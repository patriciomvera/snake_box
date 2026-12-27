import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2565332 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3309933) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 1663051) (lf 128108608643239)) (node (node (lf 88520417992841) (lf 10469269532) (lf 88520417992841) (lf 88520417992841)) (lf 12684992683) (lf 102158438002440724053245970) (lf 1666395641519816754)) (node (node (lf 118208171532435) (lf 548910) (lf 118208171532435) (lf 118208171532435)) (lf 12685090997) (lf 66526963769417) (lf 1153060609204256988)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 121510733389981) (lf 3424567))) (node (node (node (lf 109962438246537) (lf 3449251) (lf 109962438246537) (lf 109962438246537)) (lf 1482925) (lf 5167996941) (lf 1049465172316979368)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (lf 3154468879) (lf 1089990970954113170) (lf 112434528969722038816768052)) (node (node (lf 119307817394325) (lf 119858981978166) (lf 119307817394325) (lf 119307817394325)) (lf 101167352135846) (lf 123709622395033) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 851282596235411612) (lf 15101321431) (lf 3547567))) (node (node (node (lf 11476885643) (lf 9664053264) (lf 11476885643) (lf 11476885643)) (lf 7046832169) (lf 15906480269) (lf 1941613)) (node (node (lf 10182981059645284720658) (lf 136350046027806) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1466419) (lf 14564368533) (lf 66528306077785)) (node (node (lf 50029859676187) (lf 12483166266) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023593) (lf 121510733439131) (lf 3277077)) (node (node (lf 35736342749213) (lf 138553901154406) (lf 35736342749213) (lf 35736342749213)) (lf 1745101) (lf 141302345474265) (lf 3375437))) (node (node (node (lf 25840603750411) (lf 85772107743256) (lf 25840603750411) (lf 25840603750411)) (lf 32438747504683) (lf 53331750363153) (lf 876647)) (node (node (lf 47832447000599) (lf 15033720928) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 118211661586583) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 14362001475) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001642) (lf 53332555816989) (lf 3178789)) (node (lf 53330676293657) (lf 5973352521) (lf 1089997568963535010) (lf 3318163)))) (node (node (node (node (lf 10872832138) (lf 3482023) (lf 10872832138) (lf 10872832138)) (lf 1400995) (lf 13758980235) (lf 127558852821158)) (node (node (lf 114908697043081) (lf 102265050841116) (lf 114908697043081) (lf 114908697043081)) (lf 11879686285) (lf 118211795902611) (lf 134706483716275)) (node (node (lf 963857191877664914) (lf 827438) (lf 963857191877664914) (lf 963857191877664914)) (lf 16443220149) (lf 136903762043093) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280076) (lf 126458467762266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311917) (lf 139103322218701) (lf 3391803))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (lf 1368103) (lf 6241755149) (lf 7315742795)) (node (node (lf 5570256915) (lf 10603577374) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 7852433491) (lf 136905641320661)) (node (node (lf 119309428072601) (lf 128655075131446) (lf 119309428072601) (lf 119309428072601)) (lf 100617260679318) (lf 9150593986187843240088) (lf 3449251)) (node (node (lf 1288047087694594062) (lf 15705350250) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1441187618913452080) (lf 1827035) (lf 3260741))) (node (node (node (lf 86321394720907) (lf 9664225296) (lf 86321394720907) (lf 86321394720907)) (lf 11879653543) (lf 14027382927) (lf 110016382146554406048989228)) (node (node (lf 117108257235091) (lf 12214255651) (lf 117108257235091) (lf 117108257235091)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (node (lf 32437673615371) (lf 548928) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 122610245001371) (lf 3490073)) (node (node (lf 53328528793625) (lf 138554169589866) (lf 53328528793625) (lf 53328528793625)) (lf 1630279) (lf 141302345441441) (lf 3162451))) (node (node (node (lf 9731956875) (lf 100065759117336) (lf 9731956875) (lf 9731956875)) (lf 129205167038635) (lf 14027432081) (lf 7584194665)) (node (node (lf 30238650327047) (lf 15704809578) (lf 30238650327047) (lf 30238650327047)) (lf 3825639475) (lf 999917878962077846) (lf 68727329235005)) (node (node (lf 120407194820755) (lf 16241279043) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 68725987057749) (lf 3309861)) (node (lf 123705863954589) (lf 7047028745) (lf 893029) (lf 3490145)))) (node (node (node (node (lf 1543626759) (lf 3506547) (lf 1543626759) (lf 1543626759)) (lf 827437) (lf 15772377291) (lf 1908841)) (node (node (lf 7674638247921714299016) (lf 119857237147676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 133605361377491) (lf 134156727763122)) (node (node (lf 84628054252200188107210772) (lf 917550) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828646) (lf 123709622509721) (lf 17249050849)) (node (node (lf 121506572230805) (lf 138553095848026) (lf 121506572230805) (lf 121506572230805)) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3309885))) (node (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (lf 127005875314855) (lf 14832738507) (lf 130307900334251)) (node (node (lf 14161191059) (lf 117658348077086) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 6241820693) (lf 139104933028053)) (node (node (lf 7969822190145161576596) (lf 138550679928886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 51133398278171) (lf 3383707)) (node (node (lf 8191075032088930599054) (lf 16242221170) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 581699) (lf 1826975) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 9664503824) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 114362766901390) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 524323) (lf 117108525703317) (lf 117108525703317)) (lf 133602945179827) (lf 12617969311018801217558) (lf 141303956283577)) (node (node (lf 50031738707979) (lf 827456) (lf 50031738707979) (lf 50031738707979)) (lf 136901614280857) (lf 999920078253867162) (lf 3391773)) (node (node (lf 18143888220177) (lf 136355683172466) (lf 18143888220177) (lf 18143888220177)) (lf 127008023060679) (lf 9445746397716005191840) (lf 3424599))) (node (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 1053936882281627786) (lf 123709085556881) (lf 7584161841)) (node (node (lf 84022336846697872777953286) (lf 16241680498) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7852204085) (lf 66526426882133) (lf 1711436585126035516)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 103366643826842) (lf 68725718491165) (lf 3457327)) (node (lf 88521223381137) (lf 13490512009) (lf 1941733) (lf 3228003)))) (node (node (node (node (lf 4765048839) (lf 3342709) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 1053962173263995018) (lf 108807456308923179341512744)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 26941189316623) (lf 1089990970954121427) (lf 66528306159701)) (node (node (lf 88520954929289) (lf 102266795671606) (lf 88520954929289) (lf 88520954929289)) (lf 101717107957927) (lf 136904298930389) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 128657893703776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3440961))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 3288670247) (lf 15906513101) (lf 129758144512170)) (node (node (lf 12013756563) (lf 126454441230366) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 16443416787) (lf 9150688575524852891828)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 1558295504352788506) (lf 3375377)) (node (node (lf 999886538786652302) (lf 16913309820) (lf 999886538786652302) (lf 999886538786652302)) (lf 630857) (lf 1585320401323098192) (lf 3162443))) (node (node (node (lf 1171471) (lf 9664593936) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 17044108140563) (lf 14362632278) (lf 17044108140563) (lf 17044108140563)) (lf 102816619585683) (lf 122610110882003) (lf 136904835801273)) (node (node (lf 102815008792731) (lf 917568) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 1810525) (lf 3440927)) (node (lf 53328528777233) (lf 5436416071) (lf 1859683) (lf 3391835))) (node (node (node (lf 82209907429036952849072136) (lf 10201464856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009357) (lf 50033618231379) (lf 13577312604388730732592)) (node (node (lf 100615985504407) (lf 16912769148) (lf 100615985504407) (lf 100615985504407)) (lf 12416622771) (lf 66526426882121) (lf 141304224653533)) (node (node (lf 8043618172539944263826) (lf 128657222615126) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026805) (lf 123709890977949) (lf 3309875)) (node (lf 1008894837821505680) (lf 15638143177) (lf 7047274567) (lf 3211625))))) (node (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (lf 417827) (lf 12175328511995280900106) (lf 128108608413863)) (node (node (lf 97316511015049) (lf 10940022812) (lf 97316511015049) (lf 97316511015049)) (lf 11611234445) (lf 102158438020455122562727954) (lf 1666395641519685682)) (node (node (lf 118209782145171) (lf 14362001454) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 53332287234073) (lf 1153060609204256956)) (node (node (lf 51131384569883) (lf 123159932829786) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 139103053766813) (lf 3506487))) (node (node (node (lf 109962438312073) (lf 3506553) (lf 109962438312073) (lf 109962438312073)) (lf 1876141) (lf 6241787981) (lf 1117020815994978472)) (node (node (lf 3422740499) (lf 138548935098396) (lf 3422740499) (lf 3422740499)) (lf 3154436111) (lf 1744981) (lf 112434676543674628493180980)) (node (node (lf 119307280490633) (lf 123157516910646) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135830) (lf 136904298930329) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 15435874405) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1135011022429913260) (lf 1843423) (lf 3178821))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 3825541129) (lf 8707854109071898132620) (lf 68727060930667)) (node (node (lf 10182981059645553156114) (lf 138549069316126) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 63225878470707) (lf 16443482325) (lf 1693419988130267224)) (node (node (lf 50029725442059) (lf 133053390143546) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023577) (lf 121510733373595) (lf 3277079)) (node (node (lf 53328528793629) (lf 15704391786) (lf 53328528793629) (lf 53328528793629)) (lf 1876173) (lf 141302345474257) (lf 3178833))) (node (node (node (lf 25840603750407) (lf 86871619387416) (lf 25840603750407) (lf 25840603750407)) (lf 32438747488267) (lf 62128917192721) (lf 876591)) (node (node (lf 30238650327059) (lf 1335397) (lf 30238650327059) (lf 30238650327059)) (lf 8929043885775664726162) (lf 999917878962176198) (lf 1153058409375531192)) (node (node (lf 120407060603019) (lf 14630469699) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272303001626) (lf 68725718605909) (lf 3195173)) (node (lf 53330676293649) (lf 7047094345) (lf 1089999767986790562) (lf 3375457)))) (node (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (lf 1466531) (lf 129207314784459) (lf 1044962122311188646)) (node (node (lf 114909770817673) (lf 10469507100) (lf 114909770817673) (lf 114909770817673)) (lf 15906250925) (lf 133605361361107) (lf 134706483585203)) (node (node (lf 963870386017198226) (lf 1876014) (lf 963870386017198226) (lf 963870386017198226)) (lf 9002857885867424759956) (lf 119311441764505) (lf 2105567)) (node (node (lf 88521223397525) (lf 128657491050586) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311901) (lf 123709890863261) (lf 3440955))) (node (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (lf 30239724199943) (lf 7315496973) (lf 7181459531)) (node (node (lf 10134659219) (lf 100066161770526) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 5704933397) (lf 136905641320629)) (node (node (lf 119309428007049) (lf 12214730806) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 9150593986187843141784) (lf 3482023)) (node (node (lf 1288047087694561294) (lf 917605) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1441187618913452064) (lf 14967070879) (lf 3293509))) (node (node (node (lf 112709673787531) (lf 117657408552976) (lf 112709673787531) (lf 112709673787531)) (lf 12416524455) (lf 14966939847) (lf 139104127639757)) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (lf 92487031319405306755432466) (lf 1761367) (lf 13872496542763149099064)) (node (node (lf 50029859659787) (lf 14362001472) (lf 50029859659787) (lf 50029859659787)) (lf 101717107875993) (lf 120410684874907) (lf 3522841)) (node (node (lf 35736342749201) (lf 16241279088) (lf 35736342749201) (lf 35736342749201)) (lf 12027736542807803314182) (lf 141302345375905) (lf 3342675))) (node (node (node (lf 10671497359) (lf 10201071640) (lf 10671497359) (lf 10671497359)) (lf 129205167022219) (lf 15101206729) (lf 7584194641)) (node (node (lf 47830836371463) (lf 917539) (lf 47830836371463) (lf 47830836371463)) (lf 4094074931) (lf 999917328870719638) (lf 1711436585663037532)) (node (node (lf 102815008776331) (lf 16643981379) (lf 102815008776331) (lf 102815008776331)) (lf 103916399648923) (lf 68725987057741) (lf 3326245)) (node (lf 88521357598865) (lf 14027399367) (lf 958565) (lf 3514795)))) (node (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 14698504331) (lf 66528037642343)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488486540) (lf 120410953375891) (lf 133605831098546)) (node (node (lf 84628054252200188107210760) (lf 16241279022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828630) (lf 136903762043081) (lf 17249018081)) (node (node (lf 121508719763613) (lf 15033213024) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3350935))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (lf 100066833784994) (lf 15906480331) (lf 130307900137643)) (node (node (lf 10403111059) (lf 119857371365406) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 7852433429) (lf 139104933028021)) (node (node (lf 7969822186296669536392) (lf 12482773050) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1558296054712647754) (lf 3178761)) (node (node (lf 999887088878043286) (lf 16643981413) (lf 999887088878043286) (lf 999887088878043286)) (lf 614467) (lf 1843297) (lf 3260743))) (node (node (node (lf 112710479126669) (lf 15369109520) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 122059750981774) (lf 1135037413930598604)) (node (node (lf 954862087250813074) (lf 1335360) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816485367955) (lf 1540279456911474710) (lf 136905641238745)) (node (node (lf 85232590957988797898440714) (lf 1876032) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614182553) (lf 999920078253801626) (lf 3522845)) (node (node (lf 35736342732825) (lf 138554706460786) (lf 35736342732825) (lf 35736342732825)) (lf 15503909063) (lf 9445746397716005126304) (lf 3490135))) (node (node (node (lf 44533509398543) (lf 15369175064) (lf 44533509398543) (lf 44533509398543)) (lf 1417261) (lf 123709085524113) (lf 7583965233)) (node (node (lf 87421443301523) (lf 16643981347) (lf 87421443301523) (lf 87421443301523)) (lf 4094074901) (lf 53332287348809) (lf 141304224719085)) (node (node (lf 120409073868939) (lf 14362124374) (lf 120409073868939) (lf 120409073868939)) (lf 103366643761306) (lf 123709890978005) (lf 3522863)) (node (lf 123705863938201) (lf 14564335817) (lf 2007269) (lf 3309923)))) (node (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417385) (lf 1679437) (lf 136904835915977)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 981902380739747986) (lf 68727329415253)) (node (node (lf 101715631349911) (lf 12214337590) (lf 101715631349911) (lf 101715631349911)) (lf 101717107957911) (lf 123709622493337) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 15033303136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3473729))) (node (node (node (lf 10403045515) (lf 86871082516496) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 14027432077) (lf 129758144315562)) (node (node (lf 14161240211) (lf 128653464518686) (lf 14161240211) (lf 14161240211)) (lf 11879678120) (lf 14295916693) (lf 9298262528114529304756)) (node (node (lf 17044376608787) (lf 12483076154) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 122610379350227) (lf 3457297)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 11953940565911115726914) (lf 1585320401323098144) (lf 3195211))) (node (node (node (lf 17043571204107) (lf 133050571571216) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 62128917192781) (lf 925803)) (node (node (lf 17044108140551) (lf 14630469667) (lf 17044108140551) (lf 17044108140551)) (lf 133603213631667) (lf 119311441748119) (lf 1153058410180968664)) (node (node (lf 120407194837147) (lf 16241279040) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 53332555817045) (lf 3473695)) (node (lf 53330676293661) (lf 5973286983) (lf 106993846205060452603936802) (lf 3440987))) (node (node (node (lf 82209907429036952849055752) (lf 136349643374616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315365933) (lf 63228026216531) (lf 1990771)) (node (node (lf 118208171548823) (lf 12214255662) (lf 118208171548823) (lf 118208171548823)) (lf 12685058227) (lf 66526426882073) (lf 139104664527037)) (node (node (lf 8043618172539944263818) (lf 14362214486) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026797) (lf 139103053766869) (lf 3326259)) (node (lf 1008894837821472912) (lf 14564270217) (lf 7047274535) (lf 3309929))))) (node (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (lf 811043) (lf 14698520779) (lf 127008828350631)) (node (node (lf 114908697059465) (lf 10469359644) (lf 114908697059465) (lf 114908697059465)) (lf 15906218155) (lf 120410953392339) (lf 1666395090623021106)) (node (node (lf 118209782210711) (lf 14630469678) (lf 118209782210711) (lf 118209782210711)) (lf 16443187381) (lf 66526963769369) (lf 1153060609204125884)) (node (node (lf 33537319477261) (lf 14630559834) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311925) (lf 139103322218709) (lf 3522871))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (lf 1876149) (lf 7315529805) (lf 1925227)) (node (node (lf 5570224147) (lf 10603487262) (lf 5570224147) (lf 5570224147)) (lf 11142049619144025096206) (lf 5973385299) (lf 112434676557187076642734132)) (node (node (lf 101715631349897) (lf 12214640694) (lf 101715631349897) (lf 101715631349897)) (lf 828762948696850582) (lf 136903761928345) (lf 3326211)) (node (node (lf 1302559) (lf 15436914790) (lf 1302559) (lf 1302559)) (lf 1135011022027194524) (lf 15101321375) (lf 3195205))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 7046897705) (lf 14027415751) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 376867) (lf 86321931657363) (lf 86321931657363)) (lf 63225610002451) (lf 14832803989) (lf 1693419988130267192)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 122610245066955) (lf 3375385)) (node (node (lf 18144022437905) (lf 133056611369066) (lf 18144022437905) (lf 18144022437905)) (lf 1876181) (lf 141302345474209) (lf 3211601))) (node (node (node (lf 9961448974183116652550) (lf 10939990040) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 58827831894059) (lf 12396716465226405969936) (lf 843823)) (node (node (lf 47830836371475) (lf 15435874339) (lf 47830836371475) (lf 47830836371475)) (lf 8929061900174174208146) (lf 999917878962176150) (lf 2072701)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 68725718605901) (lf 3227941)) (node (lf 88521357631641) (lf 5436416009) (lf 827491) (lf 3408225)))) (node (node (node (node (lf 1543577607) (lf 3391859) (lf 1543577607) (lf 1543577607)) (lf 1859747) (lf 120410282221707) (lf 127558852591782)) (node (node (lf 6493974569610265067656) (lf 10469531676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 120410819158163) (lf 134156727894226)) (node (node (lf 963870386419851410) (lf 15435874350) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 123709622509769) (lf 2097374)) (node (node (lf 103914654638235) (lf 14630649946) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810909) (lf 139103322218653) (lf 3506491))) (node (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (lf 56628540203047) (lf 100344827939109294114947084) (lf 13355929156955920744490)) (node (node (lf 10403094675) (lf 102265185058846) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 7852466261) (lf 139104664576213)) (node (node (lf 6789122479188201341064) (lf 133053121708086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 9150593986187708924056) (lf 3514795)) (node (node (lf 122606352326811) (lf 1876080) (lf 122606352326811) (lf 122606352326811)) (lf 1441187618913386528) (lf 1827031) (lf 3342661))) (node (node (node (lf 95118293049483) (lf 119856431841296) (lf 95118293049483) (lf 95118293049483)) (lf 11342766217) (lf 13624729743) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 12482723875) (lf 117108525670547) (lf 117108525670547)) (lf 102816619602099) (lf 48934106587159) (lf 141303956283625)) (node (node (lf 50031738740763) (lf 14630469696) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 999920078253867210) (lf 3244315)) (node (node (lf 53328528793617) (lf 16643981424) (lf 53328528793617) (lf 53328528793617)) (lf 14430052551) (lf 9445746397716005191888) (lf 3359063))) (node (node (node (lf 10671480971) (lf 117657945423896) (lf 10671480971) (lf 10671480971)) (lf 837764100167843978) (lf 14027399313) (lf 7584194609)) (node (node (lf 47832447049751) (lf 1335408) (lf 47832447049751) (lf 47832447049751)) (lf 7852171315) (lf 1777753) (lf 1711436585663037500)) (node (node (lf 120407194820747) (lf 16912449603) (lf 120407194820747) (lf 120407194820747)) (lf 102816351084699) (lf 68725987057693) (lf 3309863)) (node (lf 123705863954585) (lf 14564270279) (lf 1876195) (lf 3539297)))) (node (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (lf 1384611) (lf 15772246155) (lf 66528037642313)) (node (node (lf 7674638256168252850312) (lf 10469810204) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189349415) (lf 133605092909203) (lf 2007157)) (node (node (lf 88520954929301) (lf 16643981358) (lf 88520954929301) (lf 88520954929301)) (lf 1396146674501730326) (lf 119311441666201) (lf 141304157634784)) (node (node (lf 121506572181645) (lf 15369764960) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3375425))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (lf 126455112851618) (lf 13758980237) (lf 129207851638955)) (node (node (lf 12013723795) (lf 123155906297886) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 14564368595) (lf 136905641074869)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 1558296054712647706) (lf 3293449)) (node (node (lf 999887088878043278) (lf 16644874360) (lf 999887088878043278) (lf 999887088878043278)) (lf 680003) (lf 53332555800657) (lf 3293511))) (node (node (node (lf 918828891648401546) (lf 126453501706256) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 122059750949006) (lf 1135037413930598572)) (node (node (lf 954862087519248530) (lf 1335363) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213615283) (lf 1540279456911376406) (lf 141303956185273)) (node (node (lf 87421711769747) (lf 15435874368) (lf 87421711769747) (lf 87421711769747)) (lf 833265998702641304) (lf 990912328639266970) (lf 3359007)) (node (node (lf 53328528777241) (lf 138555109113976) (lf 53328528777241) (lf 53328528777241)) (lf 126458200129735) (lf 9445746397715736690848) (lf 3539287))) (node (node (node (lf 82208726765350394861289480) (lf 126454038577176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094042157) (lf 1008921229187940496) (lf 62129722695729)) (node (node (lf 100615582834835) (lf 16644333688) (lf 100615582834835) (lf 100615582834835)) (lf 7852236853) (lf 66526963769431) (lf 141304224719069)) (node (node (lf 6862900449933387776138) (lf 15369683030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 102816283967642) (lf 123709890977997) (lf 3162419)) (node (lf 123705863938193) (lf 15638077641) (lf 1892455) (lf 3342691)))) (node (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 5436448843) (lf 136904835915945)) (node (node (lf 1812111379) (lf 10469900316) (lf 1812111379) (lf 1812111379)) (lf 3288719375) (lf 1089988771796639890) (lf 68727597867093)) (node (node (lf 119307817394327) (lf 12214362166) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 136903762026649) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 133055940280416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3506497))) (node (node (node (lf 11476787339) (lf 9663963152) (lf 11476787339) (lf 11476787339)) (lf 3825606697) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 14161436819) (lf 10604118046) (lf 14161436819) (lf 14161436819)) (lf 11879678096) (lf 14832836821) (lf 9298276040562678857908)) (node (node (lf 17044376608779) (lf 126456320278586) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023605) (lf 122610379350171) (lf 3522833)) (node (node (lf 18144022470681) (lf 15435956326) (lf 18144022470681) (lf 18144022470681)) (lf 1679561) (lf 1585320401323032608) (lf 3244363))) (node (node (node (lf 17043571204103) (lf 136349106503696) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 53331750395921) (lf 925799)) (node (node (lf 30238650343447) (lf 14631067738) (lf 30238650343447) (lf 30238650343447)) (lf 133602945163411) (lf 119311441649815) (lf 1153058410180968632)) (node (node (lf 102814874558611) (lf 16643981376) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 53332555817037) (lf 3490079)) (node (lf 35736342700049) (lf 7047028807) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 97316511015053) (lf 138548666662936) (lf 97316511015053) (lf 97316511015053)) (lf 7315234829) (lf 50033618214931) (lf 64329148424243)) (node (node (lf 118209782161559) (lf 12482723886) (lf 118209782161559) (lf 118209782161559)) (lf 12148170901) (lf 66526963769429) (lf 139104664395965)) (node (node (lf 8043618171440365453450) (lf 133055269191766) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738222026781) (lf 121510733455517) (lf 3359031)) (node (lf 1008894837687255184) (lf 15638012041) (lf 6912794663) (lf 3359083))))) (node (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 15772262603) (lf 127558852821190)) (node (node (lf 114909770817679) (lf 100066027552796) (lf 114909770817679) (lf 114909770817679)) (lf 12685025453) (lf 133605092925651) (lf 134706483716307)) (node (node (lf 819742003801809042) (lf 15033172014) (lf 819742003801809042) (lf 819742003801809042)) (lf 12685058197) (lf 123709622509781) (lf 1153060608667254972)) (node (node (lf 85837127663781805736280084) (lf 15369715802) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 123709890928797) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (lf 1026919682631073954) (lf 7315628109) (lf 7315742819)) (node (node (lf 3422773267) (lf 10940039198) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 6241820755) (lf 139104933028083)) (node (node (lf 119307817394313) (lf 15369420854) (lf 119307817394313) (lf 119307817394313)) (lf 101167352037526) (lf 8265118743802991411352) (lf 3350935)) (node (node (lf 1288047087694594070) (lf 15704342629) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 35738222010417) (lf 14967070935) (lf 3227973))) (node (node (node (lf 7453250302387237781643) (lf 9664200720) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 89464347826477860678582280) (lf 14027415695) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 1335342) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 16443416725) (lf 1693419988130136120)) (node (node (lf 50029859659795) (lf 138550948364346) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 122610245066907) (lf 3424537)) (node (node (lf 35736342749209) (lf 136355146301546) (lf 35736342749209) (lf 35736342749209)) (lf 125358554317000) (lf 141302345441489) (lf 3293521))) (node (node (node (lf 87420906365067) (lf 10200924184) (lf 87420906365067) (lf 87420906365067)) (lf 102815948431499) (lf 15101206733) (lf 1648379043383132206)) (node (node (lf 47832446984211) (lf 15436374118) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 972895731106496662) (lf 68727329366077)) (node (node (lf 102815008776339) (lf 917571) (lf 102815008776339) (lf 102815008776339)) (lf 1414162721943142426) (lf 68725718605853) (lf 3260709)) (node (lf 88521357631633) (lf 5973286921) (lf 860261) (lf 3440993)))) (node (node (node (node (lf 2617319431) (lf 3424627) (lf 2617319431) (lf 2617319431)) (lf 434221) (lf 129206375243915) (lf 127008761233574)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 133604958691475) (lf 134156727894194)) (node (node (lf 1253401) (lf 15704342574) (lf 1253401) (lf 1253401)) (lf 31339772796951) (lf 136904298930391) (lf 17249050873)) (node (node (lf 121506840682651) (lf 136354072559706) (lf 121506840682651) (lf 121506840682651)) (lf 68723570745373) (lf 139103053717661) (lf 3522875))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 14027432139) (lf 130307900334283)) (node (node (lf 12013707411) (lf 10603724830) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 7852499029) (lf 139104664576181)) (node (node (lf 7969714099905612644488) (lf 136351656640566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 1794139) (lf 3547567)) (node (node (lf 88521357582479) (lf 16241279077) (lf 88521357582479) (lf 88521357582479)) (lf 1441187618644951072) (lf 14967038111) (lf 3162439))) (node (node (node (lf 112710479093899) (lf 123154966773776) (lf 112710479093899) (lf 112710479093899)) (lf 15637749927) (lf 122059750981830) (lf 130307900154029)) (node (node (lf 99516339658901) (lf 12483584058) (lf 99516339658901) (lf 99516339658901)) (lf 100617462112403) (lf 1540279456911474758) (lf 141303956283609)) (node (node (lf 50031738707987) (lf 15033172032) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 8191345281055680184474) (lf 3326235)) (node (node (lf 53330676293663) (lf 16912449648) (lf 53330676293663) (lf 53330676293663)) (lf 15503794375) (lf 8302034753247350751392) (lf 3408215))) (node (node (node (lf 86871083442314) (lf 119856968712216) (lf 86871083442314) (lf 86871083442314)) (lf 1053944578930204834) (lf 15101206673) (lf 7584161873)) (node (node (lf 47832446984199) (lf 16241279011) (lf 47832446984199) (lf 47832446984199)) (lf 4094107701) (lf 53332287348821) (lf 1711436585662906428)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 103366643826858) (lf 68725718556701) (lf 3408169)) (node (lf 123705863954577) (lf 15638012103) (lf 1908965) (lf 3162467)))) (node (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 129207314768011) (lf 66528037642281)) (node (node (lf 7674638256168252833928) (lf 15369207836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 119307280507029) (lf 16912449582) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 136903762043033) (lf 3162371)) (node (node (lf 121508719730829) (lf 126458870415456) (lf 121508719730829) (lf 121508719730829)) (lf 103916399599773) (lf 9298167940976811344028) (lf 3408193))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 1384489) (lf 14832771277) (lf 129758144512202)) (node (node (lf 14161207443) (lf 15369224222) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 14832804051) (lf 9298276040563618513076)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 1558296054712582170) (lf 3244303)) (node (node (lf 999887088878010510) (lf 16912449637) (lf 999887088878010510) (lf 999887088878010510)) (lf 811075) (lf 53332555800609) (lf 3342663))) (node (node (node (lf 918828892453707914) (lf 128652524994576) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524425) (lf 122059348295822) (lf 1067481769849749676)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (lf 133602810945683) (lf 1540278906820018198) (lf 141303956054201)) (node (node (lf 87421711769739) (lf 15704342592) (lf 87421711769739) (lf 87421711769739)) (lf 1116994424628740264) (lf 999919527894007962) (lf 3408159)) (node (lf 35736342732817) (lf 1646665) (lf 9445746396616225063072) (lf 3359067))) (node (node (node (lf 82209907429036952849072140) (lf 128653061865496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315267629) (lf 1728595) (lf 62129454063665)) (node (node (lf 118207768879251) (lf 16912449571) (lf 118207768879251) (lf 118207768879251)) (lf 7852171285) (lf 53332287348761) (lf 141304224719037)) (node (node (lf 8043492070650799079562) (lf 126458199326806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1548349) (lf 139103322218715) (lf 3277107)) (node (lf 123705863905425) (lf 14027399305) (lf 7047274595) (lf 3178857)))) (node (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 7315497035) (lf 136904835670185)) (node (node (lf 3422724115) (lf 133051376877596) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 1089990970819895442) (lf 68727597867061)) (node (node (lf 101715631349909) (lf 117659958689846) (lf 101715631349909) (lf 101715631349909)) (lf 100617327796375) (lf 136904298930377) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 15101321435) (lf 3522881))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (lf 3288670217) (lf 14832738445) (lf 129207784521898)) (node (node (lf 7748434236364146507923) (lf 133051511095326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879645328) (lf 16443449557) (lf 2039929)) (node (node (lf 32437673631771) (lf 128655343566906) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 121510733439179) (lf 3178773)) (node (node (lf 18144022470673) (lf 136354877866086) (lf 18144022470673) (lf 18144022470673)) (lf 1745097) (lf 1585320401054597152) (lf 3342667))) (node (node (node (lf 25840603766799) (lf 138548129792016) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 62128917192777) (lf 925743)) (node (node (lf 47830836387863) (lf 15033172003) (lf 47830836387863) (lf 47830836387863)) (lf 133603213598867) (lf 122609976631495) (lf 1153058410180837560)) (node (node (lf 120407060603027) (lf 16912449600) (lf 120407060603027) (lf 120407060603027)) (lf 33539064487963) (lf 68725987057755) (lf 3522847)) (node (lf 53328528744465) (lf 4899528713) (lf 1053968771944571042) (lf 3539291))) (node (node (node (lf 114908697059469) (lf 86871887822876) (lf 114908697059469) (lf 114908697059469)) (lf 11879686315) (lf 63227757748243) (lf 1666395641519816786)) (node (node (lf 100615985488019) (lf 524334) (lf 100615985488019) (lf 100615985488019)) (lf 16443154611) (lf 53332287332377) (lf 139104127525053)) (node (node (lf 8043618172539877081226) (lf 136353804124246) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311931) (lf 139103053766861) (lf 3408183)) (node (lf 1335331) (lf 8560262142083443769480) (lf 128108608643271) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fa4ebc49109c5 0x211a158c2b10572 0xac61588841055e 0xf1a4ecc65f1219) (w 0x115420389db87e6 0x114a4eec70b08ae 0x1c2c4efc45707d6 0x278e24a800893c3)) (q (w 0xf1c1e689e589c6 0x279e3858415080e 0x24424ecc9d91379 0x27644f4c65d0cca) (w 0x27ae41a875493b3 0x27be0d389ed8f2a 0x267a4f8c3d313b1 0x1e52309c9970c26))) (q (q (w 0x27b41d649f3906a 0x266c282887893eb 0x5340d349f7939a 0x23044a281cf13f3) (w 0xf403749fb931e 0x27fe234845293fb 0xebc3cfc72f0f3d 0xebc396879c9403)) (q (w 0x4e41b84a038eba 0x281e410881e940b 0x10540044a098f32 0x125434386371417) (w 0x1c2c27689f109c6 0x53449c4a0d8de6 0x22d41b881c7034e 0x260c00481010166)))) (q (q (q (w 0x283e06b84150822 0x138c508c3f30a59 0x1c2c31b844f0d0e 0x1ab437987110e1e) (w 0x28562ee86069427 0x266c38786110c26 0xfe44f246138e22 0x19744cb49e58e16)) (q (w 0x1c444cd8607142f 0x1ab420383c713ca 0x279650984150be6 0x1a1c3448a0f09d5) (w 0x2074398875513ca 0x21c41a18a130d96 0x283437b86950e16 0x184c3878711133e))) (q (q (w 0x1b2e01e863a8c27 0x3dc1e38009080e 0x138c275851513ba 0x14541e349e58e16) (w 0x18dc20389e7141f 0x1bcc2f989e50d0e 0x27ac40e49e58d5a 0x1f9a4f3c6c70356)) (q (w 0x286e40f8a199042 0x278a50ec1cf0b7d 0x278e4f28a13082a 0x13ac34980b50011) (w 0x284c20a870b13c6 0x27ac3f149e393ca 0x288650e81ab143f 0x273449583350d8d))))) (q (q (q (q (w 0x1d54398881d0cba 0x22f2511c1cf0356 0x2072511ca230cba 0xd0c4f34a25906a) (w 0x26fc43a88b903c2 0x2408081031446 0x13ac4ee80d700b2 0x278c2ee868709c6)) (q (w 0x27945098613082a 0x1c3c34a85f30e16 0x1f8a309ca0d0d5a 0x20d43c349dd906a) (w 0x1eac3f087688f0f 0xeba4f1c3bb0426 0x266a4f2c6c71412 0x27c430949e7942e))) (q (q (w 0x82410686388c27 0x283616e800893e3 0x183c303824f0466 0x197c4814a13879e) (w 0x27c43098a1792f6 0x28943be46138de6 0x2896208854c9447 0x188a513c32b0645)) (q (w 0x113c1fa8a29849e 0x1c2c1e9860f0c0e 0x19744dd4a2b8e1e 0x17cc4bc8a2b145b) (w 0x22515c6131386 0x10bc4ed4a2f807e 0x28bc519c4551463 0x1c2c27184eb016a)))) (q (q (q (w 0x28d41e98a2c946b 0x23a435685f30d26 0x28ac30989791386 0x28de2048008946b) (w 0x28da51cc3cd078e 0x181c5164a3791d2 0xf1c01f845507ea 0x125451c8a370832)) (q (w 0x1c2c5158a350922 0x270c47486ad0be6 0x1062515c61312f2 0x2cc2968551077a) (w 0x115401f8a2f01ee 0x1c2c27584e31462 0x22ec0f18a20945b 0x14b423480fb10ae))) (q (q (w 0x16422c83f3078e 0x35c5168457089e 0xf4c27184eb09da 0x25e451585df0d0e) (w 0x1c2c30988e91332 0x1bd4388870f0be6 0x197c48746138d5a 0x11a423683c69443)) (q (w 0x3d416e83229457 0x288651089c2945b 0x1a4c517c6050651 0x286c3634a3585ba) (w 0x28e63968822946f 0x177422b89e107a9 0x105431d8637007a 0x132c0048a3b8e16)))))) (q (q (q (q (q (w 0x1d7e397875e947b 0x10442a686870c6d 0x28fe37a86f30e16 0x1bcc4f88a3d0c25) (w 0xabc4424a3d9442 0x6a41d783ab0306 0x1f0c3a1846501e2 0x1ebc3d987190e42)) (q (w 0xec400b83cb0846 0x16fc26784d30b76 0xabc1d740f189ea 0x1ece4cd89070e87) (w 0x26343e1c5611139 0x3c42dd84631483 0x1f9c3d984f50b7e 0x1ca43aa87cd0f32))) (q (q (w 0x1b1440e881f0e62 0x273432f891481e3 0x4bc0dd80f10f67 0xc8c1958359021e) (w 0x16411981a1061a 0x2ec11384550506 0xfe423b80b70162 0x184412783f507fa)) (q (w 0x284c303860f0d26 0x101c1e383d7079e 0x1c2c2fa85dd0c6e 0x1c4438786950be6) (w 0x1abc35686f70dea 0x132c51d8a3f13e2 0x16fa078c0990de6 0x1d6a37ac3af0ce6)))) (q (q (q (w 0x115a4f8c7711012 0x3b44fc4a138792 0x28fe1be889c9477 0x1c2c0db80b30369) (w 0x3c607889d89487 0x2502522c65d1335 0xc8a523c93d0cba 0x35c1914a4981ea)) (q (w 0x18e42ee89d89497 0x1bcc3098a3d01e2 0x19744aa40f19442 0x197c47f461392b2) (w 0x3c60788a2192b2 0x28f632d86611379 0x73c526c14d0351 0x28ce5198456949f))) (q (q (w 0x29464de82311255 0x104c22b803b0aa5 0x72c4274a538e16 0x196c4a04a55839e) (w 0x82c16f800894af 0x1c2c237845494b3 0x1c2c0f781b694b7 0x1dd6413877494bb)) (q (w 0x297e10982c90ec2 0xc42530c1050371 0xdfc1d44a63866a 0x299e18286bc94cb) (w 0x29a61f583f309d1 0x6aa502c3771409 0xb82535c1c901ba 0xa143814a6d85f2))))) (q (q (q (q (w 0x1e1c3ca4a6f8502 0x28c625a8a3094e3 0x6aa539c6a70d21 0x175253ac3ad13da) (w 0x20bc3f24a778a42 0xe6c1b84a79905a 0x29f607d81b694f7 0x240c53fc0fb0365)) (q (w 0x23640044a819152 0x2a16398882a9507 0x1e743f4c7eb0fd1 0x1e02544c5bd150f) (w 0x1e0618a87298e52 0x16f23aaca850ea9 0x20bc3cb4a8b943e 0x2a3e1d68a8d905a))) (q (q (w 0x2a460af81630011 0x2a4e0ae81610011 0x1f8c54ac8350fad 0x2a66396878c952f) (w 0x1d5c3c4c82f0f11 0x2a6654c87dc9537 0x233e4678a91126d 0x58446ec8dd0011)) (q (w 0x233c548c16502ba 0x2a7654a882a919f 0x2254fc8f90011 0x238400448d391a6) (w 0x2a8623583c691c3 0x17442ea85890b0a 0xf4c2274aa38e22 0x2a862ba8aa0954b)))) (q (q (q (w 0x1624553c4670ba5 0x2a8c290851b078e 0xf1a554c7110b46 0x154a555c5890b0a) (w 0x283a556c57f080a 0x2a1c1d64a0f8a16 0x1dc63958770955f 0x5e2558c06d11c1)) (q (w 0xf1a0bcc17b0006 0x20d43be417b88ce 0x28e651c86c69567 0x1e5255aca090d8d) (w 0x2ae618a8ab79566 0x1d7418a872d0f05 0x17c42f987009577 0x2afe41087d0957b))) (q (q (w 0x2b0e26a8ac18eb2 0x2074562c8350f99 0x2b263948758958f 0x1dca465c8cb0011) (w 0x28e43e947738e5e 0x15fe2bf83c69473 0x248c48f84f5125d 0x2b3656287e29597)) (q (w 0x1d72567c82f1059 0x27cc3e6472d8e5a 0x253c19a899e93e7 0x1b40da4ad19246) (w 0x1dda56ac16b15a7 0x1c863b382cb0e42 0x1d9e4ba88d9044d 0x1c0a46cc7a30775))))))) (q (q (q (q (q (q (w 0x89a4bac5f10be6 0x1daa47cc9b911f2 0x154a393c2130e4e 0x3cc0d9476b8826) (w 0x1b7a56cc16715af 0x17cc3474adb8d4e 0xdc4020836e95bb 0x2b860b781b895bf)) (q (w 0xca2571c06d11a5 0x1a3a572c2070416 0x1040044ae78d4e 0x2bae2ee863895d3) (w 0x6ca576c5a30e19 0x20bc3ec4aef82d2 0x14d4579c7cf15e3 0x2bde2ee869295eb))) (q (q (w 0x1ba57cc47b0a69 0x2bee22a844f007e 0x22ea57ec4130a99 0x228a57fc8bd0cb6) (w 0x2262580c37f06fa 0x250a581c93d06fa 0x245a4a1c89f06fa 0x6aa582c8850716)) (q (w 0x231c0044b079406 0x2b9657280089613 0x2b4262819101a9 0xbf617e80d48323) (w 0x2c2e44981411305 0x2c362f685f30d19 0x2c3e285848909c9 0x270a11ac2070469)))) (q (q (q (w 0x1b72588c6610cba 0xc8a589c5ef0be6 0x11d258ac0f505b2 0x115422b83f3085e) (w 0x1cae3958806962f 0x201e4e186631221 0x201c32f865b121d 0x240c27a89149633)) (q (w 0x241c33189989637 0x26842b38982963b 0xa3c31d4b1f9126 0x10e432c4b218502) (w 0xf0423a4b238be2 0x20d43fe4b25877e 0x2c9e15683ae8ffb 0x1e2c407c821101d))) (q (q (w 0x2ca641a880a8f17 0x3ec595c1e50365 0x86c1108356965b 0x1bbc54683aa965f) (w 0x2034417877e9663 0x2a16542880a8eff 0xdc2599c1010011 0x1c5a59ac2f90602)) (q (w 0x43b08b37904e 0x1a643634b398426 0x2cee28286c68d33 0x203259ec37706e1) (w 0x5a4469480d905e 0x1c6438b8000967f 0x1c661f583d48e2f 0x2d06398877d0625))))) (q (q (q (q (w 0x23825a1c6970d05 0x288c3644b4582d2 0x1c642294a23862a 0x12dc2ce471988ae) (w 0xccc19a887a8b3b 0x29c65388364968f 0x2d2647d833511fd 0x1e3a5a5c2c306cd)) (q (w 0x1a5c377472f8e5e 0x2cee19c8b3a8f1f 0x178610685ed0bc1 0x1baa5a6c7871055) (w 0x10c31f4b4f8ada 0x104422b4b518082 0xf401f863e96a7 0x2d5e19a83ae96ab))) (q (q (w 0x1c125acc6950e01 0x18da5adc69506ee 0x15ec2bf46ff8dfe 0x155a5aec54d0aff) (w 0xc4a5afc1710926 0x1c125b0c3ab156e 0xd8a5b1c5590d2a 0x12e424e4b658586)) (q (w 0x1e8c41387c896cf 0x1ee641387b88f93 0x1b22550c5731541 0x18443054b698c22) (w 0x2dae15688588c17 0x2dbe1578b6d9222 0xf1a5b6c2b116d9 0x13ac27283cd0a0e)))) (q (q (q (w 0x14341e684e896e3 0x2dd6248855696e7 0xf1a5bbc3d308ad 0xe044454b798aea) (w 0x2df625e83c696f7 0xf1a518ca3109d1 0x174a5bfc5070a1a 0x2ec0be4b8183d2)) (q (w 0x147e28f83c69707 0x19fa5c2c21b06b1 0xf1a405c7311016 0xc1435d4b87896e) (w 0x2de25c4c6db0dc6 0x13ec3634b8b8ae6 0xaf25c7c697171b 0x6d215ec2bf0436))) (q (q (w 0x10c22942bf8b8a 0x9643104b91857e 0x18225c9c6db0dbe 0x11ac0bd4b958466) (w 0x2e5e125823482f7 0x225ccc3290646 0x20ac378486590ca 0x2cdc3d147318e62)) (q (w 0x223d1c3bb0002 0x19c0da4215842a 0x175421b85d0966f 0x2e7616d83749737) (w 0x2e7e2e983f30ba1 0x219a5d0c3770e0d 0x6d25d1c8fb0666 0x177a5d2c06703de)))))) (q (q (q (q (q (w 0x2abc2dd45df8bda 0x165c1e08598955f 0x166623185be8b2f 0x1a325d3c04308ad) (w 0x122c2a88ba98986 0x16940f68ad89757 0x2ebe208844e975b 0x1b7a5d8c5770e09)) (q (w 0x13925d9c6db04b2 0x210a5dac4eb07da 0x84a5dbc8fb00be 0x2b0426947218e42) (w 0x2eee3858b769773 0x69c5deca1f0b75 0x2f0606f81a6977f 0x17825e1c2db0d25))) (q (q (w 0xb3c1914bc58c0a 0x2f264178756978f 0x2f2e1fa83eb0c19 0x6aa5e6c5dd0d19) (w 0x89a5e7c3131592 0x2ecc3808301051e 0xe2c1d54bd18dbe 0xbfc34586b897a7)) (q (w 0x2ad655a83aa8d17 0x1f5a5eac16f06e1 0x16fa398c5330e62 0x1f625ebc4d5159a) (w 0x11e43d14bc99792 0x18ac29c4bd988fa 0x20bc40887d90cfe 0x18ae3ae87570fd6)))) (q (q (q (w 0x2f6e290851b078d 0xdba28cc5190a3d 0x16fa28fc2ff0612 0x2f7e0d48bdd943e) (w 0x267a5f0c13f034d 0x290a5f1c9a10e1e 0x13dc5614be583ce 0x21825f3cbc101be)) (q (w 0x25a5f4c837037e 0xf4c2754beb8046 0x157c29b4bed8b5a 0x2fc638883a497df) (w 0x2fce021803b08a5 0x2fd629a8a970b75 0xa140208a9304d9 0x176431b863f1527))) (q (q (w 0x159c34b889d0cfe 0x1c4438989cf139a 0x197c20088ed1336 0x1f6429c85351632) (w 0x1d5c3f5882f1022 0x20425fbc1390eba 0x2fe63ee867f0fd6 0x10043f985390bb6)) (q (w 0x1a5c39184530fc2 0x273c4e6800108de 0x23ac4b389ab10b2 0x266c38587110e26) (w 0x11ec32f86630cca 0x18403180e50272 0x6a40d3805900be 0x2fde23d8bf70272))))) (q (q (q (q (w 0x18dc31f8a931109 0x14d42ec84010ace 0x20443ec867f0a72 0x18ac3f5882f121e) (w 0x231c09c875d0eae 0x19c4362462b922e 0xb04191832b075e 0x1e5440e88110d06)) (q (w 0x1f5c3ee88350fd6 0x4c412b80208ebb 0x172c068812f1527 0x22140bd85c708de) (w 0x10042b3845313c2 0x23ec3ae85390a6a 0x16443380d701da 0x18ac0d48bc1034e))) (q (q (w 0x244448b89150d2e 0x242c48387110e26 0x4e423d870b17ee 0x1c943c987be8b8f) (w 0x18da315c0010806 0x7ac0db475d8c96 0x27fa5fbc70b00d6 0x1a3a5fdc70b080a)) (q (w 0xbc41d54bfd85b6 0x2ffe1c286ed070a 0x18fa600c6a90c45 0x73c47f4c03882a) (w 0x21040f188fe980b 0x30261b888fc980f 0xc4a605c2c10625 0x30360d38ac99592)))) (q (q (q (w 0x16ea607c1db11fd 0xc5a3e8c7d11432 0x2b040d54a198bfa 0x69a609c4d31823) (w 0x2b0c0d34bdd97ba 0x2e7260ac0ed1587 0x92411a4c1784d6 0x306e0e488669833)) (q (w 0x159c1bb81a11109 0x241260ec6eb0dda 0x168c4834c1f8b52 0x308e1cd88849843) (w 0x30962af8561122e 0x22a2613c1e111fd 0x1eb41dd4c29980a 0x30ae09888668f5b))) (q (q (w 0x219a616c34311fd 0x27743be4c2f81fa 0x6e23bec3130b76 0x2a3437849dd80da) (w 0x30ce03684569863 0x6ca61aca790dd5 0x1fac3e94c378376 0x30ee1358a589873)) (q (w 0x30f6170800304d9 0x2f4a61fc1ed0215 0x1e12620c7ed0f3e 0xfc0da47858f42) (w 0x31161c083629887 0x1f6a623c0ed1151 0x9b240fc81f1042 0xf4c2714c4986da)))))))) (q (q (q (q (q (q (q (w 0x8cc20a8a0c9897 0xa14600863f0c12 0xc5a506c5dd0436 0x283432c4c018f0a) (w 0x1a4c463890b0782 0x27642ee868d0d5a 0x210403588a8941b 0x313e1ea844e989b)) (q (w 0x7342de8a1f0351 0x22a4420814d08c6 0x164004806d00d2 0x314647e88c708a6) (w 0x314e2d683d508a1 0x315601e8c3b04d9 0x312262bc2350641 0x30ec61e4c498082))) (q (q (w 0x1af430e86090462 0x1a4c31f82ff044e 0x193c4ec85dd0d1a 0x28341e384330c96) (w 0x16f2506c90b118e 0x3b40d34a97952e 0x30b661686c8987b 0x205a62cc1f710cd)) (q (w 0x1a8c3d58c5b8fc2 0x2afc2694c5d8776 0x2dc1914c5f8fce 0x182412586e298c3) (w 0x193c1134c638c3a 0x319625c86ab078e 0x319e2ee8c630dbe 0x193c001826d0c7d)))) (q (q (q (w 0x31a61e3849b0866 0x1874635c2310c11 0x1aac168868e98db 0x12dc5e8870498df) (w 0x192c35383c7096a 0x6ec04b884097a3 0x1f942dc85bb08c6 0x157c375882d105e)) (q (w 0x2ba65748552905b 0x9244168905092e 0x1104304863f049a 0x1874219843d0872) (w 0x1a9c63283c7122e 0x242c46386950972 0x27642ee8a0d0c82 0x10cc21c8aa498e3))) (q (q (w 0x242c639c3c70936 0x1774638868f017a 0x1ed263aca0d13b2 0x5c1e586a118b6) (w 0x133c269845f05ea 0x20ac3e785b90dd6 0x1f6441a882f0fc6 0x100429987310fae)) (q (w 0x196448182850c7e 0x31d41e084a3090e 0x2424480852f0abe 0x11dc320867b1216) (w 0x27642ee85f5141a 0x1ed637286bf1222 0x193c31f8c490aa5 0x122c1e38433087a))))) (q (q (q (q (w 0x1c3c5e847d98bba 0x1a3c3ec890497a3 0x27642ee8c710f6a 0x28345e889171222) (w 0x1c323dac8c71216 0x312648387d98e26 0x1e9c1dd47b58f6a 0x206c27984ef0f4f)) (q (w 0x100c1e987bd1206 0x1f5c29985350062 0x20ac20d8607106a 0x319437583c70c3a) (w 0x242448086950972 0x177423b86410c4a 0x2f4448b855f13b2 0x316e463890b141a))) (q (q (w 0x242c2978c7313b1 0x2212638ca0d017a 0x16f40c281bb0346 0x1ea41dd845b085a) (w 0xbd43508815100a 0x1f043f1882b0dd6 0x14cc39887d7106a 0xa44279863f0802)) (q (w 0x19644818285051e 0x128c24384bb096e 0x316c3478c710782 0x19ec48489010abe) (w 0x27642ee84770c82 0x245c3da86bf1222 0x231c4858a0d17a2 0x2ba431f41859892)))) (q (q (q (w 0x10b61e38433087a 0x24143dac48b092e 0x283448588c7030a 0x20b20c2c9d90bba) (w 0x1104304824d0492 0x31941e3861d0872 0x177432086950972 0x28345e8891713b2)) (q (w 0x22a23e0c8c71216 0x16ec416cc050b62 0x14cc3eb88350fc6 0x1964142863f0802) (w 0x2f42d6849b0782 0x177423b87c10d1e 0x14bc0c2891113b2 0x28345e889170abe))) (q (q (w 0x311a3e0c8c71216 0xdcc582831302b2 0xd3c47d8a6d11fe 0x13dc3f588670f06) (w 0x14cc39889030fba 0x18fc1e38401090e 0x89c142864f051e 0xcac17c82c1017a)) (q (w 0x316c6318c670d1e 0x19042af87c109da 0x1c2c4ec85dd08ee 0x28345e88917030a) (w 0x61461088c71216 0xb820c2c185183e 0x1c32327c2311876 0x242c1e3864b0e2a)))))) (q (q (q (q (q (w 0x18fa3e0c5b3030a 0x8ca3ebc2851416 0x188c113860905a2 0x1774327860895d3) (w 0x1f8c2dc464f843a 0x1f34628883508b2 0x183c1e484cf1876 0x231c574864f049e)) (q (w 0x177431f89111216 0x2c6c48184771416 0x121c3eb84b90d1e 0x61450687c1091e) (w 0x2f4646389d90bba 0x66c3f181bb0b7d 0x10401b883508b2 0x315400487cd08a6))) (q (q (w 0x93c30783c9099e 0x282c2ee863f0c9e 0x158444285dd15d2 0x2c6c34787d717a2) (w 0x12ec25c84b71206 0x231c3e0848f090e 0x177450684771216 0x183a327c18513b2)) (q (w 0x30723e0c6071452 0x2c448b868f0d2a 0x10f422080bb017a 0x242c1e3849b0c96) (w 0x27642ee8a0d0c82 0x5341b24a0b8a5e 0x18fc61d825f11fa 0x17742d8844b1152)))) (q (q (q (w 0x1a3c32c870506ee 0x123c25c84b70fae 0x20ac3c68a0b0782 0x1f343e988350fd6) (w 0x137c4818b1b099e 0x11dc463864f0e16 0x6143e083c9141a 0x137e48589d90bba)) (q (w 0x24142d485dd0f69 0x276450688c709be 0xc241b844df9216 0x2f434786bd0c9f) (w 0x126c634864b0176 0x14bc50688c7078e 0x242c2ee87c107a6 0x1c320c2c18513b2))) (q (q (w 0x1f5c32c87b58e22 0x231c0c283c1091e 0x177426f8907141a 0x241c2d189d91216) (w 0x167c216418589be 0x614482848b092e 0x242c46384df120e 0x6164ec85dd141a)) (q (w 0x10b638786a70e01 0x22a226fc7e30b79 0x2459980f71836 0x5341b347cd918e) (w 0x1f5e2038c4e8fa7 0x1bba310c24f0c41 0xb4434848358d2a 0x1eac1dd4a0b8d56))))) (q (q (q (q (w 0x1a4c17f86bc8f57 0x74c1d54a0d8d1a 0x286c3614a298686 0x73c0f18c4c95d3) (w 0x55c0aa80089667 0x76c54088a9110a 0x132c46381bb039e 0x50461188fc97a3)) (q (w 0x16a43864c1b829a 0x1f263e483ba983b 0x1f7260fc3ad11fd 0x5cc2ab47dd8fd6) (w 0x308e4fc88fc9843 0x16ea623c0ed0625 0xd0c6174c419882 0x245a617c8ff1692))) (q (q (w 0x31262ac855f0e02 0x31362e984bd0ba9 0x2e52628c5731449 0x9b416e821b0c46) (w 0x1a343548a590012 0x242c46380450d26 0x2e5620383c6918f 0x177431b890b118e)) (q (w 0x231e0c289d915d6 0xbf262ac3431569 0x8342ef42fd815e 0xb9610582e48bbf) (w 0x1ae2119c2070465 0x17cc35d46b98be6 0x178e10685e28d77 0x9b2171c20b05c5)))) (q (q (q (w 0x824137426d8412 0x9c6104827084df 0xb8235bc5f30d6d 0x17cc53342e18416) (w 0x1af62f986bc94cf 0x188a32bc5f10cad 0x17c432c46238bde 0x194e2f886528cb3)) (q (w 0x2ab232ac5f10ca9 0x82c5364aad8b52 0x2dd62d38b7494db 0x2c22552c5ad1549) (w 0x17cc3454c5b80da 0x18662f386188d17 0x100a351c5eb0d45 0x17ac35244038766))) (q (q (w 0x1a862f586a08d4b 0xb22165c2030595 0x80c16342c98406 0x19262f48648858f) (w 0x1202241c3b50905 0x8041174481876a 0xf2e1d883ca845f 0x2c3a102c2050bb5)) (q (w 0x16a457e45db81ee 0x2c3e2d08b7295fb 0x2e9215fc70b057d 0x16a45124b738b4a) (w 0x2a8e2d18aa2944b 0x297a5d2c5b108a5 0x1b45c84a5f8406 0x18ae1d9862a9723))))))) (q (q (q (q (q (q (w 0x25ecc3b517b1 0x1c9400047238e46 0x1c6e38d80008e4b 0x238ec71d0001) (w 0x1d8410940018e3e 0x1d863b182128e3f 0x84a3b1c7650425 0x1dbc12342138ed2)) (q (w 0x1d963d283ba848f 0x199a1ddc7a90775 0x20bc3a846679006 0x1d1e41087468ea3) (w 0x1d2239dc8090e75 0x1e8439e47498fd6 0x1d2e3d0874a8e7b 0x1fba3a9c7a10ea5))) (q (q (w 0x209c3d74769904e 0x1e8641487ba8edf 0x1d8238dc8290e35 0x20a43b247619052) (w 0x1e9640d87f08ecb 0x1d8a38ec81b0e39 0x206c3d347639036 0x640280008f4f)) (q (w 0x1cd21ddc8050775 0x1f843e347358fc2 0x1c8e3f087228f53 0x1d3a3d5c7e10f55) (w 0x1e4c3bd474f8f26 0x1c963c987248ef7 0x22103c2070011 0x83400442198432)))) (q (q (q (w 0x7fe0ff8008841b 0x22104c2090011 0x85c004420b8416 0x1e4e46a8008842f) (w 0x223d7c8e30011 0x239c00447bb914e 0x1f8647880088f8f 0x223f5c8ed0011)) (q (w 0x23d400447ef9106 0x200e47480088fe3 0x89a004c83f0011 0x1c1134005800a) (w 0x17941db8204800f 0x89e2f685e2840b 0x2ec22f1c4b90d15 0x1c2c5c845e58e22))) (q (q (w 0x20162d08b708d17 0x1eaa404c1c917cd 0x133c40dc4f909e2 0x209e1e4844e9043) (w 0x1141e3848f0411 0x20be05e820a9053 0xdc430480bb040d 0x884184862304da)) (q (w 0x20bc34786bd043a 0xf0438687110e26 0x114463890b1052 0x6142ee863715d6) (w 0x243a414c5a313b2 0x55c584482f8cc2 0x220e0a28c44907f 0x2f02453c0050415))))) (q (q (q (q (w 0x7a443388a9029a 0xeaa46ac1bb03e6 0xd0c5e948e386fa 0x23a61a183ae91cf) (w 0xe92476c0b71731 0xa0413848f18502 0x2ec47ac37506e2 0xc8c5a44b718006)) (q (w 0x2f240d44b918656 0x1de639187789763 0x2f9e3638ac709a5 0x84a622c6611219) (w 0x5640ce4c659036 0x31a650386c898cf 0x30f2638c7850625 0x12dc5d44c738282))) (q (q (w 0x1a3c25c86929753 0x31de0d488a898eb 0x113c63cc03f0831 0x2f2429c4c7b88aa) (w 0x3ac072872498fb 0xe243934c7f8356 0xac458283ac9903 0x20a64148b189907)) (q (w 0x66a642c3c90f81 0x321e0ab81b50066 0xeb2644c3d315f5 0x2f424d4c8b9862) (w 0x2ac18380d2991b 0x323e0d9819b033e 0x174a3fac7250fe9 0x32462c5847103ea)))) (q (q (q (w 0x1d5637887550351 0x1b22649c4011549 0x2c22504c3af1412 0x1a4264ac005000e) (w 0x8a43064c9788ee 0x3fc1914c998c22 0xb045134c9b85ba 0x32760768b06944f)) (q (w 0x23f264fc1031611 0x2214650c37f02ca 0x1baa651cbd30756 0x4c2542c67f150a) (w 0x1e7c1d54ca581f2 0x14d457984d2994f 0x32a623d84fb01be 0x135a655cc4b1205))) (q (q (w 0x1f040d983c901ae 0x4e40a085d91152 0x242c23d85350cfe 0x2a545948cab195b) (w 0x2c14377882b158a 0x156438685c511fe 0x244c48a8697110a 0x12f42d189171052)) (q (w 0x15cc4828587096e 0x276448583c70b0a 0x2f9e0708be68b8b 0x1714655c5a30fb1) (w 0x240c2d0870c8b8b 0x32c65e48534995f 0x2b1454a8b291959 0x27cc1d74cad9056)))))) (q (q (q (q (q (w 0x13ec1a180df09a6 0xac447f88671152 0x6ec0fa81f303d2 0x1fcc1e488209967) (w 0x20862ec82050f82 0x22a443381411951 0x672654c1ef03ee 0x5043828885098e)) (q (w 0x1bba65ac1391836 0x1a5c2b3838b195a 0x19744864cad922a 0x32b647f8911195a) (w 0x2b1422b83c909ad 0xebc583879500b2 0x23fc47d8b4901da 0x219c068819c996f))) (q (q (w 0xebc1d6834306ee 0x176432086369973 0x19fc37584011977 0x2a545948acf0a66) (w 0x32e265ec7950f2e 0x23f22e3c1cb0b8e 0xeb465c837f02b2 0x2eb462d81b49973)) (q (w 0x2d2265fc70b02b2 0x23f4532832b194a 0x77443380d1197e 0x16cc2e388a91972) (w 0x2104388891711fe 0x171e38585cf08de 0x19fc32e882113b1 0x32f45628b290aca)))) (q (q (q (w 0x32b444285c70f2a 0x24242e7846f0562 0x171448583c71202 0x1c2c23d86251222) (w 0x2bb438889170d2e 0x171e48a88291226 0x32a465e82b10759 0x32cc4428b050ace)) (q (w 0x245c34b85c70376 0x11ec576871111fe 0x24444148913122a 0xe2c54786ee8b8f) (w 0x22a2410c6970ace 0xe6c3824a8f834e 0x32a62e38cae994b 0x1962656c1d71041))) (q (q (w 0x32e631f8caf850a 0x11142f08cbd8c6e 0x30aa660c4e31896 0x23fc1958c2f0686) (w 0x23f463388a89857 0xea453281cb06ee 0xf4c3e04c67875e 0x2ca433f89d90bb2)) (q (w 0x12ec6158c670f2a 0x32b44428cc108ee 0x173c23788410562 0x24442e2890b078e) (w 0x23fc2e389030b42 0x32a438889170d2e 0x30ae48a88291226 0x7dc3cf88e710cd))))) (q (q (q (q (w 0x208437782b11066 0x1a5c47f85670716 0x32244ec48e78376 0x239c44281f503d2) (w 0x1c4448b8c2b0b96 0x171c48185a11952 0x24444148913122a 0x38426945c79632)) (q (w 0x292e1608a4a9857 0x210415881dd075d 0x1b1c412879f08de 0x319e47f83430d2e) (w 0xc8c19487c1172d 0xf2416085d911f6 0x1a0c33f80d701c2 0x2b1459484d3099e))) (q (q (w 0xd0c34b86c7103a 0x2bb438888ff122e 0x146c43384ed122a 0x171c283890308f6) (w 0x20a4489890b078e 0x2f9e19c8be68b8f 0x1b1a644c0df09a5 0x1e7c40e83ab16b6)) (q (w 0x20025adc7d5158a 0x9ec654c6490f56 0x1fd63fa8204995b 0x2c62660c03f1611) (w 0x32ec3764cc3944a 0x1e5c5948acf0cfe 0x2c641d684110f2a 0x33160dd86970716)))) (q (q (q (w 0x394663c05b0fe9 0x69c0d4867f01d6 0x197433c81390d82 0x27ac594872b0aa6) (w 0x1e543cd86250822 0xa3c32083ad0cae 0x245c2f2870106ee 0x330c23b84b9198a)) (q (w 0xac442088a9110a 0x7dc0f681f311fe 0x231448084fb10ce 0x244c2e2890b078e) (w 0x6ec488859f1052 0x2cc584467988b2 0x15342a8804309ca 0x242c1e386c1890a))) (q (q (w 0x115a395c5c50b3e 0x4e41e481a900b2 0x27ac5628553099e 0xeb432b87950822) (w 0x17943808377051e 0xac44548cc5122e 0x6ec2cf81ed11fe 0x11dc659888508de)) (q (w 0x2c623cdc9111986 0x332e2a98cc98822 0x1f543af8bc10272 0x2d4a666c0df09a6) (w 0xa3c26786570792 0x245c2f2870116b6 0x23fc1588343198a 0x219c66688a918b6))))))))) (q (q (q (q (q (q (q (q (w 0x123465988850f36 0x11bc66184770972 0x6ec39589030cf2 0x242c1e385d10b9a) (w 0x167c41489130b8a 0xb9419045e59222 0x2c2410e824d02e6 0x331a33cc1370042)) (q (w 0x1a0c33f80110146 0x27ac59481a70352 0x19e419583af0f2a 0x244c4628901196e) (w 0x28e09c884111fe 0x19e6246816d1611 0x1974051c65b0145 0x152c33c88a90396))) (q (q (w 0x1c4448b869711fe 0xac442088291226 0x167c2e285cf08de 0xf1c24684bb08ee) (w 0x1cae27d88671216 0x72c2fa80a310cd 0x1cac45489d918ce 0x123466485530cf2)) (q (w 0xac466184770976 0x242c1e3846f1082 0x245c34b88ff1222 0x20a448985e50e22) (w 0x167c2e285cf122a 0x2c22051c5c7120a 0x1234665867997e6 0x240c05185cb1986)))) (q (q (q (w 0x242c1e385e50d82 0x24142cf89150b8a 0x13ec62a40a38b8e 0x1cae0e28bc08bcb) (w 0x241405184b51985 0x171448583c70b8e 0x17160f68a7c8147 0x278a2e3c41f0c55)) (q (w 0x2c22323c6470c8a 0x240a3cdc16d02d2 0xc0464a4a7d88f6 0x1b7c38087050c9a) (w 0x315648586b11766 0x28a633c139034d 0x104465e40a39956 0x32f609c8c3c996f))) (q (q (w 0x14d2662c6950dbd 0x23b2663c1410ace 0x23a443348ed817a 0x6ec0f988ff0562) (w 0x332e18486b891d3 0x1f6a474c1f511d1 0x2fe42994ccd901e 0x1fcc2b187aa97f3)) (q (w 0x1c046658706999f 0x32564858c949997 0x1202668c1db155d 0x309438347c98f92) (w 0x91430c4cd38ab2 0x23f416188fa99ab 0x16bc07d84e499af 0x163c2c883c699b3))))) (q (q (q (q (w 0x33762ec868499b7 0x11dc2994cdf8c6e 0x338e200853299c3 0x231c2ee84770c6e) (w 0x339e32186ea99cb 0x127a5e8cbd110cd 0x33a627484e3016e 0x14d23ffc7ff0c91)) (q (w 0x2f42675c13908ee 0x89c3034bd183c2 0x33be1e8860699db 0x23fa678c0fb09d1) (w 0x2f4447f4cf3875e 0x17745064cf58e16 0x33de2ee8636941b 0x1a8e36482f10d45))) (q (q (w 0x33e635684870d19 0x1a3a351c6a30d85 0x8c419346af8d5e 0xf1c24588c699f7) (w 0x33543634cfd9216 0xc3c1634cd58d86 0xfc05b8b08861f 0x6d42a885530366)) (q (w 0x34061ce8c9499ff 0x124c681c1631611 0x34162d3854d0aa6 0xe2437682770759) (w 0x29e653c85ba9a0f 0x2a1c2dd4d098dde 0x231a686c3ab1a17 0x343e4858a0d077e)))) (q (q (q (w 0xf4450a83f909c5 0x1a5c6734d11918e 0x344e58a8b0899cf 0x34560b984170aa5) (w 0x155268bc2ff1929 0xc8a68cc173082e 0x1db41174d1b8696 0xa141de86589a3b)) (q (w 0x177467b863f030a 0x183c1f786089a3f 0x348e10d82329a43 0x16ea68ec7231a39) (w 0xdf46684c5f98be 0x349e18486bc9a4b 0x34a61b982fb05c5 0x2a2c0d34d2b86ea))) (q (q (w 0x23ec19c83129517 0xdca696c2c105b6 0x2c22697c26b02c2 0x2ec24e4d3181ee) (w 0x10046704d338aa6 0x2dc2670cd1f1a1e 0x320c47f4b71817a 0x22145828a289907)) (q (w 0x34d61bb86ee9453 0x221447f81d71905 0x28a462c4c839082 0xea2514c8ff1906) (w 0x1a743238341056e 0xade37886ef0d3e 0x28a262cc2690cb1 0x14fc5064a2991d2)))))) (q (q (q (q (q (w 0x18da69bc90b1a3e 0x19fa62cc63f18b2 0xfac6744d398bb2 0xf446744d3b877e) (w 0xb6c1904d3d877e 0x4dc05580d49a7f 0xe6464a4d41826a 0x16042be83c69a87)) (q (w 0x18fc21e8cae9a8b 0x1c3c3864caf8c6e 0x56c0f38cfe9a8f 0x13dc4334cff8b56) (w 0x2c2408080f31206 0x35260d981b500ce 0xb926a5c2330c11 0x3536194832705f2))) (q (q (w 0x2c226a7c4ed0dbd 0x35244204d518202 0xeb46508b049aa7 0x144c28483c69943) (w 0x355e30d86069aab 0xf1a677c61b19dd 0x1aea6acc5250a3a 0xcac6794d5b85fe)) (q (w 0x12f421b89da99e7 0x34ce699854c93b7 0xeaa6aec64b078d 0x57c2a84d5f86fe) (w 0x103458484931ac3 0xeb2682c5a71a0a 0x102c3ae4d6386fe 0x19341cc87068ebb)))) (q (q (q (w 0x1acc1ca87049acb 0x2e41714d678e1e 0xfd45c44d6986e6 0xac46b14b89877e) (w 0x354c4544d6b91fe 0x35b616c83289aa7 0xdc26b7c3490dbd 0x1aea6b8c393059a)) (q (w 0xe7c3834d738612 0x17646314d758c9a 0x1a54359867f192a 0x2ecc6804d778e1e) (w 0x1b8a680c70f0e0a 0x4d26bcc61d069a 0x1acc64a4d7b803a 0xefc1e080a29afb))) (q (q (w 0xe741cf8c949aff 0xddc1af8c089b03 0x35c0828a8e9b07 0x36161bf8aae951f) (w 0xc8c11882cd1929 0x9ac1348c9f064e 0x15846ba8884993f 0x1aac6b74d878ab2)) (q (w 0x36266318d4a9adf 0x15843828d811109 0x2a1c2df4d8b8ab2 0x363e21b83c69b1b) (w 0xdc26c8c34f0dbd 0xb543484d9385b6 0x56c6a44d958d56 0x76c0e788851152))))) (q (q (q (q (w 0x6ec38588ff0562 0x23f40b28d529a93 0x299458281e3039e 0x352419588ff0752) (w 0x245c36d86e10e16 0x2c841b943a98376 0x23fc64a8ca304d2 0xea4195835106a6)) (q (w 0x16521d4c9170dc2 0x1c3c21687030736 0xc046a14d498d4e 0x1a34646868e9a87) (w 0x33be2ee8cee991b 0x9b2413c401104d 0x79c0da4d53807a 0x22a44428d9780d6))) (q (q (w 0x366609c814d028a 0x2a5426788270a65 0x2ccc47f4827958a 0x32bc1e08d329b37) (w 0x113c2ff8cb7996e 0x34ca627c411189e 0x36764ed8a25096a 0x31da6cfc3d30c0d)) (q (w 0x34ca6d0c05918b6 0x327c5d14da3880a 0x35ac31d83af11fa 0x113c23484390562) (w 0x1fb41e984070f3e 0x2f442dd89d91632 0x13b44858d550a2e 0x2e5264fc8ff1222)))) (q (q (q (w 0x219c22985250a3a 0x1f8c2dd81e11666 0x3696276890b104e 0x18ac3db83b90795) (w 0xc41dcc0a10e4a 0x133c2998535002e 0x2b1454a8da789a6 0x369422c85b90fc6)) (q (w 0x11ec32d865d1632 0x23144808c9f1206 0x244c47f891109da 0x11a46828c82993f) (w 0x27643cf8aa513b6 0x2f4420285bb0fda 0x1c3c276890b1aaa 0x33fa641c8ff1222))) (q (q (w 0x22a442085251a8a 0x73c0f18867110a 0x34164858c2703b6 0x155c09c879b18ed) (w 0xf2402c84cf08ee 0x367463bc44f08a6 0x2c643af8ac50822 0x34142dd87ed0fc6)) (q (w 0x327c4828c831206 0x1c3c36b891711fe 0x241c48584ed0e1a 0x327e142826c9907) (w 0x2e4a682cd511151 0x163c62a4b938d62 0x2e4e1df8b929aa3 0x2c226cec06908ad))))))) (q (q (q (q (q (q (w 0x1f3454b4da580d2 0x115c20084150a66 0x13a42448b251b4a 0x312c1e9847719d2) (w 0x1f3622c852f120e 0x100a54bcc5b13f9 0x1a926d4c8d90f72 0x36ae33f868505da)) (q (w 0x2a126d6c6b1078d 0x19ac22f87a70d36 0x1e843d28667040a 0x107401884030f7a) (w 0x240448485330a6a 0x1a5467986de8ccf 0x1a6e33586730dd6 0x20543f982051b55))) (q (q (w 0x11523d0c3bb0f56 0x5c1dc47a59b36 0xee601884cf09a6 0x3440f880510331) (w 0xd4464a88ff160a 0x1a541bb86df1766 0xf1c23a86eb0de2 0x36a4433841b083e)) (q (w 0xee427984ef09ee 0x14cc29a81390062 0x1f945628a95159e 0x2404484890b0fc6) (w 0x17d423d8907118a 0x13dc61547bd922e 0x1b8c1a78d88902b 0x15342468da4950b)))) (q (q (q (w 0x368a615c4531a66 0x330422a4cf38782 0x36261e98cc1954a 0x12246c487cd1631) (w 0x241462583d319d2 0x36a23e6cc8313b2 0x14d427984ef0062 0x368e54a88270a66)) (q (w 0xddc58280cb0615 0xb4c6d1882b0de2 0x196464a8b090836 0x1904142803d04da) (w 0x114c2ff86370c7e 0x245c4808909089e 0x344c47d4daf8c4a 0xe2439388fd0662))) (q (q (w 0x2ffc3d683af1ac6 0x116c33988670e62 0x16f427984f70cd6 0x231448089090b76) (w 0x2bc43f287df0f3e 0x11ec2998a951056 0x21045f28b088e63 0x73c0f188851152)) (q (w 0x36c65998bff83b6 0x10541e384a30e62 0x1b546d78401080e 0x242c30d861d0d9a) (w 0x1c3c48b847b11fe 0xcac37046cd9222 0x19cc34a86d5875e 0x20ac2de87318dd6))))) (q (q (q (q (w 0x106c6d187950fc6 0x18fc32082850cb2 0x360a6d7c6250c6e 0x191437881390582) (w 0x368c56785350d0a 0x1f8c3f28a951652 0x360e23d89011212 0x1a1404c82ef061d)) (q (w 0xebc6b183ad09ae 0x1e7c55f880f1b4a 0x1f7c3ed88410eea 0x118c22d867311b2) (w 0x16f427984ef0cce 0x36bc2ec8d830b76 0x113c22983c91666 0x189423d89011212))) (q (q (w 0x1cc2187c911122e 0x1f9441585bd0cd6 0x1f7c5788a950f3e 0x100420a85331b62) (w 0x23fc48886cd061e 0x17d423d870f122e 0x20fc0da430f9632 0x2214454884117ca)) (q (w 0x2ccc0ed81cf03c6 0x196466f46cd8376 0xdcc1b882690582 0x1bc41bb837f11fa) (w 0x13bc6d4841b0c8a 0x4e41dc803109e6 0x2ca456785330a6a 0x1f8c3f28ac5152a)))) (q (q (q (w 0x240448486cd0b7a 0x11ec48b8911118a 0x16f2322c6250bea 0x14cc57887e517fe) (w 0x19142008447082a 0xc3c58c845908f6 0x240c4ec870f11fe 0x320c48389050f9a)) (q (w 0x3622187c9130e1a 0x22a2223cc4b0926 0x2eec02c8c5b0356 0x1fb43af8b190822) (w 0x13a422c80d70b7a 0x312c1e984470926 0x111e47f8bd113b2 0x155c0d5879b1151))) (q (q (w 0x32da322c477099a 0xca466b47318822 0x1a1434a82c10752 0x191426b80d70cfe) (w 0x2ca463b84f710ce 0x1f8c3cf875f158a 0x16422783c90fda 0x322a1d4c41108a6)) (q (w 0x21046158d45160a 0x16f433584630ce6 0x1cc42ec86050752 0x113c36683cf189e) (w 0x23fc488890b0822 0x240c489870f122e 0x328448b43a9888e 0x19b41d386f08c8b)))))) (q (q (q (q (q (w 0x191648b8ca30c8a 0x11b430d82b10da9 0x10dc33f83c70d2a 0x155c2a98477096e) (w 0x1e7c5948acf0c8a 0x16f43f687e30fca 0x178436683a908b2 0x2c6420887310bb2)) (q (w 0x244447f830f088e 0x241c485870d0e1e 0x3682187cc831226 0x35142a943a98272) (w 0x35c0d58d04888f 0x2a54299847709d6 0x16ec3f687e30ebe 0x1645078867184e))) (q (q (w 0x11542008407082a 0x13b448583d3154a 0x133c00b83ca8c8b 0x2dc274401789a6) (w 0x1b5662583d31b12 0x1a5c36186690dd5 0xf1c3258cca8cd3 0x1e6e23d8da68e63)) (q (w 0x1f361df83cd19d1 0x18fc5e8c03d08a5 0x17644054bff882a 0x16e43e084770fc6) (w 0x11641f989db1986 0x13b44ec83d3154a 0x245448986971216 0x30ae1e7844e9017)))) (q (q (q (w 0x1f9c5678a070cd1 0x1b52627c5b90fca 0x369459246458c8a 0xf4c6258ce90912) (w 0x2fb406b81aa98ef 0x1ac1e384891152 0x16448584691b4a 0x13ac2f187089907)) (q (w 0x30bc5a483770646 0x192c1d78aaf0656 0x23fc64184750562 0x245c3cf875f19ea) (w 0xfcc2dc8c4f0fda 0x242c63b84ed13b6 0x2444386830f122a 0x244c322845907a6))) (q (q (w 0x219a2f1c907120a 0x13b428284e91a62 0x1b2433883ae9917 0x11dc5f68c2f0ce3) (w 0x281c67a853311fe 0x1f8c3f3879f152a 0x105464585b90fda 0x11642f18bbb0802)) (q (w 0x245448383d30c8a 0x2444482870d061e 0x2ffc58445e393b2 0x2f2c6918658985f) (w 0x3f421b84750c76 0x219c5298069007a 0x313c27485051916 0x244c48386e51016))))) (q (q (q (q (w 0x2eec1e9830f122a 0x104455284590e1a 0xea2405c9110bc6 0x104451285530926) (w 0x18ec05b8a969943 0x1be4534846d1896 0x1d7c650857f13b6 0x242c67a85bd0fda)) (q (w 0x104455284591776 0x2a5c4058916952f 0x27642f1870d120e 0x16ec36688fe8bc7) (w 0x202e23d88270fc6 0x28942a980bb0cf1 0x2c1468446798822 0x245c34b88ff1666))) (q (q (w 0xf3c33c857f1a8a 0x2414208844f08a6 0x240c489890b1016 0x133c6d08a129017) (w 0x154c23b81390176 0x219a509c411144a 0x2d241a188fd1a26 0xf41d78d250656)) (q (w 0x11b4442863b0562 0x15fc2c186f913c2 0x245c47f86cd1426 0x1d7c3cf890b189e) (w 0x1e6c48284110fda 0x16e43f18ac5152a 0x231431285f508b2 0x244c40589111202)))) (q (q (q (w 0x178c58d89d91206 0xc3c48a89070e1a 0x12140818bec861f 0x104c1e38b090466) (w 0x1b5455283f9080a 0x2fa2f1c24f1216 0xfe43e040c98192 0x202e1fa87c08d9b)) (q (w 0x2c6250dca1b0b75 0x1d943d8430f861e 0x22a409c81a8952f 0x313e07681aa9777) (w 0x3392413c47b104d 0xba452f4ca1830a 0x186c1e78a1494bf 0x24142998477118e))) (q (q (w 0x276468f84010822 0x328e3f18a95061e 0x32de463848f078d 0x242c1e78cc39612) (w 0x186c65b8da49997 0x101c6658a1508aa 0x242c2ee8d1f17fe 0x2444231884113b2)) (q (w 0x241c65185b908b2 0x205c3504ca3861e 0x328c58c4cb78f56 0x101c67b4ca3922a) (w 0x33bc67c8185078e 0x2df266bc5dd1216 0x351c6514b7d8862 0x202c3224ca3922a)))))))) (q (q (q (q (q (q (q (w 0xf4c48585dd142a 0x328c35f86459632 0x2c62405c907061e 0x202c48284911a1e) (w 0x202e65186bf061e 0xefc37586951919 0x332c2dc87c10cd6 0x101c20a87e51056)) (q (w 0x177468f8af1152a 0x14bc488890b19c2 0x347a66fcb19122e 0x337c4828b190822) (w 0xc3c65186bf1016 0x30ba405c9d9120e 0x28543e0849507ea 0xf4c48585dd1a22))) (q (q (w 0x328c35f8b19185f 0x32142674cdf861e 0x1a346468477077e 0x28541e78ca0990b) (w 0x328634a86c30c22 0x2b1454a8a07190a 0x240c48587e30fce 0x32162ee852f0d7e)) (q (w 0xefc1e08ccb0f81 0x18da672c5dd1216 0xf3c6658185080e 0x16e422c8bff0f4a) (w 0x2c642ee8c850b76 0x28541fa844e8f4b 0x10443ae8cfd079e 0x3264364475d8bba)))) (q (q (q (w 0x1d763ae8b18990b 0x241c66f87a5120a 0x2764187880b1946 0x11dc30d88c68f4b) (w 0x330a405c533142a 0x10546658a150c36 0x242c58c8d1f080e 0x12b465b4c99922a)) (q (w 0x105422944ad85ea 0x330e6d28b091947 0x337e24a810309c9 0x1baa677c6a90d19) (w 0x2762256c6f1095a 0x24546a3830f1932 0x275c32289049933 0x1afc58d84ed07a6))) (q (q (w 0x241c18787a513b2 0x101c4ff430f9932 0x1e9634a8d348c8b 0x113a4ebc0f310cd) (w 0xef43eb49ff880e 0x326650087ec8faf 0xf4c5528c7908a9 0xce4642831498f3)) (q (w 0x27e4454810511f6 0x32161e98bed01ae 0x115c67ac0430369 0x34165f981b499fb) (w 0x13525c3c431170d 0x2a543cd4d0f8792 0x1e6e2dd87e3158a 0x20ac34dc69b0b79))))) (q (q (q (q (w 0x2bc454a879f0fca 0x345a688c5330fbe 0x18fc31b8321050a 0x1baa68bc5ff0c06) (w 0x2ca4567867f1976 0x14d265dc7e30fca 0x36a40188bb19762 0x16465d85bd08b6)) (q (w 0x1b8c34a8d1708a2 0x24246bc834f0dbe 0x13bc27985b11152 0x13dc4338d110802) (w 0x17d43cd84ed1636 0x11ec48088c50c4a 0x16a448285ad1206 0x1f9c34d40318e16))) (q (q (w 0x1f3c55f879f159e 0x199c2de469b8faa 0x1d5c4f58af10fc6 0xf2422880590356) (w 0x23ec076869b09ae 0x2c6c68884010062 0x24042fa879b09da 0x16c4454870b118a)) (q (w 0x240c2d4890508f6 0x36a2018c6250b5a 0x2e243de46678296 0x11642768b1b0b7a) (w 0x276432e80310f36 0x241c46289011216 0x245c2d489050e16 0xc3c2d689031226)))) (q (q (q (w 0x301458c86251222 0xc3c2d888a9120e 0x1004225880a8063 0x1f8c54a89d91a3e) (w 0x1a6e2d489050b76 0x186c6888477118d 0x177468f8a850802 0x219c4ec8911122e)) (q (w 0x1c2c34d84ed09ee 0x16a448285ad1206 0x2a54670469b9632 0x1f8c58c87bd93b2) (w 0x16b434d8b1b0b76 0x199a34dc5a9120a 0x199e2998535083a 0x1e961b887a50d21))) (q (q (w 0xc4187869b120d 0x16c44548907180a 0x19743cd4031861e 0x35dc30d86da8d37) (w 0xdcc6a88269078e 0x1e8447e88850836 0x4e460d814d0282 0x2ca429a89d90cba)) (q (w 0x2404484890b152a 0x189435f89110dca 0x203c32e87a09017 0x16f422d86670fb6) (w 0x13cc277880b0fc6 0x2424312869b09da 0x11ec37288c51202 0x1a6a333c6bf1222)))))) (q (q (q (q (q (w 0x2c6431286671636 0x240c46289011222 0x1a6e16086848ccf 0x244a405c7ab102d) (w 0x22a42d6870b0cce 0x199e2d489050b62 0x11dc5fa83b90a65 0x276432e85dd0d1a)) (q (w 0x1f8c54a8ac50c4a 0x240435383b98b76 0x2762542c911118a 0x231448083b91942) (w 0x281c3f18a951222 0x2a1448a85bb0fce 0x16a433389051206 0x2e4c2ca43b98b5a))) (q (q (w 0x18ec5758d81080e 0x19345378703085a 0x1b7c5d98351192a 0x2c6c27b86a710ce) (w 0x1c2c48583b909da 0x199c2d689030b52 0x2c64483830f0062 0x37c6968c228063)) (q (w 0x306c0a68c088773 0x301401846678272 0x241c18785b11152 0xc3e27a85be8063) (w 0x10442a980bb1a05 0x156458c85a9144a 0x15b4442855f120a 0x2a1648b89070062)))) (q (q (q (w 0x1f8c3af8ac51425 0x116448385bf0fda 0x16a401885590cf2 0xdfc1618b609427) (w 0x2e2624b8d6096c3 0x127a417ca13105d 0x16b46604b93896a 0x16b46a34c0587a6)) (q (w 0x67c090852c9847 0xfcc60d8b250342 0x31dc6d08da50066 0x16b4482841508ae) (w 0x23f2650cc0507a6 0x18bc6428709184a 0x28cc3e084b5097e 0x1d7c2ac890b07e6))) (q (q (w 0x1f9c50387ed0f0a 0xf4c2d68457122a 0x308c6508b08984b 0x158444287ed0ebe) (w 0x241c48280310ab2 0x10545844c85950a 0x32144548c5b08ae 0x199a62dc5ad07a6)) (q (w 0x29ac47e88fb05b2 0xeb2333c1a9149a 0x1c2447f82b106ee 0x1764317867f0d2a) (w 0x12d41e383f91b3e 0x1ac0808bed08ee 0x16443386671152 0x1b5422a8407141e))))) (q (q (q (q (w 0x1564483890b154a 0x16b44898a850062 0x283c433470987a6 0x115c203890b184a) (w 0x312a612c3d30b5a 0xf4c2d684e9016e 0x14b40f28a80990b 0x320c0378b25034a)) (q (w 0x308c64283f3184a 0x2ca462d80030e12 0x1fb43f1879f0ebe 0xc42b088851222) (w 0x2a1448289030b5a 0x19bc6164709920e 0x219c3338759140e 0x22a46aa8a0f122a))) (q (q (w 0x3014035840700b2 0x210455286d508aa 0x1c242df859908b2 0x16b41e989111216) (w 0x241c54289051206 0x2cc5f647099632 0x35546124a818176 0x11dc21784191896)) (q (w 0x115c20080430a72 0x1f8c3af8a951b42 0x301422c85bf0fda 0xf4c38481391502) (w 0xc44828a851216 0x1c2648185ad120e 0x306c06281f10339 0x22a433381a910ce)))) (q (q (q (w 0x3542333c05900d6 0x9b2602c70f0a12 0x306e31b8639082a 0x322a384c70913b1) (w 0x301422b8915082a 0xf4c36a8ce918ee 0x276427685ad120e 0x241c4828561110a)) (q (w 0xc7436f4c058062 0x1f04127870f0466 0x181c67484e90972 0xf4c6258d3d0c1e) (w 0x311427685ad1216 0x1c24602890f044e 0x362a18eca851206 0x1b4e387861d0da6))) (q (q (w 0x19fc5d18ca71025 0x360434a823111fe 0x18bc3838c4906ee 0x1b4c303860d0bb2) (w 0x22142ac890b1ab2 0x1832317c70f0ac2 0x186c1ff8c95049a 0x354468083c70d66)) (q (w 0x242c3878d870c5e 0x1b4e2b088850ab2 0x2102366c6cd0c0d 0xcd405382c71b32) (w 0x14e43428599067a 0x2bc440687e70dea 0x1f543e78abf0f3e 0x1da43b78205002e))))))) (q (q (q (q (q (w 0x24243d688d90ef6 0x2e42163c47b1202 0x1a1436480d70582 0x2b145948a0709a6) (w 0x16fc2ec87e30fce 0xf5c22f86150f82 0x157448588ff058e 0x24442fa86250ab6)) (q (w 0x101c36989150802 0x241418e847b089e 0x241c0188a851226 0x185457485be8da7) (w 0xb1c47f46f588be 0x334c6a9863a858f 0x2eec0cd47099b0e 0x1fc0358c550982))) (q (q (w 0x192c23a83c7010e 0x242c22b80590e12 0x241c2b088850ab2 0x35441e340878e1e) (w 0xf5c043842f0c5e 0x242c35f870f0f42 0x2a1437289011212 0x1584442855b0aba)) (q (w 0x17d431289070062 0x1ac5dd8666810f 0x5a317c0591b4a 0xc8a333c8d90ede) (w 0x1f045a485d90d36 0xf5c30a86c90656 0x35c04389150cce 0x2b145948a0709a6)))) (q (q (q (w 0x1fb43f187e70ebe 0x242c36984590b7e 0x156c2ae89011212 0xc7423d89070062) (w 0x24442fa89051226 0x1a6e1bb8c1e810f 0x18bc2298401058d 0x116422f88410f42)) (q (w 0x20343f385bf0b32 0x1f543e78abf0ebe 0x242404383c9099e 0x157437285591202) (w 0xc42b088850ab6 0x244c18e847b120e 0x17d45428625120a 0x30e440840879222))) (q (q (w 0x1a0a163c7a10cce 0xb046c5862f8d2a 0xd3c19383230462 0x37c076886711f6) (w 0x2b1459484d301ae 0xb1c22f85bf0fc6 0x1b9448089090d7e 0x189423d855b0aba)) (q (w 0x33ec6c542c78bea 0x23ec36486950656 0x35c07683dd0dea 0x281c26984cf0cce) (w 0x24243f187e7158a 0x17d42ad855d1202 0x1a5434d87048da7 0x1e7c406867f0ce6))))) (q (q (w 0x1da43ea87cf040a 0x16fc22f88d90cce 0x22a416389150da6 0x2444043870b0b62) (w 0x15742ac89011212 0x11ec48380310ab6 0x18944828913063a 0x2c644ec85f5150a)) (w 0x18741a986e2810f 0x58f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(11,103375185313602399407587400),(24,15033139246),(67,8929233057844627357728),(81,123708749971502),(100,64383048328715367900954771),(120,1157564208898793578),(188,981886983952629915),(189,125359426797777),(194,1094505017351143470),(200,121508115734677),(255,9799024675),(258,194620672491619),(259,11208376458),(260,11476811914),(261,12013682826),(262,15234908298),(265,14905419600110310195234),(266,11342594186),(267,11611029642),(268,12147900554),(275,16242262243),(279,10847144907794660253702),(281,12215189671),(282,15436415143),(291,125732122414916735919767560),(310,102266125508746),(311,128655344107691),(312,128654404575370),(344,9664602161),(347,4237577169922119083631047376055497164277121058),(350,1450128),(351,9482639885309574332558),(355,9445854489054595588249),(356,11289920813158069854226),(357,11289920815357093109778),(368,837769598330101906),(369,1089971177462849682),(370,1089973376486105234),(382,116560246309013),(391,12987052816778589241376),(398,8929233057844493140000),(468,10552235748378051723296),(476,421997659811881758231824646077799723163673),(477,14794739153262386675778),(485,1468229558448218118),(513,1486246156249423882),(534,1139547611231781084),(547,68916963058801972490772634),(576,12470512451469814947858),(577,12470512453668838203410),(598,517249969341432039186687935647780430217282),(623,1855536378965262368),(652,1121521666642092236),(655,134702725243050),(703,1139536064883155144),(715,1135030266232520860),(716,12987016787981636993041),(718,9298167940976341516444),(738,8302034750494746026126),(739,32947139632030936394186758),(749,999917329071677587),(751,15705358563),(752,16242229475),(753,576949881964410728194726223918),(754,36574286079816538886766617),(773,1040455772025438313),(777,1884224),(780,13282160193960348811304),(784,1049465172316979367),(785,136355079848104),(789,32039338462675541940060166),(791,1666466560019677234),(802,1058467971981254798),(803,20771479616325677961960456857401491490),(804,13429734148749316948012),(807,1103484725191131290),(809,138554371817676),(810,138554371817644),(811,130307833036972),(812,138554371571884),(819,56826565873199333472240387547522990146),(820,940948073496163801277559177304),(824,931027628072796158036596424736),(828,8670969634721743110190),(837,9482639885312862707851),(844,13872496542212319518776),(848,13724918087124272185396),(849,931043344219167655751412547668),(850,13724936103172250435636),(855,1139544311555596466),(859,1135043461982863540),(860,1117027414004367540),(861,1135041812513849524),(862,1135043461982617780),(864,67103500542411431478992942),(869,1062978718232862859),(870,9150625517433354133702),(873,2164075288757813845190056379581938309510931290731030249503),(874,8523395679932775006254),(890,36574286196927723263828000),(895,9335110971469111836861),(907,14351864145614343323654),(908,1035949974448849038),(909,14499438098204019736582),(910,14647012050793696149510),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,3449143),(917,10551929440373620023313),(918,3514655),(919,3547451),(920,5192923331157036129659551064162504),(922,3318025),(925,3481873),(926,3547409),(929,11806425149669892284448),(931,3449113),(932,3514649),(933,3547417),(935,3350811),(936,3416349),(937,3547421),(938,309517654212945806846964482062),(942,9335147003014977118254),(943,3547423),(944,14499591230488700059682),(945,14647165183078376472610),(946,14499591248083033849922),(947,963869287847886934),(948,3187043),(949,999920078253408395),(951,3187015),(952,3481903),(953,3547439),(954,3186995),(956,11326598117525976858630),(958,240188176162094098593387642902),(959,3039543),(960,1896046233139855382),(962,3547447),(963,3383611),(964,3416379),(965,3039547),(967,14020088512500852293692),(969,9799024707),(973,156547503123621811077211596800598703620128),(975,3547457),(977,2028448957264014187361744988487686),(978,940907879848905379600898433116),(979,14647165200672710262850),(980,3318097),(981,14942313105852063088706),(982,15052993570294320398402),(983,9799024741),(985,2031736),(986,16980386014),(988,3187019),(989,86871217618974),(990,1022614643927039393172862754862),(992,9150625517433353994438),(993,702623121031274587),(995,126453636218982),(996,2312442308819152052944432278290450),(998,8929224050653963935945),(1000,1544788004676763680),(1001,11584965138294637936671),(1003,8671005664617938157773),(1004,16711950558),(1006,3514715),(1008,133050705985650),(1012,3514721),(1013,9799024752),(1015,85771705991196),(1016,136349240868984),(1018,262474119589653374185372729350),(1022,3383659),(1023,14610325769466728251436),(1025,128652659474538),(1026,8412728725739308417174),(1027,1917040),(1028,3579060201952221806617),(1029,13761721485134651785282),(1030,3416435),(1031,3449203),(1034,12618009843415447429145),(1037,122408203798455938494070850),(1039,3088731),(1040,309521584070549411513952895005),(1043,1022605575507076218189836386391),(1044,133605763907630),(1046,122602056433697),(1047,67707926036242664536784928),(1050,1711502556964552764),(1055,716158662817759278),(1074,83572682735640),(1089,11585118278274758623261),(1107,8412526043962317013138),(1123,1094503916161794094),(1125,100065357152310),(1127,86322065391674),(1129,9799024704),(1130,708169710489149547042967085102),(1132,14315123807345938333762),(1134,119856566452314),(1136,123155101335648),(1137,11806208973589243494429),(1139,4563940815297672230835734140272669),(1140,96722367329169363065249838),(1142,126457998663827),(1144,1135011022027186332),(1146,1053945129088532618),(1148,1135006073687965820),(1185,8929061886975671803965),(1210,140754468774076),(1259,716155363745185816),(1260,230),(1261,125359158403281),(1262,999886538786652299),(1263,122059348320398),(1264,141300801806478),(1265,2028448957264014187371642338213922),(1266,36574286084320138245832736),(1267,15436873824),(1268,103),(1269,3383583),(1270,2629919),(1271,1445673074652561430),(1272,2482463),(1273,2810177),(1274,1292568831210160160),(1275,1117015863091658841),(1276,10551947470165694996502),(1277,5801383230797183359292692140400662),(1278,94018848555151),(1279,1058467972183072966),(1280,1950094376537817120),(1281,1292568830941724704),(1282,102816283074587),(1283,3449209),(1284,36573843362462369216593952),(1285,1121529911972389045),(1286,623996742166823858302160109778),(1287,1026940026482163865),(1288,9150593986187708997784),(1289,71032657030041188637720608),(1290,1094503917638443206),(1291,1753174),(1292,11437445235497895346198),(1293,1697910392007360544),(1294,12986944725439260139551),(1295,2892063),(1296,64),(1297,36573843362457421347078166),(1298,129207382008018),(1299,100615380738099),(1300,96723363741581918556004398),(1301,125358554357905),(1302,1094475876802961555),(1303,8523418188582915293334),(1304,564567761230172343402269032598),(1305,8412715216040072102030),(1306,73450766883216111613165715),(1307,1589837196700614712),(1308,1544801200426909752),(1309,86441553801713007995387935),(1310,1884267),(1311,702623118883528763),(1312,981870488190722141),(1313,1157513075835953294),(1314,15033229408),(1315,15436562490),(1316,828762948696744083),(1317,101167351095319),(1318,10551947470165694996494),(1319,86441775180659589822799886),(1320,761200153763561526),(1321,1157546065211736203),(1322,1008885485730537503),(1323,12483125306),(1324,133603213598858),(1325,1157548812581085326),(1326,9482639851224109817998),(1327,282280554205729115229634494482),(1328,8191322743262911086734),(1329,11437526296992653131814),(1330,11806479192865622130736),(1331,1135043461982617785),(1332,999917328803635350),(1333,10551974489564368805902),(1334,837771247731761298),(1335,1153060609203740843),(1336,1445688469694529562),(1337,1139547611231568050),(1338,19647258394216945615552526),(1339,77379554490082916455153817),(1340,1715924790516842528),(1341,1139513522008596634),(1342,963833548283469870),(1343,8191322730618527367321),(1344,127008022683795),(1345,117657543196758),(1346,16913268782),(1347,2892097),(1348,1445708812874547232),(1349,29319845686869884500394006),(1350,3121473),(1351,86446129026639429122654234),(1352,102814874558554),(1353,534850549165912247018506551433),(1354,3383643),(1355,12064621030353373036610),(1356,2842939),(1357,2580767),(1358,3121499),(1359,138548264124540),(1360,1026944424931451089),(1361,1139536065151565984),(1362,127008023118026),(1363,9445746397716005101728),(1364,1139536065151107225),(1365,1139536065151606984),(1366,139102919434394),(1367,29319845722916825407553568),(1368,1008893737504464992),(1369,3383607),(1370,36574286084320138514333728),(1371,2629943),(1372,1445686270402805782),(1373,1292563883072208918),(1374,140754468774108),(1375,3449175),(1376,2810143),(1377,26599578080260235488083990),(1378,3383639),(1379,3088727),(1380,1292563883072307222),(1381,9150593984536427307062),(1382,2892119),(1383,3416445),(1384,1117015865104793657),(1385,999887088878043275),(1386,999901932352168075),(1387,8191075032088930623635),(1388,8191196629828960985235),(1389,9445872513350522044600),(1390,133606032556210),(1391,103366643826827),(1392,8191340759860443791502),(1393,87420973473856),(1394,100615381467274),(1395,1139547611231699122),(1397,1094504467595583658),(1398,2097377),(1399,8191340745017036816531),(1400,3416411),(1401,2842967),(1402,1544785255830536218),(1403,1094503917571162290),(1404,12765664863547799822362),(1405,999913479774388368),(1406,120960977617035),(1407,15704768542),(1408,1134992872366907451),(1409,8486340029205837258813),(1410,1134992872366907438),(1411,19647110820264355939139598),(1412,9799024686),(1413,8265123215508995563547),(1414,16309330130),(1415,123709488177302),(1416,1917031),(1417,140754200338616),(1418,842274297670213779),(1419,8265141263449455722638),(1420,234),(1421,1117010361842343982),(1422,15705309280),(1423,9298167939323382202461),(1424,129206173802669),(1425,138554371612844),(1426,123159598211216),(1427,11806208971939372072977),(1428,3383667),(1429,8191070527389791625366),(1430,8191322730068637335705),(1431,136351858475181),(1432,37783211921949166198521888),(1433,644068077390381089),(1434,102816753819802),(1435,8191075032088930558091),(1436,2028404384168011861222355525255174),(1437,13872496542762679066649),(1438,102816283836477),(1439,986375739971551296),(1440,1860017436120989718),(1441,13651153631026661179442),(1442,8265127720761850675296),(1443,1116976274834137143),(1444,100063678767150),(1445,11585073224686030372890),(1446,3121467),(1447,14020088509751603503133),(1448,129207784136843),(1449,1058467972921213070),(1450,129207784038539),(1451,11806461178466844147744),(1452,1153060608667254901),(1453,6957500395825312273116320831569952),(1454,76472970805842434749710536),(1455,8191340775256492564627),(1456,309519768837001462063827255318),(1457,1153060605445185629),(1458,11585073225236054728730),(1459,1103514963975757970),(1460,1693481561116835896),(1461,648579923354984495),(1462,9664208945),(1463,79169199677487),(1464,128657021952147),(1465,1013397337668722827),(1466,1094495120404332698),(1467,1040453574143328398),(1468,8412728729038447345864),(1469,702630265642000443),(1470,1026942225639629000),(1471,1026944424662982860),(1472,77379554490089513994674333),(1473,8043730777923791315082),(1474,1116994424494465176),(1475,1026942225236975816),(1476,8966117539901095518355),(1477,1026944424931451080),(1478,13872496542762007986201),(1479,113643639274792352479641625),(1481,1089990971155439762),(1482,1058471270986375368),(1483,15436554407),(1484,126456119574678),(1485,9445746397715736666272),(1486,1094477526070542490),(1487,9445746397716005068960),(1488,1153060608667254845),(1490,114362766581902),(1491,999907979330437259),(1492,133605831188693),(1493,8966135555399117086874),(1494,1013412731167121555),(1495,1058467972921295046),(1496,27808651527870649867649038),(1497,1153058410180837545),(1498,999917328870744214),(1499,819734300642762767),(1500,1292581477406097430),(1502,1292586425544015904),(1503,29319845722898681519357974),(1504,10551929440923711389721),(1505,1094498968359362743),(1506,133056142303399),(1507,828762948898046099),(1508,2842911),(1509,127007620407462),(1510,1099011915513651410),(1511,16926990841650492131688462),(1512,999913480042930315),(1513,11806479192865420607517),(1514,986391685037965471),(1515,29319698144468883111936022),(1516,2028466291749516060052333485178886),(1517,1026944424662892697),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1520,10551803340134145040406),(1521,1157548257859010656),(1522,9482342612548990410894),(1523,36574286084332234618626073),(1524,5756068777307792465944),(1525,515043509127709532471063355532),(1526,127008023134358),(1527,12765709902292852490266),(1528,9482639867718797721756),(1529,122059750596747),(1530,29319845736440270149648410),(1531,1157512525677510801),(1532,35063091961364546388115530),(1533,1157545514515964046),(1534,1099011914909311159),(1535,1058470172145877131),(1536,1950088878576943126),(1537,129207784259723),(1539,79171347136545),(1540,846774596815765550),(1541,1396214294534086678),(1542,16926990841650492131721238),(1543,53329401225245),(1544,1544752266454679566),(1545,26599578134303431016497166),(1546,26599578080272879938953242),(1547,8966176068551893532811),(1548,15436488871),(1549,1062978719843827884),(1550,2097371),(1552,8191340772507713495179),(1555,53329401225241),(1556,86867928530977),(1557,1040453573673566409),(1559,74962366992199752598872110),(1560,1445724207111176252),(1561,999910181239513227),(1562,1589839395724034140),(1563,999886538786652193),(1564,3514711),(1565,1094503914618118315),(1566,10551929453568162258970),(1567,68009973379530092304326802),(1568,309514329667067985549920043037),(1569,8191268687422998921355),(1571,11437373169657520209951),(1573,1040453574210543826),(1574,9445746397715535364256),(1575,10551929453568162258958),(1576,8670983146620136890578),(1577,8486506690986064281742),(1578,633901773859742341624216854574),(1579,1035929081647349928),(1580,9298217483320551882939),(1582,2515308503280075497729613917339700),(1583,29319845722928921511723030),(1584,950360688727310483),(1585,9445854489055267061929),(1586,20106601897586841678289148997976522786),(1587,1288114707726852118),(1588,1896081970556502072),(1589,1044962122311065769),(1590,1121523315976364201),(1591,1121529913046130869),(1592,1950089428668399638),(1593,86441553801710807428620317),(1594,133605831123122),(1596,70730683843136839006945484),(1597,8634076145474074149062),(1598,1292583126337929242),(1599,8296213655892576140887563882840074),(1600,1012672734756945604285477224482),(1602,127008090284179),(1603,67103500276667713489895563),(1604,12617969311018800898073),(1606,9003105606939157643476),(1607,4503239689706928515274841466798220),(1608,9445746397714998075537),(1609,127008023117899),(1610,98967590600750),(1611,134156727500883),(1612,1589806406348177440),(1613,1094475876803010707),(1614,215421213946507966181938552846),(1615,130304611541130),(1617,1058467972182556811),(1618,9445872510600199233693),(1620,2271899778577775247328590166507564),(1621,2040033),(1622,2271899778577775247328590166507581),(1623,1135036313882042570),(1624,1292583676697788442),(1625,557121682735483249356844974126),(1626,5192923322693485143355571409510427),(1627,2434178864865468816033824912195636),(1628,9298226495469085360330),(1630,10552235715936553009183),(1631,636369189169841731118690410542),(1633,8670969628119773880366),(1634,1153058408301527157),(1635,12765709898993713274909),(1636,1794251),(1637,73450914551747043317071918),(1638,3039579),(1639,878975210514250651880223473730),(1640,29319845722916825407553565),(1642,931039717331005828323848421448),(1643,76473745663677920228073518),(1644,972895731106177177),(1645,1139536064882999453),(1646,1666456664415027250),(1647,8966117537701804040339),(1649,1558357077675171922),(1650,74962366992199751994261550),(1651,114852565094406983399596124),(1652,73148203422957272563351750),(1653,1558361479949549659),(1654,1089999768255258822),(1655,1121529913046376658),(1656,8191327264457341788313),(1657,8929224051753676882125),(1658,8191268687422998823051),(1659,1094504467595583690),(1660,1139544311555875029),(1662,8191246169424861970571),(1663,8117553768172308537390),(1666,8191291205421135675531),(1667,114859759342610675168288800),(1668,37783211944482009621430304),(1669,1445708812874612768),(1670,29319845722916825407619104),(1671,1540340479873966102),(1673,6899911046514391203886),(1674,8670969634721742938251),(1676,8670960626972128403595),(1677,824256599686324374),(1678,2068969201561778894192116961984518),(1680,127008761258150),(1682,29319845722916825340444701),(1683,1135043461982617789),(1684,73146911988722182323912850),(1685,8929066404872709161106),(1687,1058449279075721355),(1689,73148203431966121018425546),(1691,5111781311830621047207447798382638),(1692,1666456664482406482),(1693,73148203422957272563327177),(1694,73148535482366097423524041),(1695,1094477526137757862),(1696,534854176828936409132123234440),(1697,9334903784443359854638),(1698,1026942225773822109),(1699,16980582622),(1700,5132066197314388150353245138157755),(1701,1044962122311057576),(1702,8929061901822569136274),(1703,1153058410180575321),(1706,1121521666105204940),(1707,1121523315976511686),(1708,1121521666105114777),(1709,1135041812513849523),(1710,9335119983616638746824),(1711,11806479192865622130720),(1713,11806479192865622065184),(1714,9445872505652396908717),(1715,1139547609687875765),(1716,73146948904729977818603690),(1717,96719378794475642115440672),(1718,842273746773524627),(1719,9445854495651665469621),(1720,842273747780214938),(1721,1135041812513849533),(1722,9445872505652396794013),(1724,9445854489054595702953),(1725,65288783422205408773849233),(1726,9335174032305966874670),(1727,15101239342),(1728,1139514620849135662),(1730,309514329667067985550121500704),(1731,633901773342954216755231940654),(1733,633901773674973092083867017262),(1734,1445708812606111776),(1735,1026942225304133832),(1736,9445854496201421283481),(1737,1094478076094898330),(1738,1121529911972421813),(1739,999886538988011665),(1741,78621591322657),(1742,999910181239398539),(1743,127558852821207),(1746,80274080784430),(1748,262473514573386303199385239562),(1749,921139219441970303187357958226),(1750,9335174032309725266120),(1752,9482248003965963059233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565332,get4 s2565332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c6c38d7d1b15 0x241c01882c71632 0x13dc43389d90e1e 0x132c04384ed1636) (w 0x2a144838905063a 0x115c01d8b08810f 0x10442498553063b 0x16a40188559144a)) (q (w 0x2a3c119469b87a6 0x16a42a88bed0272 0x2ab41d484568e13 0x121424983c7080a) (w 0xf4c2d4890b0e12 0x101418e8aac8753 0x13b43608c85078e 0xea44f587e30b7e))) (q (q (w 0x178c127845907ea 0x1a6c1138d9f0c1e 0x1564483890b07a6 0x2a1404385a90062) (w 0x2c6c3878c54863b 0x10445098d3309da 0x16a40188559120e 0xc744818a85010e)) (q (w 0xc761e78d56810f 0x21e4ec80871631 0x30ba1d4c439078d 0x93c64a440599ae) (w 0xf3c69082ff0c0e 0x177446386930d1a 0x10b418e81848bc7 0x19bc2df469b8bba)))) (q (q (q (w 0x205c3f3881d0d46 0x199c3d58abf158a 0x1bd40c28b588ccf 0x1a6c48a866707ae) (w 0x101448185e308ee 0x240448485f51222 0x157433d86e50ab2 0x24140188d870ab6)) (q (w 0x27645428087120e 0x16fc22f86668d83 0x1a6c23b89150da6 0x240448485f50bc6) (w 0x157433d86e50ab2 0x21c4888d870ab6 0x27644838031150a 0x16b42d889031152))) (q (q (w 0x117e58c89050d82 0x2c6434d84051635 0x1564542808708be 0x362a2f1c9070062) (w 0x178a333c6a71766 0x13b43338b1b0b5a 0xc45428087120a 0x117e4ec890708be)) (q (w 0x1c2c04384051631 0x33da202ca8508be 0xefc6728185082a 0x18942ee80f1191a) (w 0x21c2028b190e1e 0x10164ec8a8508be 0x2c2222fc45917b9 0x2e458445e39502))))) (q (q (q (q (w 0x28942f185df0d26 0x15642488afd0aa2 0x10142d480870062 0x21c3ae8a848bc7) (w 0x1012333c4050b52 0x240c333890d105e 0xa3c1d044058bc6 0x1c146c083511a86)) (q (w 0x1c3c5d986df10ce 0x2c6c27b86a7085a 0x178c202890309da 0x15644838a85010e) (w 0x19e458c40878062 0x101623d84d28743 0x10041e98a7d0a71 0x2c622f1c45308aa))) (q (q (w 0x309c4eb46679986 0x4e465a88a90362 0x133c3e78af10bc6 0xf3c48183c708f6) (w 0x115420383c907a6 0x366c0dd890b08a6 0x16dc2ac86671632 0xc44828a85010e)) (q (w 0x21c6038913120e 0xc33345b7920e 0x23fc0f18db11082 0x16de04389070b6e) (w 0x1c322f1ca0f19e1 0x199e4838087105a 0x2c2234dc1550361 0x22a40688be5190e)))) (q (q (q (w 0x78459981cf10ce 0x11b41e3866711fe 0x6ec2ac890b08d2 0x1584442882d0b6e) (w 0x241c0438031120a 0x16de4838087180e 0x24c04782531b01 0x199e5f98049033e)) (q (w 0x2762360c47b099d 0x101c66545b78b6e 0x114c22a86671632 0x241c043882d0376) (w 0x199e0188559150a 0x1c140c2839f0cad 0x11b41e386ad0e02 0x199a0c2c90b08d2))) (q (q (w 0x22140c280871b36 0x156454289070ac2 0x365a0c2c9d90062 0x73c4548be5107e) (w 0x20b40c288ff1666 0x21c0188561110a 0x21c2db8c07120e 0x30a20c2c907120a)) (q (w 0xc42ac818519fe 0x303c4428907010e 0x241c6038907010e 0x21e5768031810e) (w 0x101c4158ce7121d 0xfb448180a3104e 0x168c52d845307a6 0x24444858d7f02f6)))))) (q (q (q (q (q (w 0x616389891509da 0x5741b880af0339 0x16de1bb837f11fa 0x209c43385111205) (w 0x1bbc598882b0686 0x27640c28da50b6e 0x1c4c48a88ff0d2e 0x35fc0bd85cf09da)) (q (w 0xc42d181f51216 0x1e542db83aa830b 0x31ec3de83431b4a 0x14841f6886714b6) (w 0x6144898829077a 0x1c4c48a88ff122e 0x35fc0bd85cf010e 0xc42d181f51216))) (q (q (w 0x101c58c4185920a 0x114c1f680a30caf 0x35fc0bd85a314b6 0x66a333c0311216) (w 0x31419180530172 0x2d2443380f517b6 0x7d4485832b0686 0x1a5c55a46d391fe)) (q (w 0x1eb463f89028deb 0x244c41483d70a1a 0x27ac0d4814b0dea 0x22a436983ab0f2a) (w 0x1646d2806b0b6e 0x6142b285630cce 0x23144808909120a 0x1c4c48a88ff122e)))) (q (q (q (w 0x5ec2e784ed010e 0x168c0fa890b1afe 0xfb405141858062 0x244a2b1ca5b17f6) (w 0x2e242db86d30dea 0x245c0c285631b4a 0x21c389891511fe 0x35fc0bd85cf09da)) (q (w 0xc42d181f51216 0x113c1e486c0830b 0x20742038ac50ac7 0x244c34b86c71632) (w 0x14845ed89031052 0x22a40e388670a22 0x199c6d2806b0da6 0x13b4389891511fe))) (q (q (w 0x242c6bf817b0b9e 0x159601885a303ea 0x6142b283a11209 0x242c6bf817b0b46) (w 0x6160188087122e 0x296c2b2c3cf13b1 0x20ac33445b78062 0x5ec2d18827103a)) (q (w 0x199e48580311afe 0x2cc41bb837f1811 0x4dc05980b50656 0x219c062801f025e) (w 0x1f34481866709f6 0x7d42d1867b0d2e 0xdc2369c9050062 0xdfc47e815d14b2))))) (q (q (q (q (w 0x20ac15b470986ee 0x1c2458c87bd0f2a 0x369403486d31226 0x231448089090b6e) (w 0x1c4c48a891111fe 0xf5c04385c10ab2 0x15e4482858b0146 0x1b4e48b8031030a)) (q (w 0x1844299881f0d89 0x159422783ff0802 0x1a44489869708f6 0x2d41958a671206) (w 0x4bc09b80f7016e 0x71c43380c5003e 0x16dc6d2806b1152 0x170405189050da6))) (q (q (w 0x6142ac858b0af2 0x21c38988ff122a 0x35fc0bd85a303ea 0x61648b890b0062) (w 0xffe06f847b1825 0x135a2dbc0ff0365 0x2bea369c53315e6 0x195c552475d879a)) (q (w 0x35fc0bd8b7f0ef7 0x89a3d0c0311216 0xef43e0844f080e 0xddc6978d12903f) (w 0xeb447e832b1692 0x20b647f8d6b075e 0x19a41028615199d 0x207433f865b0d86)))) (q (q (q (w 0x1f3c562880d159e 0x106c40f83c90d82 0x11ec2fa86970cf6 0x7741a189e48cd3) (w 0x240c3348bdb10ce 0x242427689d90f42 0x35fc0bd85a31202 0x1a5c48888ff1216)) (q (w 0x19a60188713122a 0x14cc3ef879f1059 0x168c63d844f0802 0x242c0188d7f02f6) (w 0x241447f8b6d1222 0x23f41bf82b6903f 0x2a5465f879f1056 0x72c29988a90fbe))) (q (q (w 0xf3c227881f0802 0x199c27d886713b2 0xf5c3e6890308f6 0x173c2ac858b0146) (w 0x2404484867b0cd2 0x35fc0bd85a3118a 0x2db448888411216 0xc4389891511fe)) (q (w 0x28544ec4667920a 0x168c1fc83ed18f6 0xef44858d7f02f6 0x2c22334c0311052) (w 0x1e5441582b70e12 0x115422787bd007e 0x2314480890918f6 0xf5c1de89151222))))))) (q (q (q (q (q (q (w 0x241433485cf0ab2 0x199c489882911fe 0x35fc0bd8185122e 0x21c38985a31216) (w 0x244c41485650062 0xc404381850cce 0x1b5448142b7922e 0x1a5c36389d909f6)) (q (w 0x242c6bf817b0b46 0x23fc38989150686 0x14c43d243d78062 0xee423b88fd0272) (w 0x240c65988d50e56 0xf5c48988290eba 0x27ac5598acf140e 0x219c3ca87970f32))) (q (q (w 0x7a40f988e91152 0x241415b81bb0b92 0x242c6bf817b0b46 0x24440c28841122e) (w 0xc40438713122a 0x6142bc83a0830b 0xc46bf817b0b46 0x2a641b241859216)) (q (w 0x1e844138902856f 0x35fc0bd85a309da 0xe8601889d91216 0x10c423d8d39195d) (w 0x173c36a859b1206 0x20ac59489d90742 0x159c47386ef1632 0x35fc0bd85a3120a)))) (q (q (q (w 0x2c1448888851216 0x245434b818511fe 0x245c01880870e26 0x28c1e785e08743) (w 0x10442ba844f195e 0x19ec1d08b190cf2 0xc46bf817b0b46 0x34dc4ec40a39216)) (q (w 0x276450a8b188743 0x244c41483f907da 0x243a1dcc0310146 0x2b3c37886430f7a) (w 0x173c51487950f2e 0x168c482859b0ace 0x245c4858d7f02f6 0x244c41483bd110a))) (q (q (w 0x1c4c48a89110146 0xc404388ff160a 0x19e20c2c3b9030a 0x35fc0bd85a30742) (w 0x21c0c287131216 0x2c6405189130062 0x28e3888aec810f 0x1cc2018c031010e)) (q (w 0x1b7a043c7111556 0x1acc38241858d66 0xee626183c68743 0x14621ebc0dd179d) (w 0x32c461e456588ce 0x12fc35d45c988f6 0x6da333c6dd0c87 0x1774347466981f2))))) (q (q (q (q (w 0xfe412a86228cf3 0x1c2621a80548dab 0x1f02398c1450a69 0x88432c475d8bba) (w 0x81a379c6f30d7a 0xe6c44347a1816e 0x1e962af85611262 0x24aa3dec55f1b09)) (q (w 0x24aa40fc9290cb6 0x20a647d88278cbe 0x1c2c416c51109d1 0x20fe2b68c40905f) (w 0x219e1c5856d155d 0x24aa462c343125d 0xae449548c7855e 0x157c5448d6291ab))) (q (q (w 0x23a62ee863e91cf 0x30638b873f0181 0x191a47dc7e90b31 0xdd230ac6150c2e) (w 0x198c494461784d6 0xcf41c283aa91fb 0xeac17886ee9207 0xaac38f42f1870a)) (q (w 0x29c46b149058552 0x52c391490986fe 0x161c1e3490b828e 0x1584692490d8b16) (w 0xde419d83aa921f 0xaa415582128677 0x1c00288ca9223 0x15845fa4915924e)))) (q (q (q (w 0x275e2d48920924f 0x12fe25f84b50d19 0x1c324f2c5a9175d 0x177425f4a138b62) (w 0x11ec5dc89f89453 0x29f625a849a94b7 0x2a16360847b15e9 0x2de2544c5ad0e19)) (q (w 0x2ec2a64a8f897a 0xdfc37a4ae98aa6 0x14e457984ce95eb 0x14a41df852a95e7) (w 0x14ae40586a28a53 0xdc2351c46f0ba5 0x32445ed480b85be 0x67c05681a2960b))) (q (q (w 0x33dc2ee8cb89613 0xb54355868e9667 0xdcc05c836e9693 0x2de63f185ba96b3) (w 0x66c0ce828d00a9 0x2e460a081a89713 0x2e8e55683cf078d 0x15425d7c1d910fd)) (q (w 0x1e842744bb98afe 0x8a45114bbb89c6 0x288e303860f0c22 0xeb25f2c0b50415) (w 0x2ae41d74bfb94e2 0x154c25b8d8e9573 0xbfc1704c058aae 0x1152603c6930d1a)))))) (q (q (q (q (q (w 0x4045774a319462 0x2ae61998ab895df 0x8ca604c06d19f9 0x303e303860f049e) (w 0xeb260fc1e110dd 0x4c2611c37d03ae 0xabc4cd4c258976 0x2d160b68b44984f)) (q (w 0x30a631f8c9f0c6d 0x2192616c1010365 0xf4c3074c2f8202 0x114c1f58c04988b) (w 0xf4c6074c4988ae 0x316e208863e98ab 0x87412582e50645 0x165263bcd4d046a))) (q (q (w 0x1c143818c7f887a 0x321e347836b1907 0x26d2645c2c30d05 0xabc55c4c959626) (w 0x32861618310993f 0x17b42f78d9f1349 0x2ddc5188bec934b 0x1bf46b94a3187a6)) (q (w 0x329e14786588dfb 0x13a2659c2c11685 0x113461443d187a2 0x127425b8552996b) (w 0xc0854c219842 0xc9c5f283209973 0x32fe25b849c9977 0x2532660c58702f5)))) (q (q (q (w 0x2df42e94cc38666 0x333e1c489e29997 0xf521f7c3ef07a9 0xda41704cd387da) (w 0x1c0c21882fb0c7a 0x18f266bc64b0e02 0x1c04381853f06d2 0x15162a2870c8c7b)) (q (w 0xda4386853b0e09 0x1b7453685450c7e 0xf1c6aa83f9191a 0x1a3c34680bd19ae) (w 0x151625f870f0d4e 0x32346a4851106a9 0x17c464a82e10c7a 0x12fc2a28225043e))) (q (q (w 0x1a3405e8cd70d7e 0x151638786a70d1e 0x229c32683990e05 0x1b6c53682f90bde) (w 0x151438786df1766 0x1a9c347868d017a 0x18e4219863e8a8b 0x1c0607684d28c7b)) (q (w 0x253c45781cd108d 0x33860ac81b299af 0x250445e813f1139 0x13642d48c8c99cb) (w 0x136625f868d0e1a 0x82a673c65f12b1 0xa3c31f83730086 0xbe445382690c72))))) (q (q (q (q (w 0x2f436f8a6d1766 0x136436d85ef0d1e 0x3b45e744d98d1a 0x18e46538372979f) (w 0x143f04ca78c7a 0x5bc1ba4cf19362 0x33f623d8bf499f7 0x127a67fc16b06e5)) (q (w 0x1eea680c541096e 0x22dc00388b7000a 0x1c0c26186b89a07 0x234a688c7070d73) (w 0x344e4a98005000e 0x299e3478c7514cd 0x345e07981670371 0x234a50dca1b0d8d))) (q (q (w 0xd5a68fc16702d6 0x348e12582f90632 0x183a692c0bd0aad 0x17743044d2d8bba) (w 0x193435c8d649a63 0x12dc24d46b98732 0x157c2b088a29a6b 0x5ac0b388e09a6f)) (q (w 0x7b40db4d399272 0x5546164d438b4a 0x16bc0b38c2c9a93 0x35460828ae4985b) (w 0x354e64286d91b3d 0x2b926abc489078d 0x26426b0c10500ce 0x34de69b88910ada)))) (q (q (q (w 0x35ae42f869710b5 0x5ac0da803d06e5 0x35de5f283709ae7 0x10126bec6a70e05) (w 0x35cc6bb47d18fa2 0x325e34a8c969ae7 0x166a6bbc69112b5 0x2c7a6bfc3bd077e)) (q (w 0x35fc5cf4b1f9a6e 0x11c423983c69b03 0x1b7c1fc86209b07 0x58c2a946218dba) (w 0xdc26c3c4171b0b 0xbfc184851f0082 0x362e00f812e9b13 0x5d2416c5a11059))) (q (q (w 0xe5438141758086 0xfe43114d8f8d66 0x22a236cc6d904b2 0x157c45948a98cbe) (w 0x2fb445c4d998b76 0x28526cdc8bd0cba 0x22f26d0c3f907da 0x197c45e48a99152)) (q (w 0x86c3118d4a9b47 0x2f9e27d8be69b4f 0x114a6d7c04302fd 0x11ec3694db18822) (w 0x2c6e58d89069b67 0x21c26dac3f50c45 0x267a6dbc4f509f6 0x36de6db887b09ee)))))))) (q (q (q (q (q (q (q (w 0x2e6c2e883f50771 0x153a1dcc5a50baa 0x21da1fac575081a 0xb922bac99909ee) (w 0x2e6e1938321016a 0x1526dcc3f70041 0x68c38380350882 0xfc401041a3833a)) (q (w 0x20ec0f188b49b77 0xcdc3644a5594aa 0x1ad635a83c6866f 0x36f621784390c75) (w 0x4da6dfcb7f0ba9 0x37066ac8351019e 0x149a6e1c50d151d 0x1bf26e2c3bd0782))) (q (q (w 0x2ec68046fd8986 0x1c2601c87089a03 0x2dda530c5af14c1 0x295466b4b778b5a) (w 0x335e3878d8e94ab 0x1a2a6bec70f1af9 0x16b4625468b8b86 0x17162d785c49897)) (q (w 0x2bba6c7c5b11b2d 0x1c4534aef8b5e 0xfd62cf83f4914f 0x1f3269dc3f31a75) (w 0x16c460447cd8b5a 0x1ae611086b89813 0x31e23e4c3b50f91 0x17ac65b4c798b5a)))) (q (q (q (w 0x365e1d98da8996f 0x28c22f1c5af0bc5 0x17bc1dc4a318b5a 0x188658986208773) (w 0x3702433c1db10cd 0x17a43234da9844a 0x18562f386148c8f 0x3142624c5a91891)) (q (w 0x144c3e64c518b46 0x1c7439b80648f9b 0x10c2a184189b83 0x31d435e868e9b8f) (w 0x1b0434b8a389b93 0x372e2088c489473 0x16da6e6c2fb0645 0x7544454dcf82aa))) (q (q (w 0x182469086229ba3 0x374e0ab81b49a43 0x6ca6eac5ab0e19 0x81c65d4dd781f2) (w 0x18e431e86589977 0x1400387f09bb3 0x105438c4ddb936a 0x260c20289709bbb)) (q (w 0x25f434b89809bbf 0x331c54e86ee92fb 0x37862cf8552953b 0x299a6f1c0b306e1) (w 0x8c42ef4de585b6 0x379e16d8d3f1b92 0x2dfa6f4c28506dd 0x1c1064deb8b16))))) (q (q (q (q (w 0x229a6f6c5ed000a 0x1c1034def859a 0x1a5c4e54df1800a 0x10c0bb4df3939e) (w 0x10125accb5906e6 0x34941b84df581be 0x16a42ab4d2582e2 0x4f409d87249bef)) (q (w 0x36e06d8724827b 0x1b7a6fcc1650aa5 0x37ba6fdcacf106a 0x37f61ba8373072e) (w 0xdba6ffc2db06dd 0x13ec2024e0186ee 0x182e1e4860a9c07 0x4222a1c54316b1))) (q (q (w 0x1aea702c50f0a46 0x18e2703c2db059a 0xc8a704cdd90516 0x8c46f74e0b8206) (w 0x1bba706c323064e 0x1b0a64bc535192e 0x1856323861509f2 0x37b2323c2c30625)) (q (w 0xdc2707c349069a 0x193c5fe4e11872a 0x385607f88649c27 0x90c1f384ef13c5) (w 0x28742de842904f2 0x1dc03c83ad075e 0x27ac39d87950fc6 0x1440143e78eb6)))) (q (q (q (w 0x8224d4c9a9000e 0xc041258e17800e 0x26ea70cc3290646 0x224270dc6650cc6) (w 0x6a45268e1d827e 0x388635386dc9c3f 0x21b270ec14d1c39 0x2372436c0ed01ba)) (q (w 0x388e3f788e10ac2 0x3896002800711c1 0x389e0a2814d10fd 0x247a714c1411111) (w 0x21b6436886901be 0x389248fc0050011 0x3b418a4e25932a 0x38b65f284e49c57))) (q (q (w 0xec31d86f90aa5 0x1be620b870b007a 0x1b466f286d117f9 0xeb26f2c2691bfd) (w 0x266c3ca8e2f855e 0x71c1d54e3193d6 0x110432c4e338666 0x38d632d899a8883)) (q (w 0x241c71bc65f1335 0x36246f182069c73 0xc1419083230612 0xa7c18a4e3b85fe) (w 0x1d643c4872906ca 0x17c5834e3d8eae 0x16c445a4e3f855a 0x322e23d8c8a9c83)))))) (q (q (q (q (q (w 0x148c36f83b90dc5 0x353e34a8d4e8773 0x82721c6ef0b76 0x1b6a042c3f7010a) (w 0x256236dc5f30bde 0xaea158cb6f0562 0xc1704e4584a2 0x23c12982ba9c8f)) (q (w 0x71c45c4e498126 0x159c54e4e4b90ea 0xb6c3484a9d8716 0x29de0f68a769c9b) (w 0x14da5c2c2211709 0x16a46d842b7856e 0xa4414580929b63 0x53402f81a89c9f))) (q (q (w 0x394e40086489ca3 0x320272ac5690f55 0x35cc0d94c81870a 0x15ac2b487ac9ae7) (w 0x39562b58e549caf 0x2e6a72cc65f12f5 0xb4c1b84e5b8cf6 0x397e0ac8d8e9cbb)) (q (w 0x2ba2730c55f0b79 0x55c59b4e638822 0x399e20987a09ccb 0x10741f082771951) (w 0x16f42dd86f1094a 0x1f743f4882b0a6a 0xd9415b878d0f0e 0xdfc2af814d1212)))) (q (q (q (w 0x148c36f42b7839e 0x1d8e3b187fe894b 0x17523ffc4070c75 0x2c14734c5a308de) (w 0x360a735c5a3160b 0x39b62ea85d10b0e 0x39be3498c750935 0x325e5678af1192d)) (q (w 0xc4a730c4631cc1 0x119c5ed4e718666 0x39d60bd85cc9ce7 0x1a9273bc5610e61) (w 0x167c2a844a98952 0x174c28d8d828b3f 0x1a9c38246a58ba2 0x5ec28c85d49cf3))) (q (q (w 0x14622c3c5870b16 0x39ee2e985d50b16 0x39f638f87690409 0x81434084a90d09) (w 0x1c7c39387691032 0x1512254c331065a 0x1843914e7f8bba 0x2f41704e8180c6)) (q (w 0x22c643688b09d07 0xc8a742caab0ba1 0x17dc1024e8794ce 0x31223f9c7f30c4e) (w 0x3a2631f8b550082 0x18ea745c4111852 0x297a746c27f0516 0x297e1b28361014e))))) (q (q (q (q (w 0x1e1c4fc8a4b06c5 0x5341d6879513d6 0x39e41fc8cda9497 0x31aa747cadb1c42) (w 0xb443574c6b84b2 0x1b8a748c5dd0d5f 0x3a4e1a7861b0a4a 0x3a5617d83010641)) (q (w 0x3942352c1f70d49 0x228a74bc55f177a 0x26ea74cc89f0d2e 0xeaa588ca3d1622) (w 0x16c40fc4e9b866a 0x1de63bc82ca9d3b 0x1014015814700ba 0x30f4627832f062e))) (q (q (w 0x253448d8e2b01da 0x1d7c4688949115e 0x1f8c56287ed0f0a 0x27542af898e865f) (w 0xebc15c88bc9d3f 0x16a44c742b9866a 0x1f8c2dd855f1d43 0x24bc4608c4f13d6)) (q (w 0x157c5de4ea393aa 0x2732753cc4f1d4b 0x84a754c98f1cc2 0xeb419683310566) (w 0xad41f342b38756 0xacc1c483850e4e 0x1e542de8e571caa 0x3aae62789eb0fc6)))) (q (q (q (w 0x27ac3f48c4f1b31 0x2d5a6ccc7950f3a 0x3a9c4a64b57855a 0x3a9e6cc8b57115e) (w 0x16a4455805f104e 0x157c6858b569d5b 0x3a9c02f88b3115e 0x3a9e7568d0b8b52)) (q (w 0xab419a805f1939 0x257c49888c3193b 0x17c7514ea79d4e 0x333a751cea71182) (w 0x29d422e832d0662 0x17c0768eab160e 0x25744ea88c1055a 0x2b2c4b589b311e6))) (q (q (w 0x3a8c27a84f309de 0x333e0dd84cb0062 0x1a0a753ce9d03ca 0x2a40a94eab88f6) (w 0x16c61e87010e9e 0x11844b188b30f5a 0x179c257856b0abe 0x1b2436385bb0b7e)) (q (w 0x27ac5628a070fd2 0x1e543cc879d1b32 0xcda257c335075e 0x1db4306822f0c22) (w 0xf242fe872312aa 0x135402d805d028e 0x281c1148c4f187a 0x1f9c197875f158a))))))) (q (q (q (q (q (q (w 0x157c2dd87ed0fc6 0x2524457894d01da 0x84a117c4af11a2 0x30f419883379216) (w 0x16642af898c895f 0x8a415246118b76 0x35c1b9832704be 0x6a40d583770272)) (q (w 0x1e7c3b9875f075a 0x1db43f686108edb 0x200a3b9c031055a 0xc2330c7c70cc2) (w 0x22a43b9896380be 0xb6c4ad47738b52 0x198c33283230f36 0x23440d5803101ae))) (q (q (w 0x16ec3f6875f1292 0x23fa6ccc94d0abe 0x22bc6cc88ff80be 0x1db23b9c7730b52) (w 0x16644e74d99855a 0xab43b687ed0b33 0x257c461803100be 0x16a430847738ee6)) (q (w 0x1fb427a8ea88c23 0x17c3b685a91d53 0x13d44608031055a 0x13d44ae89d51d5b) (w 0x3a740f28ea70ee6 0x1ba42dd4ea78376 0x1f8c374c6c70756 0x1d644f58a070f2a)))) (q (q (q (w 0x1e5440e86e89d5f 0x1ba63c18ab30fd2 0x16ac41c8b1f1881 0x310642f81bb03ca) (w 0x1bd455a869f0595 0xdc400083770eee 0xac00982c1014e 0x30f471583130272)) (q (w 0x310441d80ed189e 0x210c19a8eaf0dd2 0x20f442481bb06b6 0x3ac627a884710be) (w 0x216c16d85dd1cdd 0x199442b88550f36 0x132c426855f0cc6 0x16a4759c83d1092))) (q (q (w 0x2c540dd8eb59082 0x217427a8eb11d6f 0xc2753cea710be 0x17c58d4ea39d46) (w 0x333e2d88cce9637 0x333c758ceb110b9 0x1c2c60e898c999f 0x1e743f486109d73)) (q (w 0x6ec01882ad075e 0x81c19446118656 0x3aee6f78007000a 0xebc4e788fb0f39) (w 0x13d43088031055a 0x682308c32b0376 0x3af66fe88fb8506 0x1e544f581a90272))))) (q (q (q (q (w 0xc4156805f075e 0x26d44608ddb072e 0x7e419581bb0c22 0x3af61cb8ebc936b) (w 0x5940d48ea51299 0xc402f8ebd0272 0x257c4ae8d1309ea 0x7e44da8953115e)) (q (w 0xd2c08f85b10376 0x26d67538ccf068e 0x5740b28eb31081 0x13d462081f91d7a) (w 0x217c42e88471d76 0xd2c1a389b510a6 0xcac08d811f199e 0xeaa420c1bb1d4e))) (q (q (w 0x1e5461e85bb0306 0x1e0c559872d0fd2 0x226c32d889c8307 0xdc44788374936b) (w 0xebc33b89ce91e3 0x27ac50387950d92 0x19de0d38bdd0eb2 0x504620c5a91321)) (q (w 0x230c19a80ed0cee 0x3a82667c9311146 0x16a44a64ea198e6 0x1fb43af8c731d4b) (w 0x246c27a856d0b76 0x22bc4af895d1116 0x221c46388669d4f 0x1d340a94eb389ea)))) (q (q (q (w 0xa8c0d54ebf8e3a 0x3b475786e91c56 0x1ba627a8eb3066a 0x22ac43f8335107d) (w 0x333c374c4f50dd2 0x4ec7404ccf89ea 0x24443af8c4f187a 0x20fc2dd832d0fda)) (q (w 0x1bc2759c56d10ce 0xcb448887ab084a 0xeb42de8bd31d83 0x27ac56787950fc6) (w 0x13cc2778ea10eae 0x23042b6838b1d66 0x23cc4ea88a1125e 0xc4667896b1366))) (q (q (w 0x7ac0f881bb1d4e 0x35c6334ccf9082 0x9ac331889a98cf 0x86c1d287ef06e6) (w 0xabc44e4ea1843a 0x226a759c031155e 0x9a434086eb0c4e 0xb6c6f7889f1d32)) (q (w 0xddc1b983710582 0x1f945948acf1d66 0x3ace44b85bb0fc6 0x3acc761c5a9163d) (w 0x3a860188b151d42 0xb6c4488cfd113d 0x69c06b83230b52 0x3b0c2dd87ed0ebe)))))) (q (q (q (q (q (w 0x21fc75084f50272 0x26bc59c4ea189ea 0x11dc1da869111de 0x134c03080630276) (w 0x35c18481ab034e 0x3ace19188f106e2 0x22ea762c2db1395 0xdd475987bb04d6)) (q (w 0x2442759cb151d8a 0x26bc4b489118e46 0x39419182db11de 0x69c030806301ae) (w 0x3acc09c88a90352 0x2b14567878f0cc6 0x1fb43f187e50ebe 0xabc15582a9067a))) (q (q (w 0xe2c433883f0b76 0x13d40188ea10ada 0x23be23b8e4c8557 0x184031813b1221) (w 0xddc0d581a7155e 0x23c41b880d705ce 0xa141b949118646 0x2c82750c28f12d3)) (q (w 0x9ac1b983a5082a 0x198c4e48a9f1d67 0x1fb43af8911059a 0x25b40188b150b76) (w 0x230c45188f7136e 0x244615584f51d86 0xb6c4c88cfd13a5 0x69c06b83230b52)))) (q (q (q (w 0x3b0c2dd87ed0ebe 0xaac46189110272 0x198c4e342ab89ea 0xdd4103826b1223) (w 0x244267ecb150642 0x33f416687f11d66 0x7ac1558031162a 0x1d5a67ec1bb03e2)) (q (w 0x5cc0d3898f192e 0x34fc191820701ae 0x6a2762c13905b6 0x1d7c1d68ec7853a) (w 0x11ec66387df0f3e 0x27443f88173131e 0xe2c67e81391d8a 0x275445088c10ada))) (q (q (w 0x7c40dd80310556 0x35da67ecb1503d6 0xddc269878f08ee 0x23c41b880d70612) (w 0x39f26bbc95f0646 0xe3431382450bee 0x1b1c34086c3071e 0x256c34b878f169e)) (q (w 0x23444a882c105b6 0x1f9456787e31652 0x15b42dd87e7140e 0xc8c6338d76848b) (w 0x2b143f6875f048a 0x16ec3f28acf0fc6 0x257c445856d09ea 0x33f44578b4f92ba))))) (q (q (q (q (w 0x7ac0f881bb199e 0x1ba44424c679082 0x1ba619584f5107e 0xdcc667c2691631) (w 0xb6c44f86f506ee 0x18b26bbc83f11e2 0x1c8c2ec825f005a 0xb6c5338dff1136)) (q (w 0x90474c8de50426 0x1b2436383770dce 0x281c1d583af1206 0x1f8c3f3879f0ffa) (w 0x2254446832b0fda 0x16ea316c2731102 0x39431686e79d86 0x4e40d381a901d6))) (q (q (w 0xd2c1a38ebb1aee 0x3abc44b887f0dd2 0x18b627a832b107e 0x11dc2a38cc71299) (w 0x1a5434b895b1c9a 0x1f9c54a8a070d8e 0xd1c2dd88f10fc6 0x222c753856d048a)) (q (w 0x13d4195862d115e 0x151e59a88f0848b 0x19dc18981390582 0x13d419580ed0306) (w 0x2722316c8a312be 0x1ff601886e98cc6 0xddc1b98a6784d2 0x1b9c3f6879f0756)))) (q (q (q (w 0x3a0448b4d7792be 0x1b241c182410426 0x281c1d583af0352 0x1fb43f3879f0ebe) (w 0x9cc47b89b712da 0x4e433b80e50dce 0xd2c1a38ebb1aee 0x228c461862d1262)) (q (w 0x13d4122895f1372 0x19ac4e642418656 0x2b3c3f485bd0de2 0xe2c122c7970f3a) (w 0x27544508bd30ada 0xcac08d824112ba 0x21040f881eb18ce 0x11dc38043838376))) (q (q (w 0x1e5434a8ac50d22 0x1bd41d58ab5133a 0x18b645a837106ee 0x2a41c482b51671) (w 0x1c041d583af1206 0x1cb461c8795187a 0x1e0c559805b00ba 0x18b41608313179e)) (q (w 0x3b44b288df1326 0x2c6c6274677916a 0xddc1d5879513d6 0x260a373c4cb06e2) (w 0x16a41c482b5066e 0x30f41d583af1206 0x2acc02e872d0f2a 0x264c1898bcf0f06))))))))) (q (q (q (q (q (q (q (q (w 0x22d4076896511be 0x22d43738676866f 0x267c4d083370582 0x5840ae88e0866f) (w 0x248c56883370cef 0x9ac70d4337929e 0xc8447089070462 0xe5c712834b162a)) (q (w 0x1b9e1ba83710726 0x1a0c23d85a91305 0x6a55acb291083 0xa403a807707ca) (w 0x6ac07580e50e46 0x241a014c7350352 0xe9c109802900be 0x20ac3c780778712))) (q (q (w 0x264c0878ab50e72 0x1a5c160896511be 0xcf437382db133a 0x2ad440e4b1b8682) (w 0xeb433a899a98cf 0x20ac3ca894f0dda 0x2ad439c80770ceb 0x259446f8993021e)) (q (w 0xb6c4ce86970582 0xcf442788b50dce 0x1de4cf894f0682 0x1c7c3b48e350409) (w 0x19d434083890bee 0x1dc3ab89eb101a 0x1b1c361833d0682 0xb0446f899318ce)))) (q (q (q (w 0x1b9c16d899d0d2e 0x319203bc99f129e 0x1bb41d6842704ee 0x109e3ca89031056) (w 0x10a402e801b00f5 0x1cd440d80290846 0x109c1c483a70426 0x264c08783411636)) (q (w 0x1ce427c896511be 0x1a5c55a87951206 0x1b9c16082db133a 0xa459389068053) (w 0x1a5c1608ab50f2a 0xa637382db133a 0xa43ab880d1081 0xb6c4ce869700ee))) (q (q (w 0x267c0dd86e70582 0x253c0f288b5109e 0x1a0c3b688128053 0x1ee4f681a880ef) (w 0x79419b86770051 0xe0c42789a10376 0x15c43c740299d3a 0x13c427c82cb0f5a)) (q (w 0x23c4316877705ce 0x4ec09e82c10002 0xc4c01580130272 0x2b3c6278c3d1c56) (w 0x1e543cb89eb1566 0x248c56880ed17a6 0x259446f899306b6 0x224c1c588b5133e))))) (q (q (q (q (w 0x2c72000c9a1129e 0x23c41ba821904d6 0x18544cd413b962a 0x1bbc37683410ade) (w 0x20744158bd31206 0x267434b8ab50f2a 0x4ec09ec2c105b6 0x224c1c5896511be)) (q (w 0x1fca09dc9a1129e 0x1a0437686c51036 0x1e3c34b86f50ae2 0x2ca45678a07133a) (w 0x1e5c3cc82c105b6 0xd1c5e988f10f2a 0x25944c9813b0656 0x26844a788930716))) (q (q (w 0x1e3c64b899c8277 0x5cc5678b1f1306 0x35c0d388e10eae 0x2c5409c89a10646) (w 0xe2c4b288df027a 0x30209ec9a11126 0x61c34f869d004e 0x1d441c58b310312)) (q (w 0x43c7618bd30f2e 0x268409c896511be 0x6a407580e51126 0x2f4c3ca89eb034e) (w 0x4ec09c813d0656 0x7ac44988b50002 0x267c4d0802903e2 0x60dd8383129e)))) (q (q (q (w 0x313c013c29d0061 0x13b44148aaf0053 0x24aa060c70b0dbe 0xeb42de86730052) (w 0x20cc418879f0fd2 0x30606086950dde 0x120c0a9874f0f95 0x29c50c413b8152)) (q (w 0x1d3c3b781530796 0x1bb42f487ad11b2 0x9c1d68797159e 0x13cc1d88015196e) (w 0xac09d870109ae 0x3b41968c4f187a 0x15ac2b4855f13ae 0x1afc5598ac50182))) (q (q (w 0x4f62d4884c8277 0x16fc4eb8c4f00e6 0xa446a884280e7 0x4ec014c795075a) (w 0x2b3c3858e428277 0xcde4f587e30eae 0xe0e72a88eb0425 0x109e37685e904ee)) (q (w 0x19cc1da83d9196e 0x15ac2df870109aa 0x135a214c0ed0ad2 0xe0c241c3b1076a) (w 0x1bb42f482770cda 0x13b427986df0d2a 0x275c076832d0852 0xeb411e83370abe)))))) (q (q (q (q (q (w 0x2b3c55f87950fc6 0x4ec3ab875913d6 0xc5a09dc6bf0e16 0x1d3438e82030402) (w 0xac00a847f02a6 0x30f4380848309aa 0x2b144eb80ed189e 0x1cc1d640159566)) (q (w 0x5600a87950fc6 0x54c23f80a70d05 0x1bb42f487a70e9a 0x9c1d68797159e) (w 0x313c61e84830056 0x2b1459489d701da 0x13cc36f86950052 0x15a42af801509da))) (q (q (w 0x4ec38580c10ad6 0x642fe83ca802b 0x19f446c83170ede 0x19cc1ec84270bd6) (w 0x15ac2df870109aa 0xa607684830ad2 0x1c9c31382030d01 0x9dc3368e571952)) (q (w 0x1b7c34a86ed0bd2 0x120c01484ed09e6 0x275c11e80ed065a 0x15ac2b4855f075a) (w 0x1ca455f87950fc6 0x27ac19b880d159e 0x4ec00a87570eb2 0x29c75f40158e16)))) (q (q (q (w 0x120c01582010026 0x313c61e8e2b0626 0x3042af89d701da 0x1e544f58ab3158a) (w 0xc200ac0150756 0x29c3bc40298532 0x17c09e40738406 0xdc41bb80148277)) (q (w 0xc20a9c18106b6 0xd6c00a42998276 0x560dd81f10302 0x8621c1cd0f08a1) (w 0x2213c1a1006e 0xb1c4ec4015802a 0x1d8223fc70b0853 0xf2c2aa87b1130a))) (q (q (w 0x642fe84770e12 0x134c2df81a107b2 0x11fc276812109aa 0x2afc3f183170402) (w 0x313c3ac89eb0e52 0x8dc07681f10376 0x13e632d898c89e3 0xb040f8829909e1)) (q (w 0xa663858b13114e 0x11fc4f584ed16f1 0x10ec1c144f1989e 0x1c2401b8055158a) (w 0x4842dd81a10fc6 0x13c402c847f09da 0x6ec45382990abe 0x43858b1303e2))))) (q (q (q (q (w 0x109a14cc0ed06e6 0xe2414c80cf05a6 0x333c1bb8373070a 0x6ec00081f102a6) (w 0x5600a837706e6 0x20a20a9c269103d 0xab40184015802a 0x13bc22e87ac8533)) (q (w 0x118472b438389e6 0x39ba213c5bb0b7e 0x11ec23f8cf11bda 0x157c2dd853509da) (w 0x57409c84cb1522 0x2bc41b78ccf02ca 0x30f44f587e30eae 0xa6c01845558272))) (q (q (w 0x16f421286ea8ad3 0x13cc2778e570f5a 0x109c27786a10ad7 0x21344c287271032) (w 0x1bac2f489e28adf 0x107427984ef196e 0x157c5f785bb0b7a 0x15a41d683890ade)) (q (w 0x19ec100823b065a 0xb0417183170626 0x5940ae86bf0aaa 0x1ca43ab8acf15e2) (w 0x120c4f587e30f2a 0x4e461e8759157e 0x157c467455581da 0xbfc36f84ed0b76)))) (q (q (q (w 0x27ac3f1870b06b6 0x15be0dd8139187a 0xad619882b5075d 0xad4393856b084d) (w 0x109e426898511b6 0x15c6314866b1951 0x107427984ef0bd2 0x2fbc2dd85bd0dd6)) (q (w 0x109e68384270abe 0x7c42b7830b0d2a 0x2bc40c6818b02ca 0x1f8c3ca8757159e) (w 0x1d6455f848313d6 0x3b40dd8139187a 0x7c40dd855505ce 0x18a4654418b831a))) (q (q (w 0x2fbc29a86eb08f2 0x11842318af1159e 0x69c545875708ba 0xe2419b42e78abe) (w 0xb9e2af81a705ce 0x5840ae818b1195 0x2bfa00ac001002a 0x198c018418b84d2)) (q (w 0x79400a88a88617 0x3b45648c3c802b 0x14d426685ba8aab 0x2a543f481a70adf) (w 0xebc3ca879d13d6 0x210c490855f0532 0x17de09c82c10aaa 0xbc423d8cb7084d))))))) (q (q (q (q (q (q (w 0x1e543f185350906 0x11745788acf157e 0x2a2c3ab875913d6 0x13bc27980ed187a) (w 0x54c48a44278abe 0x38ac2b483ae82a7 0x1d644f587290f2a 0xdbc30ac153187a)) (q (w 0x5940c681390bee 0x3b45a0418d8376 0xe5c1d589150f2a 0xf0c02a45f786ee) (w 0x6841418037114e 0x189e16085f706e6 0x13bc22e85eb0f59 0x16ec2de8b3109e6))) (q (q (w 0x3afc39b855f00ca 0xac15187250e3a 0x80c1ad8615014e 0x4c1d5879d0fd2) (w 0x2b146278e2b0906 0x1e5407689eb1566 0xe5c2fb83ab122a 0x189c1ba837106ee)) (q (w 0x1960c081bb031a 0x2a543f4856f0625 0xebc3ca879d1566 0x62c1b782990582) (w 0x4e40b288b30abe 0x23ec1b940a7872e 0x22ac6818397014e 0xd4c08f80651076)))) (q (q (q (w 0x6ec00a832b06a2 0x560f881e50002 0x17f4032ca970795 0x135420d84610ab6) (w 0x13b46ac8bdd0b76 0x5840ae8a9e814f 0xc5c2b483ac831b 0x1d644f587290f2a)) (q (w 0x15be02f89168533 0xddc2b78299189d 0xa6616080ed06e6 0x16ec00c8531014d) (w 0x1f8c18b870109aa 0x1d644f58729157e 0x273a00cc4ed01da 0x11441e48bd708c6))) (q (q (w 0x10ec00c8c4f00b2 0x68401b870900aa 0x229c23f84ed0242 0x26dc4b681bb14ce) (w 0x3b40f8885f1372 0xda416081e51186 0x7c442f81bb0532 0x166200cc1e51186)) (q (w 0x13b43808ac50fc6 0xbfc4e986df08f6 0x1c2c0dd801905aa 0x79446181f110be) (w 0xf6422e87aa8033 0x135415985bf08f2 0x2afc3ca87e30e02 0x29e076875913d6))))) (q (q (q (q (w 0x1fa438085310b75 0xacc3ca879d158a 0x313c61e805d1216 0x13b423f40a7814e) (w 0xe5c47c80a70533 0x641b883770726 0x26dc4b681bb1322 0x230c0f8885f11ee)) (q (w 0x540c6893103ca 0xdc200cc5a90002 0x47c31388f9072e 0x64195835106a6) (w 0x6ec00a88c3031a 0x560f281f10002 0xb9a00ccb1511b9 0x13cc22e89af196e))) (q (q (w 0xecc23c847b099a 0x2fbc29a85bb0b7a 0xcdc57887e3070a 0x157c35f875713d6) (w 0x4e44b181a8814f 0xd3c0538018823f 0x2408f82db0272 0x661a78b150376)) (q (w 0x1e4c3d7869505cd 0x47436f8009119e 0x59400c832301ae 0x6ec1ad813902c2) (w 0xd3c58a81f10e16 0x93c75e8dee8033 0x1b7408e8121064e 0x1c2c1a78b130dbe)))) (q (q (q (w 0xdcc01b81a0814f 0x6362af86ee8243 0x29d43cb813b159e 0x35c0188b6d075a) (w 0xe5c6f7824f064e 0x1b8c105812106ee 0x1a54703864301a2 0x6ec16d82cd014e)) (q (w 0x2c543858b1303e2 0x1410442b3869e 0xe5c08e86e3049e 0xdc419183210726) (w 0x2c4c00c82b306ea 0x41a78b150e16 0x5843dd4019802a 0x18744ec42b3962a))) (q (q (w 0x4841cb8d0305cf 0x190c06886e30f76 0xb6c16680a71c0e 0xd3c58a870b03ca) (w 0x166612786e28adf 0xe4c1cb811d1a06 0x15bc1b883230642 0x79438580190566)) (q (w 0x660008015069e 0xd3c58a8161153d 0x15be02f8a748567 0xc9c5b680d70062) (w 0xddc1cb8def049e 0x3443718a9f0242 0xb340538e070c86 0x1c2c58981bb05b6)))))) (q (q (q (q (q (w 0x7c442f834f162a 0x23e22fbc1e51186 0xe4c1cb811d0b32 0x17dc1b883230642) (w 0x541a780190566 0x5da00ac0010e16 0x2c6200cc0b90b52 0x1c2c36f86890c7e)) (q (w 0x20a43af8c3c8567 0x166627685bb0fda 0xace17181bb0566 0x2442ff8e090ca9) (w 0x11a462984510886 0x1b7429281271ab2 0xacc11082ff0dbe 0x5cc0218035163e))) (q (q (w 0xdb405c80190076 0x6b400a81f90272 0x66000870b1626 0x24ac1d686730b79) (w 0x20c461e879f0fd2 0x1a5437783371066 0x353c5fa41278d22 0x24b4490847b153a)) (q (w 0x1c2c19b8c3d110e 0x29f434386de8567 0x1c2c2658e6f024e 0x49a2fbc1390566) (w 0x2c7c15985f70176 0x2c8458c41278272 0xddc1d281270a92 0x1664099412786de)))) (q (q (q (w 0x2c4c6678007003a 0x172444845498e16 0xacc1c58887113e 0x2cc05685488b33) (w 0x10409c8b1f02ee 0x30619b80c08a93 0x49e09385a90a91 0xacc6ca80bb14f9)) (q (w 0xdbc28f83770dbe 0xace09c870b0996 0x5dc05d8d950b31 0x4e458f82b30082) (w 0x6ec00c81270b52 0x6b400a81f90002 0x119432f89168033 0x14dc20e87650f8a))) (q (q (w 0x4e4093c9b712da 0x274a159c99100e2 0x13bc159451f95f2 0x2c7c54585bb09e6) (w 0x1f8c3ab8af101da 0x4e44988c3d13d6 0xc415789ce8567 0x642d482b28a93)) (q (w 0x6b400a81f90376 0x69c2668cc68033 0x2f4c3ca89eb152a 0xace4438921107e) (w 0x8e433986290ec5 0x38ac2418881095a 0xe142798bef083a 0x16ec44a88910712))))) (q (q (q (q (w 0x1f8c5e983af0756 0x2b3c3948abf0f2a 0x1d5c3ac89eb15e2 0xacc0768c3d1516) (w 0x2be444845c9963e 0x27ac578879517a6 0xacc2e48c3d0eae 0x1afc2d485c9963e)) (q (w 0x15241d745f78272 0x24c461e89eb0f2a 0x6ec00c832b0bee 0x6600a81390002) (w 0xdbc31d828f0749 0x6b400c88a88a93 0x17a4393856a8033 0x2b3c19b86eb0712))) (q (q (w 0x13b436f86950eae 0x1c2c4f587e30b76 0xb0418b82010bef 0x13b436f86ab11e2) (w 0x2afc3f184830b76 0x27ac198832d0e52 0x30f42cc85c90eb2 0x2c7c07686bf0e16)) (q (w 0x2264575889a8b33 0xa3c01886650cc6 0xc22e4c373074a 0x225444682131d02) (w 0x9a44da46159102 0xe241c286148c4f 0x229c060823709e2 0x1724313870b1626)))) (q (q (q (w 0x13b462f45c985aa 0x1aac6ca86df08ee 0x51c2e446158e16 0x3b430a88f11122) (w 0x18561c580c08b93 0x16662cc8b1f0b92 0x32022e4c65f1139 0xc4c377856b0662)) (q (w 0x2ca43c287e91056 0x15ae34188131022 0x15ac160864f11e1 0x1f4427686df0d2a) (w 0x220444f889108f6 0x1854385888d112a 0x166658f859901da 0x5400c81bb0b52))) (q (q (w 0xdca30ac8290002 0x225c1bb88a70c4e 0x2acc3ca8bd30756 0x189e16080ed0626) (w 0x16f4378866b1255 0x1e5c3ce8acf0fd2 0x221c2b6838b17a6 0xd441a988f10c4e)) (q (w 0x40dd86150656 0x22a230ac019002a 0x1b8a313ce9d03d6 0x189a316c3c70c3e) (w 0x16ea30ac615002a 0x299c3f188f90532 0x147a14ccc7313d6 0xa643ab82d515e2)))))))) (q (q (q (q (q (q (w 0x16a44c8814118e6 0xa661bb837306e2 0x16ec25584f3024d 0x2bc43f181870a6a) (w 0x2a2c3ab89eb0ea2 0x16a44c8814118e6 0x7e4038829901da 0x49e45181bb034a)) (q (w 0x3b0c09385b11185 0xa665de8c4e824f 0x6430a81271261 0x18ba00cc0150002) (w 0x13b43ed86df101e 0x49e23d8bf50a6a 0x37fc44882c1113e 0x1c2c1bb838b06de))) (q (q (w 0x22042e48dc08957 0x37ec3cb451f911a 0xa7443383ad09da 0xc428fc70b0a3e) (w 0x69c0d480eb01ca 0x9402084ab066e 0x4e42d48b1f02ee 0x22a41a78b1500e2)) (q (w 0x960dd81ad03f2 0x6b61a78b150415 0x197c0d68eb31385 0x6b616680310cc6) (w 0xc8c184811d0dbd 0xd3c38588f106e2 0x9601281ad0613 0xc40d6c65f139d)))) (q (q (q (w 0x49a30ac0250957 0x3104093c70b0282 0x62317c2c11146 0x5600080150c2a) (w 0x27ac3f18e6112b1 0x4e40b281a7129a 0x255c32d89588033 0x641b98c3b0c2b)) (q (w 0x190e48d80ed108e 0xddc19b88ff189d 0x190e48d88470c86 0x2d4099825b0041) (w 0x1aec17183bf01a2 0x13b436f86e305fe 0x2534321895b0fa2 0x22bc076895f0e16))) (q (q (w 0x23fc5e746439236 0x190a327c91b0656 0x211c160864f0b52 0x157c7524643915e) (w 0x190e4af86430c9f 0x193c48d88ff09e1 0xdc41c983971a26 0x246c07680190c86)) (q (w 0x7c44af88af108e 0x3a7400cc1bb03ca 0x8ec27989e28c87 0xe3c1c68479083a) (w 0x331c29b83170b76 0x2bc439487e3066e 0x1d5c3ac89eb0656 0x5046398a8b0aaa))))) (q (q (q (q (w 0xb0475280ed0ada 0x252446889510376 0x15c211dc95f1116 0x256c2568c9704f6) (w 0x11e423d841d09e6 0x1f8c66385370b76 0x1d5c4f58af1159e 0x25440a08c731516)) (q (w 0x3a94076856d1292 0x222c35f81bb0476 0x190c0f588af12be 0x54000891b0032) (w 0x4e4658811e8033 0x1bbc1bb8120823f 0x344594882b11a6 0x29c34a8e070d06))) (q (q (w 0xb6c4ad847b023e 0x2c544af81bb0582 0x3af4689411f869e 0x234c12781611b12) (w 0x47408a86e30dbe 0x254c38583230642 0x47a08ac34f162a 0x47e08a895f0abe)) (q (w 0x2d9c4698d190c29 0x47c4a68165014e 0x45416d834f162a 0x40fc88af0996) (w 0x16c400a88470032 0x256c0938ea4814f 0xd3c0dd82c105b6 0x222c2b681eb115e)))) (q (q (q (w 0xcda08ac95f03e2 0x234c0d380411c02 0xc8c18480d70272 0xd3c58a81bb022a) (w 0x222c2b681eb115e 0x29c08ac95f03e2 0x600080150032 0x38e200ac2ad0add)) (q (w 0xa745c840018002 0x663cf875f075a 0x227427a8bbd18e5 0x17c41c40a7939a) (w 0x2e4208fcc73189e 0x2edc49085bb143e 0x2172090cacb110e 0xff4010423b89ea))) (q (q (w 0x17841b48c02871b 0x227409389ca871f 0x305c6f38dec824f 0x15b61908e6f040e) (w 0x27322b7c141177d 0x16f42dd846309ea 0x17c27888288ae3 0xb5445380310c9f)) (q (w 0x333c335c70b1626 0x13b414c88288cdb 0x229c17f86df0533 0x1c2c589805f0c9e) (w 0x8042fe8d1c8c9f 0x135402e805b0152 0x30f418b87010906 0x1e1456282b5189e)))))) (q (q (q (q (w 0x1fb43f1879f0ebe 0x13b441485bb01da 0x1b7c2618d5a80b7 0x19b4327805b00bb) (w 0x156466782c10e16 0x4ec031890a80b7 0x84c2fb8c3d0062 0x8dc2788389070a)) (q (w 0x2c4c16a88a70182 0x214441e88490e16 0x15aa054c843199e 0x1f4423d84ed198a) (w 0x2a442d813d0e16 0x214441e88490582 0x16c2ac884301da 0x2a6533866a80b7))) (q (q (w 0x274c3e884ed00b9 0x264405485590e16 0x24c442f80ed0b52 0x15640dd864300b6) (w 0x7e40c9818f06e6 0x197c4e6405b8002 0x2f3c054c33500bb 0x16c160803100be)) (q (w 0xa462740c18376 0x8bc3f6832f0ebe 0x13d42d485bb1a16 0x6ec1ad80c112ba) (w 0x7e40c080010ab2 0x2b2c751402980b6 0x16c0dd84cb0052 0x30622e87a28053)))) (q (w 0x3b427a83350ef9 0xa44af893113aa 0x42ac82c100b6 0xa602d8eb10376) (w 0x7c402dc5a90b2d 0x22a40008029027b 0x53 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,623989487873968829390566662231),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(10,19647258389713345988182033),(11,103375185313602399407587400),(12,1072083579481882522276921073693),(18,23021427535668994809096255707608375379297770856513),(19,401423),(20,2810198825071643325414123692036803945416106071),(24,46),(45,1135030266366763164),(46,16643981359),(50,252569994259103259350857695238),(57,282270278373146871828672757766),(59,17083352303969161398580570537074319746650840752142),(61,1445673074652561422),(66,114910240563337),(67,626472622208501129055070486728),(81,2072801),(83,41209232202558450366265775935877021727),(84,1116928445541441583),(96,136129065361747252246513225262754831613958),(100,64383048328715367900954771),(109,1012654900665982928595003260938),(120,1157564208898793578),(138,343046002601115163180937760140506201514048),(143,5801155427461321985286155127750687),(144,2765597333844362201865158963498706369933213727),(147,22747317924693645571658359563771330093728217169951),(157,8227896424701978992655),(158,76170591781490883629883537),(169,6899902037667077226550),(186,7490215850328657715346),(188,981886983952629915),(189,125359426797777),(193,51675705947773902220299130318660821021),(194,9445872513348709843125),(197,842268249550995486),(198,14020088509750865256508),(200,121508115734677),(209,5192923322692562860233022061576336),(214,16912449583),(255,9799024675),(258,194620672491619),(259,11208376458),(260,11476811914),(261,12013682826),(262,15234908298),(265,14905419600110310195234),(266,11342594186),(267,11611029642),(268,12147900554),(275,16242262243),(281,12215189671),(282,15436415143),(285,9150233632238566301712),(288,188591443028348072294724696417992834080688040963661856),(290,794832463234256747209230352416),(291,125732122414916735919767560),(310,102266125508746),(311,128655344107691),(312,128654404575370),(332,537320986753730234229943689230),(341,188589250764692702181744400942686418765971075577159712),(344,9664077871),(345,2431028978125437824821774765129465178603380762),(346,11806208971389213605905),(347,170159794802593255868650828357602610855967),(348,792329382176922983840048463889),(350,1450128),(351,9482639885309574332558),(355,9445854489054595588249),(356,11289920813158069854226),(357,11289920815357093109778),(368,837769598330101906),(369,1089971177462849682),(370,1089973376486105234),(371,16712016041),(376,114859759342597481028821024),(382,116560246309013),(388,41875732739393940818062132015852109977),(389,107),(391,12987052816778589241376),(398,136904701657289),(411,5821668117791996939387748397580320),(413,11806208973589042167833),(449,1010189298781429888547734175761),(454,128104380104841),(455,73148683092331539253846155),(464,9445872513348978311349),(468,1067478470241165512),(476,77380439947296056504737945),(477,14794739153262386675778),(485,1468229558448218118),(488,8523395679932774949014),(491,16926990841650492131713038),(499,214768032062890090241803503869556212477074084810858510),(503,128108541427911),(506,8302021236950171861131),(511,284753715345052483775252078606),(513,1486246156249423882),(514,12618090910408166268950),(531,163140121661021964807507684806060692587175391348867089),(532,1153058408301404313),(534,1139547611231781084),(544,138554371309709),(547,68916963058801972490772634),(559,63169953139549035506647062),(575,1121518917258649753),(576,12470512451469814947858),(577,188022327369750),(594,9445854496202025271449),(596,33798608172834084806772845579824859166915435003938),(597,2064508),(598,517249969341432039186687935647780430217282),(599,214019743157674430025922052971258104918595119113035782),(607,133605831155925),(620,77380440032896890051510454),(623,1855536378965262368),(636,14630608986),(652,1121521666642092236),(655,12505353780612117738984846352132843411909106094200156122595334),(660,1117015867454570648),(661,511805285337479959051515661745160391819330),(673,547230857286301562250231775387),(674,9335174031210683580598),(675,9298001287996704522394),(676,623992811645060895890143002780),(682,26296202859679909463449626),(689,846818089928944044966125699159),(690,1121521666642092241),(692,401447),(694,23021416411157025209913612361774237419723805638802),(695,240188176272918665578061996054),(696,106394622148047674540294161),(698,8634085116382599127127),(703,1139536064883155144),(707,633900564159114441002814013597),(715,1135030266232520860),(716,849340763923871857587569528356797650309413327951718591892214090301471),(718,9298167940976341516444),(719,1013430877135978650),(731,8191178615430451511443),(738,1013428124329910414),(739,32947139632030936394186758),(740,10469367836),(749,999917329071677587),(751,15705358563),(752,16242229475),(753,8412683683694915084441),(754,36574286079816538886766617),(763,214781643701966718818560155572340796808854098036408352),(773,1040455769877454919),(776,5111719397296501780194533204041745),(777,1884224),(778,1916992),(779,1058448728715903115),(780,13282160193960348811304),(784,9445854496202360815783),(785,136355079848104),(787,8265145736259939016734),(789,32039338462675541940060166),(790,633900564159073903107468886185),(791,23021427534301385192606913613462980294643472924703),(798,129207784546474),(801,2810232853475219092906955545339243604310941760),(802,1058467971981254798),(803,11437499272096421175318),(804,13429734148749316948012),(809,138554371817676),(810,138554371817644),(811,1679563),(812,138554371571884),(816,128658296684682),(819,633901471628318969761451409588),(820,8191178615430451503246),(824,931027628072796158036596424736),(828,1099011915513651378),(837,1157548814124703883),(844,13872496542212319518776),(845,67101286662874168734933134),(848,13724918087124272185396),(849,9445746397716004733073),(850,77379665184065855450980497),(855,1139544311555612853),(858,9187582055974079889589),(859,1135043461982863540),(860,77380587624863328481271981),(861,1135041812513849524),(862,1135043461982617780),(864,12618090910408166268998),(869,1062978718232862859),(870,9150625517433354133702),(872,77682782163752040904728759),(873,27808651550416138681237526),(874,136355079987377),(876,15638143161),(877,140754200338648),(884,138554169589807),(889,9482743481300378353868),(890,309521584070535900715876286496),(892,9482765993799748542603),(894,134706416558269),(895,9335110971469111836861),(896,12617969311018801094687),(900,111611974123661),(907,14351864145614343323654),(908,1035949974448849038),(909,14499438098204019736582),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,3449143),(917,10551929440373620023313),(918,3514655),(919,3547451),(920,12765561280206010277917),(925,3481873),(926,3547409),(929,11806425149669892284448),(931,3449113),(932,3514649),(933,3547417),(936,3416349),(937,3547421),(938,309517654212945806846964482062),(942,74962366992199753001402566),(943,3547423),(945,2271899778577775211286597128749090),(946,14499591248083033849922),(947,963869287847886934),(948,3187043),(949,999920078253408395),(950,71948258538071699694848073926311141390),(951,3187015),(952,3481903),(953,343041681879954688832544042526451706363921),(954,3186995),(957,127008023118029),(959,3039543),(960,1896046233139855382),(962,3547447),(963,3383611),(964,3416379),(965,3039547),(967,14020088512500852293692),(969,9799024707),(973,156547503123621811077211596800598703620128),(975,3547457),(976,116009685147786),(977,2028448957264014187361744988487686),(978,57128644878783260614418486),(980,3318097),(981,14942313105852063088706),(982,15052993570294320398402),(985,2031736),(986,16980386014),(988,3187019),(989,86871217618974),(990,309514329630174497402702397472),(992,9150625517433353994438),(993,702623121031274587),(995,126453636218982),(996,282280555275775397087943393298),(998,1121529362753708233),(1000,284755528881373903497283764246),(1001,11584965138294637936671),(1003,8671005664617938157773),(1004,16711950558),(1006,3514715),(1008,133050705985650),(1012,3514721),(1013,9799024752),(1015,85771705991196),(1016,136349240868984),(1018,262474119589653374185372729350),(1022,16913350780),(1023,129758144340138),(1025,128652659474538),(1026,8412728725739308417174),(1027,1917040),(1028,3579060201952221806617),(1029,1094478076094660755),(1030,3416435),(1034,12618009843415447429145),(1039,15704965174),(1040,309521584070549411513952895005),(1043,12214255663),(1044,1490998),(1046,1013428126947156118),(1047,9482639882013656686742),(1050,1711502556964552764),(1055,37782510927659966457446429),(1074,83572682735640),(1078,963870386016215063),(1089,11585118278274758623261),(1107,1026919683100868776),(1108,1294366),(1112,7896026205551489368087),(1122,9150404751430072582169),(1123,819690869933613103),(1125,100065357152310),(1129,9799024704),(1130,819690869933613073),(1132,14315123807345938333762),(1134,119856566452314),(1136,123155101335648),(1137,11806208973589243494429),(1139,309514329630138468605683433504),(1140,1094503917571096746),(1142,126457998663827),(1143,1099011912292032595),(1144,9298001285247925452954),(1146,1053945129088532618),(1150,128655074705455),(1154,117269494144196338226946082),(1156,37781330205425513064038426),(1157,122407096840658888262115334),(1158,1026944424931295389),(1159,29319808829428677921341469),(1160,136355146301487),(1167,68915413320611903080366096),(1171,29319808829438021958082586),(1185,8929061886975671803965),(1204,1067456478330593434),(1210,140754468774076),(1214,9298249001915302977622),(1234,15369691238),(1236,1053941280395296874),(1260,230),(1261,125359158403281),(1262,999886538786652299),(1263,122059348320398),(1264,141300801806478),(1265,2028448957264014187371642338213922),(1266,129207314809030),(1267,15436873824),(1268,103),(1269,3383583),(1271,1445673074652561430),(1272,2482463),(1273,2810177),(1274,1292568831210160160),(1275,1117015863091658841),(1276,10551947470165694996502),(1277,5801383230797183359292692140400662),(1278,94018848555151),(1279,1058467972183072966),(1280,1950094376537817120),(1281,1292568830941724704),(1282,102816283074587),(1283,3449209),(1284,36573843362462369216593952),(1285,1121529911972389045),(1286,623996742166823858302160109778),(1287,1026940026482163865),(1288,9150593986187708997784),(1289,2097311),(1290,1094503917638443206),(1291,1753174),(1293,36574286124867380446691360),(1294,12986944725439260139551),(1295,2892063),(1296,64),(1297,571996609764109550677930729494),(1298,129207382008018),(1299,100615380738099),(1300,1094503917571219669),(1301,125358554357905),(1302,1094475876802961555),(1303,8523418188582915293334),(1304,1040456872677785742),(1305,8412715216040072102030),(1306,73450766883216111613165715),(1307,1589837196700614712),(1308,309521584070549424160954171448),(1309,86441553801713007995387935),(1310,1884267),(1311,702623118883528763),(1312,981870488190722141),(1313,1157513075835953294),(1314,15033229408),(1315,15436562490),(1316,828762948696744083),(1317,3732416480631746550397719739105311),(1318,10551947470165694996494),(1319,86441775180659589822799886),(1320,761200153763561526),(1321,1157546065211736203),(1322,123155906691105),(1323,12483125306),(1324,133603213598858),(1325,284753715345052498618726211606),(1326,9482639851224109817998),(1327,52174511276858908223245567086349860904),(1328,968374535870169230),(1329,11437526296992653131814),(1330,11806479192865622130736),(1332,999917328803635350),(1333,10551974489564368805902),(1334,837771247731761298),(1335,1153060609203740843),(1336,1445688469694529562),(1337,1139547611231568050),(1338,19647258394216945615552526),(1339,77379554490082916455145625),(1340,1715924790516842528),(1341,1139513522008596634),(1342,981904030141407378),(1343,8191322730618527367321),(1344,127008022683795),(1345,117657543196758),(1346,34760011924706101771681818),(1347,2892097),(1348,2097367),(1349,29319845686869884500394006),(1350,3121473),(1351,8412728729038447386824),(1353,534850549165912247018506551433),(1354,3383643),(1356,2842939),(1357,2580767),(1358,37783211917454912755327005),(1359,138548264124540),(1360,1026944424931451089),(1361,1139536065151565984),(1362,127008023118026),(1363,9445746397716005101728),(1364,1139536065151107225),(1365,1139536065151606984),(1366,139102919434394),(1367,29319845722916825407553568),(1368,1008893737504464992),(1369,3383607),(1371,2629943),(1372,19647073926779507122053142),(1373,1292563883072208918),(1374,140754468774108),(1375,3449175),(1376,2810143),(1377,26599578080260235488083990),(1378,3383639),(1379,3088727),(1381,9150593984536427307062),(1382,2892119),(1383,3416445),(1384,1117015865104793657),(1385,999887088878043275),(1386,999901932352168075),(1387,8191075032088930623635),(1388,8191196629828960985235),(1389,9445872513350522044600),(1390,133606032556210),(1391,103366643826827),(1392,8191340759860443791502),(1393,87420973473856),(1394,100615381467274),(1395,1139547611231699122),(1396,999920078253801619),(1397,1094504467595583658),(1398,2097377),(1399,986406526632845459),(1400,3416411),(1401,27506309415048039130251290),(1402,309521584070535900715809177632),(1403,1094503917571162290),(1404,12765664863547799822362),(1405,999913479774388368),(1406,120960977617035),(1408,1134992872366907451),(1409,8486340029205837258813),(1410,633894217187867454869351899281),(1411,19647110820264355939139598),(1412,8117414157133615882380),(1413,8265123215508995563547),(1414,16309330130),(1415,123709488177302),(1416,1917158),(1417,140754200338616),(1418,842274297670213779),(1419,8265141263449455722638),(1420,234),(1422,15705309280),(1423,1135030266030686301),(1424,129206173802669),(1425,138554371612844),(1426,123159598211216),(1427,11806208971939372072977),(1428,3383667),(1429,8191070527389791625366),(1430,8191322730068637335705),(1431,136351858475181),(1433,9298253517067185127626),(1434,102816753819802),(1435,8191075032088930558091),(1436,2028404384168011861222355525255174),(1437,13872496542762679066649),(1438,102816283836477),(1439,986375739971551296),(1441,13651153631026661179442),(1442,1008926723725811808),(1443,1116976274834137143),(1444,1121529913046163637),(1445,11585073224686030372890),(1446,3121467),(1447,343045835717441516694573079946668944916511),(1448,129207784136843),(1449,1058467972921213070),(1450,129207784038539),(1451,96718529974000387191210001),(1452,65893947393870761792094364),(1453,6957500395825312273116320831569952),(1454,76472970805842434749710536),(1455,8191340775256492564627),(1456,309519768837001462063827255318),(1457,1153060605445185629),(1458,11585073225236054728730),(1460,1693481561116835896),(1461,648579923354984495),(1462,9664208945),(1463,79169199677487),(1464,128657021952147),(1465,1013397337668722827),(1466,1094495120404332698),(1467,127008023068814),(1469,702630265642000443),(1470,1026942225639629000),(1471,1026944424662982860),(1472,77379554490089513994674333),(1473,8043730777923791315082),(1474,136351858401432),(1475,1026942225236975816),(1476,544755278406032920444406988938),(1477,1026944424931451080),(1478,13872496542762007986201),(1479,113643639274792352479641625),(1480,10551947455322220896270),(1481,1089990971155439762),(1482,1058471270986375368),(1483,15436554407),(1484,126456119574678),(1485,8929061902373466046630),(1486,1094477526070542490),(1487,9445746397716005068960),(1488,1153060608667254845),(1489,76473081513328474905436314),(1490,114362766581902),(1491,999907979330437259),(1492,133605831188693),(1493,8966135555399117086874),(1494,1013412731167121555),(1495,5829873742162616893457),(1496,27808651527870649867649038),(1497,1153058410180837545),(1498,999917328870744214),(1499,819734300642762767),(1500,76472970805842434749694106),(1501,8191327264457341853834),(1502,1292586425544015904),(1504,10551929440923711389721),(1505,1094498968359362743),(1506,133056142303399),(1507,828762948898046099),(1508,2842911),(1509,127007620407462),(1510,1099011915513651410),(1511,26296202859679909463449614),(1512,999913480042930315),(1513,11806479192865420607517),(1514,986391685037965471),(1515,29319698144468883111936022),(1516,2028466291749516060052333485178886),(1517,1026944424662892697),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1520,10551803340134145040406),(1521,1157548257859010656),(1522,12013723786),(1523,4464634531228745654297),(1524,5756068777307792465944),(1525,515043509127709532471063355532),(1526,127008023134358),(1527,12765709902292852490266),(1528,9482639867718797721756),(1529,122059750596747),(1530,29319845736440270149648410),(1531,1157512525677510801),(1532,35063091961364546388115530),(1533,19647258443765338347929626),(1534,1099011914909311159),(1535,1058470172145877131),(1536,1950088878576943126),(1538,68916963058805820916039834),(1539,8966135548799832473746),(1540,108862389870731),(1541,1396214294534086678),(1542,16926990841650492131721238),(1543,127008761233590),(1544,1544752266454679566),(1545,26599578134303431016497166),(1546,26599578080272879938953242),(1547,8966176068551893532811),(1548,15436488871),(1549,1062978719843827884),(1550,2097371),(1551,8043465016613079097377),(1552,4908892835657731691631724427624587),(1553,11806208973588706598929),(1554,65289853522526062886723734),(1555,1008859097451601967),(1556,1058470170803519626),(1557,1040453573673566409),(1558,968376734960574611),(1559,7932816107608877383704),(1560,1445724207111176252),(1561,999910181239513227),(1562,1589839395724034140),(1563,999886538786652193),(1564,3514711),(1565,1094503914618118315),(1566,10551929453568162258970),(1567,68009973379530092304326802),(1569,8191268687422998921355),(1570,127008761372838),(1571,11437373169657520209951),(1572,1026941125120966798),(1573,127008090284242),(1574,9445746397715535364256),(1575,10551929453568162258958),(1576,1058469622188777682),(1577,8486506690986064281742),(1578,127008761372854),(1579,1035929081647349928),(1580,9298217483320551882939),(1581,129207784661162),(1582,2515308503280075497729613917339700),(1584,950360688727310483),(1585,9445854489055267061929),(1588,1896081970556502072),(1589,1040455771153162409),(1590,1121523315976364201),(1591,1121529913046130869),(1592,1950089428668399638),(1593,86441553801710807428620317),(1594,133605831123122),(1595,8929260061856581730450),(1596,8634116677871190278348),(1597,8634076145474074149062),(1598,1292583126337929242),(1599,8744765618765524795548),(1601,633901773675225360191439995036),(1602,127008090284179),(1603,348491185511917335013650390637992102559899),(1604,12617969311018800898073),(1605,111829918476942290041921591),(1606,9003105606939157643476),(1607,4503239689706928515274841466798220),(1608,9445746397714998075537),(1609,127008023117899),(1610,140752857792632),(1611,1032515441575152628765896966170),(1612,1589806406348177440),(1613,1094475876803010707),(1614,299607786041963098112555999249),(1615,279794095952418218034696757270),(1616,11437499272096421175334),(1617,1058467972182556811),(1618,9445872510600199233693),(1619,9298217483319410770074),(1620,2271899778577775247328590166507564),(1621,2040033),(1622,2271899778577775247328590166507581),(1623,1135036313882042570),(1624,1292583676697788442),(1625,13651396827605965365330),(1626,8670987637573165375626),(1628,963870386017198219),(1629,101167351873674),(1630,10552235715936553009183),(1631,1089992620221554834),(1632,1026944424931369117),(1633,981834200615673881),(1635,12765709898993713274909),(1636,1794251),(1637,5192861427203010447022950421430432),(1638,3039579),(1639,12550774955),(1640,29319845722916825407553565),(1641,126458401571015),(1642,931039717331005828323848421448),(1643,1139547610761617589),(1644,972895731106177177),(1645,1139536064882999453),(1646,1666456664415027250),(1647,8966117537701804040339),(1648,8191196629828961018006),(1649,1558357077675171922),(1650,837756402579406875),(1651,524335),(1652,73148203422957272563351750),(1653,1558361479949549659),(1654,1089999768255258822),(1655,1121529913046376658),(1656,8929034874177625145458),(1657,8929224051753676882125),(1658,8191268687422998823051),(1659,1094504467595583690),(1660,1139544311555875029),(1661,986391134678106271),(1662,23021416385296395543787167469104285147859488792641),(1663,846779545692659851),(1664,133055739748507),(1665,810742502202261534),(1666,8191291205421135675531),(1668,37783211944482009621430304),(1670,29319845722916825407619104),(1672,77380587624863328548389044),(1673,98967590600768),(1674,8670969634721742938251),(1675,8191196629278802469006),(1677,824256599686324374),(1679,102815008776256),(1680,1117019716348870822),(1681,136351858450599),(1682,8191340768108727459987),(1683,1135043461982617789),(1684,73146911988722182323912850),(1685,8929066404872709161106),(1686,1094503917571063974),(1687,1058449279075721355),(1688,1094503917638443174),(1689,73148203431966121018425546),(1690,995415378779332754),(1691,1135026963334570077),(1692,1008893738108059706),(1693,8929224050653896777929),(1694,73148535482366097423524041),(1695,1094477526137757862),(1696,534854176828936409132123234440),(1697,1013397337601654926),(1698,1026942225773822109),(1699,16980582622),(1700,8191322730618527391891),(1701,1044962122311057576),(1702,8929061901822569136274),(1704,968374535870103690),(1705,9187519004480523149459),(1706,1121521666105204940),(1707,8412683687543608770707),(1708,1121521666105114777),(1710,9335119983616638746824),(1711,11806479192865622130720),(1712,7932924197847889485967),(1713,11806479192865622065184),(1714,9445872505652396908717),(1715,1139547609687875765),(1716,73146948904729977818603690),(1717,9298248963432396005392),(1718,842273746773524627),(1719,9445854495651665469621),(1720,842273747780214938),(1721,8191201148272062488730),(1722,9445872505652396794013),(1724,9445854489054595702953),(1725,65288783422205408773849233),(1726,1139547611231781052),(1727,1135028616763613340),(1728,633901470742785174533190189212),(1729,1026944424327389329),(1730,8191345281055142944907),(1731,8670969634721742692491),(1733,65289410570967669760229521),(1734,1445708812606111776),(1735,87421711761553),(1736,9445854496201421283481),(1737,1094478076094898330),(1738,1121529911972421813),(1739,32040223946946570214768650),(1740,71948258538071699694843562080279339022),(1741,968389379210002462),(1742,999910181239398539),(1743,127558852821207),(1744,1094503917571219657),(1745,10603585566),(1746,80274080784430),(1747,9150625516332097388717),(1748,75263159357832243644145800),(1749,921139219441970303187357958226),(1750,9335174032309725266120),(1751,8043694749126906568850),(1752,129207314808974),(1753,34760011924705551143452694),(1754,136355079921832),(1755,1117015863091470423),(1756,114910240571529),(1757,109412682432649),(1758,129206643695786),(1759,633894217187867485109344632992),(1761,8412728729038447386839),(1762,1008925627905581208),(1763,1053963822531436699),(1764,9298276039463032750258),(1765,1058471271455735950),(1766,851281496925184150),(1767,8191178615430451536019),(1768,702614872478982169),(1769,8191075032089131860107),(1770,17181663391),(1771,8191178615430451511449),(1772,1135036313881641130),(1773,1116991675178483832),(1774,8671005664617937617035),(1775,846818694760842776950768074774),(1776,1013430877135913114),(1777,846779546229465235),(1780,1067456478330634413),(1781,8412728729038313152669),(1782,124806650757288),(1783,8412557571359201657000),(1784,1026919682631073959),(1785,1135040155125457008),(1786,103367400738063698075312153),(1787,120410617757850),(1788,8191345281055143190685),(1790,68915671624569631903293594),(1791,1094478076094898346),(1793,103367622207080622914215958),(1794,9187491977931131117714),(1795,9298262511619103187123),(1797,968375087236792467),(1798,69823878640316744065187990),(1799,1121521114201645228),(1800,1139513522210095258),(1801,73450582312183786861117594),(1802,6752224486891466080280),(1803,8412526040113959207050),(1804,564557786411420262863350186122),(1805,15705358383),(1806,981870484633411611),(1807,86446239585456102966550542),(1808,9445872513350522175672),(1809,8265123215512351883357),(1810,1008905284121591904),(1811,711654509138894875),(1812,6862891406993494630427),(1813,11437373169657520111647),(1814,8191327264458147258506),(1815,11806425149670160719904),(1816,86748692131075967546679328),(1817,11806208974138932191257),(1819,15033172015),(1820,1835104),(1821,134702725259445),(1822,710595718614070529746301829142),(1823,19647110815760756311769105),(1824,123160268374046),(1826,12416589996),(1827,837769598330101899),(1828,7674620241769743368332),(1829,8486213926217247629345),(1830,1099011913835569335),(1831,8744693534779314937998),(1832,86441553675605619815735313),(1833,14905473674646081077292),(1836,14362001455),(1837,6863017558368784269427),(1838,846779546430816403),(1839,102815008792721),(1841,1058467972988493971),(1842,8191075032089131884683),(1843,986404330495336599),(1844,1153045214161797265),(1845,77379665184031766362661009),(1846,633894217187867485655878836369),(1847,8966135553199758000274),(1848,11437274089915626496022),(1849,1026944424662933657),(1850,77379665184065855451496660),(1851,12765583798204147130397),(1852,9445872513350522077372),(1853,633900564159114441001941598365),(1855,9335174031210683621558),(1856,122406174417886809864421391),(1857,950361788171845811),(1858,633901773084934055631653503136),(1859,76171477315281164491440278),(1860,8670996659618042167435),(1861,1058471271926030522),(1862,129206173704365),(1863,633901773859778374817403043997),(1864,9335147005214604058805),(1865,9445854489053589069977),(1866,103916131229862),(1867,2535541388330389455694742132350993),(1869,11806461178467179749408),(1871,9298276025712023183453),(1872,130304678666394),(1876,8762615032928076463675377891672081),(1877,13651113095329869389874),(1878,22655762166280417809474604178551580943200366624785),(1881,76170997447708378330775691),(1882,303562945709921061303527923984414709907472),(1883,2486787651422577324925375899799800601415180304),(1884,14966194266),(1885,68915671624575129729958038),(1887,1825580289944514897476308764278790),(1888,2329486767356351424437063343924869841002446768916767563810),(1891,10551758312384275669018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be0f285ab0b2d 0xb560c9818f06e1 0x4117802900b6 0x1e545b683ae8053) (w 0xb0407683131566 0x64c0c7837302a6 0x8bc0dd81f90c86 0xd4c1a8832b0002)) (q (w 0x4f6000813d0052 0xb54478853d0b2d 0xa40008351027a 0x16ec02f823a827b) (w 0xc4c3c187e90062 0xeba0a9c0ed179e 0x16ec3f6879f11aa 0x54c48d88431596))) (q (q (w 0x15640dd84cb03e2 0x4f4160832b0002 0x16e000805b0052 0xb542cb853d0a8d) (w 0x1fb43cf82b8827b 0xd4c46084f50b76 0xdcc41d818b1a06 0x6ec0c981f1031e)) (q (w 0x22ac31388af0ab2 0xa409e82f900b6 0x381a014c001045e 0x36644ab405b8986) (w 0x1fb475a866300be 0x9a401886e90b76 0x474193824f1bde 0x325436f86dd09da)))) (q (q (q (w 0x1c2c0dd86bf069e 0xa402d82d90ab2 0x63c0c9837303e2 0x13d43b9405b8002) (w 0x13d4756885c82a7 0x6ec3b98eb68317 0x7c40148001045e 0x13d40c5895c8477)) (q (w 0x8bc01481f10476 0x27520c5c1bb0002 0x6ec0c5885f02a6 0x7c40008029045e) (w 0x62e488803082a7 0x8ee1668ddb04d2 0x18442dd8d6b146d 0x15640dd823b09ea))) (q (q (w 0x63c0c9837303e2 0x54c1a5832b0002 0x8ee014805b05b6 0x185215cc66312ad) (w 0xb3411d8d1304d2 0x40c7819306e6 0xa402d81530696 0xa4012811480b7)) (q (w 0x96000822f03f2 0x6ec012862f13a5 0xa41a782db0ab2 0x2d3a012c00100b6) (w 0xa40dd811599fa 0x4117805b03f2 0x9145e94153804a 0x25744ea88a10716))))) (q (q (q (q (w 0x54c195811b0482 0x8bc02d85590376 0x452012c0250002 0x165c0fc853d0612) (w 0x6ec01282d5027a 0x960148001045e 0x94000822f1151 0xfe429340019c72)) (q (w 0x9636f86dd097a 0x3ae2014c55f0fa1 0x456018805b8cbe 0x21a209ec65f10f1) (w 0x218a0a9cb47118a 0x64e265886d01c2 0xeba09ec13d0061 0x1470b422f853a))) (q (q (w 0x359c73c82e28477 0x63e1cd815d031e 0x916667847f114d 0x29bc13486a71389) (w 0xd4436f42f98e16 0xcbe38583098d66 0x1d0c49585551179 0x11642de87ed0f3e)) (q (w 0x494453828b0122 0xd45d985590656 0x39e456d8d7d00d2 0xb8c0fc81770d4e) (w 0xdac05c818f12ea 0x16a40dd870b0272 0x419782c10b62 0x49619782448123)))) (q (q (q (w 0x9c40d0864b00a9 0xb8c1428003018a 0x1563858e790e0e 0xe6c4ba812506e5) (w 0x91627681258e16 0xb8c17e80b50265 0xd4c5d98adb0d62 0xbf6197870b003a)) (q (w 0xdcc1fccccf114d 0x149e385897509e3 0x91229ec70b0db5 0x1552122c70b031e) (w 0x22bc48d8adb0656 0x4e405c809105c6 0xbf445383990a4e 0x6ec385824503f2))) (q (q (w 0xcbc16085b10062 0x916276853d0002 0x1a9c71085ff190d 0x22cc2b08a85117e) (w 0xf244148c1510fe 0x35642348c5308a2 0x149428e812900d2 0x5dc4ba81f916b2)) (q (w 0xdac05c818f0122 0x6ec385813906da 0x24600085b10b52 0x1520c7c6a71919) (w 0x336c6b3436d99b6 0x4941b6c52506da 0xe6c0f8897506e6 0xbf445341258e16)))))) (q (q (q (q (q (w 0x31fc6be42fd865e 0x31fc66b45279cf2 0x333c17e456b9ace 0x49a2cbc70b12ea) (w 0x1c1c2ac81278cbe 0xc6ac82710c96 0xb04018870b05c6 0x4a42938ccf0ad6)) (q (w 0x25d41b985970a3a 0x42d481bb0e16 0xbf629e82fc8ad7 0x3564308c64b0ffd) (w 0x3884646861d0bbe 0x14742d485ad0d4e 0x272a313c70b1626 0x15842e4462f855e))) (q (q (w 0x2c4c4538627024e 0xe541b482fd0252 0x7e408a856b0732 0x40dd870b024a) (w 0xc412280910582 0x187c1fc41258b62 0x1e7c593832b0dc6 0x156466d85bb0fda)) (q (w 0xc4385832f00aa 0x20ec1b6839b06e6 0x6ec1cd81f106e6 0x18aa02ac5b1116e) (w 0x14cc07380ef0286 0x11ec3e8866317ea 0x3564293841b117e 0x1c2c1b985970a3a)))) (q (q (q (w 0x22dc45288ab0062 0x15842dd87e3152a 0x22f2093c8b310fe 0xddc1b6caaf055e) (w 0x7e443f8561024e 0x24409288b300aa 0x16c401885a90376 0x39e202ac2450002)) (q (w 0x10142dd895b0ab2 0x1d644f58abf0fc6 0x7c4423805f189e 0x24607681bb0736) (w 0x49663985611779 0x246c4a680911116 0x154048c1bb115e 0xc42d4870b048a))) (q (q (w 0xc471b80010b62 0xd4c385862c80ab 0x9c411d864b1ab2 0x1c1c38282850d62) (w 0xdbc56f89751ace 0x49e385839b05aa 0x91600e83530265 0x2b41228ccf0475)) (q (w 0xdbc56f81770166 0xcbc2d885a906e2 0x91627680ad8a7a 0x1a9c5738bb31bd9) (w 0x140bb42d58e16 0x1c2c21483f9800e 0x14f419785b10b52 0x2e5431b44298732))))) (q (q (q (q (w 0x43406a81328ad7 0x187c2b582710006 0x1b8c35886fb0bc2 0x741a98bb3058e) (w 0xb5421483750476 0x16b438582450732 0x13b429e832f0b62 0x24843cd892c848b)) (q (w 0x1d7c61e88c9123a 0x17842dd85f50fda 0x192c383856b0ab2 0x16a466782710c4a) (w 0x1012163c70b12ea 0x26740768c3d1582 0x149c16389831246 0x2b4292851d1ab2))) (q (q (w 0x4e4385897506de 0x368c2d4837115be 0x8ea056c0310b62 0x14f4214837508fe) (w 0x2aba163c3950732 0x15841b642d5855e 0x2b21b6c8b310fe 0x49c0fc8245058e)) (q (w 0x40dd85b100aa 0x101431783ac858f 0x1d644f58abf0f2a 0xb52214c0ed187a) (w 0x189c214892b0f4a 0x16a41ba813907f2 0xe541cc83770b62 0x24aa16ac70b1626)))) (q (q (q (w 0x1fb4157875f189e 0x156402c85bb155e 0x192c203842d18a6 0x18746ac85df08d2) (w 0x2c4c2928ae71c42 0x10a446345278e16 0x17242b08141155e 0x45416a823b0a4e)) (q (w 0xe541cc83770062 0x2441b6870b1626 0xc42d481bb0e16 0x24609483770b62) (w 0x248c4498e3118e5 0x24445a894f1306 0x16a40568377058e 0x16c40fc82450062))) (q (q (w 0x6ec0008055024e 0x1c2c6b28b1880ab 0x16f4231898c8123 0x21340dd80910ab2) (w 0x2b61738dee8123 0xab43b687ed0122 0x6ec4a6884d0276 0x1b8c58980310b52)) (q (w 0x11ec03b40918e16 0x197c42c89cb00be 0xb0401881bb0562 0x1c2c36f869505b6) (w 0x7c4048803119ce 0x13b46d18077869e 0xc471b85b10062 0x35d2048c0550002))))))) (q (q (q (q (q (q (w 0x1fb42dd8b190ab2 0xb1e02f8858824f 0x339c0dd865f0eda 0x6ec38582b1024e) (w 0x38344ec42d58062 0x2c4c03b811d05aa 0x38dc0f8834f0e16 0x15400080910062)) (q (w 0x1de2d880311b46 0x1dc1b78adf0411 0xd3c58a80010736 0x2d6431d407780aa) (w 0x16c42d482690c9a 0x15aa16acb190123 0xb54056436d9aba 0xd3c27686e31626))) (q (q (w 0xe6405644298e16 0x13b43718b130852 0xdb2056c70b069e 0x35e430f8b190bc2) (w 0x1ac437182db1626 0x10a6385834f0dbe 0x37bc16ac39905a9 0x1c2c1a78b130852)) (q (w 0x15ac3258d588853 0x2c4c70685e11632 0x147429282db0e16 0x47416a834f0852) (w 0x15403b80010852 0x2b7c1cc800480ef 0xcbc371824f040e 0x1dc1918321023a)))) (q (q (q (w 0x1541a78b13162a 0x396202ac0010e16 0x10a601880778b5a 0x7c4448405580aa) (w 0x2f3c189813b0306 0x253427a833501da 0x6ec459898f1242 0x118e19a89cc8307)) (q (w 0x2164156805f160e 0x209c293c0ed0cbe 0x18b601881bb0b2f 0x11e422e846100c9) (w 0x13542df822b045a 0x2afc3f1831709a6 0x313c3ac89eb0e52 0x246c27a805f01da))) (q (q (w 0x25444a4895d108e 0xb0401881bb0c5a 0x1b1c5b185ba80cb 0x1e7450387e90c5b) (w 0xcd45ab862f8f32 0x22ac460883b09ea 0x7c41cd8065115e 0x60c00081bb0e16)) (q (w 0x16c401880550582 0xcd445040658b52 0x1cb43ca8c73075e 0xa8c18b87831566) (w 0x2f3a321c0ed053a 0xb0432f864308c6 0xcf41c382128c87 0x209a19ec3ad0682))))) (q (q (q (q (w 0x13d409246438c86 0x2574445891b0c9f 0x1d0c45e46438c86 0x15842dd87ed0f3e) (w 0x230443f84f5066a 0x19432188af1156 0xc42d481bb0306 0x19616080550b62)) (q (w 0x1e7c3b6832b164d 0xed400b4183855a 0x1fdc3fc876f0eca 0x1a543618cd50bce) (w 0x15742ad84610e0a 0x20942dd8a1d0ab2 0x17c0c187d50fda 0x1c2c32f866510b2))) (q (q (w 0x45402e864389ea 0x339c6d1839b0062 0x19ae01881bb03e2 0x1e6a336c4150c75) (w 0x272c47589670ac2 0x19d64e684f5113a 0xb6c32f86650cc6 0x19ac01881bb022a)) (q (w 0x16c402a800100ca 0x19ae32f87ea80cb 0xe6c1b88adf02ba 0x158405346778062) (w 0x197c45e889d1256 0xc402d85b10062 0x1eb41c38726814f 0x116c1d68331065a)))) (q (q (q (w 0x29a22dc2af0e86 0x402a81bb0cee 0xd1c75d467780ca 0xe646f446838696) (w 0x19b6135866c8d0f 0x368a048c3990121 0x339c02e86438c86 0xc40dd81f10736)) (q (w 0x2ec31886928d13 0xdc41b78adf02ee 0x346a318c5b10b52 0x69c71d8ded01ae) (w 0x11dc3af86910d26 0x5042dd8bf50fda 0x19e234ec89b0ac2 0x1a7431889d90df6))) (q (q (w 0x19943318da30cea 0x1a1c01885b10cbe 0x19e634183228c63 0x18c22b7c5610add) (w 0x3d43f7463189ea 0x26c2341c8970cf2 0x11dc23d8679161a 0x5042b78bf501ae)) (q (w 0x19b404886830ac2 0x156450d466d9632 0x1c2c38187070d2a 0x368c27a866c8d07) (w 0x16c40dd87b30c62 0x19dc08a86890062 0x402a85b100ca 0x38ac14d83ae8003)))))) (q (q (q (q (q (w 0x1d644f587290f2a 0x213c0f8889318e6 0x248c56880ed1c7e 0x38da02ac94f0376) (w 0x302000c0310002 0x16f40a584fd0a02 0x27ac3f481a90b76 0x1e543ce80e901c6)) (q (w 0x19602f8b571c7e 0x1a544be85dd17f9 0x1bbc00c88328183 0x472c40198182) (w 0x35a2000c5ad0062 0x25a2060c221050a 0x15645d040e38732 0x1410383208c63))) (q (q (w 0xb6c0718d108cdb 0x1c2c4ba8371114e 0xf142ca8abc81c7 0x38a2cac70b0786) (w 0xcda33bc21b0732 0x2e444e786898716 0x22741c589ce8d3b 0x22740a0898c8d3f)) (q (w 0x19619a80648d8b 0xdd236ec2690475 0x217a373c23b07f2 0x21244288845056e) (w 0x197c02f813b0542 0x3b400a413b8cc6 0x21344c886e986fe 0x3a5a37dc9371242)))) (q (q (q (w 0x24ac4e7814d084e 0x197c37d894110b2 0x12a61bd84a88df7 0x1afc37d471d901a) (w 0x24e237dc0310b52 0x2684491884f0dd2 0x401881bb0df6 0x216c3c48b4a8dd3)) (q (w 0x27e40a68e7f0eae 0x3b4422885510ae 0x19945db805f0542 0x39fc58c46fb8cc6) (w 0xb0c254473593b2 0x23ac4d583ad075e 0x12a615889cb1256 0xb0c18b829f06cd))) (q (q (w 0x1cd4254429f81da 0x1d5c4f5880d0f2a 0x16c37d8941149a 0xc432f86650cc6) (w 0x6ec50b86e50d7e 0xd9e0008a170dd2 0xd9c254c5b11b45 0xa5c1d643678062)) (q (w 0x27ac3c4879506ca 0xa8415b46e98eae 0x6a4492891d1262 0x2c040a686e9187a) (w 0x197c33181151282 0x285c0188e370062 0x226c73f8942856f 0x1ca41be8b03053e))))) (q (q (q (q (w 0x1d5c3ac86e90f12 0x53433186651476 0x197c4a0805b1256 0x368c50b82b70062) (w 0x6ec2d8836703e2 0x322a14fc0010062 0x38fa15bcb650f16 0x32744224367866a)) (q (w 0x1bee48c88ad128a 0xd9e4c783671099 0x149e2d885271b45 0x15742ad846113c5) (w 0x28741bc837b0682 0x1f8c1d68b270b76 0xab472889eb0f2a 0x22ac421892f1596))) (q (q (w 0x2494464891d1242 0x149e2d885a90a4e 0x149c45a80551305 0x6ec2d485b10df6) (w 0x450b829f0062 0x28ec1be8e3c80ab 0x24e444989831616 0xc407680a715a2)) (q (w 0x1ba476340a78b52 0x534487837d0a4f 0x246456588871242 0x285c01880a71246) (w 0xcd468640a78b52 0xdf42b086fb89ea 0x22d445588ad1166 0x16a4053887f1182)))) (q (q (q (w 0x1540f881eb142e 0x288400081bb053e 0x29e32f894080ab 0x1cde000829f8062) (w 0x16c0a686e91499 0x4ec32f89cf06fe 0x272a09dc0310376 0x1dc4152835d1d56)) (q (w 0x8a43ab875b101a 0x1a545cd8a4d1496 0x1b7c56d832f00b6 0xd7632f834f0e16) (w 0x16ec45385590741 0x1d7c1bb87e3024e 0x29445268a4b13d6 0x1c2c589830d00b6))) (q (q (w 0xc9c19186650cbe 0x17c1ae84ed023a 0x197c09d8859055a 0x4761a780310376) (w 0x49e3858b131d1d 0x450b811d03f1 0x60d2873700aa 0x292a08ec6e90351)) (q (w 0x16c0a68a3f0a4e 0x7c409dc0310cbe 0x1541a781bb0002 0x38e401884a90e6e) (w 0xd042ad89e28003 0x118422e8b270b76 0x27ac1f387950fc6 0x259c27a805f149a)))))))) (q (q (q (q (q (q (q (w 0x273442c88eb1356 0x197c525837b06f2 0x394442c435d8062 0xcac1d7879513d6) (w 0x2db4018865f06ba 0x1cdc02a81bb00b6 0x1560188a170002 0x273444e84f5121d)) (q (w 0xe86150836486bb 0xd7402d45278f0e 0x1ba21aec0310cbe 0x387c02d814d147e) (w 0x1540f8835d053a 0x16a439b81bb0cbe 0x60188a170002 0x293414e82a11211))) (q (q (w 0x1561bf814d0dd2 0x2fea000c0011c71 0x1b0a1aec29d0542 0xc22f3c5eb0bce) (w 0x288400084a98952 0x17ae1be86e88003 0x2cf2000c5ad0001 0x1e5418b83ad0582)) (q (w 0x1b0e3ac89eb0e52 0xb1e018865f058d 0x14d22fbc55f0bed 0x272c23d84050b6a) (w 0xf9c2fb89cf1cfe 0x23ac4d5896701da 0x197c4bd89d91632 0x1d6455f875715e2)))) (q (q (q (w 0xc4593832b055a 0x6a44f58795056a 0x109c4e745b5839e 0x27ac3f186bf0b76) (w 0x24aa213c1cf0352 0x197c59382ef0b6a 0x6a44f587950062 0xc432f8859039e)) (q (w 0xeb22dac2c7022a 0x27ac3ca85b516d6 0xc432f81cf0352 0x118400d45b5858e) (w 0x84413c83e700ea 0x17dc3c887330722 0x8ac241890b0e2e 0x1b0c55f873b0402))) (q (q (w 0x3b462787590eb6 0x51c0a5813906b6 0xbbc19582b5055a 0x197c4bd81cf164e) (w 0x313c4bd401b8062 0x43c00d879513d6 0x6e018865f039e 0x6c53a80ed12f5)) (q (w 0xc4156865f039e 0xb1c2da882910b2 0x454018865f0302 0x2c6469787ea8037) (w 0xb6c1c74075962a 0x383419189bb0f8e 0xddc1cb8a7501ae 0x17c03a8b15039e))))) (q (q (q (q (w 0xd3c5898859055a 0x197c33286630036 0x248200dc0310e16 0x24841b3896f01da) (w 0x73c2cb4201839e 0x16ea108c65f12f6 0x60c3f6855f1d52 0x273c0e7803100be)) (q (w 0x9e6018865f022a 0xe6c02d86431399 0x197c2d481a504f2 0x197c4bd81cf0062) (w 0x2164018801b0422 0x166200dc0310cbe 0x273c41484270272 0xaca108c1cf1a6e))) (q (q (w 0x3b444389310282 0x73c108832b1c7e 0x3502108c65f00be 0x1b8c36f86b1071a) (w 0x9e6385847f065e 0x13b441481251139 0x221c4f58b908567 0x38fc59380ed0f2a)) (q (w 0x9e2163c05f039e 0x844163832b0566 0x73c000865f022a 0x84600d80310b52) (w 0x13bc3ca845b10b1 0x4944f58a8b09e6 0x3b408f81410ac2 0x20f442888431072)))) (q (q (q (w 0xc4108884d1092 0x10a42d4801b039e 0x221c2b081208423 0xace39383828243) (w 0x22841c383e7024a 0x544b589b311e6 0x47c19a8331065a 0xab40e782c701da)) (q (w 0x1584032411f80be 0x25cc46b897f111e 0x1960e7811f12c2 0x212c42e864f1071) (w 0x844100812100ca 0x6c0e780310b52 0xe2c4468ca880cb 0x1bac37785e904f6))) (q (q (w 0x117436f89cf0d2a 0x16f427684f309de 0x47e3858d370b76 0x9e427687c30b75) (w 0xc432f8663023e 0x16a408a834f039e 0x17c0c188330fda 0x260208fc1cf0062)) (q (w 0x16ec34484ed04f2 0x25bc44785611722 0x1fb42d4834f023e 0x73c018805f0306) (w 0x271c2ee8bc2823f 0x11ec27a89d1137e 0x158429a85bb08ee 0x199433185c90282)))))) (q (q (q (q (q (w 0x17c0c187ed0fbe 0x48608a8031039e 0x1e543d5833d164d 0x27ac28084fd08ba) (w 0x15845c885bb0b7a 0x235c4b7897f111e 0x47c090896112e6 0xab402f81830fda)) (q (w 0x47e2d481cf0062 0xc408f865f10b1 0x1c5c121871e823f 0x6c08f80648243) (w 0x1ea4400401b8002 0x1bac212864908ca 0x1d5c19b8acf0712 0x1bbc2128cac80cb))) (q (q (w 0xe14039411f8dd6 0x10741d683171b66 0x1eb43cf87850796 0x47c39288330f6e) (w 0xecc1da86d28307 0x80c60042018762 0x80408f81831066 0x3b461e81471356)) (q (w 0x273c34a80651256 0x13b42de870b0dbe 0x73c2dd84ef09e6 0x2acc715892a8307) (w 0x84619583af0f2a 0x197c03881cf0306 0x18403186630cca 0x60e01882a3053a)))) (q (q (q (w 0x80410185e9095d 0xe2407683170dd6 0x1b7c4e7892b0d2a 0xbbc19581cf0e16) (w 0xed423d80728403 0x1c040768c3d062e 0x804121c4ed1052 0x2b3c1d683af05de)) (q (w 0x1e7c3af8785158a 0x60c3f687e30fca 0x184031865f039e 0x60e01882a3053a) (w 0x14dc101841d17b1 0x1ca409c83170a6a 0x1d5c3ac86c315e2 0x9e627883708403))) (q (q (w 0x8041b786dd134d 0x4e40ae8c3d05c6 0x2b6c49580ed04f2 0x18c331865f039e) (w 0xc4151829d00c2 0x844385839b12ea 0x13b4279847f065e 0x197c0e785bb0b7a)) (q (w 0x84601882a3053a 0xcbc13c8cbd1255 0x1c2c4ba865f08fe 0xeb41d782ef0486) (w 0x1e7c3af8785158a 0xe6c10887ed0fc6 0x18c1ad81cf0306 0xc4151829d00c2))))) (q (q (q (q (w 0xdbc343823a8307 0x84406088a68423 0x3572060c70b12ea 0x30423f8b190a4a) (w 0x39e438387050d62 0x273c1cd89751ace 0x30638585590abe 0x313c4f5806509bd)) (q (w 0x1c2c36f892b0d2a 0x1ca47154065839e 0x313c58387590536 0xb1e0e780ed0487) (w 0xbbe32f832b1256 0x11ec1b782f919e1 0x4e40ae853505c6 0xe6c1978adb04f2))) (q (q (w 0x16ec2798065139e 0x1d5c4f587e315e2 0x11fc177892b189e 0x3040c182990a7a) (w 0x1c2c32f866300b6 0x30603881cf0062 0x39620c1cab71c55 0x802060c0310182)) (q (w 0x31cc0928a8b09e6 0x227436289ab0ac2 0xa8c08a80ed039e 0x18c2d4865f053a) (w 0x912100c03100c2 0x20a2122c4ed05fa 0x13cc03242018402 0x34dc4e782990b76)))) (q (q (q (w 0x197c2d48071039e 0x912032c0310cc6 0x19444e812505aa 0xc432f82c70656) (w 0x73c62789eb0fc6 0x6c0608201022a 0x1960188e591052 0x3060e78183075d)) (q (w 0x197c14e82a308c6 0x2a416341838062 0xc441380310306 0xa6c3c0406580ca) (w 0x60e0d58b070eb2 0x19601880651cb1 0x8060b08b150fd5 0x10540234245869e))) (q (q (w 0x1fac024827984d6 0x2c5412282999632 0x916018865f069e 0x914171c0690fd5) (w 0xd3c58a80310cbe 0xb6c1068e6e848b 0x147c07281a685df 0x1b1434f89cf066e)) (q (w 0x18c69b865f039e 0x1c62d4807100c2 0x1c40e7869d1139 0x197c1a785a91a6e) (w 0x116406b8a8a80e3 0x2c640488e491c1a 0x5dc01a82f993b2 0x2c4c2d481a50002))))))) (q (q (q (q (q (q (w 0xc432f82e30e16 0xdd217ec34f162a 0x35c135856f015a 0x2c640488e0d0fd6) (w 0xd3c5898b1513b2 0xc432f889d0e16 0x22740a0856105fa 0x197c72c811500e2)) (q (w 0x19412281cf0062 0x99c1b940718036 0xbba056c3990123 0x15b2122c16102ba) (w 0x37246f6834b162a 0x9141b88393072e 0x13d43cd42fd85b6 0x1fc43f0879303fe))) (q (q (w 0x7fc2af8a9e83ff 0x5840ae805b066f 0x9e219ec6630cca 0x262c46e804900d2) (w 0xa6213ccb150b52 0x9e414cc33700d2 0x1b746fe4279962a 0xa646b889871316)) (q (w 0x9e62d482790696 0x12641cb83c51c31 0x3d405f837106ea 0x9e400182d9018a) (w 0x198c332865f067a 0x197c4bd85a905fa 0x37bc35c8b1884f3 0xd2c1a386830422)))) (q (q (q (w 0x197c12282010656 0x13d4385839b12ea 0x38c1a580748403 0x1dc4e682011ae2) (w 0x16a432f82790736 0x273203ac1cf0062 0x152458c40e38556 0x2732100c0410086)) (q (w 0x80418d82118482 0xc432f80e3068e 0x842100c1a5039e 0x38c100817701ea) (w 0x197c2d481cf034a 0xe2c00c40e38062 0x223c4c0897712f2 0x34dc071896f12fe))) (q (q (w 0x1c403a85a9039e 0x198c332801b00ca 0xe5456f40198062 0xbe2071c3f91bde) (w 0x197c09c81cf1482 0x5dc01a80690062 0x38a100c1a50b52 0x5dc100834b05aa)) (q (w 0x19e2071c5a9034a 0x38c16c80f505aa 0x1d42d480190b2a 0x400d806500e2) (w 0xeac3a1869e8033 0x806331880281c7 0x84675082690c71 0x2c543f882ab1505))))) (q (q (q (q (w 0x1c403a81cf034a 0x2c62122c0650036 0x271a13cc2211d66 0xdd214cc9790556) (w 0xa641358eb3059a 0x1d40e781a5048a 0x6400d806500e2 0x376a122c0310cc6)) (q (w 0x842120c7670482 0x90413c8201041a 0xd1c47882d90636 0xc40d282450696) (w 0x1940388075039e 0x2372108c0190036 0x2c541778e2303fe 0x177c118823a83ff))) (q (q (w 0x39bc60b83751c22 0x2b605682db1a7e 0x7fc056867500b5 0x197c332866300ee) (w 0x1de58a85a90b2a 0x2b60028def1c21 0x1d40e780770061 0x19dc45386e680ef)) (q (w 0x165403b834b068e 0x1c403a80190422 0x19400d81a50b52 0x6e003891e8033) (w 0x2c62032c2ff114d 0x5fa038c9d90bba 0x1544e74075800a 0x1c03a40779282)))) (q (q (q (w 0x73c03b805a80eb 0x6403bc0310cbe 0x7c35a86de83ff 0x8463858da91ab2) (w 0x1d5c374871d0aa9 0x23ac4e58a3b0586 0x73c39a892b1356 0x199432f86e50d7e)) (q (w 0x250402d814d0cc6 0x64018865f142e 0x1644382424183fe 0xd44359839d0422) (w 0x14c0cd42118e16 0x14c6ac8136848b 0x314003819b003a 0xa6605c8a4884f3))) (q (q (w 0x3a4c30f88a718ad 0xaae385834f1626 0xb562be80d10335 0xff462b831f0269) (w 0x1b7c35883c71d26 0xd3c5898d590dc6 0x194438342ef8e16 0xbe61cf870b0b22)) (q (w 0xbe409382ef1735 0xd3c110821b073e 0x1b7c1558dac824f 0x2c4c6ac832f0dc6) (w 0x2e6a155c70b069e 0x1c2c3718adb049e 0x314c06b845e85df 0x2e6c17282310646)))))) (q (q (q (q (q (w 0x1d417784ed0c4e 0x36bc09c870b1626 0xa640bf803b0082 0x1d60d285a9069e) (w 0x1c2c067839d0345 0x2e6c00282068347 0x1c2c5898adb05de 0xbbe453866c8533)) (q (w 0xc9c172824f1c41 0x13c0cd81170646 0x2c4c14c82ef042a 0xa662c8870b069e) (w 0x1c193824d0259 0x1d414c80c501ea 0xaac1de85910346 0xd3c58981cf024e))) (q (q (w 0x9e414c41a38e16 0xaac1de859100ea 0x1c2c1a78b130422 0x7fc0e781a3024e) (w 0x612080190002 0x73c018813b014d 0x17ac0d44075869e 0x403a8240824f)) (q (w 0x8bc16340018032 0x28ec4f587950152 0x197c02d892b039e 0x1d60188a17014e) (w 0x278a054c1cf0239 0x129c1ec83410aba 0x134c26a83af0b76 0x1e543f1837b06f2)))) (q (q (q (w 0x1d644f586e9157e 0x13d40e789f917ba 0x259c47589ab029a 0x18bc1d7411d8cbe) (w 0x27c4152413b8e16 0x1c5c7408263149e 0xc9c38f82130452 0xde409d832b0682)) (q (w 0x4ee0e7837706f6 0xeb405485270f29 0x39409d41a3839e 0x259c08e80d701d6) (w 0x13d432f89ab11d6 0xc402d814d0346 0x197c03b89410f66 0x285c00080750062))) (q (q (w 0x13d431640758032 0xe9c50387e300ba 0x2a43ac89eb06ee 0xa7402d814d149e) (w 0x197c03b894100ea 0x285c0e780310e16 0x62d680190002 0x38e200cc34b1af5)) (q (w 0x12404740018002 0x16a42d888b280eb 0x16c400088a880ef 0x76c0f188388003) (w 0xcd427a86c88153 0x4764ed819a81d7 0x4ee00280070fdd 0x68e28e80d10261))))) (q (q (q (q (w 0x7fe00280070fd5 0x846161847b0d09 0x23ac4d5896713c5 0xe8c146819a8483) (w 0x1a34741868e84f3 0x53c0a887228533 0x5463328954829f 0x222a000c0011441)) (q (w 0x9943e942a58386 0xb1e0b088d28557 0xbbe45380071cdd 0x7360e181cd1071) (w 0x97217cc8a71cdd 0x2ebc41d41198232 0x6fc44941cd839a 0x4960e1812484bb))) (q (q (w 0x21e417ec1e112b1 0x73c0e4886a85ff 0x73c0f08862865f 0x1c6f682f8866f) (w 0x18747108b9a85f3 0x7fa19ec70b0462 0xd240c241ff935a 0x6e429801a830b)) (q (w 0x33da1b3c6951d55 0x22721b7c8e9050a 0x34a0eac87903aa 0xe0e0cc819f098a) (w 0x2b9a1c7c4111851 0x1b342744391914e 0x21340a68844873b 0xe7e0d581a700be)))) (q (q (q (w 0x153a1d8c1030419 0x26941ce43b382c6 0x10546ce439d87a6 0x34f47338aa4876b) (w 0x1b343e08db51896 0x17d41e989a51b3e 0x17d41ce43e79a42 0xfe62f78606873b)) (q (w 0x18fa212c3d309d1 0xfb4296442784d6 0x1882214c4e509d6 0x3d45e3445b8d4e) (w 0x119611a8b9a88bf 0x11fe5f089f91121 0x4ea241c2090c7d 0x12ec099413b912e))) (q (q (w 0x12be20a8cba894f 0x137e43c84f712f5 0x2b4a278c57512f1 0x5b40da44fd82ae) (w 0x33d228ec0670a03 0x4140db451f80ce 0x5a42db45259ac2 0x14b62188dc68a4f)) (q (w 0x3882148c2910881 0x3ec61744418e1e 0x152607c8e148a7b 0x2b6a2b6c70f1cf1) (w 0xc340c945758e1e 0x15f62d48b528327 0x12922cac5a514ed 0x79c73244a58e26))))))))) (q (q (q (q (q (q (q (q (w 0x14762d5851c8b2f 0x384a2ccc0b51bc5 0x16bc29245b5859a 0x17261808dcc8a4b) (w 0x39aa2fbc5e90ec5 0x1c4c73d461f83e2 0x189e0f88b048c43 0x38fa00ac1cb0029)) (q (w 0xd3419e462d8396 0x161e2d18586867b 0xdca1cec5ad0739 0x16b41f345438a86) (w 0x14ae2f3852a87cf 0x116a19ec21d0679 0x1c4c2c3445b8e1e 0x15be0e1856e8b0f))) (q (q (w 0x8ea317c1db107d 0x5144934643850a 0x19b62cb88e08c9f 0x218a33ac1c51071) (w 0x6f433a467797d2 0xb6410546758cee 0x24d427a89388cf3 0x213c12e88b48d07)) (q (w 0x93c1f341cd839a 0x9766cf8c45073a 0xd8a1cec4910a99 0x20ea1f3c381027e) (w 0x19d433b887f03a2 0x19de12f83608ceb 0x1d9c6ed84f51c49 0x25ec27a899a8d0f)))) (q (q (q (w 0xb647054689939a 0x1ace16e8e0a8d3b 0x1ad63ac85f918d1 0xe0a35cc2091bb1) (w 0x1b0e10b804d02c6 0xcde1978337115d 0x16da0efc1df108d 0x40c5cc46d383ce)) (q (w 0x19743e346dd85b2 0x7ac56c46e78fd6 0x1cce5a88ca68e3b 0x1cd62af8a790319) (w 0x1cde19480bd1a99 0x2b239cc163088d 0x1f4239dc3730732 0x1ac0dc474d8ac2))) (q (q (w 0x1cec13380ac8e9f 0x222c0ae82c6815b 0x70e68f88af0386 0xb1e1e68aad078d) (w 0xdcc1b882d90411 0x5ac0b0887e86e3 0x59c0ac87ee8e77 0x1d860348ca28eb7)) (q (w 0x4b23b1c1df10d5 0x22ba096c0c503e2 0x139450b42a5854a 0x21823b2c4ed09ea) (w 0xdd23b3c15701f2 0x281c338476d85b2 0x19c63f687e70f3e 0x16fc339866f1411))))) (q (q (q (q (w 0x73c43f46718ce2 0x1542152c2a503b6 0x73c45c46738b06 0xe6c1b8477192aa) (w 0x1dde0e787ba8ee7 0x1de615281c302ba 0x23a3bbc77711a5 0x7946eb477d803e)) (q (w 0x1e2e0368a608f03 0x24f23c8c04517a1 0x198c43b47938cca 0x1e9e1bf87348f4b) (w 0x1f1a3d4cc7d1499 0x2f463047af8cca 0xd961be83648f6f 0x1f06021803b0e31))) (q (q (w 0x1f0e05c80bb0d25 0x1f160f181e1106d 0x70c0b581db0eb5 0x1d6e03581b68387) (w 0x1de615281610ef1 0x211a3e9c1db0fdd 0x2a6054888b03b2 0x1e341d58a2706c5)) (q (w 0x29c461147db8f3a 0x27723f8c2650fc3 0x5cc61047f382da 0x355c40247f78006) (w 0x5b43b547f9961e 0xf042198d328ed7 0xca407c83588867 0x854103820b1976)))) (q (q (q (w 0x2fcc2a947ff8432 0xfe436648058826 0x1b360368ca287f3 0x32145dd820d1889) (w 0x12140bd480f87a6 0x206620987f69023 0x22c240dc40716fd 0x10c463c41938326)) (q (w 0x75c41b4831954a 0x74c0ee8838907b 0x20f641e8860907f 0x210642c81dd10f1) (w 0x348235cc2170d71 0x210e1068207042a 0x15a35cc20d0d71 0x23c04a88498512))) (q (q (w 0x21460ee80089097 0x1faa429c1ed0ba1 0x1faa42dc16702d6 0x5ac5b9485d80da) (w 0x21a6148863a90cf 0x4bc09a830301a9 0xede1db87f481ab 0x7fa27cc4f91315)) (q (w 0x20fc41e47f58cb6 0x21dc32d8878907b 0x72c0e088389103 0x2f240a685349073) (w 0x73c4ab488793f2 0x223e45d888d9332 0x225645981c11121 0x222c43581bd115d)))))) (q (q (q (q (q (w 0x227e0e38860837b 0x27ba452cc1f1299 0x213a458ce3301ba 0x1f163e2887103ba) (w 0x175244fc1c1113d 0x22d245bc47303ee 0xa944a788930382 0x22fe55d81a6854b)) (q (w 0x231606280f7025d 0x1d8e3e28763129d 0x231e32f86631385 0xeba464ca3f12b1) (w 0x219c41b48cf82a6 0x21960e981d710ca 0x1fbc39d8b73107d 0x20fe0d2886510c2))) (q (q (w 0x218643181d310fd 0x218241fcc2d107d 0x257a0dec1bd113e 0x24fa430c8a30382) (w 0x574104486594ae 0x219e6ff8d930082 0x56444fc5af1659 0x5840ae820c9147)) (q (w 0xf0c1e2859291a3 0x12dc2618e4c8787 0x11cc0f785d491ab 0x21fc0eb883a88e7) (w 0x22740ed899a91af 0xe466f6839091bb 0x23e66c980411bfd 0x1e3a46bc83911ad)))) (q (q (q (w 0x22aa3c7c363169a 0xbba0c9c86d0326 0x135a177cc8d0d56 0x2a64398486d9582) (w 0x69c4fc8e288e63 0x1a46aa880e91f7 0x2ddc55285ad08d2 0x203e2d6880e91ff)) (q (w 0xc22481c0490335 0xcfc39343098e1e 0x4fc03d8c22867f 0x1c9e034845480f7) (w 0x1392483c2cf1c15 0x4fc0d449098b5a 0x243e00181089217 0x12c6258809d0f45))) (q (q (w 0x2c9a006c00d0241 0x16b421241219b1a 0x44404e81a6884b 0x197c489409d81b2) (w 0x4bc4ed80968f47 0x65e0cb80969223 0x244e2e88191025d 0x1d230bc16b0c2d)) (q (w 0x1e8c4e5407580d2 0x245632f80308f47 0x253248bc1e919c1 0x2ca4342491d880a) (w 0xb640598374923f 0x24b65638b8c924f 0x24b248fc91f0fc5 0x23ba496ce030d2e))))) (q (q (q (q (w 0xd3419148ef8d2a 0x24d608088d29263 0x25a49ec47b0a71 0x8ea146c287051a) (w 0x1fda1a8c35306a2 0x174a138c271008a 0x3a121a9c1ef1b06 0x17424a1c1ef08e6)) (q (w 0x14d24a4c58d03d2 0x9c41374951999a 0x9c60a687a884df 0x11fe23f88fb126d) (w 0x2ae20c2c70f0309 0x250a3d4c0dd038e 0x71c45848fb8b4a 0x250e27d8c889163))) (q (q (w 0x2f024adc567192d 0xeac5028961838e 0x258e0e3879f0ebe 0x189a4b2c4111bed) (w 0x168c00049698b4a 0x9162c5824492d7 0x25b62ea8cc10ba1 0x6a24b9c55f0b75)) (q (w 0x1fc08e49759406 0x87411082ba80ff 0x25de61a8972823b 0x2aa24becd590ae9) (w 0x148445b498183da 0x261e3528aab116f 0x11524cec5a919e5 0x303a4d3c06b0b62)))) (q (q (q (w 0x2b3420249af80e2 0x1f824d8c4f70b7e 0x10ec0cd47e186fa 0x9d41798b38936b) (w 0x274088823f0016 0x26e60d58113075e 0x26ee22e846111b1 0x114c22a83ed16f9)) (q (w 0x15340ba85509387 0x27160e7895882eb 0xe640ff49c79336 0x5843f549d3872a) (w 0xd2c0ff49d782ba 0x26e41d549e3868e 0x27b64f783aa9373 0x1faa333c6670dc5))) (q (q (w 0x19744c449f18206 0x225644a894c9313 0x280e44d81c112ad 0x173c09b8191057d) (w 0x10d402b8bdb12d2 0x8741288253011e 0x1ac23785a30576 0x15c01c8e4880af)) (q (w 0x147a02bc06b08de 0x270c352451f8b46 0x147c10b8a431cd2 0x11bc2d1806b00ae) (w 0x85c10a82ba80af 0x195e32b8bda8a3f 0x26344a081c100a9 0x22f44e78959113a))))))) (q (q (q (q (q (q (w 0x9fc14385430cbe 0x10c448688491c92 0x391213fc0310b9e 0x31404781370512) (w 0x113413f8d7f003e 0x10c420c86b900ae 0x168c23786570b9e 0x3d459740579552)) (q (w 0x9fe09b812f1c8a 0x9fc26280c50b35 0x1ae402b84550106 0x173c38984310832) (w 0x11bc2d186571cd2 0x105458c40579552 0x155a02bccc900ae 0x3d447683290172))) (q (q (w 0x39145978c19042e 0x15cc5c58d41079e 0x47438985a30b82 0x1af4347849c8513) (w 0x144428d820d0416 0xa242e7854d15d2 0x113c08e80690106 0x11bc2d1871308a6)) (q (w 0x2a3a08ec0571552 0x168c73486a5116e 0xc435c82008513 0x114c2bc806915d2) (w 0x11bc2d18289023a 0x91208ec0571552 0x85409680c50166 0x110c14582bb1c8a)))) (q (q (q (w 0x9fa100c5cf17b6 0x8042e0851f018a 0x114c034808300fa 0x11bc2d186210c3e) (w 0x3a3458c420180ae 0x9fc05581351c8a 0x208213fc7130b82 0x26344e689cb0382)) (q (w 0x22f44e78959113a 0x18242ee82898cbe 0xa2c15d86550492 0x2f6c36a8cd30886) (w 0x147c13f85cf0a22 0x1a4041807d0062 0x1c4c229844f00d6 0xa9c554846f0b46))) (q (q (w 0x1f6100811d00ae 0x2aa43eb8cf70511 0x80408e8057054e 0x10f4291851108de) (w 0x1f43528e6917b6 0x1f603580310b46 0x20e4ae81c11141 0x168c229807d1631)) (q (w 0x250202bc05708de 0x253a03ec98d029a 0x9ac694411d865e 0x2a6c1f342018c2e) (w 0x9fe1f984748493 0x69a144c2330c19 0x1044744428b90da 0xcbe0f88d8a854f))))) (q (q (q (q (w 0x2e7a1f3c41113bd 0x374583441983d2 0x1c444c344438666 0x4cc0408130893b) (w 0x147e0ae81988103 0x21e28d8521010d 0x20522a1c26b19fd 0x21b4627461f958a)) (q (w 0x16742ab465581da 0x1294084459d8aa6 0x18344ec46578a1e 0x22d40e3811c8d4b) (w 0x63208ec33710e2 0x252a0c6c3ad151a 0x35640844337923a 0x137c4cd46d59aaa))) (q (q (w 0x18ec5908b228faf 0x16c436684151a8e 0x19e458c854304d6 0x208625c849e8a87) (w 0x21264ac869f0759 0x20865c988210dbd 0x1b7a207c40f0c75 0xabc0c646578cae)) (q (w 0x22d445788c31166 0x21fc461838b117a 0x584481418d915e 0xabe0dd82a514aa) (w 0x34408b8e070dc1 0x142437041178636 0x45c08480d3098e 0x150c18d82cd05b2)))) (q (q (q (w 0x96c12a808c822f 0x29540b08dfd0092 0x9562f781bb054a 0x131e0dd808d14a9) (w 0x19e4438c26b1631 0x5cc0b08b1e90ff 0xec1478372916f 0x17fc30e8457114e)) (q (w 0x105431d84270bc2 0xb6c2f7887f1632 0x17be3858679059a 0x1a540c68a8b1c6d) (w 0x11646de86d50dc2 0x34bc09c8bf3116e 0x18ec2f880d706e6 0x66a43fc26b082a))) (q (q (w 0x45c21e82bd0232 0xe94453865900d2 0x21fc1b58b21008e 0x18341e981090fee) (w 0x109c2f882910bc2 0xb6c13584150c76 0xc7c18d82cd05b2 0x1c3c389870b0cf2)) (q (w 0x4662f785430062 0x11c027804908e9 0xa4638589e108a6 0x1b8208cc1191631) (w 0xabc37e83c313b6 0xa4472481170826 0xb6c1b4839704aa 0x5840dd870f0636)))))) (q (q (q (q (q (w 0xa9452a804900d2 0x19e42a187130232 0x13141378592822f 0x99c3c8843701fa) (w 0x34bc0cf83830332 0x584024811706e6 0x4640dd82a514aa 0xb6c38587130e1e)) (q (w 0x150c33c82cd05b2 0x42d68108822f 0x22e400a88548233 0x45c386425592aa) (w 0x4662d18118822f 0x45e16c8543022e 0x2a22133c26b0e65 0x14ec646426f8e16))) (q (q (w 0x2632148cba90d1a 0x37c0d542af8fa2 0x16b403b896f10de 0x2cd411d40778b52) (w 0x11bc310423b8496 0xda60fa85a30637 0xd3c38985230dc5 0x13dc07084d486d7)) (q (w 0xe0e1188d6c86e7 0xe9622b842f08a9 0xc9a124c24917c1 0x2fcc1ba4327822e) (w 0xa042cc43c38f22 0x20e445e442f924e 0x196c4ab44d592b2 0x135445488390a77)))) (q (q (q (w 0xa945f8846f1642 0x253c2b08a8a89ab 0x1d5c4ad895f0e22 0x22bc4a6888b034e) (w 0xeac4f788bc8a87 0x10c26a8543122a 0x4e40b0816b02e6 0x3a54195887106ea)) (q (w 0x116447c83771a7e 0x135606b82db0786 0x309c7178a410b79 0xeb45b6846f0062) (w 0x164e3f1879508b2 0x17be152846f11ad 0x1c4445a85610b79 0x1e744ad87e91186))) (q (q (w 0x38bc018460d8f2e 0x22f439d88b30c1a 0x17bc2c989eb034e 0x116447c837705b6) (w 0x5cc0b581610272 0xa9423788468b27 0x22bc4458543037e 0x5840b581730b26)) (q (w 0x116447c83770272 0xf0e06b82db0786 0x1c642ef84e11785 0x17cc6f8454388ae) (w 0x8c4302868f0b6a 0xf402284570a86 0xf0c5ce8c170502 0xf0e47c82db09aa))))) (q (q (q (q (w 0xa0411d8ded15b9 0xc0412582db173a 0x1a3c37b86d089ab 0x18145cb454385b6) (w 0x10c01d84570a86 0xf0c194832309aa 0x81a1e1c2db11f2 0x1c42a18d930f86)) (q (w 0xf0c16d83290646 0x37fc2cc82088b27 0x150c3d08d3e8b6b 0x164c2da80711786) (w 0x13546c943c38786 0x135616d83230652 0x16ea2a1c3c30e19 0xc9c190459389ea))) (q (q (w 0xefc2428bb88643 0x16d60f581b2864f 0x2bea2efc5f10c85 0x19cc15245ef8e4e) (w 0x18363a180308be3 0x222c45781bf108d 0x73c4d041bf91ae 0x16ac293464392be)) (q (w 0xe762d3839c8a4f 0xf0a137c26f0521 0xd1c22f42918e16 0xf0e2d487f2868f) (w 0x1b4a22fc5a90ed5 0x1d9c2a4467382aa 0x11ce2d284728a93 0x2522368c5b113b9)))) (q (q (q (w 0x169420c46d38e22 0x9160fa82448833 0x2012219c43d0865 0x16a440c47198b52) (w 0x15e0fb80568e4f 0xc9a221c1c70885 0x6ec41f4327878a 0xd4e2d28352878b)) (q (w 0x1ea399c5a11b7d 0x148c043407b8382 0x1b0e11086c2810f 0x195a100c0030401) (w 0xe9c76046578e26 0x11bc0358ba4874f 0x1b362d886cc8e77 0x462369c5a50da5))) (q (q (w 0x169c19341198b62 0x1d0e38888fa864f 0x6a20c6c2a50319 0x1d9e02f82ad13ea) (w 0x1dae2d5815b1655 0x286a3f9cb5b09a5 0xe546f647f789ea 0xe6638283958732)) (q (w 0xea64ef83a908a5 0x1c1601d803f1809 0x6723b8c771132d 0x41ac427984f2) (w 0x391c13648058646 0x125416f86929033 0x20fe01d817e9073 0x22f2174c2e900e5)))))))) (q (q (q (q (q (q (q (w 0x118c4ac4855938e 0xa3c21644639256 0xcd46af428f8ada 0x4b607b812c885b) (w 0x2fa438ca0f1189 0xe2c4a3487f81ee 0x682453cb011112 0x155a41fc033107e)) (q (w 0x365a45bc553197e 0x1c2c2eb48b9883a 0x18dc2ef863e8baf 0x2b8c6e988d28bbf) (w 0x39a2476c5b11b9e 0x3604237873b1996 0x104c39c48f98b62 0x23ee0b68b3e8e73))) (q (q (w 0x23b248ec4131891 0x7644458a550376 0x27020ecc94f108e 0x1b9a476c9cf0cba) (w 0x75c4274927882a 0x2a60548893129e 0x1362427c8a71265 0x4ca26cc6ab18de)) (q (w 0x2e4539494787fa 0xd0c46049498176 0x31428f495b90c6 0x3244237873292d3) (w 0x261e54c8b6492df 0x235c0de85231cd1 0xd3c25248d78376 0x225c0e08952894b)))) (q (q (q (w 0xc0c09749c19152 0x389c4444303826a 0x254c55541418282 0x38740a08936938f) (w 0x272e56089428283 0x2eca4eeccb1034d 0x330c43749e18d4e 0x132405b84a090df)) (q (w 0xc824f7c0d1025e 0x70444e49f58462 0x73c02a4a05917a 0x115401f880e9413) (w 0xc041c84a19954a 0x15b42ba89e10db6 0x17743e143018e1e 0x31d425f8e2c8723))) (q (q (w 0x224a36dc4870b5a 0xf942584a1b83a6 0x289e4868b80943b 0x92180c28f0601) (w 0x1c3c4be85750a32 0x96c1c645198d4e 0x21640e588bc871b 0x36841e3497d92b2)) (q (w 0xc1c0cf4a379452 0xc1e001804901a6 0x4ba51dc579037d 0x258443b4a3f896a) (w 0x22f243bc9791176 0x230245dc85900be 0x27444c7887b1bea 0x101c614487b92fe))))) (q (q (q (q (w 0x1f44b0887892f3 0x28c4e749d1917a 0x28fe25d8a3e9493 0x39bc05d80b709a9) (w 0x1db2525c2db1786 0x1db631f820d02e2 0x25921c1c3830bc1 0x3072527c0b70166)) (q (w 0x1be62088b770df2 0x27ac3ca80e319cd 0x11ec5fc40e38352 0x20c3d188950d2e) (w 0x156445480e310c2 0x7dc02c8bdb0b9e 0x2bec22a8a17170a 0x88c2d18aed0e26))) (q (q (w 0x6fa071c32b0062 0x295e1528a5188de 0x2f1465788311621 0x20b424f80bd0652) (w 0x2e2c2728b87096e 0x1c444e085cf01fa 0x6f42888a570baa 0x127e15285a10376)) (q (w 0x337c229806915c9 0x27040df8b87093e 0x295c07e84e50b9e 0x16840dd81bd0a22) (w 0x3f441683cd054a 0x155a24fc1bd054a 0x35fc0c880b11992 0x173c097830301aa)))) (q (q (q (w 0xefc290801f093a 0x6fc0de82a50376 0x176407141919382 0x2bdc05f86070272) (w 0x348c35240e39732 0x31ec262813101c6 0x10045c38431078e 0x173c5c5849d089e)) (q (w 0xd1c00381910c46 0x27040de81bf0032 0xa940dd85d50e26 0x5044a840e3893e) (w 0xc0e16082d91686 0x11362268caf1631 0x393c58c82830c71 0xca45e2844d0126))) (q (q (w 0x28d43d1847b0606 0x218402b8a17096e 0x1c4c0418559093a 0x1c2e78b8b112a) (w 0x6415285d5068e 0x27040de81bb037e 0x127c0c880e307aa 0xca45e2844c8033)) (q (w 0x285c3d1847b0606 0xa9424e8861093e 0x15640df81bd1382 0x28bc6464283912a) (w 0x10c4229828305ba 0xf5400c83c70d7a 0x2e2c1a3808301c6 0x6ec2ea85cf0e26)))))) (q (q (q (q (q (w 0x6fc24e8191093e 0x664e081bd054a 0x10fc04b812b0645 0x6ec16e801917b6) (w 0x6fc02b80f508de 0x38e4e081bd054a 0xc0c05f8b1502f1 0x25c23d81230256)) (q (w 0x10fc24c8083112a 0x2f6c28d85231716 0x285c0dd80190322 0x15c07a846f093e) (w 0x2704152849d10c2 0x1e8c2ac81bf037a 0x32cc19140e381c6 0x28e43e7832b101a))) (q (q (w 0x267444a847b0d82 0x3a1a091ca170f46 0xf5409182dd145e 0x6fc24e80f50792) (w 0x48e15289c1037a 0x28b458a8ced08c9 0x25c00e812b0c46 0x48c22789ff086a)) (q (w 0x2f6c2918083068e 0x640c880e309da 0x3d424e805710c2 0x127c4e081bd0376) (w 0x660df82a508de 0x20e46981c10fdd 0x10240258791008d 0x114a023c06917e6)))) (q (q (q (w 0x1a402b80930072 0x6ec23780190106 0x27040df81bd054a 0x25e2d1849c8033) (w 0x1c2c35986d719bd 0x48e48a889c81c7 0xdca0bcc1e10a91 0x197c44241918792)) (q (w 0xc0e33288988507 0x10fe1e480590ca9 0x96e1fe825b0c45 0x1e542668b291685) (w 0x2cd409843fd96c2 0x113605d80b111e2 0x113405f80c711e1 0x6dc03580a8817f))) (q (q (w 0x39cc2e840c78376 0x19c0d844998ba6 0x1ac518449d82ae 0x303c2708c06893f) (w 0x13365438d5e898b 0x146e38686cf1799 0x1ae22a4c3a5078d 0x79c24e4607882a)) (q (w 0xf4c4d285488c73 0x1a961a1892c8a93 0x1ace0f485a51b9d 0x1b3e0f485a50369) (w 0x39ba416c1ed1bad 0x16bc6a442d185a2 0x22160fa896e9063 0x7841a185050241))))) (q (q (q (q (w 0x2840a5800c8243 0x6a403c82f10712 0x2b3c59383ad0356 0x1f943cf875f0e7a) (w 0xab42af85bd0fda 0x1414338400d80be 0x2861a7832280f3 0x21e2156c46713fd)) (q (w 0x101c55288750cba 0x21cc5bf817b1102 0x12dc348473d8a0e 0xf4c50c48758986) (w 0x22561c985989103 0x236244ccd2d0f45 0x35ca4a8c55b0aba 0x269a4b7c1590736))) (q (q (w 0x267651583c7079a 0xd822a2c5450f45 0xa561618ca1052a 0x269643c80e11255) (w 0x27060b78d25116d 0x266c4d28a41055d 0x28be5598744855f 0x19251ac0dd0279)) (q (w 0x15dc2cf40658be6 0x17ce34987a28aef 0x349a349ca730f45 0x1a3c63a880b0dee) (w 0x4da16fc2df0f86 0x96612d862304b2 0x28840e082831409 0xd52141c8a90383)))) (q (q (q (w 0x1c0c32885190002 0x1c2c6f683950732 0xd562d185ad0bda 0x4721cac7f51351) (w 0x78c00443998b62 0x71c41b451991a6 0x72c43145ed9076 0xc22f6c5ed03ba)) (q (w 0x23bc5c646518c5a 0x258c3ea88251286 0x2a7237bc7a305b6 0x35141d9470388f6) (w 0x15321d9c4130b52 0x104c2d687191022 0x1a2c1e685ee8e33 0x16b438c8b8b1542))) (q (q (w 0x1c6657587a28d17 0x1e8a26cc5dd09b1 0x19ec17244918922 0xb5e16b87a285cb) (w 0x1e8a355c6ab0f45 0x1a343d1468f8d1e 0x1a4634887a28d1b 0x1aea2eec5dd0f45)) (q (w 0x29643d146bb8cf6 0x89e33d82268feb 0x1e8a353c6a70f45 0x3c43d146ad8d5a) (w 0x121e24387a281e3 0x1e8a245c48b0f45 0x19ec250448f891e 0x125e24b87a28943))))))) (q (q (q (q (w 0x1e8a24ac4950f45 0x19ec35b42db85b6 0x1aa635487a28d6f 0x1e8a16ec2dd0f45) (w 0x19ec2f0481196ea 0x20de5d587a28bc3 0x1e8a41dcc3b0f45 0x28343d148639416)) (q (w 0x250e33d8ce891df 0x1e8a4b1ccf90f45 0x326c3d149a9942a 0x28365d487a29417) (w 0x1e8a50acc750f45 0x19ec69d4a3999ee 0x296664687a294af 0x1e8a530ccdf0f45))) (q (q (w 0x1d743d14a679ade 0x12fe25f87a28ebb 0x1e8a3e6c67b0f99 0x19ec63b4a299452) (w 0x29c633d8d4c94df 0x1e8a539cb330f45 0x19ec37e4a779692 0x29e633d8d008dfb)) (q (w 0x1e8a405c80b0f45 0x37243d14a8595ce 0x2a3633d8df29513 0x1e8a547ce4d0f45) (w 0x36543d144418882 0x2a5e60387a29523 0x1e8a2b6c56d0f45 0x3a443d145758aea)))) (q (q (q (w 0x1abe35787a29533 0x1e8a54dcc6f0f45 0x325c3d14aad9cde 0x2ad673f87a2955f) (w 0x1e8a474c8e90f45 0x1c43d14a2d945a 0xa6614c87a280e3 0x9721b7c36f0f45)) (q (w 0x19ec232425d8cf6 0x2ade5e687a288cb 0x10ca22dc45b0f45 0x19ec39b44338cf6) (w 0x1c9e33d87268e6f 0x1e8a3e1c7c30f45 0x219c3d1439d873a 0x235646a87a290cf))) (q (q (w 0x1e8a17cc2f90f45 0xbbc3d1418f831e 0x2ae669887a285df 0x1e8a4d7c9af0f45) (w 0x19ec1004abb9b26 0x150e2a187a28403 0x199a137c26f0f45 0x19ec41046678cf6)) (q (w 0x135626a87a29043 0x2e4a55ec67b1a55 0xa443d14ac18cf6 0x21e33d80868523) (w 0x22da563ccef0f45 0x8b78cf6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15034212505),(2,1026919682631073931),(3,1026919682631073939),(4,80274013634576),(6,1393932703973667667987760962823637930990624785),(10,2398346971400487747601),(11,103375185313602399407587400),(12,8191178614330737565727),(13,810742502202146832),(18,633900564749405747211666915480),(19,401423),(20,309519770017737215563647942678),(24,46),(35,999913480244043915),(42,37782289463144991374442527),(43,1026944421978120337),(45,14966013999),(46,16643981359),(50,134702188298408),(56,1859698),(57,282270278373146871828672757766),(58,7674566196924947456136),(59,10552541996447690915854),(60,36574175444388092634726425),(61,19647221500728248306376718),(62,981886980864598043),(63,4624926718781908451817054773846159),(64,65288783350142316842197135),(65,702641815479918623),(66,114910240563337),(67,76473229087284363451900019),(72,846779545893945483),(75,1139536065151049873),(78,708186330525489717430808944659),(80,1121496924475826326),(81,2072801),(83,12482723887),(84,123155772473377),(86,76472970648196653763477643),(95,41875063330742616552647318617246056595),(96,240186664156269352916145717279),(99,8265141231560799993889),(100,64383048328715367900954771),(106,534854175943384603354314457224),(109,1012654900665982928595003260938),(113,9482747983799017463955),(117,113643491624268673533354039),(120,1157564208897736810),(138,1826906),(139,1121499123834839191),(140,14966513810),(142,123155906756641),(143,517249969260297448407461202620828797698114),(144,36573585072016539659739153),(145,1277980),(146,29319808829440772280672285),(147,160950038497076826678363373582),(150,64986551913254707258335368),(157,810742502202245148),(158,1245208),(160,8043618172539943247899),(167,122407096840672632358789126),(168,15435563055),(169,1116992773347090489),(186,549711876443407409131537268882),(188,453134114898949621847144275996),(189,125359426797777),(193,160949132097927575430135726094),(194,1139547609419407541),(197,16644915320),(198,623989487689222148431123177502),(199,76473745587107379573063794),(200,12618469216075332902937),(201,963870386419859479),(203,547232368480420023590592848008),(209,75263491412736369298186390),(214,16912449583),(222,86871888822305),(223,86871888756769),(224,86871887847455),(225,842260551895359521),(230,1008893188419747873),(234,702645112270495777),(236,1008906931509133345),(239,648571676950536217),(255,98967590600816),(256,71031291804385585078034547),(258,194620672491619),(259,11208376458),(260,11476811914),(261,12013682826),(262,15234908298),(264,111829881506892948957519927),(265,14905419600110310195234),(266,11342594186),(267,11611029642),(268,12147900554),(275,15705333875),(279,11806208971939372072975),(281,12215189671),(282,15436415143),(285,68915671633577930871070874),(288,33853022344527157685223464),(289,1764730584649793254458840997609486),(290,8301958157414907936913),(291,125732122414916735919767560),(292,37781108803955435071840278),(298,69519064447542895225200662),(300,74961997971732838896312468),(301,16644907145),(302,1117019716349255795),(307,1135036313881763979),(310,102266125508746),(311,1099002568859426930),(312,27506087995559712257204238),(316,623988277582909994478114914452),(319,1008925627570028688),(321,10604478497),(324,1044962120432009384),(325,26297162157915841098891286),(326,7674696810111240904840),(327,1139547611231649965),(328,141299795026034),(330,6369444173129812637842476311650351),(332,9003029023752843591794),(335,1523770),(338,123155906789409),(339,1058471271926030475),(341,94904624852840169098043423),(342,1058469622390038726),(343,37222805897928568520630582733133504544),(344,9664077871),(345,136129065463174158265326177157794008154129),(346,11806208971389213605905),(347,287236849089221411937397956634),(348,15703998511),(350,1450128),(351,9482639885309574332558),(355,76472970792329436978536602),(356,11289920813158069854226),(357,11289920815357093109778),(360,73450582451812417874075794),(362,66196547657538609962229900),(363,99517816004722),(365,102816619585650),(366,100617327632498),(367,9482743480200128323731),(368,837769598330101906),(369,80274080784496),(370,837768498751094899),(371,16712016041),(372,282270278373169389826809610246),(375,5050884560279532621497785340199026),(376,114859759342597481028821024),(380,68916815462319288170643570),(382,61579160985625),(383,83570400698401),(384,1139547611231650008),(385,126454306562076),(387,4462655047742850250367179798225035),(388,1139547609419391129),(389,107),(391,12987052816778589241376),(397,75264044999740250368745617),(398,136904701657289),(400,1121499123901980838),(403,1139531116678127770),(407,65289410557456870878118033),(411,103371201321300479883870230),(413,11806208973589042167833),(414,76473745609628124609700009),(415,1012665177679264893948108488729),(419,100617461899411),(424,9187505471138766872729),(425,77379665184064755402530961),(426,42041886290877463537151839017664676008),(430,19647258443764787920977935),(434,11584848044703789326362),(435,13651694059681800183858),(436,1121521666641600657),(437,1121523865665069209),(438,9335110972568959090888),(439,1058472919582482546),(440,846779546565034122),(441,12618009843414642122777),(449,73148387750768276181008531),(454,15637545097),(455,1058470171944370314),(456,1094503917570711699),(458,128654941454504),(460,123160268832801),(462,990912328974811250),(463,708167595791243854139286085654),(464,11584825526705987993615),(466,122059549622414),(467,284361177655804617240852458975203837999482091549876258),(468,8744783633713387356302),(472,1022435325195247754),(473,8412701701392093651083),(474,1058467971511492747),(475,32040297801453765893636102),(476,77380439947296056504737945),(477,14794739153262386675778),(481,120407194779787),(482,557138004341023851702978617377),(485,1468229558448218118),(488,8523395679932774949014),(491,16926990841650492131713038),(499,1058467972921237646),(503,128108541427911),(506,8302021236950171861131),(508,1117019716349272262),(510,3579439765654531617179110517549393493321203744),(511,284753715345052483775252078606),(513,1486246156249423882),(514,12618090910408166268950),(519,1062978718434410635),(524,9445746396615218028701),(530,127008090284182),(531,1058470170803527819),(532,614085967522769794793001386134),(534,96718677800160054364004384),(535,842273747243294867),(537,8744756610466489933939),(543,60149335686491133622616095),(544,1139547610493157490),(545,2398324453952106733582),(547,68916963058801972490772634),(550,41875063390166459185540506879612076179),(557,9335174024060434964594),(559,120960977199243),(561,136351656575033),(562,69520097645399546329890931),(569,9445746394416194773137),(575,86446239720617418101612566),(576,12470512451469814947858),(577,1058470170803191946),(579,118211795902578),(581,120410819158130),(583,117112149532786),(584,120410953375858),(586,118211661160562),(587,120410684416114),(588,77379665184065855451037849),(590,67101286662874168734916747),(591,8523422700977024843921),(592,981902380672106611),(594,1121530462734835865),(595,65289853522526062416937096),(596,1826846),(597,2064508),(598,517249969341432039186687935647780430217282),(599,1058457525211816082),(600,16617236399593237087901235419493253126),(607,124259378307186),(610,601708682897674255939212075154),(611,67706339863979995392180257),(614,13023964301730452537376),(618,842273745968218226),(620,9445854495652940931253),(623,963853890657984601),(632,8634085150470546735193),(636,15705260122),(638,999887088878067851),(640,8191340745017036750987),(652,657604719695110177),(653,75264598447103409892565202),(654,986376289995858059),(655,56826413324833400558870668),(658,7932924198398517723281),(659,986388934446801043),(660,1117015867454570648),(661,62476231120297846563851675032787419202),(662,128657693171867),(669,15704399936),(670,968361341193633816),(673,122058341539954),(674,9335174026812032729202),(675,9298001287996704522394),(676,69823657405504043420336230),(682,26296202859679909463449626),(689,846818089928944044966125699159),(690,1121521666642092241),(692,401447),(693,8707921674062834335944),(694,1139547609687883890),(695,3579078226246335963158),(696,106394622148047674540294161),(698,1139547609419415666),(699,1139534415481421978),(702,129207314727054),(703,1139536064883155144),(707,9187505493132287672477),(713,12987052816778924843040),(714,9445746390018148262041),(715,999886538987937931),(716,103366643605651),(718,623989487837070846992120512666),(719,1013430877135978650),(730,8191070525740457050257),(731,8191178615430451511443),(738,1013428124329910414),(739,32947139632030936394186758),(740,103916131229846),(747,8302039256846978121888),(749,999917329071677587),(750,129208120270962),(751,1058470170803470504),(752,15436898419),(753,8412683683694915084441),(754,36574286079816538886766617),(755,206716307021912),(757,86742825899817444212711450),(758,711652313672458273),(759,999913479774388363),(760,626465367915641610837500837921),(761,124258908258418),(763,277331515939561726010775109666),(771,138554237345938),(773,1040455769877454919),(774,1441214007528063008),(776,139103993176234),(777,1884224),(778,1916992),(779,1058448728715944075),(780,13282160193960348811304),(783,15237447501882203758617),(784,75264044999740253589995677),(785,136355079848104),(787,77379665184065851223122065),(789,32039338462675541940060166),(790,2398328957001978265617),(791,4612122915974116999197),(792,1153060608666214461),(796,8191070527389523124363),(798,129207784546474),(801,1135030259721445407),(802,1058467971981254798),(803,11437499272096421175318),(804,13429734148749316948012),(807,29319808829438023770046493),(808,292764764185214993),(809,138554371817676),(810,26297162157928485549760526),(811,75264635295529718219202706),(812,138554371571884),(816,128658296684682),(819,77380550735873279708790899),(820,8191178615430451503246),(821,9799024687),(822,67708036968946623038234720),(824,36574175444400737622622240),(825,8191178614880561422481),(826,711654513233231905),(827,1414224295265525810),(828,102816619585674),(833,8265105217604838694970),(835,74961665921321318558793817),(836,1117015867252408409),(837,9482653398311506731147),(838,134155586912370),(839,134155586650226),(840,134154512908402),(841,1139547609016713330),(844,13872496542212319518776),(845,67101286662874168734933134),(846,968376736571383955),(847,1134992875521056829),(848,13724918087124272185396),(849,9445746397716004733073),(850,309521584070549423609721593878),(851,139104933027954),(852,136905641074802),(853,136905640812658),(854,139104664330354),(855,1139534962821079154),(857,1013410532143898771),(858,10588976090494949449784),(859,1135043461982355571),(860,138554236878986),(861,1135041810500321395),(862,1135043461982617780),(864,12618090910408166268998),(865,66195625378883369109225618),(866,981870488190181403),(869,1062978718232862859),(870,129206576210059),(871,1013397337870123150),(872,87421510402187),(873,1139534415279677597),(874,75264044963701557610864786),(876,15638143161),(877,1094498968695120010),(878,1035946124346056851),(883,15436234890),(884,86742825904327641916506138),(889,9482743481300378353868),(890,309521584070535900715876286496),(891,3793263718511453111298992850067481),(892,9335110974217756795019),(893,299610809352780439751368302624),(894,134705007009907),(895,9335110971469111836861),(896,12617969311018801094687),(897,309520072913274905323253260317),(898,68916963058805820781355147),(900,111611974123661),(907,14351864145614343323654),(908,1062978720179241074),(909,14499438098204019736582),(910,8191196629278802469009),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,14942159955973048975366),(914,15089733908562725388294),(915,986405978688807027),(916,3449143),(917,10551929440373620023313),(918,3514655),(919,3547451),(920,11621863147636018077725),(921,77379665184062006355394720),(922,37783211944481459865616416),(923,7785363769252576936051),(924,8412715217138778087563),(925,123708615418001),(926,1013429227599626264),(929,9335079445721628532881),(931,3449113),(932,3514649),(933,3547417),(934,284755528844466903997535723542),(935,999886538786652305),(936,3416349),(937,3547421),(938,309517654212945806846964482062),(941,999887088878010513),(942,74962071826278523992588402),(943,3547423),(944,1058467972182581387),(945,123155504037921),(946,8191300207120281772121),(947,19647258389713345988214801),(948,3187043),(949,986375740105891990),(950,71032472486093690145947786),(951,3187015),(952,1035951070201561121),(953,9334894775043202695306),(954,3186995),(955,711649014735183905),(956,842260002139545633),(957,127008023118029),(958,62871558931738411075223692),(959,3039543),(960,8191178614880561479833),(962,3547447),(963,3383611),(964,3416379),(965,968374535870169227),(967,309521584070553912365539541018),(968,122059750727819),(969,126456319918127),(973,156547503123621811077211596800598703620128),(975,3547457),(976,116009685147786),(977,1982578),(978,128653061382168),(979,309520072249192119219465445408),(980,2398324453952576544793),(981,14942313105852063088706),(982,15052993570294320398402),(983,126453636218927),(985,2031736),(986,16980386014),(987,116010826260627),(988,3187019),(989,86871217618974),(990,309514329630174497402702397472),(992,1035949974448464011),(993,124255217016946),(994,1008889889078911009),(995,126453636218982),(996,282280555275775397087943393298),(998,1121516168412733555),(1000,284755528881373903497283764246),(1001,5756041752415788605473),(1003,1008923974476628057),(1004,16711950558),(1005,1059731987518848873676346228762),(1006,3514715),(1008,19647221500734295620403217),(1012,3514721),(1013,9799024752),(1015,85771705991196),(1016,2170378777931900061016850704842769),(1017,348491185024837405443428870524907521572886),(1018,102816350814322),(1019,36574286124867380379582496),(1020,8412728725738905321619),(1022,16913350780),(1023,1116993323573330058),(1025,128652659474538),(1026,614085967559519150158011236502),(1027,1917040),(1028,3579060201952221806617),(1029,846779544618819698),(1030,3416435),(1031,127008090284170),(1032,986406529451376754),(1034,12618009843415447429145),(1036,6863008549520195027115),(1037,8670996659068152242379),(1039,15704965174),(1040,77380439915785704130625651),(1043,12214255663),(1044,1490998),(1046,8302034732902559989913),(1047,9482639882013656686742),(1048,968361891486474387),(1050,1711502556964552764),(1051,8338928240844812271730),(1052,1094498968694907027),(1053,1058448728783151218),(1054,702645114417717281),(1055,36558191914900458220800452084559372427),(1056,684626315714240545),(1057,136354945187978),(1060,11807051200049633951776),(1061,515044717463179285298995609736),(1063,1135009371148230714),(1064,5387097863740195086361),(1065,77379554490089514531545241),(1066,123155906428961),(1069,102815008776304),(1070,87420973473904),(1072,1134992876326101023),(1073,1121511768218574962),(1074,15704997946),(1075,846779546565058674),(1076,1135036312271011981),(1078,1292580927314640918),(1079,981868287690743863),(1080,564565645203929936007949082760),(1082,133605495578802),(1083,708172432527603088907829780506),(1085,6937198175856412664564704217071704),(1087,64987511238522682488291475),(1088,1040453574210543824),(1089,11585118278274758623261),(1090,77379665184065855115468945),(1091,27808651527885493341773846),(1094,1053965465220816927),(1095,1053965468711075873),(1098,842272646657925267),(1100,1058472919313989746),(1103,968361341596418201),(1105,968376734893449369),(1106,981868288160776225),(1107,1135009371148263485),(1108,1294366),(1112,2398346975798534291481),(1115,67103463626397585247453299),(1116,32040223946949318993838090),(1117,711647913478316047),(1119,16926990787607296603275286),(1122,65289927079803932852248712),(1123,1916975),(1124,85769423659067),(1125,100065357152310),(1127,96723215973969593341706272),(1128,124807120396443),(1129,9799024704),(1130,995412628188094578),(1131,77380439947281762584371233),(1132,14315123807345938333762),(1134,1008892085954682913),(1136,123155101335648),(1137,11806208973589243494429),(1139,309514329630138468605683433504),(1140,1058472919582457970),(1142,16913318012),(1143,623996741871657937073956601970),(1144,9298001285247925452954),(1146,1053945129088532618),(1148,5192920849231701194928768112885905),(1149,120407194820672),(1150,128655074705455),(1151,9187519005580034916497),(1153,66496823744058005491163275),(1154,117269494144196338226946082),(1155,968375087236817043),(1156,118761685926038),(1157,10551803340134145040398),(1158,1026944424931295389),(1159,963857191877664907),(1160,37887480728195765903539943364824760456),(1161,42539859956988795637283773789393567880),(1162,113),(1163,8302034735101583270038),(1166,1026941121899643019),(1167,1589833896957722674),(1171,129208052965522),(1174,309521584070549423609117614102),(1176,1121496924475957398),(1178,968361341193633856),(1182,12765664862997775466522),(1185,67103426741923787801411699),(1187,70427898891316682393043092),(1188,1139547611231117459),(1192,117269494288334069109948482),(1197,9150296712868308394014),(1200,10551929459065653248025),(1201,1139534964968824946),(1202,129207314825370),(1204,56826413324833400894414988),(1205,1826969),(1206,77379665184065855182602397),(1207,9335052403229385285789),(1209,12987070831177367224352),(1210,19647110820264355939172366),(1211,309520072655047512639608127520),(1212,1058470171004846218),(1214,86871083188257),(1216,1139536065151099033),(1219,12802558334100885135386),(1220,126458467852378),(1230,8412683688093364248721),(1234,819738702582046743),(1235,114362498146449),(1236,1058473471284658290),(1239,127006882054258),(1240,284755528844462396549617623062),(1242,66498631741153310279942292),(1244,239478555724302879372056982676053456799775627191435274),(1245,117269494288329120636485649),(1248,599230082477750450638705615007),(1249,8412715218239430983822),(1250,61579160985631),(1251,1139534415615557696),(1253,10588976081698453446681),(1256,708167595791306962263798898753),(1257,1139514622124294256),(1259,102814874558576),(1260,230),(1261,125359158403281),(1262,27808651527870649867649046),(1263,122059348320398),(1264,9445872513350522044585),(1265,833266547921461360),(1266,129207314809030),(1267,15436873824),(1268,103),(1269,3383583),(1270,19647258430245742634549270),(1271,332155803724378353995795301093445775597704),(1272,968374535333167216),(1273,2810177),(1274,9187518983037966016681),(1275,1117015863091658841),(1276,10551947470165694996502),(1277,5801383230797183359292692140400662),(1278,94018848555151),(1279,1058467972183072966),(1280,1950094376537817120),(1281,1053928081825472543),(1282,711654510548230177),(1283,3449209),(1284,37782510941170765541007391),(1285,828762947421626482),(1286,124259646742642),(1287,1026940026482163865),(1288,9150593986187708997784),(1289,2097311),(1290,124259109585010),(1291,1753174),(1292,8523395679932775006406),(1293,8264843959344669401113),(1294,136128400686889749762659555718424179056646),(1295,2892063),(1296,64),(1297,571996609764109550677930729494),(1298,129207382008018),(1299,633894217187867481260516696221),(1300,1058472920589443186),(1301,125358554357905),(1302,828762947018973298),(1303,2547993),(1304,1040456872677785742),(1305,8412715216040072102030),(1306,83566574952471),(1307,8966176092744169758924),(1308,1062978720179503218),(1309,8302030249094074728481),(1310,1884267),(1311,7859263322892843270280),(1312,981870488190722141),(1313,1157513075835953294),(1314,15033229408),(1315,15436562490),(1316,15100510320),(1317,8966135553199758074039),(1318,10551947470165694996494),(1319,129207314342035),(1320,1013424825727942689),(1321,1157546065211736203),(1322,123155906691105),(1323,8191336271657335070835),(1324,9003029041347177382002),(1325,284753715345052498618726211606),(1326,9482639851224109817998),(1327,52174511276858908223245567086349860904),(1328,8191327264456335057010),(1329,11437526296992653131814),(1330,11806479192865622130736),(1331,9445854480806043885682),(1332,999917328803635350),(1333,10551974489564368805902),(1334,837771247731761298),(1335,8486340044052466122867),(1336,6863013045421294633075),(1337,9298217486069330952306),(1338,19647258394216945615552526),(1339,1121520564580032626),(1340,121510196109427),(1341,1139513522008596634),(1342,981904030141407378),(1343,8191322730618527367321),(1344,127008022683795),(1345,117657543196758),(1346,1139547610090455154),(1347,2892097),(1348,9298276030114096889970),(1349,29319845686869884500394006),(1350,1134973634403524720),(1351,1098993770350174322),(1352,1121511768487010418),(1353,534850549165912247018506551433),(1354,3383643),(1355,8338874179505261527154),(1356,9335110974215340597362),(1357,1121520564311597170),(1358,37783211917454912755327005),(1359,138548264124540),(1360,1026944424931451089),(1361,1139536065151565984),(1362,127008023118026),(1363,9445746397716005101728),(1364,1139536065151107225),(1365,1139536065151606984),(1366,8338910223695174844530),(1367,1032495794575179479632694444058),(1368,1008893737504464992),(1369,3383607),(1370,9335174026812368273522),(1371,1099007517198532722),(1372,1058473471284396146),(1373,846779546565034098),(1374,6899902032168378056819),(1375,3449175),(1376,981904029939548275),(1377,26599578080260235488083990),(1378,3383639),(1379,1121520566325100658),(1382,2892119),(1383,3416445),(1386,999901932352168075),(1387,8191075032088930623635),(1388,8191196629828960985235),(1392,8191340759860443791502),(1396,999920078253801619),(1398,2097377),(1399,986406526632845459),(1400,3416411),(1401,27506309415048039130251290),(1402,309521584070535900715809177632),(1404,12765664863547799822362),(1406,120960977617035),(1409,8486340029205837258813),(1411,19647110820264355939139598),(1412,8117414157133615882380),(1415,123709488177302),(1416,1917158),(1418,842274297670213779),(1419,8265141263449455722638),(1420,234),(1422,15705309280),(1424,129206173802669),(1425,138554371612844),(1426,123159598211216),(1427,11806208971939372072977),(1428,3383667),(1429,8191070527389791625366),(1434,102816753819802),(1435,8191075032088930558091),(1437,13872496542762679066649),(1442,1008926723725811808),(1448,129207784136843),(1450,129207784038539),(1453,6957500395825312273116320831569952),(1454,76472970805842434749710536),(1455,8191340775256492564627),(1456,309519768837001462063827255318),(1460,1693481561116835896),(1462,9664208945),(1463,79169199677487),(1464,128657021952147),(1467,127008023068814),(1469,702630265642000443),(1471,1026944424662982860),(1473,8043730777923791315082),(1474,136351858401432),(1475,1026942225236975816),(1476,544755278406032920444406988938),(1477,1026944424931451080),(1478,13872496542762007986201),(1479,113643639274792352479641625),(1489,76473081513328474905436314),(1491,999907979330437259),(1494,1013412731167121555),(1496,27808651527870649867649038),(1497,1153058410180837545),(1498,999917328870744214),(1501,8191327264457341853834),(1504,10551929440923711389721),(1509,127007620407462),(1513,11806479192865420607517),(1514,986391685037965471),(1515,29319698144468883111936022),(1517,1026944424662892697),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1520,10551803340134145040406),(1521,1157548257859010656),(1522,12013723786),(1523,4464634531228745654297),(1525,515043509127709532471063355532),(1526,127008023134358),(1527,12765709902292852490266),(1528,9482639867718797721756),(1529,122059750596747),(1530,29319845736440270149648410),(1531,1157512525677510801),(1533,19647258443765338347929626),(1535,1058470172145877131),(1540,108862389870731),(1541,1396214294534086678),(1542,16926990841650492131721238),(1543,127008761233590),(1544,1544752266454679566),(1545,26599578134303431016497166),(1546,26599578080272879938953242),(1549,1062978719843827884),(1550,2097371),(1554,65289853522526062886723734),(1555,1008859097451601967),(1556,1058470170803519626),(1557,1040453573673566409),(1558,968376734960574611),(1560,1445724207111176252),(1561,999910181239513227),(1563,999886538786652193),(1564,3514711),(1566,10551929453568162258970),(1567,68009973379530092304326802),(1569,8191268687422998921355),(1571,11437373169657520209951),(1572,1026941125120966798),(1573,127008090284242),(1574,9445746397715535364256),(1575,10551929453568162258958),(1576,1058469622188777682),(1578,127008761372854),(1580,9298217483320551882939),(1581,129207784661162),(1582,2515308503280075497729613917339700),(1585,9445854489055267061929),(1589,1040455771153162409),(1590,1121523315976364201),(1592,1950089428668399638),(1598,1292583126337929242),(1601,633901773675225360191439995036),(1605,111829918476942290041921591),(1607,4503239689706928515274841466798220),(1609,127008023117899),(1612,1589806406348177440),(1615,279794095952418218034696757270),(1616,11437499272096421175334),(1618,9445872510600199233693),(1619,9298217483319410770074),(1621,2040033),(1623,1135036313882042570),(1626,8670987637573165375626),(1628,963870386017198219),(1629,101167351873674),(1635,12765709898993713274909),(1640,29319845722916825407553565),(1641,126458401571015),(1644,972895731106177177),(1645,1139536064882999453),(1646,1666456664415027250),(1649,1558357077675171922),(1650,837756402579406875),(1651,524335),(1653,1558361479949549659),(1661,986391134678106271),(1666,8191291205421135675531),(1668,37783211944482009621430304),(1673,98967590600768),(1674,8670969634721742938251),(1675,8191196629278802469006),(1680,1117019716348870822),(1687,1058449279075721355),(1690,995415378779332754),(1692,1008893738108059706),(1697,1013397337601654926),(1698,1026942225773822109),(1699,16980582622),(1701,1044962122311057576),(1704,968374535870103690),(1705,9187519004480523149459),(1706,1121521666105204940),(1708,1121521666105114777),(1711,11806479192865622130720),(1713,11806479192865622065184),(1718,842273746773524627),(1727,1135028616763613340),(1729,1026944424327389329),(1730,8191345281055142944907),(1731,8670969634721742692491),(1735,87421711761553),(1736,9445854496201421283481),(1741,968389379210002462),(1742,999910181239398539),(1743,127558852821207),(1745,10603585566),(1746,80274080784430),(1747,9150625516332097388717),(1749,921139219441970303187357958226),(1752,129207314808974),(1755,1117015863091470423),(1756,114910240571529),(1757,109412682432649),(1758,129206643695786),(1761,8412728729038447386839),(1762,1008925627905581208),(1765,1058471271455735950),(1767,8191178615430451536019),(1768,702614872478982169),(1769,8191075032089131860107),(1770,17181663391),(1774,8671005664617937617035),(1775,846818694760842776950768074774),(1776,1013430877135913114),(1781,8412728729038313152669),(1782,124806650757288),(1784,1026919682631073959),(1788,8191345281055143190685),(1793,103367622207080622914215958),(1794,9187491977931131117714),(1798,69823878640316744065187990),(1799,1121521114201645228),(1800,1139513522210095258),(1805,15705358383),(1813,11437373169657520111647),(1815,11806425149670160719904),(1817,11806208974138932191257),(1819,15033172015),(1820,1835104),(1824,123160268374046),(1829,8486213926217247629345),(1833,14905473674646081077292),(1837,6863017558368784269427),(1838,846779546430816403),(1839,102815008792721),(1841,1058467972988493971),(1844,1153045214161797265),(1846,633894217187867485655878836369),(1848,11437274089915626496022),(1850,77379665184065855451496660),(1851,12765583798204147130397),(1861,1058471271926030522),(1865,9445854489053589069977),(1869,11806461178467179749408),(1871,9298276025712023183453),(1877,13651113095329869389874),(1885,68915671624575129729958038),(1887,1825580289944514897476308764278790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8a147c28f0f45 0x27843d149499292 0x20e641c87a293c3 0x1e8a4f7c67b13dd) (w 0xe443d142d185a2 0x28de51b87a28723 0x1e8a43dc67b10f5 0x19ec1c144c5898a)) (q (w 0xc0618087a28707 0x1e8a36dc6db0f45 0x292c3d140e381c6 0x146e28d87a29497) (w 0x270243ac8750f45 0xb7c3d1467b8cf6 0xd561aa87a285bf 0x214a26cc4d90f45))) (q (q (w 0x168c2e847a38b4a 0x173e2eb85ce90a7 0x11522ebc8c91281 0x232637186038c06) (w 0x26344ac8703139d 0x130c2a8818d0cbe 0x180c37086950d76 0x2e446481230e1e)) (q (w 0x2d42728a17059e 0x119418c82dd017a 0x7dc04580310002 0x8404081f103d6) (w 0x2bc0988133049a 0xc6416782dd016a 0x1ef44c6408185b2 0xac44ac89cf1282)))) (q (q (q (w 0x255a045ce370cbe 0x253445789330556 0x20405789468267 0xd3c0c286e305ca) (w 0x7840ef40818e1e 0x1ac0aa80a8815f 0x16c40dd81b70366 0x6363988882830b)) (q (w 0x77e3ca8ab30c8d 0x1b02065c0cb0341 0x5fc0cf424d959a 0x78409e417f9612) (w 0x2f0423d89ca8557 0xf1c21d8c8e8633 0x32e403f8b888877 0x10ec1e085070982))) (q (q (w 0x10642e986cf0366 0x7a42d2815b0af2 0x11961228bda80ff 0x3440ca8d830b9d) (w 0x130623785ce832b 0x173a261c2870745 0x2434029808917b6 0x6540974089803e)) (q (w 0x39b20cac05317b6 0x121c0bd455183ea 0x180e2d184e31432 0x138a35dc40b1bf1) (w 0x16241e345a78b4e 0x1b3e0eb80088d83 0x22b2381c1570365 0x24dc49c8683024a))))) (q (q (q (q (w 0x377a092ca171112 0x363a19bc33703c2 0x284a29ac5350272 0x1b9427b84fb17c6) (w 0x163408e8a17027a 0x11ec29a87c489f7 0x2bc408e8983129e 0x11ec29a46838f9e)) (q (w 0x2bc434180af114a 0x4f427d83370f9e 0x4742ac8583142e 0x127446943378b1a) (w 0x78405785b1030a 0x1d6a24ec11d0376 0x253c3e284fb8b62 0x6ec19b80d7093a))) (q (q (w 0xcde2c6811d027a 0x20c424ec59711a5 0x253c05785358b5e 0x16340dd811d027a) (w 0x26544ce40af866e 0x4f405787c503c2 0x163c2c88337023a 0x78450d40af8b1a)) (q (w 0xcdc6e8894e866f 0xfb44d34337827a 0x74442384731b06 0x254c445886b138e) (w 0xcdc2c28711037a 0x74c44b43ed815e 0xd40da447390e6 0x6ec035884b011e)))) (q (q (q (w 0x1d0c1fd8d830b46 0x20f419b81bd08e6 0x16241f684731556 0x2be05783370b0a) (w 0x344c00d81d70275 0x1b042908aa28277 0x2bc0dd813b043e 0x2aa209dc0a90b0a)) (q (w 0x2a409d82250376 0x88c554413b815e 0x2a405781bb0276 0x6d62bb85f08277) (w 0x84210fc69717cd 0x234a111cca10efe 0x78c46942258fa6 0x22721f6c00911c2))) (q (q (w 0x39da1fdc9410c9e 0x227449585d7130e 0x15643f944739282 0x3a7c4cf45778fa2) (w 0x13c432d87d68b0b 0x229c5bd895e89e3 0x17c62b38af88b23 0x3362327c5a5122d)) (q (w 0x16ac57046838a22 0x1a5e48a89ac8b57 0x1ddc4704097812e 0x1cc652a80690d83) (w 0x1d0e2a187270941 0x1e6460895b00f1 0x1d6e0348a2b08a1 0x1eba3bbc5ad08ad)))))) (q (q (q (q (q (w 0x1ddc0348da5101e 0x2c623bbc4db016e 0x27f44ec877f91d2 0x1a2c2ea47bd8eee) (w 0x16b40dd8a5502f6 0xddc36147c58d2e 0x29d42ce8b2303f6 0x1be431d8dbd02f6)) (q (w 0x276458c844f12b2 0xec4a187c50cbe 0x27f403782b10f7a 0x16b405b80d70062) (w 0x22a43bb80fd09b6 0x27322cec69700b2 0x2c1c19583430cae 0x113c23a813d12b2))) (q (q (w 0x3f42d680d70cbe 0x22a43bb80b70062 0x12e41e083bf00b2 0x66c0df46578b3a) (w 0xac432b46c38376 0xec01980310d86 0x167425b84bb0eee 0x16b422b877700de)) (q (w 0x195e0a68c7c8b3b 0x1be64268845073e 0x199470d84150f8d 0x1ef618588568eef) (w 0x1ddc4078415118d 0x167605b84db0b3a 0xc232bc65713f1 0x1ddc6d2459d8b3a)))) (q (q (q (w 0x253432b89328eef 0x198662d86608caf 0x1f1605b820d0412 0x12841068be51559) (w 0x1f162ce80b70f8a 0x2dc3e2820d0c1d 0x294c24c460f8f42 0x1f1634b85a90af2)) (q (w 0x643e2873108ad 0x1f4e0dd85a90826 0x29540248ba70335 0x211614181bb0e62) (w 0x1b0e01d80330d85 0x212e01c80430335 0x173c23786c308ad 0x6ec141884b108a))) (q (q (w 0x34d424d84bb12d6 0x243a361c7d314fa 0x1f4e2ce860f12d6 0x24dc448826506c9) (w 0x2bc429c894d1316 0x11fc0a087570f12 0x1be400a865684cb 0x212c0d081f106ee)) (q (w 0xe4021803104ca 0x11dc06b8401082a 0x34d4454890f0d86 0x1f4c3a1849b0976) (w 0x68605b859d0c1e 0x541bb883f08ad 0x1ef4018830b12ae 0x199412a40159b3a))))) (q (q (q (q (w 0x27f441f88e906ee 0xc46ce801508ae 0x25545818254802b 0x1a44fe88e90cca) (w 0x226a12ac03108ae 0xc2c4ab893f0bd6 0x5423f814104aa 0x1f4c3a181a10062)) (q (w 0x34d424d84a10976 0x183c48786c301ae 0x5605b88a90b3a 0x1c20a0c6970eb5) (w 0x15f4745803b116e 0x16a420987431632 0x2dc2ce860f002a 0x16460840158d2e))) (q (q (w 0xf2423b8c4909ae 0x1a5c2a08a170826 0xfc403a8a548343 0x6439c857907d6) (w 0x1a5c2d481a10376 0x58c141828a80eb 0x11dc03a85530272 0x285c20985a90792)) (q (w 0x5427088a901ae 0x6860f8890280eb 0x150c1488aed0001 0x4e40d0847f04ab) (w 0x7dc2e74265834e 0xc2c44641f788de 0x212c0d0804111d2 0x1d7c13281bb0506)))) (q (q (q (w 0x285c0fb84d70faa 0x34d453e83c908ee 0xefc1ea84a10976 0xe7c01842658936) (w 0xa4626b8a168517 0x215a1b2c78d1872 0x72c30a447f8cb6 0x212c5548a7308fe)) (q (w 0x1a5c0dd828312fa 0x11fc436828a88ff 0x11dc2d18743142e 0x12ec1e084a11a6a) (w 0x22ec609428b8936 0x11dc48a80310d12 0xeb223fca1714aa 0x1e54099854196da))) (q (q (w 0x13414989eb06ee 0x141608653073e 0x2ffc01882bd03f2 0x1e4409b82d1155a) (w 0xe342ff861d0e16 0x15d43708d91164a 0x295412a847f069e 0xf5413283650516)) (q (w 0xefc1e084bb0972 0x1d453e849b0942 0xf24454847701ae 0x5427080b70212) (w 0x128417c404d8d2e 0x86410b84e1042a 0x1a5c05b8015009a 0x372c185880280eb))))))) (q (q (q (q (q (q (w 0x304c56180590272 0x85c54182150d0e 0x234c47081cf0432 0xd3c65d41338d2e) (w 0x4ce1e484770266 0x186c25c8b8b1ce9 0xdac252871307de 0x1d409985a91c0a)) (q (w 0x542708109009a 0x1a5c06b80b71152 0x546908660802b 0x82410a820d00ea) (w 0x5605b804d0f42 0x2c92026c591109d 0x1d622884570b46 0x2572099c9891319))) (q (q (w 0x2dc08641f993f6 0x1ddc2274255802a 0x2dc515888108aa 0x121c27084db0b5a) (w 0x2d52132c69704aa 0x1774607428b80e2 0x994145806e8527 0x994493845684cb)) (q (w 0x16b400a80b70526 0x1a3a132c25509c2 0x249c227428b81e2 0x16b44a18b251102) (w 0x136c2708265016e 0x203c373426584aa 0xaf612a84db016e 0x13842d68265076a)))) (q (q (q (w 0x6ac6d1426584aa 0x38dc2de87ed0ebe 0x86c5918583039a 0x18ec5e585590466) (w 0x1c142f080310aa6 0x1044153803b007a 0x279422c857d00b2 0x83431f41cd8d2e)) (q (w 0x28ac0e682d18412 0x1244242841113ca 0x5405b80d704ca 0x1a5c12a84e10b5a) (w 0x1df41e341cd9632 0x1a40a084090072 0x234a01cc6971456 0x1c4435c41418396))) (q (q (w 0x118c316895884cb 0x11bc6d1865f10b2 0x138406b85ef0062 0x16b40e68015057a) (w 0x13842f7436584aa 0xdae12a85ad057a 0x12dc410811b10a5 0xdac0bd8485090e)) (q (w 0x73412a84db06ca 0x1a5c05b8015020e 0x105436580748237 0x276410d828880eb) (w 0x96458c80751646 0x11bc0bd85cb0976 0x1c4438985ef08d6 0x138426d85ad0236))))) (q (q (q (q (w 0xaf408381cd04aa 0x5634b80b7002a 0x19aa03ac5cb0e19 0xc400a80b71812) (w 0x41c2d88074820f 0x29cc58c4075802a 0x1d422283d5020f 0x12d4233846b1546)) (q (w 0x30fc34b817b090e 0x5ec2438015016e 0x172c57640758d2e 0x7362d88ad48237) (w 0x3ec132845f0941 0x302212ac015016e 0x2dc132810b09c2 0x16c42e88b1904aa))) (q (q (w 0x5425a80750236 0x1d634b817b096e 0x95658c86cd04c9 0x96603a8015016e) (w 0x17542e98b8b14f9 0x2dc08581ed0b2a 0x6bc22a42898d2e 0x16c426d84e10baa)) (q (w 0xa2412c8075002a 0x96403a80150b62 0x17346ea8d3480eb 0x1d408285b1016e) (w 0x375453e41af802a 0x1d408280b7035e 0x5405b8255002a 0xf542508106835f)))) (q (q (q (w 0x1ffc604845f088a 0x11ac38887130b96 0x1a5c0bd84b708ce 0x540828a16820f) (w 0x6bc0838a1284ab 0x5405b8075020a 0x1a5c48e849a80eb 0x1f5c1fd898c820f)) (q (w 0x6be1d68e2f184e 0x6bc2df837d1271 0x1f54562879f0fc6 0xc046db8a2109a2) (w 0x48c22b8a730792 0x372c20a8ddd0942 0x95423b80d71632 0x4143a184590062))) (q (q (w 0x12dc25a8469016e 0x16c42cb83371456 0x1a5c00a80f900ea 0x104250877e835f) (w 0x6bc0b687c10086 0x2dc00a81050b62 0x126c0b68106835f 0x1d405b81af164a)) (q (w 0x19aa082c015020a 0x412083c031016e 0x41600a810700da 0x41400a86cd1631) (w 0x8b464f4105820e 0x14f446587c70062 0x35c3f58935101e 0x136c00a8105016e)))))) (q (q (q (q (q (w 0x31541138070835f 0x6bc20a81051622 0x42e08280b70216 0x85c10a821905f1) (w 0x2dc20884150942 0x1a5c00a810b01f6 0x1a5c624810b9632 0x8342ef8394835f)) (q (w 0x1b410b82150432 0x42c00a80b7035e 0x8b60828c0e835f 0x35c1e484e10521) (w 0x3a2c1ca425588ee 0x83410b82150432 0x2dc0d7816f02da 0x29ca0b7c697002a))) (q (q (w 0x8741198d211a8e 0x82450a842705c2 0x2c641e088e90bba 0x126c1df83d5035f) (w 0x16c405b84e10942 0x5bc0858105002a 0x115c036820c82df 0x5bc2d880b7045a)) (q (w 0x1eba116c0150216 0x8b61168031016e 0x42c0b785b11865 0x212a085c22d002a) (w 0x11b44ce8b870976 0x11541d28763066e 0x16c465c84e108ae 0x42c0dd810500ea)))) (q (q (q (w 0x1a5c00a810700da 0x5be0dd8c0880eb 0x5bc1ea8445035d 0x2dc250849b077e) (w 0x1d407d81070b62 0x1d6082810b002a 0x42c0dd85b10a01 0x34120b7c01500da)) (q (w 0x41c036816f00ea 0x42c0dd80150b62 0x13742858a32802b 0x21a203ac6970b5a) (w 0x1a5c1e34037806e 0x42e34b8aa8820f 0x15fa0b7c697141d 0x1a5c0bd41af8d2e))) (q (q (w 0x8b634b8b7e82f7 0x2f6a12cc6971465 0x1a5c47742898d2e 0x1e34b80068523) (w 0x3552002c6970009 0x1a5c4ed42bd8d2e 0xdae34b8d4486cb 0x1d721bec6971ab1)) (q (w 0x1a5c2b2438d8d2e 0xed634b85e2873f 0x28c21e3c69719b5 0x1a5c62443ef8d2e) (w 0x114634b8b5c8813 0x360a22fc6971745 0x1a5c550446b8d2e 0x124634b8e0c88ff))))) (q (q (q (q (w 0x1882250c6970b0d 0x1a5c31344b98d2e 0x136e34b8eba89a3 0x111a26ec6970ad5) (w 0x1a5c05644478d2e 0x138634b87f8815b 0x206a163c697058d 0x1a5c5c545018d2e)) (q (w 0x15ae34b8dea8acb 0xd422bfc6971219 0x1a5c47f43518d2e 0x164634b89108b0f) (w 0xd4a17cc69705f1 0x1a5c17743538d2e 0x165634b89c285df 0x15a2cec6970e65))) (q (q (w 0x1a5c4c040578d2e 0x178e34b8a2a8b97 0xdb2153c697054d 0x1a5c1b4436d8d2e) (w 0x17ae34b8df086d3 0x1b5211dc6970475 0x1a5c043460f8d2e 0xea634b83a8810f)) (q (w 0xc6a30ac69711f1 0x1a5c6e5431b8d2e 0x189e34b88848c43 0x289a316c697146d) (w 0x1a5c24f463f8d2e 0x126634b8498893f 0xeca329c6971d15 0x1a5c34543b38d2e)))) (q (q (q (w 0x10ee34b843a8caf 0x119203fc69700fd 0x1a5c04444658d2e 0x65634b81948113) (w 0x180a2a8c6970aa1 0x1a5c4b646038d2e 0x1a1e34b88708cc3 0x44a345c6971b85)) (q (w 0x1a5e2118111143a 0x1b0e62580150849 0xd7c62342bd857a 0xd7e1998e3312c2) (w 0x41a117c333045d 0x29742ea46cb8d52 0x1be62ee86528dab 0x2402382c5dd18a9))) (q (q (w 0x8b2399c9670cbe 0x38c38642ad855a 0x13f239cc5ad01c7 0x4e44b244fd8b62) (w 0x41606b8105034e 0xd9636183651549 0x9623a1cd2f06e1 0x168c1e986c30a0e)) (q (w 0xe341df829084b3 0x17cc032864d0fb2 0x26a412785dd0d1a 0xe32032c7191132) (w 0xe362d183bf0fb2 0x1c3418f86f30d1d 0x126c08384e90c36 0x18f43168065071a)))))))) (q (q (q (q (q (q (q (w 0x26a444c85dd0e32 0x19600185a30526 0x188c18fc3bd14e5 0x1142ef8a9b0d5e) (w 0x26a412785dd00ca 0x2a22032c2931132 0x9b416e82210f6a 0xfe45dd8a4b040e)) (q (w 0x168c44c82930bba 0x93e2d187d900ca 0x9b650a82dd040d 0x180c52c86f30e19) (w 0x93c38c863d0c5a 0x168c032826d0fb2 0x1962ee88990526 0x177431e83cf020d))) (q (q (w 0x1054103424f80ca 0x177432c821b1a42 0x177431e88e90e32 0x369c32c42079956) (w 0x18f438c820705ba 0x17741278a15077e 0x41a103c0a31956 0x194127c3cf080e)) (q (w 0x369c40c42939472 0x99438982dd05ae 0x168c22285cd1076 0xefc25f8a15141a) (w 0x177451c80450526 0x29ca149c20700ca 0xa4c31980a30782 0x28c18f42d7840e)))) (q (q (q (w 0xc7e10382930c66 0x8cc10e87d90d79 0x2ffc05189791496 0xf4c52c81070872) (w 0x19418f85a30bba 0x1af2119c2d70526 0x348218fc21d0c3a 0x2964304831f05de)) (q (w 0xa1416b83d30466 0x19410380a30526 0x1f0c0bb40658bba 0x1ccc06c80da82ef) (w 0x36e1c98e5c81b3 0x199a103c6730939 0xaea119c61d069a 0x173a142cbeb050e))) (q (q (w 0x73c4af42878af2 0xaee13582088527 0x257a16bc46b0b9d 0x2d7c16842ef838e) (w 0xaee34e82ba85a3 0x17b218fc4950411 0xe3608e81bd0c4e 0x1492064c4890191)) (q (w 0xba2222c1e71062 0x313c18b8e2b0056 0x1ccc3af8785187a 0x211c0e288ae85d3) (w 0x9120e2c5ed10d6 0x168c1cc449d860e 0x12fc0c7452592d6 0x1c2c4f080710b5a))))) (q (q (q (q (w 0x2c6431689d8897f 0x25ac2d185ad1b8a 0xd3417386e28bdb 0x2502173c70b0bda) (w 0x1f5c4cd89590f4e 0x17ce2d684ab122a 0x17ca301c55f12ed 0x17ce3858bb30d2a)) (q (w 0x12aa304c5dd18c5 0x80c390461d897e 0xccc40a831308fa 0x184a101c38501c2) (w 0x20a458c82030c12 0x1fb43f18785158a 0x25cc39a85e904f6 0x1a5411b84f70c06))) (q (q (w 0x16b450b870b1766 0xb9c2f9813d06b6 0x25ac2d184bf0bda 0x38e408a861d0a4a) (w 0x156c62e41158b46 0x230a101c7330aba 0x74c471423785de 0xb9e0ee8b2684f7)) (q (w 0x16b4083862d07a1 0x16b418f84e485df 0x192c2038a38863f 0xe162ee896305de) (w 0xc24a86db0521 0x10b44a042918bba 0x273c4ac892b139a 0xbbc24384e487a3)))) (q (q (q (w 0x2ffa177c5ad0c5a 0x8240228a390872 0xbbc31e85ad0522 0x2d541f740458bba) (w 0x125428d42918bba 0x1141488209063e 0x1774177863d0b5a 0x35c1f74045870a)) (q (w 0x2acc7158315142e 0xa8c14e83af0f2a 0xac464c429180b2 0x266c22c85e30b7e) (w 0x14440b7850b13fe 0x25ac21283d309da 0x3740768879142e 0xa440c1892b01ae))) (q (q (w 0x2764231892b1632 0xc7e0f3869a85df 0x21040e38e5f1179 0x19458c438590f2) (w 0x3b41488242885b 0x13bc350811e8487 0x1f8c2de897307c2 0x157c3ab89eb159e)) (q (w 0x1d0c58c43e18e66 0x10e61bb892b13ae 0xe2c44d815910ed 0x4e45f78aaf0c52) (w 0x1d7c3f2855f0b5a 0x5663f18a950fda 0x219455d8ceb151d 0x1bac1bb837f0d2a)))))) (q (q (q (q (q (w 0x2b3c3f18a950de2 0x54547438b8fca 0xddc37784878d2a 0xb6c0ac8abb09aa) (w 0x28841c587e5159e 0xa5c01841598abe 0x358c11e827714be 0x564432837f1abe)) (q (w 0x157c186838b0bd2 0x1cbc3cf8a210556 0x13c42dd41598fda 0x16b451082ab02b2) (w 0x1d820acc55f0b66 0x8b413f42978bc6 0x115c22784e300d2 0xe2e0e3895885b7))) (q (q (w 0x9721fcc3d307f1 0x4c2278c6c30a2e 0x14440f988c504ae 0x10f42074131818a) (w 0x102c168826b1a2a 0x2db41998a0084af 0xaec2dc892b0fda 0x11646de88790556)) (q (w 0x13b428b86d70b0e 0x25643618407154a 0x1c34389899b0abe 0x95c4c68d47139e) (w 0x17740218ca684af 0x1d52021c26b11d2 0x273c45e8a050d3e 0xaee21585f68557)))) (q (q (q (w 0xaac168c18905e2 0x2b3c3a8869f11d6 0x273c5e9823d0eae 0x27ac3ca8849113a) (w 0xaac13b88bd0352 0x6a44f587951092 0x1c8c7294277917a 0x4420f802d04fa)) (q (w 0x14dc0c486f1014a 0x1d4456781a7198e 0x1e543cb89eb152a 0x171a008c7330ace) (w 0x159c6638537014a 0x1d4c41582d0814b 0x159c05287df152a 0x26c210862a814b))) (q (q (w 0x2a540c481870a6e 0x1bc4419882b0ea6 0x1bc204dc567014a 0x2b3c0c482f10576) (w 0x26c0d387570ea2 0xc4154806300c2 0x445e98849047a 0x273c34f856704ee)) (q (w 0x227445e862511d6 0xd744854011931a 0x250445e81390dd2 0x28140b885d7113a) (w 0xc40af816912b2 0x27641c88b188137 0x5a65028958814b 0x26c0c3c9651631))))) (q (q (q (q (w 0x175c2a04189892e 0x1a4211ec1eb03ca 0x1d5c1608acf106a 0xe040768be10492) (w 0xaa6177803084fb 0x61a155c4630d8d 0x256215dc09b017a 0x271445e42d191ba)) (q (w 0x1644cd8c4f05e3 0x22f4227840902f6 0x11dc24684d70792 0x1cb42d4809b0aae) (w 0xd7645e80ed1872 0x25ec1ae8411100d 0x16f44cd435d9256 0x1b82205c45902f6))) (q (q (w 0x13b434485ff06a2 0x133c2b28caf134a 0xf241e7845f09ae 0x6ec140840b089e) (w 0x1bf40d98cfb11ea 0x2dc24680bd0ab2 0x155c2a9867b08ee 0x25ec0c4809b0006)) (q (w 0xd743f48c390b52 0x104415d88f486a3 0xaee04d800306a2 0x266c42c81e312b1) (w 0x27940bd846d0816 0x1cbc33b4351879e 0x273c409863b0702 0x6bc342889d0866)))) (q (q (q (w 0xd442ec8447020e 0x25042d48003071e 0x123423b85590312 0x247a1a8c09b0a7e) (w 0xd9423b83510bb2 0x398c2088965071e 0x16a404d80031632 0xd460c489410586)) (q (w 0xc03786211631 0x8ec194435d8136 0x1e744ec82bb0922 0xdd424980b70a82) (w 0x2dc42088b2106ee 0x2f41ae8bd50136 0x10fc4f242bb92b2 0xe0623b8b190c42))) (q (q (w 0x32ba207c06b0b55 0xa040ff83830dfe 0x1724208876d1cc6 0x26c00188f506e2) (w 0x2f405b85a90312 0x91414481f68503 0x5a41c2899b0af2 0x103c45e838105e2)) (q (w 0x2dc04d85e312b2 0x124c4bd80b1091a 0xaea140c2811256 0x26c140835d186e) (w 0x30da140c0b70b52 0xd444ec42898136 0x2a1c20542bb8502 0x181419589e5164e))))))) (q (q (q (q (q (q (w 0x24ac14483290646 0xaec03785e10ab2 0x2c64310838f1cc6 0x16a404d800312b2) (w 0xc405e848d016e 0xa2642c81890502 0x25640b48ce504ed 0x156422f83cf088e)) (q (w 0x279402c806b0bc2 0x1044310838f1cc6 0xa242f18b190c4a 0x26c001848d0502) (w 0x26c0c385a90312 0x61e04481948137 0x11ca0c4c1df11c5 0x7b444e899b028a))) (q (q (w 0x6560d9835b03ca 0x26344bd847b01e6 0x50c20141df8136 0x1e5454a85f10a66) (w 0xc2c6a389cf1092 0x11744dd87b916da 0x1d342b885bd09de 0x266c42c889d1482)) (q (w 0x2eb438e81bb03ca 0x11ec0ef894115b2 0x256404d898d1356 0x29da13bc73312f6) (w 0x15c46a388f100e2 0x7944cd88591482 0x2b645d6871d0376 0xa0604d80030fea)))) (q (q (q (w 0x2a542018bef139d 0x2c643ca82630a8a 0x15043f087f100e2 0x26ec3dc803116da) (w 0x5144d5885908ba 0x13bc2da873303b6 0x164c2de85bb139a 0x175c4ac8a4103b6)) (q (w 0x98e4c68941113a 0xa2658c806513b1 0x98c4cd81ed0365 0x98e14080f30136) (w 0x303a140c5210afd 0x19944de85dd196a 0xaee01880031632 0x3cc131cb2b04c5))) (q (q (w 0x150213bc27712f6 0x2eb4405818506ee 0x256403582bb01e6 0x6ec11e42bb8f3e) (w 0x256415d8d170362 0x6c63f6879f01e6 0x1a245b68d471091 0x2eb438e81bb03ca)) (q (w 0x77c202894115b2 0x1f8c3cf8ac50362 0x26c4c682770fda 0x30c20efc97b12b2) (w 0x273c424869f083e 0x1a240a18d470c56 0x29043cd8af90a66 0x6140f2899b113a))))) (q (q (q (q (w 0x23ac04c8ad9175a 0x25ec23d895901e6 0x50e399809b131a 0x19940a181951281) (w 0x26c4c6847b0cc6 0x24ac0ef80ef01e6 0x50e54a803112f6 0x25ec07981b104c5)) (q (w 0xcb41c382b2832b 0x150415a85bb0b7a 0x23ac3ca87e3164e 0x1ccc42c80311356) (w 0x6c40a181948363 0x7b444e899b1482 0x2db456b81bb03ca 0x3cc4ac809b0b6a))) (q (q (w 0x27620a1c97b1256 0x6c60798195884a 0x1fa42dd889f1481 0x118c0f18b270f3a) (w 0x13b428885171336 0xc42da88590362 0x3cc4ac809b0286 0x334434e85d68287)) (q (w 0x22744ac84ed0252 0x266c0ca809b1482 0x2040c689ce8253 0xb3c72d847b1282) (w 0xd3c16082dd0cf2 0x26c4c680030142 0xddc1b885d68103 0x2564001868919a2)))) (q (q (q (w 0x26c4cd8a41113a 0x13b423d83fa832b 0x28404082dd0cf2 0x2db4094897b032a) (w 0x3cc4ac898d0006 0x22742db81eb0376 0x20b44cd87811482 0x1f6a040c09b0286)) (q (w 0x76c3b285bb0fd2 0x256444e89411482 0x8d2094c9cd0bae 0x1f6c3ee8af9085a) (w 0x256404d8941131a 0xca442d81550bae 0x21620a1c0b90272 0x25ec0a181d700d6))) (q (q (w 0x227419186830696 0x4a44cd8d4312b2 0x216c0aa80b90142 0x26c04081390176) (w 0x42c4e7414381e6 0x266c0f681430ace 0x3cc4c680a10252 0x216c05d80b90272)) (q (w 0x2040aa889d0136 0x273c2e5899a8253 0x26c4c685671482 0x50e0408155113a) (w 0xe44161847b0319 0x26c4c689d91632 0x2a044ec41959282 0x273c0ca897b0363)))))) (q (q (q (q (q (w 0x227442d81ed0216 0x4a4495808102aa 0x6c404041df8286 0x11ec23941b192f6) (w 0x25240ca89ce846b 0x175c37d89cd046a 0x216c09c898d12b2 0x6c4495889d0136)) (q (w 0x77c4cd815505a2 0x16c404081290286 0x4a608080448103 0xf2417389f306e5) (w 0xc44958c0f0666 0xb74145808a8287 0x21640a1870d1496 0xc2c43c81e712b2))) (q (q (w 0x25ec01885b100e2 0x266c040812909be 0x26c4ec8b1900ca 0x9ec4a0408b8376) (w 0x282c52589590656 0x50e04088790136 0x50c4958191181d 0x1fb43f1879f158a)) (q (w 0x22c44e8a410b76 0x25ec03888790376 0x266c040812909be 0x26c4ec8b1900ca) (w 0x29040ea85ba8117 0x123c06684c88287 0xce45c6824f0d2a 0x25bc4e685291852)))) (q (q (q (w 0x16ec4e785590a8a 0x20744c6800312e6 0xdcc56287e30286 0x21e44bd8c0f0792) (w 0xe442d885b71256 0x1944cd812909be 0x22c17f809b0102 0x2c6403880651336)) (q (w 0x22e040809b13b2 0x20341d783431b55 0x5c3ea87cf0f3e 0x1da43b78817040a) (w 0x1ccc23089bb0f56 0x4846a389cc802f 0x273c4ac82b1002e 0x1e6c2ae855b0abe))) (q (q (w 0x2164018830b0cca 0x11ec43c89ab11d6 0xbfc4bd84df0b62 0x26c4c680810116) (w 0xccc63840178e66 0x20544ac82c30faa 0x397c49589a51282 0x21e42d880170ce6)) (q (w 0x22c4bd847b0102 0xb9a00bc09b131a 0x2a345f341218666 0x1e7c09089588323) (w 0x13b420287d50243 0x26c4c688790cc2 0x16942db89a51256 0x7a4018808102aa))))) (q (q (q (q (w 0x6444e6419590b2 0x6540c8c7130e22 0x16940f485b71256 0x26c4c6847b02aa) (w 0x266c04088790116 0x5546c7897b002e 0x93c5218c4c802f 0x11bc39d806b134e)) (q (w 0x16940f789d91632 0x35c0b3874e82ab 0x7542d887d107f6 0x5544cd87d71482) (w 0x22c4bd847b0102 0x55600b809b131a 0xabc0b381fd0b6d 0x266c3eb85b107f6))) (q (q (w 0x26c4c6897b08f6 0x20443c885903a2 0x151c1914195913a 0x273a0d8c2d90146) (w 0x1e540518a950be2 0x175c0a289590a82 0x263407f81b11282 0x21640e8897b0136)) (q (w 0x65444e808110f2 0x516045801702aa 0x51449581910e19 0x25ec23d808110f2) (w 0x6542d2809b131a 0x516045801702aa 0x273a0d8c79f0a81 0x6c43ef85f10f6a)))) (q (q (q (w 0x4e442d89590bae 0x7440ca85a5028a 0x5c44e815510b2 0x21e404d898d12f6) (w 0x2c4200bc08b0102 0x51622983ef080e 0x1384233877b13b1 0x172406541558202)) (q (w 0x2a945c283590e12 0x273c2ac84591a8e 0x1fa44b985bb0b7e 0x7f411882e70f3a) (w 0x13b42db83290656 0x109454080bd0f6e 0x216401889d917da 0x21e404d898d00d6))) (q (q (w 0x266c4ac85af0102 0x5c0808155030a 0x32c1f789d88197 0x3372065c0170202) (w 0x27645f68c5508ee 0x11d412b8a10832b 0xdd431a8aa514ae 0x315424480bd02aa)) (q (w 0x2c64035880f17da 0xc0b381b913b2 0x40404580810136 0x55606580170b5e) (w 0x127c409812110b1 0xb0c01889d9032a 0x32c49581551282 0x21e404580170202))))))))) (q (q (q (q (q (q (q (q (w 0x144427240178102 0x32e4bd80f7092a 0x15c04a80890125 0x71c154409588de) (w 0x48614084988203 0x12540ff83050d21 0xca44bd824b170a 0x22f406b80df0646)) (q (w 0x55643c82dd002e 0x19820cac09b0511 0xccc32841218242 0x6e602a80308363) (w 0x26c4c68017117a 0x4820eac9591282 0x77e43c812183e6 0x1c3438986a51399))) (q (q (w 0x263406b80f510f2 0x65404d85a312b2 0xe5c11d837483df 0x2c643a18d6d0646) (w 0x7bc0fec2d902ba 0x27c40fe41ef83aa 0xc0ea81ef12f6 0xc0ae877283ab)) (q (w 0x2db445d897483df 0x292211ac8bd0062 0x4ac14641d583aa 0xe8c191846f03ee) (w 0x66c58480b913ae 0x3d40c38097018a 0x71c43c83470376 0x7544be8959117a)))) (q (q (q (w 0x170419740b9802e 0x25f426880b90afe 0x71c43c80f5018a 0x256400b88bd03aa) (w 0x203464540b98b46 0x275c3e78a8d1282 0x148c2328701139a 0x24ac00b88bd09da)) (q (w 0x11ec04b80c50172 0x4ae04d898d032a 0x11aa0cbc5c3032d 0x9440cb85cf13de) (w 0xe5c0ff801d026e 0x61c28f419783e6 0x61e0f980c50b32 0x65c0ff80f70261))) (q (q (w 0x36c35b8187072e 0x3140ca809b02ba 0x13440f9831b012e 0x176c16b40db8b46) (w 0xadc3c7897b0ab2 0x250403e837f0586 0x22f404d898d01b6 0x273c05c892b002e)) (q (w 0x7cc18d89cd151a 0x168c4ac8195012e 0x1444095897a81b7 0x2a3415540db81b6) (w 0x1c04562881d0216 0x148c4bd89cd08f6 0x26c4c684ed0a22 0x2e44958017117a))))) (q (q (q (q (w 0x173a095c1f3032a 0x19420c3c58b136a 0x12840cbc95908c6 0x216405c8017117a) (w 0x31409581871712 0x7cc0ae80db0006 0x22f405c892b01da 0x25f44434187802e)) (q (w 0x65423d80db0ab2 0x2e449580ed131a 0x5c45e81871282 0x2d844e741d58136) (w 0x1c444ac846312fa 0x25040ea88530e26 0x5c45e80ed030e 0x7cc05c892b032a))) (q (q (w 0x16720c3c12b01b6 0xef41fb83f1105e 0x8646281310042 0x4ac0c3897b01ee) (w 0x65a06dc1f301b6 0x2e44958a350e26 0x4ae00b88bd01b6 0x1684116856b154d)) (q (w 0x21642d0812b0cc2 0x87c25089cc8257 0x2e4495858d139e 0x25ec23d80db10f2) (w 0x26c4c681950256 0x4e40668b88830f 0x174c395846702f6 0x10143ea85a30ebe)))) (q (q (q (w 0x6440c3885309da 0x2164095897b08f6 0x65404d898d0006 0x22f406d8a3510f2) (w 0x33605c892b002e 0x1654095c5a30d45 0xffc02c85a308de 0x263423d8191117a)) (q (w 0x5c45e838b09da 0x21e405c892b019a 0x39a404d819501b6 0x26c4c6847b0322) (w 0x21e405c892b032a 0x22f20c3c0cd01b6 0xc6c4ac80170202 0x3340c3897b0b42))) (q (q (w 0x33606d88790172 0x7d44ac81b110b1 0x36c43c8a35019a 0x5c45e80b91256) (w 0x11bc03784568173 0xf2438885a30b9a 0x273c2ac840109da 0x2be449e840509ae)) (q (w 0x2634001847b0be2 0x2afc3ab8af1113a 0x2e436281a70eb2 0x33600b88bd0136) (w 0x14040378471089d 0x1b0c12c83d3045a 0x25ec2d089d91632 0x5a400b8003019a)))))) (q (q (q (q (q (w 0x2762066c0170172 0xc51a8511101e 0x22f406680ed12f6 0x113427240cd802e) (w 0x89c6a9825c81b7 0x1b14008869d0dba 0x2564502809b117a 0x1544a04101802e)) (q (w 0x281445e898d0062 0x26c00b8959139e 0x2e4066892b0202 0x21e425289cc8203) (w 0x2a7406f8695151a 0x4044bd847b13ba 0x22744c689cf0ace 0x281404d88bd0d8a))) (q (q (w 0x2e4066892b12b2 0x174a080c0a3002e 0x168c388859d0b12 0x61e07689ec82d3) (w 0x22c44f681551255 0x22f4362810f0686 0x5c08082830136 0x1c4434f8713139a)) (q (w 0x55657689590172 0xb741a380711511 0x24ac23181868323 0x21e4065819112b2) (w 0x2564141869f02aa 0x2bb438587130e22 0x26c05c86c50202 0x250205cc017117a)))) (q (q (q (w 0x201401885430742 0x1e544f587870352 0xc8c195834b0756 0x25640e782dd068e) (w 0x2e44cd8017117a 0x180422040cb81ea 0x2820aac45b150a 0x662050c0f505ba)) (q (w 0x8d40f88051014a 0x5c45e8959039e 0xddc06280b91336 0x278c19580a10196) (w 0x1c40bb40a5945a 0x32c05285d709aa 0x26c00180f50142 0x37c2b740a1802e))) (q (q (w 0x21e44cd897b0fae 0x128c0718428814b 0xb406c87cb0902 0x1d7c54a81a90a6e) (w 0x15bc5fa87ed0fc6 0x40c53084ed0286 0x29426585ad092a 0x23ac04c889d1482)) (q (w 0x25640e7809b131a 0x2e44cd8017117a 0x2c62052c0a110f2 0x1ce421489d91452) (w 0x16b424a810314c2 0x80a065c0a10172 0x2e3440486c907ba 0x281c4d589cd0686))))) (q (q (q (q (w 0x1f8c4b985bb0eb2 0x73c4bd896113d6 0x383c0aa832481b3 0x1a4c1478a85016e) (w 0x7bc4a0833b01b2 0x16ec4b98559139e 0x25844f587950fc6 0x294065897b0fae)) (q (w 0x25640e780a110f2 0x22f404d898d05ba 0x28605c899b002e 0x1c0416084770d25) (w 0xddc276894106c6 0x1a9c2b68301194a 0x29042af89cf0e1e 0x1d5c3c4898d0ab2))) (q (q (w 0x1c82052c759157e 0xbac11c8477110e 0xb041d583af0d26 0x38ac2aa895904e6) (w 0x15d4184832b03fe 0x26ac475870f13c2 0x1e543ac872901da 0xf8205bcc3d13d6)) (q (w 0x200440b8649041e 0x107425687ab0c52 0x13bc05b89cf17de 0x2a2c27687d709e6) (w 0x2b3c3f180a50b76 0x30f43ab89eb15e2 0x3b44cd898d1356 0x29639986bf12f6)))) (q (q (q (w 0x266c04d8099138a 0x22f4050892b0172 0xbb410140b7802e 0x1f8c36385bb12e6) (w 0x1d644f583d9140e 0x30f460a8bdd0aaa 0x256423181cf01da 0x32e4e6892b1356)) (q (w 0x26344bd80b70d12 0x266c00b88bd0136 0x80a05bc0a10172 0x16ec4b982ed07c6) (w 0x281c3f186c70d92 0x2f74606875913d6 0xd8c4a040d9834e 0x80c16087f505ea))) (q (q (w 0x16fc34a83e30d22 0x281c3f186c70d92 0x1d5c3ac89eb0f12 0x2dc24a89ab0006) (w 0x2e44cd855f139a 0x512071c09b131a 0x16406b85bf08b2 0x17ec2a489bc81eb)) (q (w 0x1a5434882c10622 0x1e1450386c70d92 0x16407a87ed0fce 0x5bc5da80e30352) (w 0x125406b84e50a16 0x36406e88790b5a 0x263405c899b139a 0x5c45e89ab0136))))))) (q (q (q (q (q (q (w 0x38e05b80a11256 0x28f43df841b0805 0x2fb443c872502de 0x374074802d09ca) (w 0x69c0d4853701ae 0x1fb43f1875f152a 0x263447580990b76 0x2e44cd8017117a)) (q (w 0x38a016c7330136 0x16b4495802d08c6 0x271405080b7092a 0x2e44cd8017117a) (w 0x38e07b84e4805b 0x2e401684ed13ee 0xb605b84950b5a 0x1f24578841d0a6d))) (q (q (w 0x69c4ee8a8b0eae 0x72427f85030abe 0x3dc3498879139e 0x13b427280d7016a) (w 0x22f44c689ab0132 0x132c05c899b002e 0x26c05b84950b5a 0x22c44ac4099805a)) (q (w 0x15644e7856d06ee 0x27ac3f185bb12e6 0x2d60e480dd034e 0x2d443c851701c5) (w 0x16b424a802d0132 0x2634050892b016e 0x266c00b88bd0136 0x1ccc391402d8172)))) (q (q (q (w 0x28639983ba8133 0x236205ac7330f55 0x1ccc3d640b78e66 0x3d6399871681d3) (w 0x1e6a0a2c7330e35 0x1ccc29541558e66 0x61e39983a682ef 0x47a0c8c7331d7d)) (q (w 0x1ccc039411f8e66 0x53e399814e80e7 0x26e20cac7330961 0x1ccc00641978e66) (w 0x6c63998950801b 0x1c320eac7330d2d 0x7ce38789d3097e 0x278454883550e19))) (q (q (w 0x12f425b8a0d11aa 0x1a9c38785b31906 0x27620fac1f30ada 0x63a107c5130d86) (w 0x163c1e3820f00e2 0x273c0f9856d03ea 0x1c431b418f8a5e 0x338c62c41f39632)) (q (w 0x296455b83c108ee 0x190426e41f58a5e 0x7d434a86a90dd6 0x276458c8071063a) (w 0x1f8c54a855f0dca 0x63c4b987e5159e 0x2c642a18704831f 0x63c0fac5ad13b2))))) (q (q (q (q (w 0x22f43628010831f 0x73c45188bc8023 0x266c4ac88dd05fe 0x273c0068858841f) (w 0x143c05684691336 0x26ac12e8c6d0c1e 0xc44ac81f511d6 0x17bc22c86c3117a)) (q (w 0xf4c4f881030232 0x10546de82da801b 0xe92056c22704d6 0x974006860f0076) (w 0x1b0c1e985ef015a 0x71c0fa80150232 0x40c43c8959117a 0xf9a006c98d13e2))) (q (q (w 0x69400c40ad8b52 0x70e0e187788033 0x276210fc5a50c7d 0x273a006c0fd001a) (w 0x2b044b9814303de 0x26343618bed09da 0x1b1207ec9d903ea 0x16456081a903fa)) (q (w 0x276436183ef17da 0x7d407e87ed0ebe 0x1b0c5608bec81fb 0x266c08089d90287) (w 0x27fa07ec1f501fa 0xc113806f0bc6 0x50c278850b02de 0x27641e986c307de)))) (q (q (q (w 0x7d42d6800d01fa 0x29040aa400d917a 0x23ac00880a31336 0x344bd8959131a) (w 0x3f61858b190bea 0x383c19586f51399 0x9ac4e78ca70922 0x1d0c3f5839b072e)) (q (w 0x3f44eb843903fa 0x3f64ac830d1632 0x50e04d87270fd5 0x22dc302803b0af9) (w 0x27642098b190ca6 0xa745fd41a98b52 0x50c0d48a7083df 0x50e4c6809b0fd6))) (q (q (w 0x5b41e180150aad 0x2c620fec4130b52 0x175c3b38859052e 0xc409c8959117a) (w 0xa0c24585430cbe 0x16a401881fd02c6 0x1e4c09f81268473 0xa0c0a888a90606)) (q (w 0x104c20441278062 0x2c6453989d8827f 0x16a420985530b06 0x1dfc093423d877a) (w 0x4fc2a18059007a 0x7f42d48413047a 0x41c21e81f2824f 0x154c2ab848b024e)))))) (q (q (q (q (q (w 0x17ba093c5a90826 0x104c4ef423d879e 0x92e2d481270076 0x10dc08380711419) (w 0x92c209803b08a6 0x150c001816302ea 0x49c11c85a903fa 0x2ddc0828142824f)) (q (w 0x19944de8b190dd2 0x14bc32f8941117a 0xec09c81270826 0x2884026803102da) (w 0x11bc02b8092809b 0x6ec15281bf037a 0xec01a816d009a 0x227403d8858809b))) (q (q (w 0x197c02bc9591282 0x1b401882b11b46 0x13409f805900d2 0xef41e682da809b) (w 0x1ee20985a90766 0x22da082ca69089d 0x49c20980030b52 0xb920a1c04d02c6)) (q (w 0x7ec191819f05f6 0x89c6cf84f10db2 0x12d46c3817b002a 0x1ec034803300da) (w 0x2ddc3618365154a 0x1340b189d90286 0x49c20980030b52 0x1c9c1b289d88067)))) (q (q (q (w 0x5cc2098553024e 0xce019804d8b52 0x540d782c70209 0x22dc2ab8553064e) (w 0x49c20980030b52 0xfcc2d3407b8066 0x29e40d783cd08aa 0x5453741058b52)) (q (w 0x16a45bb81050a9a 0xcc09384130006 0x41603d803b009a 0x5400181a90e6d) (w 0x49c02681050a9a 0x6ba026c4130b52 0x1ec01d804d13be 0xce01984130b52))) (q (q (w 0x136076886d1879 0x12d425d8a93147d 0x6ec06a867480f7 0x354143873081ab) (w 0xf5466983bf07e2 0x4340dd80690892 0x4fc03680330006 0x1b4001873081ab)) (q (w 0x1f140e24105827e 0x6ec09f806d00d2 0x1a40df810501aa 0x8f206ac13f00da) (w 0x154c2d4856508fe 0x4fc03684130b52 0x1b400180d50e62 0x12140bd40d5827e))))) (q (q (q (q (w 0x195c51d854f0ba6 0x16a40dd80d5020a 0x4fc03680690826 0x17841538e1a81ab) (w 0x104c408855306ca 0x23f2082c5a90062 0x2c444d783c90caa 0x35409f80590062)) (q (w 0xc45b8033142e 0x16a42ab8477020a 0x4fc03688a90826 0xf447489d881ab) (w 0x41400188b701aa 0x3562d48413027e 0x21d417082211645 0x17841d4839d0af6))) (q (q (w 0xa9c31d8db11bba 0xcc20980030b52 0x3540b9803b0082 0xa0a082c0311c36) (w 0x43606a816d02c6 0x49e06a816d1151 0x104c2d483a903e5 0x226a09fc0d50076)) (q (w 0x198c49489c904fa 0x50c331893e8287 0x122c2288afd0ab2 0x5cc0b18031027e) (w 0x2ddc50b85a913be 0x49c08680330076 0x354020841311d2 0xb0c124413f820a)))) (q (q (q (w 0x2a2c44989391342 0x11445128c510ab2 0x4e4076804d08ee 0xf244ef817302c6) (w 0x434229845908ae 0x2ddc50b813f024e 0x2c64020863b0752 0x41406a803b0826)) (q (w 0xcc01888270b52 0x16a473184828067 0x2ba4019820d0066 0xa4c46140418b52) (w 0x3d405b404d9342 0x3561898699058a 0x72c2bf82d710bd 0x21f4288895f10c2))) (q (q (w 0xef446181bb046e 0x41646186430782 0x2a7a086c0b1153d 0x43419781070bb6) (w 0x1684026410d89ca 0x230c0868860809b 0x13411b887d02de 0x72c4af404d820a)) (q (w 0x136461804d10be 0x29f2082c5a50b2d 0x299c43183490f6e 0x49e2bc859e821b) (w 0xbe1b0802f06c5 0x44c04e800b0321 0x15740ca409d8056 0x16ec2df83e50016)))))))) (q (q (q (q (q (w 0x1d243f481130222 0xc4c606802b0f06 0x4fe06e81c907ae 0x16fc005814b03a9) (w 0x44c0d38a6b0b76 0x7243a4872d0fd2 0x19f45fa414381ba 0x284165814b0aba)) (q (w 0x1cfc3a0877501ea 0x3c04f84b30186 0x724089811107d2 0x354039400f85da) (w 0x52c009855d07c6 0x69c53585bb0b7e 0x1d143a589eb0fda 0x1b2418a82ed001e))) (q (q (w 0x50c41187831676 0x14140e480dd027e 0x6ac01383ae801f 0x1d143a489eb0f3a) (w 0x752009c9590392 0x1f444d883ff0016 0x23ac4d5800d12f6 0x14140e480130226)) (q (w 0x22f4297807d0296 0x7d40388a4a8017 0x14bc45e807d0016 0x15742ad82408017) (w 0xebc2dd8275047e 0x27ac17987950fc6 0x2f740d389ed07ca 0x4c08981110016)))) (q (q (q (w 0x256428288bd0392 0x3620880408017 0xbf2009c4fd11a5 0x612013c0310cbe) (w 0x6ec27e800901e6 0x9c09e80a914aa 0x1b40db40718b66 0x61446940738b62)) (q (w 0x1ce52a81bb00e6 0x78c03980f30025 0x4f452a80a900e2 0x4e01385b30376) (w 0x374a038c5dd152d 0x1fac0dd806b0b62 0x48c018865f002e 0x4e0098a2103b6))) (q (q (w 0x1ce009891505e1 0x27d204fcded0bbd 0x1c2c119833d069a 0x20c42d6866c81ab) (w 0x34e459b88e081e7 0x4fe2d6835b185a 0x16b4283856b191d 0x5d62ee8d4a82e7)) (q (w 0x1d61f780750d85 0x646106820b1511 0x20f442381d11115 0x69e32d888e832b) (w 0x16b4249815f0a9d 0x6a46c286c08353 0x1b020d4c2a50b5a 0x5bc19741c98066))))) (q (q (q (q (w 0x72407b80c506d6 0xa9408e81a90b02 0x6d402641a994aa 0xc07b849302be) (w 0x724152811d0b5a 0x67c06784c2809b 0x138a0cfc0490342 0x2341f5819f0a7e)) (q (w 0x5bc083801f011e 0x12401f840d05aa 0xa9408e81bb0b5a 0x1a1a046c6e514aa) (w 0x67e2c0836b003e 0x67c0ce82fb04f1 0x1b04062849310fe 0xa9408e81bb011a))) (q (q (w 0x1b02046c6e514aa 0x134046816302be 0x1302026c2a50352 0x71c004813d0a22) (w 0x6ec46987bb0396 0x23602680330af2 0x23401980830f75 0x6f428880e2811b)) (q (w 0x167a071c4930b5a 0x124c071857902be 0x6ca026c04d011a 0x20f4510408d8b5a) (w 0x17542b9846b01c7 0x57e0dd85ad0ba2 0xd4c1fa883d11a5 0x57c283822d0d16)))) (q (q (w 0x23407d812715de 0xfc15f415f8376 0x155c2cf81d3126a 0x4f4093815f0246) (w 0x6ec2d6808d01f6 0x74c341813c807f 0x5b40ad88fb0fde 0xfe0dd8aef007e)) (w 0x8540eb873b0035 0x23ec3f78219042e 0x2bbc0b6815b0a96 0xdc03f0376))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15034212505),(2,98967590600843),(3,98967590600851),(4,80274013634576),(5,3712072183094808418663453975322646),(6,15772385499),(7,164713282907300581937537245383196120678425),(8,623992812235226088661085331488),(9,10671104033),(10,1728663),(11,10671513712),(12,999899733059444767),(13,8302021239695863930913),(16,4564077015904263599206057362219152),(18,633900564749405747211666915480),(19,6509830169),(20,309519770017737215563647942678),(22,80821755969562),(23,1414163272303001611),(24,46),(25,1794187),(27,1135036312270774411),(28,7822311287950268309643),(31,8302021239699286515745),(32,129207382008010),(33,9298217486068189585522),(34,1058472920454709362),(35,999913480244043915),(38,986406528377667617),(42,37782289463144991374442527),(43,56220806644811176217927694),(45,14966013999),(46,16643981359),(50,1058472921126355058),(56,71032915243979706371031154),(57,794657),(58,127008022667406),(59,10552541996447690915854),(60,5030428816701378991707253570256921),(61,64383085321286005657092240),(62,981886980864598043),(63,633893310272119309109581553816),(64,87421443268720),(65,702641815479918623),(66,114910240563337),(67,9335110970919087186035),(68,68007981018575742002372745),(69,87421040345200),(72,846779545893945483),(74,8301755495431609131150),(75,139103321661585),(76,1823976541990764550),(77,14698045552),(78,214036185039945389884543622185169514101459907418177551),(79,1058456975187476648),(80,1805998431794724936),(81,2072801),(82,338958460259231853645358888182902784475154),(83,12482723887),(84,123155772473377),(86,129207314751630),(87,1139532211961094177),(90,1824012830304206920),(91,1747451636638908488),(92,15100698736),(95,41875063330742616552647318617246056595),(96,240186664156269352916145717279),(99,8265141231560799993889),(100,64987621918987124745617555),(101,41209759550164439123129315812410908698),(102,1013390737981440055),(106,75264155671176054236848243),(108,1349350269887736214376938461898709597021224982),(109,343041516314721847716058038563825110925459),(113,85772108693537),(116,1837523629186318408),(117,113643491624268673533354039),(120,1157564208897736810),(121,67707778719034290981707872),(122,1751918947952836614),(126,38385880406627930773076171929149964320),(128,123704924070000),(130,1013397337870049419),(131,14228750536),(133,139103321718937),(134,77380439915787353331245170),(138,1121518917392867442),(139,1121499123834839191),(140,14966513810),(141,15101206689),(142,123155906756641),(143,63140865388219903370051416335550390344),(144,1153045214564425881),(145,1277980),(146,4543799557759496850596632258363447),(148,8671010164365583343730),(149,1153045214430232721),(150,64986551913254707258335368),(152,68010010214469245141696659),(153,15436824666),(157,9335047882586253582369),(158,1245208),(159,67707778840632030810742880),(160,657601414113255441),(161,71281879755114352782148243267682295833),(162,1769933346462318598),(167,14942272559708702466054),(168,15435563055),(169,1116992773347090489),(170,19109802627395240610011181250072821792),(172,579423342752194431077464154203),(180,1139534415212970144),(183,119311441690777),(185,4564079491784342178976005706940556),(186,8671014676762847412338),(187,7626493056676983223126425174900808),(188,453134114898949621847144275996),(189,15101231313),(191,4462669911486872350414054800588938),(193,160949132097927575430135726094),(194,1008893737772933153),(195,34712057819312087065533747433459632737751801389090),(196,284745856257174233466464870422),(197,16644915320),(198,37782326473739374294351901),(199,616550661052548466110146215968),(200,9298276004823047422066),(201,963870386419859479),(202,702645114417455129),(203,29233222134314316329594321042099601097795785900042),(208,66496713050082214595928203),(209,75263491412736369298186390),(211,1053965468711133217),(214,16912449583),(215,139103053766856),(216,14315123814493904920648),(220,4612095881731566207007),(222,86871888822305),(223,86871888756769),(224,86871887847455),(225,102814739865633),(226,86871620321313),(230,102815075917963),(236,1008906931509133345),(239,9445746397711776481304),(247,160950341171321148146612125711),(251,1013430876934185105),(252,708176663915671796788658708502),(255,98967590600816),(256,71031291804385585078034547),(257,2515308503280075556285756197109812),(258,194620672491619),(259,8191178614880561406016),(260,11476811914),(261,12013682826),(262,15234908298),(263,1008924526581252129),(264,111829881506892948957519927),(265,14905419600110310195234),(266,11342594186),(267,11611029642),(268,12147900554),(271,9445746390018081153181),(273,284755831075917288663650066470),(274,702641815480442913),(278,123709622509772),(279,96716463893623736394522639),(282,47757883041509976903516186),(285,6899915544067912818842),(289,571954594684751266589043851295),(290,8301958157414907936913),(291,125732122414916735919767560),(294,13023919280029776404550),(298,188030649950359),(301,16644907145),(302,1117019716349255795),(306,1157554311951171722),(307,1135036313881763979),(310,8338887688653869498482),(311,1099002568859426930),(312,27506087995559712257204238),(316,623988277582909994478114914452),(319,1008925627570028688),(321,10604478497),(322,515043509607324878387511697548),(324,15101280370),(327,1139547609687761010),(328,571947945260697484803130515471),(330,6369444173129812637842476311650351),(331,1058467972451016843),(332,9003029023752843591794),(335,1523770),(338,123155906789409),(340,9150404777269132525599),(342,8670983146620002689222),(344,9664077871),(348,15703998511),(350,136904701567180),(351,9482639885309574332558),(356,11289920813158069854226),(363,8302025743848803926161),(367,9482743470851661914226),(368,837769598330101906),(369,80274080784496),(372,71946777681972486200700469567958466566),(375,74960115935388734656348191),(376,86868935581729),(380,8043744285425212391538),(387,4462655047742850250367179798225035),(389,107),(391,12987052816778589241376),(396,299616249482075199291347124249),(398,136904701657289),(399,67101249760374973569048718),(400,1121499123901980838),(407,65289410557456870878118033),(411,123155772538913),(413,11806208973589042167833),(415,1012665177679264893948108488729),(431,6491138682434297600114784385359897),(434,127008425828554),(435,13651694059681800183858),(436,136904298438801),(438,1139539913509339336),(439,1058472919582482546),(440,846779546565034122),(441,12618009843414642122777),(446,136903761952921),(454,77379443778065785726443553),(458,128654941454504),(460,123160268832801),(463,136904298930385),(466,122059549622414),(468,1067475171706224782),(472,1022435325195247754),(474,968386083359547545),(475,32040297801453765893636102),(476,77380439947296056504737945),(482,557138004341023851702978617377),(483,139103053611165),(485,1468229558448218118),(488,96723363845178457974505504),(502,1008886590544625697),(503,127008022642830),(508,1117019716349272279),(510,3579439765654531617179110517549393493321203744),(511,284753715345052483775252078606),(514,12618090910408166268950),(524,9445746396615218028701),(531,1058470170803527819),(535,842273747243294867),(541,36890539538093969251068308095581241496),(545,2398324453952106733582),(546,968374535870193809),(565,123709286916241),(575,123709890978001),(579,842273745766621298),(583,117112149532786),(584,8523238036351483216022),(590,37389000036512102301834581669250736267),(591,1040449722094108817),(592,1121520017105748125),(595,65289853522526062416937096),(596,1826846),(597,2064508),(599,1058457525211816082),(604,9187491980683265704093),(608,1013430876934242449),(610,571996610391591634843257159794),(611,67706339863979995392180257),(614,13023964301730452537376),(618,842273745968218226),(620,9445854491254625575026),(621,6899906541266771706006),(636,15705260122),(637,87971601760401),(638,87971601817739),(652,657604719695110177),(654,986376289995858059),(659,986388934446801043),(662,128657693171867),(666,7932820615057198161984),(669,15704399936),(670,968361341193633816),(673,122058341539954),(676,69823657405504043420336230),(680,9445746397715736273041),(689,846818089928944044966125699159),(690,123709890977992),(692,401447),(693,1013431426757615773),(695,3579078226246335963158),(699,23386847406277836024879049314708425210182423019542),(703,123709890822301),(706,9298276029017134923869),(707,1121523315238322321),(712,4482848325663525781442146834940040),(715,999886538987937931),(730,8191070525740457050257),(738,1013428124329910414),(740,103916131229846),(741,139103321710745),(743,1013430876934635680),(747,102265051283517),(749,999917329071677587),(750,129208120270962),(751,1058470170803470504),(753,14228791441),(754,36574286079816538886766617),(755,206716307021912),(757,98967590600871),(759,999913479774388363),(771,138554237345938),(773,1040455769877454919),(774,1441214007528063008),(776,139103993176234),(777,1884224),(778,633901470742767128246024896657),(779,1058448728715944075),(780,13282160193960348811304),(783,15237447501882203758617),(785,136355079848104),(789,32039338462675541940060166),(790,1058472920589369458),(791,4612122915974116999197),(792,1153060608666214461),(796,8191070527389523124363),(802,1058467971981254798),(803,11437499272096421175318),(807,1013412731167154326),(809,129207784661178),(810,26297162157928485549760526),(812,138554371571884),(816,9445746397715736297629),(820,8191178615430451503246),(821,9799024687),(824,36574175444400737622622240),(828,102816619585674),(833,1013428127752511641),(835,64987289796530653948436616),(836,1117015867252408409),(840,134154512908402),(846,968376736571383955),(851,139104933027954),(853,136905640812658),(854,139104664330354),(857,1013410532143898771),(858,10588976090494949449784),(860,138554236878986),(861,71032583247640519358505117),(864,1008893187748610081),(865,15503917271),(866,981870488190181403),(869,1121531011081502834),(870,129206576210059),(871,5387097863740195086365),(872,87421510402187),(873,1139534415279677597),(874,4564091871488737379618186979319950),(883,15436234890),(884,86742825904327641916506138),(891,3793263718511453111298992850067481),(892,1058472920723439730),(897,8191075032089131925643),(898,1058472920454971506),(911,14315123789751604543522),(916,3449143),(918,3514655),(919,3547451),(920,1008893187748651041),(925,123708615418001),(926,1013429227599626264),(929,8670816494190054318234),(931,3449113),(932,3514649),(933,3547417),(934,284755528844466903997535723542),(943,3547423),(944,1058467972182581387),(945,123155504037921),(948,3187043),(949,986375740105891990),(950,71032472486093690145947786),(952,1035951070201561121),(954,3186995),(962,3547447),(963,3383611),(964,3416379),(965,968374535870169227),(975,3547457),(977,9445746396616224661657),(978,128653061382168),(980,2398324453952576544793),(985,2031736),(989,86871217618974),(998,1121516168412733555),(1000,284755528881373903497283764246),(1003,1008923974476628057),(1013,9799024752),(1015,85771705991196),(1017,348491185024837405443428870524907521572886),(1018,102816350814322),(1019,36574286124867380379582496),(1022,16913350780),(1023,1116993323573330058),(1028,3579060201952221806617),(1030,3416435),(1039,15704965174),(1043,12214255663),(1044,1490998),(1047,9482639882013656686742),(1048,968361891486474387),(1051,8338928240844812271730),(1052,1017931725836279922),(1054,702645114417717281),(1056,684626315714240545),(1057,136354945187978),(1061,8117481711128026448011),(1064,5387097863740195086361),(1066,123155906428961),(1069,102815008776304),(1070,87420973473904),(1074,15704997946),(1075,846779546565058674),(1079,981868287690743863),(1085,6937198168602709920719459677266008),(1095,1053965468711075873),(1098,842272646657925267),(1100,1058472919313989746),(1103,968361341596418201),(1105,968376734893449369),(1108,1294366),(1115,67103463626397585247453299),(1116,32040223946949318993838090),(1117,711647913478316047),(1119,16926990787607296603275286),(1122,65289927079803932852248712),(1123,1916975),(1127,96723215973969593341706272),(1128,124807120396443),(1129,9799024704),(1131,77380439947281762584371233),(1136,123155101335648),(1139,309514329630138468605683433504),(1142,16913318012),(1146,1053945129088532618),(1154,117269494144196338226946082),(1155,968375087236817043),(1156,118761685926038),(1159,963857191877664907),(1161,42539859956988795637283773789393567880),(1162,113),(1174,309521584070549423609117614102),(1176,1121496924475957398),(1182,12765664862997775466522),(1204,56826413324833400894414988),(1209,12987070831177367224352),(1212,1058470171004846218),(1214,86871083188257),(1234,819738702582046743),(1236,1058473471284658290),(1256,708167595791306962263798898753),(1259,102814874558576),(1260,230),(1262,27808651527870649867649046),(1267,15436873824),(1268,103),(1269,3383583),(1272,968374535333167216),(1276,10551947470165694996502),(1278,94018848555151),(1279,1058467972183072966),(1281,1053928081825472543),(1282,711654510548230177),(1283,3449209),(1284,37782510941170765541007391),(1290,124259109585010),(1291,1753174),(1295,2892063),(1296,64),(1297,571996609764109550677930729494),(1300,1058472920589443186),(1303,2547993),(1308,1062978720179503218),(1312,981870488190722141),(1313,1157513075835953294),(1314,15033229408),(1315,15436562490),(1317,8338910223695779127410),(1318,10551947470165694996494),(1319,129207314342035),(1320,1013424825727942689),(1322,123155906691105),(1324,9003029041347177382002),(1325,284753715345052498618726211606),(1329,11437526296992653131814),(1330,11806479192865622130736),(1334,837771247731761298),(1341,1139513522008596634),(1342,981904030141407378),(1343,8191322730618527367321),(1344,127008022683795),(1350,1134973634403524720),(1356,9335110974215340597362),(1357,1121520564311597170),(1358,37783211917454912755327005),(1366,8338910223695174844530),(1368,1008893737504464992),(1369,3383607),(1370,9335174026812368273522),(1371,1099007517198532722),(1372,1058473471284396146),(1374,6899902032168378056819),(1375,3449175),(1377,26599578080260235488083990),(1378,3383639),(1379,1121520566325100658),(1383,3416445),(1399,986406526632845459),(1400,3416411),(1401,27506309415048039130251290),(1402,309521584070535900715809177632),(1415,123709488177302),(1418,842274297670213779),(1419,8265141263449455722638),(1420,234),(1422,15705309280),(1428,3383667),(1434,102816753819802),(1442,1008926723725811808),(1448,129207784136843),(1450,129207784038539),(1453,6957500395825312273116320831569952),(1456,309519768837001462063827255318),(1460,1693481561116835896),(1462,9664208945),(1463,79169199677487),(1467,127008023068814),(1473,8043730777923791315082),(1478,13872496542762007986201),(1479,113643639274792352479641625),(1496,27808651527870649867649038),(1504,10551929440923711389721),(1515,29319698144468883111936022),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1526,127008023134358),(1528,9482639867718797721756),(1529,122059750596747),(1531,1157512525677510801),(1533,19647258443765338347929626),(1535,1058470172145877131),(1541,1396214294534086678),(1542,16926990841650492131721238),(1543,127008761233590),(1546,26599578080272879938953242),(1549,1062978719843827884),(1550,2097371),(1554,65289853522526062886723734),(1557,1040453573673566409),(1558,968376734960574611),(1566,10551929453568162258970),(1569,8191268687422998921355),(1575,10551929453568162258958),(1578,127008761372854),(1589,1040455771153162409),(1590,1121523315976364201),(1609,127008023117899),(1618,9445872510600199233693),(1619,9298217483319410770074),(1621,2040033),(1623,1135036313882042570),(1635,12765709898993713274909),(1651,524335),(1668,37783211944482009621430304),(1699,16980582622),(1704,968374535870103690),(1711,11806479192865622130720),(1718,842273746773524627),(1727,1135028616763613340),(1735,87421711761553),(1741,968389379210002462),(1745,10603585566),(1756,114910240571529),(1757,109412682432649),(1758,129206643695786),(1767,8191178615430451536019),(1776,1013430877135913114),(1793,103367622207080622914215958),(1800,1139513522210095258),(1819,15033172015),(1820,1835104),(1824,123160268374046),(1829,8486213926217247629345),(1839,102815008792721),(1844,1153045214161797265),(1848,11437274089915626496022),(1865,9445854489053589069977),(1869,11806461178467179749408),(1871,9298276025712023183453),(1877,13651113095329869389874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2565332 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fbc0e9853d0365 0x2360dd8aef0b5a 0x20f2093c5ad14fd 0x6ec04681270a3a) (w 0x74428e8846811b 0x222c4698127027a 0x2360dd8aef011a 0x15e420c843b043d)) (q (w 0x16b46218de0824f 0x1c4413c415f8af2 0x34e2bc812701a6 0x86406980fb0ed5) (w 0x121400d808d02be 0x6ec57785ad007e 0x4f429e85b48037 0x234c0f181e10012))) (q (q (w 0x6ec57785ad11c2 0xfe019804d0036 0x5b40ad82251689 0x134577801b007e) (w 0x16b4063401b8376 0x3cc01fc33701f6 0x9c09e404d8376 0x1b9a013c04d01f6)) (q (w 0x9c31c849f063e 0x9e01f85ad00d6 0x23c04982530045 0x16b46e78d508047) (w 0x1ec083404d8376 0x16b41da84e5079a 0x1ee0b780fb0376 0x6dc0c285191561)))) (q (q (q (w 0x1d8c07d87030376 0x6ec2d6803f004e 0x12dc34180e2804f 0x13f4004403f8b36) (w 0x2360dd883103ba 0x2884046807b0279 0x5a411685cf007e 0x13c0b9403f8376)) (q (w 0x234a027c51102ae 0x144439e804f10a2 0x6ec2c588310b9e 0x14440ca873c809f) (w 0x6cc01d8b8280f7 0x38c07d86830b8a 0xfa046c1bb0b5a 0xd5a01fc08d009e))) (q (q (w 0x21448981350e26 0x14f4288889f0b8a 0x86410a81dd027a 0x16b402688d30012) (w 0x6ec27e81bb1062 0x1124273404d807e 0x6cc01d817d0176 0x1ec07180fb0b8a)) (q (w 0x6ec2d6803f009a 0x175201dc0270036 0x3ec288846f17ee 0x8a01fc1bb0b5a) (w 0x6ec286822d086a 0x99429682be809b 0x1342ea85cf1486 0x6ec2d6806b0e76))))) (q (q (q (q (w 0xec013846f007e 0x3ec28886d4809b 0xd4011404f8b5a 0x17542e782bf1afe) (w 0x12c011403580ce 0x41401a850d045a 0x19c2d68169009e 0xec026846f0376)) (q (w 0x1faa011c01b004e 0x4c46dc4027819a 0x14440dd80f7118a 0x1eec0a08008806b) (w 0x1dc432e82f08013 0x1b0c3b88a450d86 0x47452a846902de 0x24544be403b8046))) (q (q (w 0xec011804b88de 0xf3400a84e28077 0x173c2bf804d961e 0x71452a81bf0a22) (w 0x132027c1bb0b5a 0x15fc0e0404d8b5a 0x6ec2e7804d1152 0x1dc2033c0230076)) (q (w 0x8c033807b93d2 0x19c288807a80cf 0x86c1d140678046 0x11c0bf8285043a) (w 0x11e1de858b00a6 0x173c03dc04d0afd 0x5a4023822d010b 0x13c033811d037a)))) (q (q (q (w 0x8c00d81bb0b5a 0xc1c0cd40678076 0x41c2188364811b 0x23e2d680670bb6) (w 0x66a049c515065d 0x41c04780531502 0x176c07b81bb0126 0x23e06285ad00ce)) (q (w 0x23c52a85110041 0xa0c07b80230376 0x1b0c03340218046 0x14440108730811f) (w 0x14542a48023011e 0x17d42d6808f0a16 0x11c116402180ce 0x6f40e28169011e))) (q (q (w 0x8c01d8021023a 0x6e0dd85ad0036 0x8606783930331 0x34401c83cd020d) (w 0x1b040b080908047 0x6ec028839712d2 0x2954152811d0036 0x196c14b888e8073)) (q (w 0x16b4285820f0077 0x11e00d8a55023a 0x16b41e0803b14a9 0x131a01dc01b041e) (w 0x6ec09b82510e62 0x295408e801d0006 0x2954023803b0046 0xa940b08021000a)))))) (q (q (q (q (q (w 0xe40dd801b023a 0x4b41288590800b 0x840cd8007003a 0x1b040ae80f7018a) (w 0x47400d81bb000a 0x1601c8a55054a 0x41c00382d30191 0x3dc062832f003a)) (q (w 0x1b040b7868702ba 0xe4002804900a6 0x6ec08e82a514aa 0x1a1c10c40058036) (w 0x140dd80530112 0x744b48218803b 0x7600d81bb0726 0x86407b82d301b5))) (q (q (w 0x6ec2d6801d012e 0x7600285110036 0x4bc05f801f0afd 0x2ec05e80b10b9e) (w 0x3dc2ed84e508d6 0x16b404b801b0376 0x9941ca401f8a22 0x85c3dd80830aa2)) (q (w 0x1428885ad003e 0x7c10a401d803a 0x20ba00ec005003a 0x231409885d51b76) (w 0x6fc00480f7006a 0x6ec2d68511003a 0x6ec0424009800a 0x11bc00481bd000a)))) (q (q (q (w 0x760028009038a 0x7e3dd81c711a5 0x2c405581c71b35 0x57400e822d048a) (w 0x6f409e801f0036 0x8600481c5000a 0x19740108bed12a9 0x8b412280b10156)) (q (w 0x7c0ae80b9003a 0x240de81c5027a 0x232004c0050036 0x7602485070ad6) (w 0x6c0dd816100f6 0x43c0de8009038a 0x58400e84c1000a 0x6ec08781bd038a))) (q (q (w 0x7600480050036 0x6842e780d108d5 0x6c0dd816100f6 0x7e00285110012) (w 0x256432d87611405 0x7c45780090b5a 0x14237801d027a 0x196c01b8956803f)) (q (w 0x170c068884b0336 0x25f4027817b0cc2 0x7c0df81610216 0x16b400e813d0a22) (w 0x24002801b0376 0x15fc02585ce803b 0x1402682830376 0x6f424e81c4803f))))) (q (q (q (q (w 0x144428385c1045a 0x2400281bb003e 0x5845288bf2803f 0x1400d85ad003e) (w 0x39a40df40098012 0x16b41c681210a22 0x2400e80050376 0x14f2004c03f000b)) (q (w 0x234c3278e5f10a2 0x6c0028c2d039a 0x24367401d8376 0x234c00e83c50fde) (w 0x6c0028c2d039a 0x70c0d940098376 0xcdc05480fb027e 0x6c00281bb0b5a))) (q (q (w 0x78429a401d8012 0x228c09e876301e6 0x6c0028009003a 0x8640c840058376) (w 0x83462a86e68013 0x79c2d688310b2e 0x302c348401b888a 0x1fdc3f686950f0a)) (q (w 0x24543eb401d8b76 0x25ea00fc5a30b5a 0x25c44a583430ce2 0x862d6897f0b5a) (w 0x29ec65282c106cd 0x4e42ac85851142 0x20343e8874d03f2 0x1f3c06f875f1782)))) (q (q (q (w 0x16c443d88c10faa 0x16b4385899f131e 0x15da011c01f0042 0x65a01ac70b08f6) (w 0xde3cf875f0e96 0xd0c33880351319 0x273a01cca21006b 0x264201dc343125a)) (q (w 0x19c401d893715ea 0xe4510801f0686 0x1e445e4039803e 0xe401fc0df115e) (w 0x16c400f80210046 0x288400f80348073 0xd6011801f0042 0x1d2c03b809d1781))) (q (q (w 0x2e3c31788250ebe 0xec46d88b31322 0xee00f83430ce2 0xec4a6802912bd) (w 0x8c00f8021006a 0x8401f803906b6 0x1f52014c5b1003e 0xd0c269814b006e)) (q (w 0x253c23d80df0632 0x264c4c185b1116a 0x84011802911be 0x3a010c5a9003e) (w 0x82011c8f7136e 0xe6c43340218732 0xd626689728053 0x30c1bd833f0221))))))) (q (q (q (q (q (q (w 0x3a4164874106c6 0x11f421187750142 0xcec2dd81b108f2 0x1e543f183d909a6) (w 0x2f743c48747157e 0x1d5c3ac89eb1012 0xc344a281f9029a 0x15bc4ae88f31366)) (q (w 0xde460898f01be 0x13541bb84871a11 0x234443389d51d3e 0x228401b8a4b0052) (w 0x25fc46080df0ade 0xa62d8898f0b5a 0x285c45e80df0015 0xa451083430ce2))) (q (q (w 0x26342d6801f0042 0xa451083430ce2 0x1bda005c021003e 0x16c400540298686) (w 0x2da44d4400b8b52 0x2b0c3ac83c9140e 0x390406f814d13f2 0x267c1a185ad12e2)) (q (w 0x2b0a01bc983129e 0x37c0a689f90d6a 0x25c44cb85b1116a 0xdc58e40398b5a) (w 0x8400f89390072 0x260c4a7899f0686 0xa472040378016 0x16b44b88021006e)))) (q (q (q (w 0x16a4005894f133e 0x1774511400b8732 0x17f444c89be8053 0x305445f83c90452) (w 0x16c44604037829a 0x3840c5898f006e 0x8400f892f128a 0x2c0a985ad142e)) (q (w 0x22b40c0800e806f 0x2464466893b024a 0x22f403e80ca8073 0x844c685ad142e) (w 0x54c00f80370ce2 0x187a01bc5b10016 0x16ec00e87e308ee 0x19bc2fc8618803b))) (q (q (w 0x157405a81770ff6 0x134c2dd897308f2 0x281c55f87e307b2 0x1d644f5880917ba) (w 0x246445589f9029a 0xce41a289251242 0x36450385e68077 0xfe4fc814d0eb2)) (q (w 0x2e3417b83e50405 0x44c2dd89730bce 0x1d2c3f1881d0222 0xdcc5eb87d5158a) (w 0xfc457404781c2 0x285c01d891b0072 0x64c4ae894d0b5a 0x16b40058021003e))))) (q (q (q (q (w 0xc5201bc5b1006e 0x1e743c188cf0ad2 0x23cc49788c10286 0xe60a9898f1366) (w 0x3a01dc6711255 0x19942b789a311ca 0xf2401480311152 0xd6c2d68a17008e)) (q (w 0xe4338803b131a 0x16b4010801f0326 0x16c40058153006e 0xa6005881f001f) (w 0x1fcc29880cb1151 0x285c2ac86710e16 0x8c46140398b5a 0xd6c2af85610072))) (q (q (w 0x13e42d68a17003a 0x7c0c9818b0052 0x54c01b85ad0042 0x28842d8800f0016) (w 0x285c1218030801f 0x248c45a89e70b5a 0x248c19c85b1129e 0x16a4005800f133e)) (q (w 0x4f42d185b1023a 0x1d7c30689d08017 0x2c72007c1a50f3e 0x1fb42dd89970bba) (w 0x94137832b001e 0x1c2c353828f0ab2 0x3e005801f0b5a 0x112c083826d1131)))) (q (q (q (w 0xdbc18e8407082a 0x1c2c086401d8bba 0x296c4a040218b5a 0x7c018865f00b6) (w 0x8e2d68a1701be 0x2c744c581591391 0x288400e800f0616 0x8417c8a170bea)) (q (w 0x762d6800b022a 0x16ec2ac828f11d9 0x287c005801f12e6 0x279c09980df13f2) (w 0x45401082f9148e 0x16b450b801d0016 0x65a00ec0230b46 0x1d2c1998bc10296))) (q (q (w 0x233449d879f0ebe 0x296c3ea89191266 0x65a010c0df080a 0x5243a4872d0f2a) (w 0x191c60687831566 0x248449b83330586 0x8446d8985129a 0x136458c402181be)) (q (w 0x285c00e80210e16 0x8e2d6800b003e 0x1a441608e711051 0x1ca455f84d308ee) (w 0x9600586ab003e 0x285c06f89f9148d 0x28bc0cb40298b5a 0x248449b886f06be)))))) (q (q (q (q (q (w 0x2f0401588db130a 0x1d6401480df0356 0x8c30980250f32 0x285c00e802101be) (w 0x2722011c01f0b5a 0x255c4cc800f12e6 0x134c23e80a50cb6 0x1d644f58abf0fc6)) (q (w 0x13e440f89f9029a 0x16b450b800b003e 0xc7420386ca801f 0x3c2ee836f0532) (w 0x45417c85f5053e 0x37c4ec85ad0016 0x285c00e80210046 0x3e2d1801f0b5a))) (q (q (w 0x225447a8e110021 0x46448780b30cbe 0xd2416684910062 0x136a008c00b0b5a) (w 0x4406a80070212 0x422008c00b0b5a 0x3f200ec5ad085e 0x4400e80310cbe)) (q (w 0x27640d2801f1442 0xccc1484011801e 0x16c495895907fe 0xc432f85ad142e) (w 0x464ec8011003e 0x197c02d818f1335 0x44007801f0062 0x12a42d485a30016)))) (q (q (q (w 0x409e85a30732 0x2e04d87ea8003 0x1ba2000c5a30001 0x5345268bb10c62) (w 0x116455f8562801f 0x9c45ef87590802 0x423d814d149a 0x2ddc20a83b08023)) (q (w 0x27f4308401d87de 0x4200fc6c302de 0x464cd8a170d12 0x21e4008801f00e9) (w 0x2c6411a805f0686 0x5340d288590062 0x14e42f18c92803f 0x13ac5788477096a))) (q (q (w 0x27c43ab86c307a6 0x1640348a4d0022 0x972010c001029a 0xd04123401d803a) (w 0x84c1ef83dd15e2 0xdec1bc893d15e6 0x18ac04c80f5016e 0x156c2ae80e517f6)) (q (w 0xa84151806100c6 0x11ec0aa8a5b053a 0x7450b86890022 0xc458c830b0042) (w 0x23ac4d589cf003e 0x6e40a685f51336 0x13d43618a168023 0x2454008401f89da))))) (q (q (q (q (w 0x2632008c29f0f66 0x460088021922a 0x17c1a181df00ad 0x2164018823516da) (w 0x1c444e6814d034a 0x8e00081b9139e 0x11bc58c87610fd5 0x245400080b90046)) (q (w 0xaa40108011053e 0xf4c1564011922a 0x38e2011c0010d86 0xa60088025839e) (w 0x2e443c82e30129 0x6448a81bb12fa 0x4401481c7034a 0x1a401340198002))) (q (q (w 0x25f45028879012a 0x6441489150376 0xa400881c7034a 0xfe436140119442) (w 0x35c25388788033 0x2f744048ab704b6 0xf2451486ad1572 0x8c46358a170d12)) (q (w 0x11645bb84570752 0x2d541b78a39013e 0x2a643f5841517fe 0x44cd802d0bba) (w 0x1f40dc89cf1632 0x9e00889151282 0x44013806510c9 0x6e405187fc8053)))) (q (q (q (w 0x4401380650052 0x288448a82a90042 0x440328e388043 0x266a013c021039e) (w 0x840e781a5034e 0x9e0088289004e 0x440328073129d 0x256429d8021004e)) (q (w 0xcc0054011804e 0x86018865f0017 0x197c17740118022 0x159423f8c2a804f) (w 0xa620880410002 0x41e7846d089d 0x362bc800c8057 0x712016c0010e19))) (q (q (w 0x40dd81210256 0xe600889d8806f 0x351a01dc1010fd5 0x1ac4083403f8002) (w 0x175c1e38706808f 0xd24483404986ee 0x1b0c28485488097 0x266a026c0010bea)) (q (w 0x13e018865f0512 0x194c028c09b0419 0xcc0188b190cbe 0x15e2b3818c80a7) (w 0x16e07783b70421 0xc0b68417116d 0x1f34026405f8002 0x19e00084e8809b)))))))) (q (q (q (q (q (q (q (w 0x2c5a039c00108ad 0x441b40758002 0x1e600089fe80ef 0x191203dc0011b9d) (w 0x425c40838002 0x2260008760810b 0x17ba046c0010a85 0x41d2408f8002)) (q (w 0x24e00086688123 0x81a04ac0010d75 0x433040998002 0x600081208137) (w 0x1b7a04ec005142d 0x1772023c61b008e 0x84a04fc5d90422 0x32bc02040a1829e))) (q (q (w 0x128401b40a58822 0x21201bc1bb0e26 0x2160f4809b073e 0x26e32f80551319) (w 0x1f5c43c83330069 0x2163898084806b 0x1b4a055c14b1171 0x4ec3d140b1810e)) (q (w 0x21e3888087012e 0x210a04bc3fd15e9 0x1b0c1e9807500da 0x35c24f4075802e) (w 0x1d400d889d0312 0xcd44ec80111b46 0xc4510829f0cbe 0x3ac114860a8037)))) (q (q (q (w 0x281c53184cf013e 0x1e645598ac51652 0xa6c11140758f2a 0xde44828769040a) (w 0x11ec03a8e9b075e 0xcd416185f50c4a 0x263402f87ea80eb 0x6c50b868900ea)) (q (w 0x23ac4d580171336 0x440188da30cbe 0x174510829f13b2 0x380c4c6401b8062) (w 0x1fc43c89a516b6 0x163436980b109da 0x172c4d2405f8e22 0xc3402f889d0312))) (q (q (w 0xf4202fc65f066a 0x285c02f89cf012e 0xc3419a865f0046 0x276400880311b46) (w 0x288400d829f0586 0x21a00dc03100ba 0x4c71b405f8162 0x440188da30027)) (q (w 0x4aa03ac01b13b2 0x1c4402f8841015e 0xa54532405f8376 0xdfc3cf87850e5e) (w 0x26342ec865280ff 0x1fc4098eab0d02 0x197c02f89cf151a 0xcd403a829f0586))))) (q (q (q (q (w 0x276400880311b46 0x174510801b013a 0xbc02d401b8062 0x1e5407388130f0e) (w 0xb0c6af8b6100fe 0x61c2de402f86fe 0x3bc115831680b7 0x11409484c480bf)) (q (w 0x188c0ba40458bba 0x126c17083bf043a 0x5c3298071155a 0x22a402285dd0cbe) (w 0x276400d80310022 0x16c1d64011861a 0x6e3ca87e31056 0xd841b182610141))) (q (q (w 0x16e559878700be 0x28540388a6d1849 0x11c371405f8bba 0x1b0a023c70f06fa) (w 0xfc00840758a2e 0x263402a88bc80ff 0x29c32f8959139e 0x6a043c07f00ab)) (q (w 0x13cc196833100b6 0xb0c0aa84ef005e 0x132017c55f06fe 0x26340178a1710ba) (w 0x26ac4ac8017139e 0x21c053865f11d6 0x27642fa86251c6e 0x2152017c07f0022)))) (q (q (q (w 0xbc009805b8cbe 0x44655803100a6 0x14e2478ac6805f 0xc4510809b0359) (w 0x177455a80a5053e 0xbc454830d0022 0x79444e407f93b2 0x29f4160805700be)) (q (w 0x2ab423b80150936 0x263400b803500e2 0x29c673865f139e 0x29401880451c6e) (w 0x276400885dd156a 0x32ac03f802f061a 0x25e408340358022 0x306a001c00300a6))) (q (q (w 0x126c11083c10cb2 0xc0388aad05c2 0x177455a80a5063a 0xc344ec802f000a) (w 0x2002c0350022 0x1458c40018e26 0xf4c04882bc800b 0xbe38983b88023)) (q (w 0x24a01ac0051051 0x3fc0c2404583da 0xe4454405391c2 0xf24126830e8073) (w 0x1cc22c898d142e 0x1b34036803316ee 0x197c00b87eb082a 0xe44ec8031003e)))))) (q (q (q (q (q (w 0x1b4200fc0311c6e 0x5424787ff16a2 0x640788ab714b2 0xb42ee86f90e2a) (w 0x5601c89d90c4a 0x54018801f00b9 0x11200acb19006a 0x4043f5887900da)) (q (w 0x641bf85e48033 0x288432f89cf151a 0xc40118a17014e 0xe44ec80150146) (w 0x1be4032401f806a 0x2c6400a89d9003e 0x24c19b40158f66 0x6ec0ec806b0132))) (q (q (w 0xcc293820c803f 0x20a401c81bb0ca6 0x210a022c005002a 0x13ea02bc07b09fa) (w 0x6ec054833701f2 0x1ec27e87fe80bb 0x6202fc1bb00ba 0xc451081d30cbe)) (q (w 0x15c02280650246 0x20a401c805f0376 0x2c644ec8005002a 0x2b4015806e802b) (w 0xcc2088041035e 0x18442c389fc8033 0x6415e804d080e 0xe61a780468057)))) (q (q (q (w 0x1f5c43c80df14b5 0x1240f7800e8083 0xe4308864b04be 0x1f423d80411d26) (w 0xa7c48a88bd131a 0x640158a171442 0x5401a80310e1e 0x28244c6400f93b2)) (q (w 0xc448a899b139e 0xa7c5108021001e 0x2ab2007c0311b46 0x101c20a82bd0416) (w 0xc7454d80030bbe 0x3c2ee86f918da 0x3e00a803513b2 0xc402a803f0029))) (q (q (w 0x3e00789d90052 0x368c00780251441 0x1c4c46b40198062 0x3c00c8a21006e) (w 0x3e01888c7002a 0x2dbc3eb81eb0125 0x273c2af88e702aa 0x285c32f88eb131a)) (q (w 0x1b40198b7708b2 0xa7c33584150d9a 0x38dc31285f51442 0x3c01a803f0062) (w 0x5a00cc9d9002a 0xc400c80218cbe 0xc3034019801e 0x2a6c636831d0bbe))))) (q (q (q (q (w 0xd401f80190bba 0xc446389d9002a 0x363a001c0151956 0xfb402984fb02f2) (w 0x7c0c0807b09fa 0xba00cc1bb00ba 0x21430a883d069e 0x307451087130376)) (q (w 0x20a400c8713007e 0x540078003000a 0xa002c35b0007 0x9a4001400f8726) (w 0x661358002802b 0xa00fc7f50005 0x594001402582e2 0xae0b580028053))) (q (q (w 0xa017c1670005 0xdd400140358736 0xe61cb8002806f 0xa020cb150005) (w 0x35b40014045994e 0x12659a8002808f 0xa026c69d0005 0x216c001405386e2)) (q (w 0x15e213800280ab 0xa02ec6170005 0x804001405f93ae 0x1b6046800280d7) (w 0xa037c3210005 0x8ec0014071822e 0x1f655e800280f7 0xa03fc8390005)))) (q (q (q (w 0xb7c00140858eda 0x2360e68002810f 0xa048c0950005 0x1417440938cf2) (w 0x2563a18002800b 0xa021c0430005 0x3c2f5400384ce 0x1814039400f8072)) (q (w 0x1ce1bb86ec8073 0xccc221829b0629 0x9c018409781ba 0x26651088a9007e) (w 0x1e422184690561 0xf4c03a82bd10f2 0x29203ac9590062 0x16f2028c03300a2))) (q (q (w 0x13bc4ee85330156 0x44cd40798abe 0x195444e83db00f2 0x263423d8405198e) (w 0x1f8c04b887900a2 0x27ac5788729157e 0x3b462787570eb2 0x25641778075142e)) (q (w 0xc4312865f1356 0x601888c70956 0xe2426b8ac50035 0x13cc277871f0796) (w 0x3040aa8331065a 0x5144cd87b10abe 0x1b140a3836901ea 0x26ac018806300c2))))))) (q (q (q (q (q (q (w 0x263423d80ed11d6 0x157c0fb899a8037 0x11ec00d89dd0ab2 0x285c0768051131a) (w 0x20c43c801106fa 0x256445d87a905de 0x189432f82a3053a 0x16425585f50062)) (q (w 0x231c4ec80990002 0x641488a90062 0x5430280bb0089 0x1b5c00380671212) (w 0x11c026804b1262 0xb435c80930206 0xd34118806e800f 0x8c400a85ea8037))) (q (q (w 0xc8c19480370092 0x23c01e8dbc808b 0xf4c00882bd000e 0x212003c001007e) (w 0xffc4c684110066 0x7fc43c87d7002a 0xb43898349069e 0x3c04a401192f6)) (q (w 0x1bc5d881390d8a 0x157c4bd847b0022 0x1c4c4cd800b131a 0x3e01f89cf005a) (w 0x1ae425780390005 0xd3c020805900de 0x157c0aa87d7001e 0x25ec4cd800b131a)))) (q (q (q (w 0x273c01680070e26 0x198c33288c711d6 0x6c01f80310cbe 0x15a003c9d90002) (w 0x2a04022400f882a 0x4642189f10126 0x1a4047861104fd 0x1b0c38a80110032)) (q (w 0x1c00e802307a6 0x4463802d0cbe 0x252008c03113b2 0x554520805f006a) (w 0x23ac4cd86890e2a 0x1ca00dc98d12f6 0x2ca402f80951056 0x2a74320867f113a))) (q (q (w 0x273c546863b0bb2 0x1c4420a80190006 0x263423d801b0076 0xb4008897b0016) (w 0x44638959139a 0x197c3318665000e 0x1ec19140018062 0x8240128a4f008e)) (q (w 0xcc0498085002a 0x445440038822 0x1e02d80308003 0x11bc044400b8002) (w 0x197c463897d0076 0x600580010062 0x1faa005c20900f9 0x6602a801180d6))))) (q (q (q (q (w 0x154368807100b9 0x5c46380190cd6 0x6600080310cbe 0x6a008c0110001) (w 0x43f580030f16 0x231c02a8011005a 0x1994331865f002e 0x4c00c80010062)) (q (w 0x2a001c0010062 0xda005c00100d6 0xc2008c0930412 0x2e00580010042) (w 0x4e046811b0d99 0x542e48bf10059 0x4401b86b301fe 0x2c009809300a6))) (q (q (w 0x2e58c80030002 0x1ae2001c0a30005 0x4005802f0056 0x601888c70006) (w 0x24403b862d05ad 0xa0c0e280290af2 0x403285dd0376 0x2e3328e4a8007)) (q (w 0x28541b683cf181d 0x46000806d0bba 0x1774008800f003d 0x4e4ec80118002) (w 0x1c1446340159632 0x5e000806d0062 0x231c00cc5dd0149 0x5600080150062)))) (q (q (q (w 0x50c0c1879d045d 0x23ac3eb898d0666 0x197c02788791356 0x22a40328a21104e) (w 0x5c00a81930062 0xc4463800100da 0xc15c401593b2 0x54400a811d0062)) (q (w 0xc3d240178062 0x5c0e3811d0062 0x54018800b002a 0x1faa001c8a9002e) (w 0x197c04588c70086 0xc01680310e1e 0x21c00440038002 0xb400885dd001e))) (q (q (w 0xc004c8c70002 0x2762001c9d90062 0x2e00980010032 0x42ee807f0d71) (w 0x11dc34a8ab6801f 0x13cc2778079023e 0x2b3c3f189730b7a 0x18943ab89eb15e2)) (q (w 0x95456340118abe 0xcac0838c0f0346 0x30404181f10faa 0xa8c45d86c5000a) (w 0x30f402c8063053a 0x273c4d58011189e 0xc4076865f131a 0xc7450b88a90006)))))) (q (q (w 0x17743878043001e 0x339c02788290002 0xb400580010062 0x9c510400593b2) (w 0x1b445480050062 0x1e00380058002 0xa240028283001a 0x1658c8001000e)) (q (w 0x10c32f80810fd5 0xc0008031007e 0x2401888c7000a 0x9d90062) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h55 h59 h61 h67 h87 h95 h96 h97 h103 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565332 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3816,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),Z1852,Z2624⟩,⟨⟨Z384,Z3941,Z384,Z384⟩,(R u82 Z1107 82),Z2088,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z551,(R Z4020 u87 87),Z551,Z551⟩,(R u82 Z1325 82),Z2240,(R Z3224 u125 125)⟩,⟨⟨Z671,Z4123,Z671,Z671⟩,Z1510,Z2364,Z3575⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3861,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z910 82),(R u34 Z1912 34),(R Z2696 u120 120)⟩,⟨⟨(R u1 Z417 1),Z3959,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1145 55),(R Z2116 u97 97),Z2989⟩,⟨⟨Z604,Z4040,Z604,Z604⟩,(R (R Z1389 u95 95) u123 123),Z2267,Z3324⟩,⟨⟨Z722,Z4140,Z722,Z722⟩,(R Z1547 u96 96),(R u127 Z2414 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3900 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z2753⟩,⟨⟨(R Z483 u2 2),Z3979,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1235,(R u98 Z2158 98),Z3085⟩,⟨⟨Z622,(R Z4061 u120 120),Z622,Z622⟩,Z1412,Z2309,Z3417⟩,⟨⟨Z780,Z4157,Z780,Z780⟩,(R u98 Z1739 98),Z2473,Z3671⟩⟩,⟨⟨⟨Z314,Z3918,Z314,Z314⟩,Z1025,Z2029,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z522,Z4000,Z522,Z522⟩,Z1282,Z2211,(R Z3121 u123 123)⟩,⟨⟨Z652,Z4081,Z652,Z652⟩,(R (R Z1469 u31 31) u61 61),Z2333,Z3488⟩,⟨Z796,(R u34 Z1810 34),(R Z2538 u97 97),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3830,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,(R u82 (R u65 Z862 65) 82),(R u103 Z1882 103),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z392,Z3945,Z392,Z392⟩,(R u82 Z1114 82),Z2094,Z2947⟩,⟨⟨(R Z560 u67 67),(R Z4026 u87 87),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u82 Z1332 82),Z2252,(R Z3228 u125 125)⟩,⟨⟨Z695,Z4127,Z695,Z695⟩,Z1515,Z2369,Z3591⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,(R u1 Z199 1),(R u1 Z199 1)⟩,Z917,(R u34 Z1923 34),(R u55 Z2703 55)⟩,⟨⟨(R u1 Z424 1),(R Z3963 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1184,(R u34 Z2125 34),Z2994⟩,⟨⟨Z610,Z4045,Z610,Z610⟩,(R (R Z1393 u95 95) u123 123),Z2272,Z3333⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4144,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1628 u31 31) u64 64),(R u127 (R u103 Z2422 103) 127),Z3637⟩⟩,⟨⟨⟨Z275,Z3904,Z275,Z275⟩,(R u82 Z997 82),(R u103 Z1991 103),Z2776⟩,⟨⟨Z489,Z3983,Z489,Z489⟩,Z1259,Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z632,(R Z4065 u96 96),Z632,Z632⟩,Z1424,Z2317,Z3437⟩,⟨⟨Z784,Z4161,Z784,Z784⟩,Z1746,Z2480,Z3697⟩⟩,⟨⟨⟨(R u103 Z330 103),Z3923,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1058,(R u103 Z2041 103),(R u55 Z2860 55)⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,(R u18 Z1290 18),(R Z2221 u123 123),Z3196⟩,⟨⟨Z657,Z4097,Z657,Z657⟩,Z1478,Z2341,Z3495⟩,⟨Z807,(R u34 Z1815 34),(R u34 (R u18 Z2560 18) 34),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3840,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z896 18),(R u103 Z1892 103),Z2647⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u82 Z1121 82),Z2102,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z588,(R (R Z4030 u87 87) u120 120),Z588,Z588⟩,(R (R Z1363 u31 31) u59 59),Z2256,(R u127 Z3293 127)⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,Z1525,Z2375,Z3603⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,Z952,(R u98 Z1936 98),Z2733⟩,⟨⟨(R u65 Z441 65),Z3970,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,(R u34 Z2135 34),Z3003⟩,⟨⟨Z614,Z4049,Z614,Z614⟩,Z1399,Z2283,Z3341⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,(R u34 (R u1 Z1663 1) 34),(R u127 (R u103 Z2428 103) 127),Z3644⟩⟩,⟨⟨⟨Z287,Z3910,Z287,Z287⟩,(R u82 Z1007 82),(R (R u103 Z2007 103) u119 119),Z2799⟩,⟨⟨Z498,(R Z3987 u96 96),Z498,Z498⟩,Z1265,(R Z2192 u47 47),Z3110⟩,⟨⟨Z638,(R Z4071 u96 96),Z638,Z638⟩,Z1436,(R Z2325 u125 125),Z3452⟩,⟨⟨Z788,Z4165,Z788,Z788⟩,Z1780,Z2484,Z3719⟩⟩,⟨⟨⟨Z353,Z3931,Z353,Z353⟩,(R Z1072 u87 87),Z2052,(R u55 Z2866 55)⟩,⟨⟨Z533,Z4012,Z533,Z533⟩,(R u18 Z1303 18),Z2226,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z663,Z4115,Z663,Z663⟩,(R (R Z1496 u95 95) u125 125),Z2349,Z3540⟩,⟨Z814,(R u98 Z1829 98),(R u98 (R u82 Z2586 82) 98),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3849,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R Z1903 u97 97),Z2670⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,Z1135,(R Z2111 u97 97),Z2968⟩,⟨⟨Z596,Z4034,Z596,Z596⟩,Z1369,Z2261,Z3318⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,Z1535,Z2379,Z3616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z971 18),(R u98 Z1943 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z449 65),Z3975,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u98 Z2151 98),Z3015⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,Z1404,(R (R Z2302 u47 47) u61 61),Z3392⟩,⟨⟨(R Z776 u95 95),Z4152,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u34 Z1719 34),(R (R Z2456 u47 47) u64 64),Z3661⟩⟩,⟨⟨⟨Z300,(R Z3914 u120 120),Z300,Z300⟩,(R u82 Z1011 82),Z2011,(R Z2805 u120 120)⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,Z1273,Z2197,Z3117⟩,⟨⟨Z647,(R (R Z4075 u96 96) u120 120),Z647,Z647⟩,(R Z1446 u96 96),Z2329,Z3463⟩,⟨Z792,(R u34 Z1800 34),Z2488,Z3735⟩⟩,⟨⟨⟨Z378,(R Z3936 u120 120),Z378,Z378⟩,(R u18 Z1093 18),Z2065,(R Z2885 u64 64)⟩,⟨⟨Z544,Z4016,Z544,Z544⟩,(R u82 Z1316 82),Z2231,Z3217⟩,⟨⟨Z667,Z4119,Z667,Z667⟩,Z1501,Z2359,Z3560⟩,⟨(R Z827 u96 96),(R u98 Z1839 98),(R u55 Z2600 55),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1875 u39 39),Z2630⟩,⟨⟨Z385,Z3942,Z385,Z385⟩,(R u82 Z1108 82),Z2089,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z554,(R Z4023 u87 87),Z554,Z554⟩,(R u82 Z1328 82),Z2241,(R Z3225 u125 125)⟩,⟨⟨Z681,Z4124,Z681,Z681⟩,Z1512,Z2365,Z3578⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3863,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z912 82),(R u34 Z1916 34),(R Z2699 u120 120)⟩,⟨⟨(R u1 Z420 1),Z3960,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u55 Z1148 55),Z2117,Z2990⟩,⟨⟨Z606,Z4041,Z606,Z606⟩,(R (R Z1390 u95 95) u123 123),Z2268,Z3325⟩,⟨⟨Z723,Z4141,Z723,Z723⟩,(R Z1548 u96 96),(R u127 (R u103 Z2416 103) 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z984 18),Z1955,Z2755⟩,⟨⟨(R Z484 u2 2),Z3980,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1248,(R u98 Z2160 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z627,Z4062,Z627,Z627⟩,Z1413,Z2311,Z3427⟩,⟨⟨Z781,(R Z4158 u120 120),Z781,Z781⟩,(R u98 Z1740 98),Z2475,Z3689⟩⟩,⟨⟨⟨Z317,Z3919,Z317,Z317⟩,Z1037,Z2031,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z524,Z4003,Z524,Z524⟩,Z1285,(R Z2217 u123 123),(R Z3122 u123 123)⟩,⟨⟨Z653,Z4083,Z653,Z653⟩,(R (R Z1470 u31 31) u61 61),Z2335,Z3489⟩,⟨Z797,(R u34 Z1811 34),(R Z2539 u97 97),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z864 65) 82),Z1886,(R Z2643 u119 119)⟩,⟨⟨Z397,(R Z3946 u96 96),Z397,Z397⟩,(R u82 Z1115 82),Z2096,Z2948⟩,⟨⟨(R Z562 u67 67),(R Z4027 u87 87),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1337,Z2253,(R u127 Z3251 127)⟩,⟨⟨Z698,Z4128,Z698,Z698⟩,Z1516,Z2370,Z3593⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3873,(R u1 Z205 1),(R u1 Z205 1)⟩,Z934,(R u34 Z1924 34),(R u55 Z2712 55)⟩,⟨⟨(R u65 Z434 65),Z3964,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u34 Z2126 34),Z2995⟩,⟨⟨Z611,(R Z4046 u120 120),Z611,Z611⟩,Z1394,Z2274,Z3335⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4145 u120 120),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1629 u31 31) u64 64),(R u127 Z2424 127),Z3639⟩⟩,⟨⟨⟨Z277,Z3907,Z277,Z277⟩,(R u82 Z998 82),(R u103 Z1995 103),Z2787⟩,⟨⟨Z491,Z3984,Z491,Z491⟩,Z1260,Z2170,(R Z3097 u64 64)⟩,⟨⟨Z633,(R Z4068 u96 96),Z633,Z633⟩,Z1428,Z2320,Z3439⟩,⟨⟨Z785,(R Z4162 u120 120),Z785,Z785⟩,(R Z1769 u39 39),Z2481,Z3706⟩⟩,⟨⟨⟨(R u103 Z335 103),(R Z3925 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1069,(R u103 Z2042 103),(R u55 Z2862 55)⟩,⟨⟨Z530,(R Z4009 u120 120),Z530,Z530⟩,(R u18 Z1293 18),(R Z2222 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z658,Z4099,Z658,Z658⟩,Z1479,Z2343,Z3496⟩,⟨Z808,(R u98 Z1826 98),(R u34 (R u18 Z2561 18) 34),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1893 103),Z2652⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,Z1126,Z2103,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z590,(R Z4031 u87 87),Z590,Z590⟩,(R (R Z1364 u31 31) u59 59),Z2257,(R u127 Z3296 127)⟩,⟨⟨Z713,Z4133,Z713,Z713⟩,Z1532,Z2376,Z3613⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z964 u67 67) u87 87),(R u98 Z1937 98),Z2736⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,(R u34 Z2137 34),Z3004⟩,⟨⟨Z615,(R Z4050 u96 96),Z615,Z615⟩,Z1400,(R (R Z2297 u47 47) u61 61),Z3351⟩,⟨⟨(R Z773 u95 95),Z4149,(R Z773 u95 95),(R Z773 u95 95)⟩,(R u34 (R u1 Z1666 1) 34),Z2435,Z3647⟩⟩,⟨⟨⟨Z288,Z3911,Z288,Z288⟩,(R u82 Z1008 82),(R (R u103 Z2008 103) u119 119),(R Z2800 u120 120)⟩,⟨⟨(R Z509 u66 66),(R Z3988 u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1267,(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨⟨Z643,(R Z4072 u96 96),Z643,Z643⟩,Z1440,(R Z2326 u125 125),Z3458⟩,⟨⟨Z789,Z4166,Z789,Z789⟩,(R u103 Z1789 103),Z2485,Z3722⟩⟩,⟨⟨⟨Z363,Z3933,Z363,Z363⟩,Z1076,Z2055,(R u55 Z2869 55)⟩,⟨⟨Z539,Z4013,Z539,Z539⟩,(R u18 Z1305 18),Z2228,Z3214⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,(R (R Z1497 u95 95) u125 125),Z2356,Z3543⟩,⟨Z816,(R u98 Z1836 98),(R u98 (R u82 Z2587 82) 98),Z3773⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3854,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z906 82),Z1905,Z2681⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1136 55),(R Z2112 u97 97),Z2971⟩,⟨⟨Z597,(R Z4035 u96 96),Z597,Z597⟩,Z1370,Z2262,Z3319⟩,⟨⟨Z719,(R Z4137 u120 120),Z719,Z719⟩,Z1536,Z2380,Z3617⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3897,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),(R u98 Z1944 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1230 u87 87) u96 96) u120 120),(R u98 Z2152 98),Z3016⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,Z1406,Z2303,Z3395⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2458 u47 47) u64 64),Z3663⟩⟩,⟨⟨⟨Z302,Z3915,Z302,Z302⟩,(R u82 Z1012 82),Z2025,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z517,Z3997,Z517,Z517⟩,Z1274,Z2200,(R Z3118 u123 123)⟩,⟨⟨Z648,(R Z4076 u96 96),Z648,Z648⟩,Z1447,Z2330,Z3464⟩,⟨Z793,(R u34 Z1801 34),Z2511,Z3737⟩⟩,⟨⟨⟨Z379,Z3938,Z379,Z379⟩,(R u18 Z1094 18),Z2076,Z2912⟩,⟨⟨Z545,(R Z4017 u87 87),Z545,Z545⟩,(R u82 Z1319 82),Z2233,Z3221⟩,⟨⟨Z668,(R Z4120 u120 120),Z668,Z668⟩,Z1502,Z2361,Z3561⟩,⟨(R Z828 u96 96),(R u98 Z1840 98),(R u55 Z2601 55),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z840 1) 18),(R u103 Z1880 103),Z2636⟩,⟨⟨Z386,(R Z3943 u87 87),Z386,Z386⟩,(R u82 Z1109 82),Z2091,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z557,(R Z4024 u87 87),Z557,Z557⟩,(R u82 Z1329 82),Z2242,(R Z3226 u125 125)⟩,⟨⟨Z685,Z4125,Z685,Z685⟩,Z1513,Z2367,Z3579⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,(R u82 Z914 82),(R u34 Z1917 34),Z2700⟩,⟨⟨(R u1 Z421 1),Z3961,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1150 u31 31),(R u34 Z2119 34),Z2991⟩,⟨⟨Z608,Z4042,Z608,Z608⟩,(R Z1391 u123 123),Z2269,Z3327⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,(R Z1552 u96 96),(R u127 Z2418 127),Z3633⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z985 18),(R u103 Z1985 103),Z2767⟩,⟨⟨Z486,(R Z3981 u87 87),Z486,Z486⟩,Z1251,(R u98 Z2161 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,Z1414,Z2313,Z3432⟩,⟨⟨Z782,Z4159,Z782,Z782⟩,(R u98 Z1742 98),Z2477,Z3690⟩⟩,⟨⟨⟨(R Z323 u39 39),Z3921,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1038,(R Z2034 u39 39),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,Z1286,(R Z2219 u123 123),Z3177⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,(R (R Z1471 u31 31) u61 61),Z2337,Z3491⟩,⟨Z804,(R u34 Z1812 34),(R u34 (R u18 Z2551 18) 34),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3835,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 (R u65 Z866 65) 82),Z1887,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z400,Z3947,Z400,Z400⟩,(R u82 Z1119 82),Z2097,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z564 u67 67),(R Z4028 u87 87),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1341,Z2254,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z700,(R Z4129 u120 120),Z700,Z700⟩,Z1519,Z2371,Z3595⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,Z935,Z1929,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z437 65),Z3965,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R u34 Z2131 34),Z2997⟩,⟨⟨Z612,Z4047,Z612,Z612⟩,Z1395,Z2275,Z3337⟩,⟨⟨Z754,(R Z4146 u120 120),Z754,Z754⟩,(R (R Z1630 u31 31) u64 64),(R u127 (R u103 Z2425 103) 127),Z3641⟩⟩,⟨⟨⟨Z281,Z3908,Z281,Z281⟩,(R u82 Z999 82),(R u103 Z1997 103),Z2788⟩,⟨⟨Z492,Z3985,Z492,Z492⟩,Z1262,Z2174,Z3108⟩,⟨⟨Z634,(R Z4069 u96 96),Z634,Z634⟩,Z1429,(R Z2323 u125 125),Z3445⟩,⟨⟨Z786,(R Z4163 u120 120),Z786,Z786⟩,(R u103 Z1777 103),Z2482,Z3716⟩⟩,⟨⟨⟨(R u103 Z341 103),Z3929,(R u103 Z341 103),(R u103 Z341 103)⟩,(R Z1070 u87 87),(R u103 Z2044 103),(R u55 Z2863 55)⟩,⟨⟨Z531,(R Z4010 u120 120),Z531,Z531⟩,(R u18 Z1297 18),Z2223,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1490,Z2345,Z3505⟩,⟨Z810,(R u98 Z1827 98),(R u98 (R u82 Z2577 82) 98),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z901 82),(R u103 Z1894 103),Z2664⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,Z1130,Z2106,Z2965⟩,⟨⟨Z592,(R Z4032 u87 87),Z592,Z592⟩,(R (R Z1366 u31 31) u59 59),Z2258,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z715,Z4134,Z715,Z715⟩,Z1533,Z2377,Z3614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z966 u67 67) u87 87),(R u98 Z1938 98),Z2745⟩,⟨⟨(R u65 Z446 65),Z3972,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R u98 Z2145 98),Z3007⟩,⟨⟨Z616,Z4054,Z616,Z616⟩,Z1401,(R (R Z2299 u47 47) u61 61),Z3357⟩,⟨⟨(R Z774 u95 95),Z4150,(R Z774 u95 95),(R Z774 u95 95)⟩,(R u34 (R u1 Z1668 1) 34),Z2446,Z3649⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3912,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),(R (R u103 Z2009 103) u119 119),(R Z2801 u120 120)⟩,⟨⟨(R Z510 u66 66),Z3991,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1268,(R (R Z2195 u47 47) u59 59),Z3115⟩,⟨⟨Z645,(R Z4073 u96 96),Z645,Z645⟩,(R Z1441 u96 96),(R Z2327 u125 125),Z3460⟩,⟨⟨Z790,Z4167,Z790,Z790⟩,(R (R Z1796 u67 67) u97 97),Z2486,Z3724⟩⟩,⟨⟨⟨Z374,Z3934,Z374,Z374⟩,(R u18 Z1087 18),(R Z2063 u120 120),Z2872⟩,⟨⟨Z541,Z4014,Z541,Z541⟩,(R u18 Z1306 18),Z2229,Z3215⟩,⟨⟨Z665,Z4117,Z665,Z665⟩,(R (R Z1499 u95 95) u125 125),Z2357,Z3553⟩,⟨Z818,(R u98 Z1837 98),Z2594,Z3774⟩⟩⟩,⟨⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R u82 Z907 82),(R u34 Z1906 34),Z2682⟩,⟨⟨(R u1 Z411 1),(R Z3957 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1139 55),(R Z2114 u97 97),Z2977⟩,⟨⟨Z598,Z4036,Z598,Z598⟩,Z1375,Z2265,Z3321⟩,⟨⟨Z720,Z4138,Z720,Z720⟩,Z1545,Z2381,Z3618⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3898,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z981 18),(R u98 Z1948 98),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z3977 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1232 u87 87) u96 96) u120 120),(R u98 Z2154 98),Z3017⟩,⟨⟨Z620,Z4059,Z620,Z620⟩,Z1407,Z2306,Z3399⟩,⟨⟨Z778,(R Z4154 u120 120),Z778,Z778⟩,(R u98 Z1735 98),(R (R Z2459 u47 47) u64 64),Z3665⟩⟩,⟨⟨⟨Z305,Z3916,Z305,Z305⟩,Z1021,Z2026,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z518,Z3998,Z518,Z518⟩,Z1277,Z2205,(R Z3119 u123 123)⟩,⟨⟨Z650,(R Z4077 u96 96),Z650,Z650⟩,Z1452,Z2331,Z3465⟩,⟨Z794,(R u34 Z1802 34),Z2525,Z3739⟩⟩,⟨⟨⟨Z382,Z3939,Z382,Z382⟩,(R u18 Z1095 18),Z2077,Z2922⟩,⟨⟨Z548,(R Z4018 u87 87),Z548,Z548⟩,(R u82 Z1322 82),Z2235,Z3222⟩,⟨⟨Z669,Z4121,Z669,Z669⟩,Z1503,Z2362,Z3572⟩,⟨(R Z829 u96 96),(R u98 Z1841 98),(R u55 Z2613 55),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),(R u103 Z1881 103),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z388,Z3944,Z388,Z388⟩,(R u82 Z1113 82),Z2093,Z2946⟩,⟨⟨(R Z559 u67 67),(R Z4025 u87 87),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u82 Z1331 82),Z2250,(R Z3227 u125 125)⟩,⟨⟨Z694,Z4126,Z694,Z694⟩,Z1514,Z2368,Z3589⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R u55 Z2701 55)⟩,⟨⟨(R u1 Z423 1),Z3962,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,(R u34 Z2122 34),Z2992⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,(R (R Z1392 u95 95) u123 123),Z2271,Z3328⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4143,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1617,(R u127 Z2420 127),Z3635⟩⟩,⟨⟨⟨Z244,(R Z3903 u96 96),Z244,Z244⟩,Z995,(R u103 Z1988 103),Z2768⟩,⟨⟨Z488,(R Z3982 u87 87),Z488,Z488⟩,Z1256,(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z631,Z4064,Z631,Z631⟩,Z1423,Z2315,Z3434⟩,⟨⟨Z783,Z4160,Z783,Z783⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2478,Z3694⟩⟩,⟨⟨⟨Z328,(R Z3922 u87 87),Z328,Z328⟩,Z1057,(R u103 Z2039 103),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,Z1288,(R Z2220 u123 123),Z3195⟩,⟨⟨Z656,(R Z4095 u120 120),Z656,Z656⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3493⟩,⟨Z805,(R u34 Z1814 34),(R u34 (R u18 Z2557 18) 34),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3837,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z894 18),Z1888,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u82 Z1120 82),Z2100,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z565,(R Z4029 u87 87),Z565,Z565⟩,Z1344,Z2255,(R u127 Z3291 127)⟩,⟨⟨Z701,Z4131,Z701,Z701⟩,Z1520,Z2374,Z3596⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,(R u98 Z1932 98),Z2732⟩,⟨⟨(R u65 Z440 65),(R Z3966 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,(R u34 Z2134 34),Z2998⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,Z1398,Z2276,Z3339⟩,⟨⟨Z755,Z4147,Z755,Z755⟩,(R (R Z1631 u31 31) u64 64),(R u127 Z2427 127),Z3642⟩⟩,⟨⟨⟨Z282,Z3909,Z282,Z282⟩,(R u82 Z1000 82),(R (R u103 Z2005 103) u119 119),Z2789⟩,⟨⟨Z497,Z3986,Z497,Z497⟩,Z1264,(R (R Z2191 u47 47) u59 59),Z3109⟩,⟨⟨Z637,(R Z4070 u96 96),Z637,Z637⟩,Z1430,Z2324,Z3449⟩,⟨⟨Z787,(R Z4164 u120 120),Z787,Z787⟩,(R u103 Z1778 103),Z2483,Z3718⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u87 87),Z3930,(R (R Z347 u67 67) u87 87),(R (R Z347 u67 67) u87 87)⟩,(R Z1071 u87 87),(R u103 Z2046 103),(R u55 Z2865 55)⟩,⟨⟨Z532,Z4011,Z532,Z532⟩,(R u18 Z1299 18),Z2224,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,(R (R Z1495 u95 95) u125 125),Z2348,Z3509⟩,⟨Z812,(R u98 Z1828 98),(R u98 (R u82 Z2583 82) 98),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),Z1898,Z2665⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,(R u55 Z1133 55),Z2109,Z2966⟩,⟨⟨Z595,(R Z4033 u87 87),Z595,Z595⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3317⟩,⟨⟨Z717,Z4135,Z717,Z717⟩,Z1534,Z2378,Z3615⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,Z970,(R u98 Z1942 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z447 65),Z3974,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u98 Z2148 98),Z3013⟩,⟨⟨Z617,Z4055,Z617,Z617⟩,Z1403,(R (R Z2300 u47 47) u61 61),Z3385⟩,⟨⟨(R Z775 u95 95),Z4151,(R Z775 u95 95),(R Z775 u95 95)⟩,(R u34 (R u1 Z1669 1) 34),Z2448,Z3651⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3913,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1010 82),(R (R u103 Z2010 103) u119 119),(R Z2802 u120 120)⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,Z1271,(R (R Z2196 u47 47) u59 59),Z3116⟩,⟨⟨Z646,(R Z4074 u96 96),Z646,Z646⟩,(R Z1442 u96 96),(R Z2328 u125 125),Z3462⟩,⟨Z791,Z1799,Z2487,Z3733⟩⟩,⟨⟨⟨Z377,Z3935,Z377,Z377⟩,(R u18 Z1089 18),Z2064,Z2878⟩,⟨⟨Z542,Z4015,Z542,Z542⟩,(R u18 Z1308 18),Z2230,Z3216⟩,⟨⟨Z666,Z4118,Z666,Z666⟩,Z1500,Z2358,Z3559⟩,⟨Z821,(R u98 Z1838 98),(R u55 Z2595 55),Z3793⟩⟩⟩,⟨⟨⟨⟨Z185,Z3860,Z185,Z185⟩,(R u82 Z909 82),(R u34 Z1911 34),Z2693⟩,⟨⟨(R u1 Z414 1),Z3958,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1142 55),(R Z2115 u97 97),Z2978⟩,⟨⟨Z603,Z4039,Z603,Z603⟩,Z1381,Z2266,Z3323⟩,⟨⟨Z721,Z4139,Z721,Z721⟩,Z1546,(R u127 Z2411 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3899,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z982 18),(R u98 Z1949 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R (R (R Z1233 u87 87) u96 96) u120 120),(R u98 Z2157 98),Z3071⟩,⟨⟨Z621,Z4060,Z621,Z621⟩,Z1411,Z2307,Z3412⟩,⟨⟨Z779,Z4156,Z779,Z779⟩,(R u98 Z1736 98),(R (R Z2460 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨Z308,Z3917,Z308,Z308⟩,Z1023,Z2028,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z519,Z3999,Z519,Z519⟩,Z1280,Z2207,(R Z3120 u123 123)⟩,⟨⟨Z651,(R Z4078 u96 96),Z651,Z651⟩,Z1453,Z2332,Z3467⟩,⟨Z795,(R u34 Z1803 34),(R Z2537 u97 97),Z3741⟩⟩,⟨⟨⟨Z383,Z3940,Z383,Z383⟩,(R u82 Z1103 82),Z2080,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z550,(R (R Z4019 u87 87) u96 96),Z550,Z550⟩,(R u82 Z1323 82),Z2236,Z3223⟩,⟨⟨Z670,Z4122,Z670,Z670⟩,Z1504,Z2363,Z3574⟩,⟨Z830,Z1850,Z2623,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
