import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2539506 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630715482) (lf 155655) (lf 155655)) (lf 3288703019) (lf 62127843418129) (lf 133056343752886)) (node (lf 96217938911371) (lf 133603213598867) (lf 14564384979) (lf 3195205)) (node (lf 7896026205551489900678) (lf 1548349) (lf 14832738461) (lf 95667980976156)) (node (lf 1859747) (lf 7047028807) (lf 4501501008774590709802) (lf 11677810734))) (node (node (node (lf 10134560903) (lf 983141) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431853606) (lf 123709085524113) (lf 8255135803)) (node (lf 1204243) (lf 12685090997) (lf 123709622509781) (lf 3309929)) (node (lf 102814874558611) (lf 1548445) (lf 576514084926324816) (lf 95668115193886)) (node (lf 56628540203047) (lf 50033081294923) (lf 7449927759) (lf 12214796342))) (node (node (lf 756688309946753158) (lf 26941189333009) (lf 120410953392339) (lf 1007679)) (node (lf 29139004497941) (lf 12416639127) (lf 4501428942933745811482) (lf 102264245534736)) (node (lf 414347110381682700) (lf 11953940565911115726914) (lf 1876195) (lf 12214255651)) (node (lf 1384489) (lf 6241787981) (lf 132506990739632) (lf 15033172035))) (node (node (lf 24740957921293) (lf 16174686353) (lf 6241820693) (lf 3178789)) (node (lf 118207768879251) (lf 12416524441) (lf 51133398229021) (lf 102264782405656)) (node (lf 1843359) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 16107044899)) (node (lf 25841543503883) (lf 114912858300615) (lf 1099011914909499570) (lf 13825409102)))) (node (node (node (node (lf 1204359) (lf 15033253984) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 62128917192721) (lf 66528305946681)) (node (lf 113810124955783) (lf 8929061900174174208146) (lf 14430134423) (lf 3342661)) (node (lf 396347555212083208) (lf 12685107373) (lf 6510338127) (lf 113260167282716)) (node (lf 1417385) (lf 14027399367) (lf 13429734148748914294828) (lf 102266795671606))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 97318524510375) (lf 8855378520966094717072) (lf 15906611389)) (node (lf 10134659219) (lf 16443154581) (lf 119311441666201) (lf 3309941)) (node (lf 120409073885339) (lf 4228341791) (lf 15101272273) (lf 113260301500446)) (node (lf 100617059377319) (lf 58829979639883) (lf 1974385) (lf 119859250413626))) (node (node (lf 900812294652559497) (lf 132503030849709) (lf 133605361377491) (lf 576527829895462974)) (node (lf 810733705035423890) (lf 828762948696850582) (lf 121510733373595) (lf 123154966773776)) (node (lf 14832345243) (lf 1745101) (lf 1892455) (lf 13825064995)) (node (lf 12416524455) (lf 14832771277) (lf 1990771) (lf 16107044931))) (node (node (lf 1171471) (lf 63225610018867) (lf 16443416787) (lf 3309861)) (node (lf 100615582834823) (lf 4501284810151336230938) (lf 123709890978005) (lf 119856968712216)) (node (lf 1843357) (lf 127008023060679) (lf 108807456308923179341512744) (lf 983075)) (node (lf 58827831894059) (lf 114363102478534) (lf 13724904574675183108148) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 15435874405) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 132505178595529) (lf 576527280542253112)) (node (lf 7600770206283894702214) (lf 3557187605) (lf 53332287348809) (lf 3162451)) (node (lf 32437673631771) (lf 12685107381) (lf 6376087583) (lf 10469810204)) (node (lf 1876141) (lf 14564335817) (lf 1080994217999302828) (lf 119858981978166))) (node (node (node (lf 13356032135) (lf 983146) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 63227757764691) (lf 15839494332)) (node (lf 10403111059) (lf 279253966913945638) (lf 1008925627905638552) (lf 3277185)) (node (lf 120407194820747) (lf 1548473) (lf 106993846205060452603936802) (lf 15369224222)) (node (lf 127004935774343) (lf 120410416455883) (lf 4722875450107926216752) (lf 126456320278586))) (node (node (lf 10403045515) (lf 11879702673) (lf 981902380739747986) (lf 1729453183464243296)) (node (lf 47832447000599) (lf 66524279136297) (lf 120960977551514) (lf 131951059927056)) (node (lf 10671579279) (lf 1630279) (lf 495453140528414790) (lf 14631067738)) (node (lf 11879653513) (lf 1695823) (lf 549502933931933778) (lf 119860592590926))) (node (node (lf 43433863667727) (lf 63225610002451) (lf 9003002018649834406036) (lf 3309863)) (node (lf 118209782145171) (lf 103916399648923) (lf 121510733455517) (lf 126454038577176)) (node (lf 1008893188419813520) (lf 118211393151111) (lf 1049465172316979368) (lf 11677491246)) (node (lf 102816082665643) (lf 1712209) (lf 16443416757) (lf 133055269191766)))) (node (node (node (node (lf 4764803079) (lf 16107044965) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488486540) (lf 132505178595473) (lf 8255332443)) (node (lf 2951695233922430500872) (lf 12416622771) (lf 66526426882073) (lf 3318163)) (node (lf 32437673615371) (lf 12685058205) (lf 1843297) (lf 131951865233436)) (node (lf 30239724216359) (lf 14564270217) (lf 7584210991) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 96768768655502) (lf 63227757748243) (lf 1056863)) (node (lf 14161240211) (lf 101717107957927) (lf 67626206978131) (lf 86871082516496)) (node (lf 6862900449933387776138) (lf 581699) (lf 827491) (lf 133051511095326)) (node (lf 6715398561535624495238) (lf 1679437) (lf 132507057856689) (lf 12483231802))) (node (node (lf 13624369291) (lf 16174686381) (lf 6241820755) (lf 3326217)) (node (lf 47832447049751) (lf 12416639157) (lf 53332555817045) (lf 86871619387416)) (node (lf 1302685) (lf 47834057990151) (lf 15638257863) (lf 15435874339)) (node (lf 15637749897) (lf 4058707078566841499718) (lf 16443662547) (lf 126457662455886))) (node (node (lf 113809185431687) (lf 102816485367955) (lf 423386749323591702) (lf 3277107)) (node (lf 6715326495144419672198) (lf 103366643826858) (lf 15101305045) (lf 10201530392)) (node (lf 811043) (lf 1035945575462789254) (lf 61030076801067) (lf 123156980039726)) (node (lf 837765199746654370) (lf 53331750412305) (lf 1990839) (lf 126458467762266))))) (node (node (node (node (node (lf 548875) (lf 15033213024) (lf 548875) (lf 548875)) (lf 4094009387) (lf 62128917192777) (lf 70926621122665)) (node (lf 113810124955787) (lf 6863008549520194945170) (lf 14564384967) (lf 3227973)) (node (lf 7896026205551422750854) (lf 33539064504349) (lf 8265136760400524181660) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 1941613) (lf 131953073193006))) (node (node (node (lf 11208302727) (lf 1876088) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431853582) (lf 132505178546321) (lf 16443613405)) (node (lf 1812111379) (lf 12416622741) (lf 119311441764505) (lf 3342701)) (node (lf 120407060603027) (lf 12685058205) (lf 576514084792107088) (lf 100066161770526)) (node (lf 56628003266567) (lf 43435877294091) (lf 7449927727) (lf 12482797626))) (node (node (lf 900803498022609030) (lf 62125695688721) (lf 133605361361107) (lf 909407)) (node (lf 46731190542357) (lf 100617327796375) (lf 4501428942383386017818) (lf 113259361976336)) (node (lf 414364153013288980) (lf 1679561) (lf 1908965) (lf 12215148598)) (node (lf 3825541159) (lf 14027432139) (lf 132506990543024) (lf 827459))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 7852433429) (lf 3195173)) (node (lf 87421443301511) (lf 833265998702641304) (lf 53332555767837) (lf 10201096216)) (node (lf 1286297) (lf 118211393167559) (lf 1908841) (lf 16107462768)) (node (lf 58827026571307) (lf 114912858300559) (lf 2007157) (lf 119861129461846)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 123709085573325) (lf 70926620893241)) (node (lf 113811198697607) (lf 8929061901273685835922) (lf 14430036119) (lf 3162439)) (node (lf 7969822186296669536392) (lf 12685107357) (lf 6510338079) (lf 117658213859356)) (node (lf 1482921) (lf 14564270279) (lf 16175177933) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 15436021862) (lf 13355835527) (lf 13355835527)) (lf 97318524510351) (lf 8855446076609772716176) (lf 16376496348)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 123709622493337) (lf 3252619)) (node (lf 102815008776339) (lf 4228309039) (lf 123709823844560) (lf 117658348077086)) (node (lf 96218610196615) (lf 50033081278475) (lf 62129722695761) (lf 123157785346106))) (node (node (lf 2730307288387953983499) (lf 11879702697) (lf 120410953375891) (lf 8658034801)) (node (lf 1237015) (lf 1515577) (lf 120410684874907) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 1876173) (lf 57731273482311) (lf 13825761358)) (node (lf 11342766217) (lf 15906513101) (lf 67627817787475) (lf 16241279043))) (node (node (lf 25840603766799) (lf 63225878454323) (lf 14832836821) (lf 3326245)) (node (lf 118207768879239) (lf 4501284810151336165402) (lf 123709890977997) (lf 123155503644696)) (node (lf 1253521) (lf 118210990497927) (lf 132506789404873) (lf 1335416)) (node (lf 58827026554891) (lf 114363102478478) (lf 16443662549) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 15436914790) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 114912858284177) (lf 544999333566283832)) (node (lf 1187857) (lf 7852171315) (lf 66526963769431) (lf 3277139)) (node (lf 50029859676187) (lf 103916399599773) (lf 6376054863) (lf 15369207836)) (node (lf 1876149) (lf 15638077641) (lf 7584211051) (lf 123157516910646))) (node (node (node (lf 7305658333200028598407) (lf 133057014022256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688294) (lf 63228026200147) (lf 134156258083004)) (node (lf 12013723795) (lf 279253966913945622) (lf 977398781112287384) (lf 3309953)) (node (lf 120409073901723) (lf 1548465) (lf 126459139874978) (lf 126454441230366)) (node (lf 100617059360903) (lf 120410416439435) (lf 4722875450107926020144) (lf 12483117114))) (node (node (lf 11476787339) (lf 16174686383) (lf 1089988771796639890) (lf 3162371)) (node (lf 47830836371475) (lf 66524279136281) (lf 990912328639266970) (lf 133050571571216)) (node (lf 10671546511) (lf 47834058006599) (lf 495453140528414758) (lf 15033172003)) (node (lf 15637815465) (lf 44535523139655) (lf 549502933931933746) (lf 123159127523406))) (node (node (lf 96216999387275) (lf 92487031319405306755432466) (lf 1761367) (lf 3162411)) (node (lf 100615985488007) (lf 103916399583387) (lf 14832853197) (lf 10201415704)) (node (lf 319523) (lf 127007486173319) (lf 1080992018976014504) (lf 113261375242286)) (node (lf 96218878664843) (lf 44535523155985) (lf 1103514964915290292) (lf 14362280022)))) (node (node (node (node (lf 4765048839) (lf 16108003440) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 132506252353741) (lf 8255332411)) (node (lf 11879456911) (lf 12685058227) (lf 66526963769429) (lf 3162467)) (node (lf 50029859659787) (lf 1548469) (lf 436900847076180048) (lf 133051376877596)) (node (lf 56628003282983) (lf 15638012041) (lf 7449960551) (lf 12214681654))) (node (node (lf 40133852274697) (lf 96218677297294) (lf 63228026183699) (lf 1056831)) (node (lf 14161436819) (lf 12416639155) (lf 50033349713947) (lf 10939924496)) (node (lf 8043492070650799079562) (lf 614467) (lf 860261) (lf 10604183582)) (node (lf 8486322024707362447522) (lf 5436448843) (lf 132507057660081) (lf 13825065027))) (node (node (lf 13624500363) (lf 11879653521) (lf 7852433491) (lf 3178773)) (node (lf 47832446984199) (lf 12416639145) (lf 53332555817037) (lf 10939990040)) (node (lf 1302681) (lf 56630687883271) (lf 15638257831) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 4058707078566841499662) (lf 16443662515) (lf 13825294414))) (node (node (lf 96217938927759) (lf 133603213615283) (lf 423386749323493398) (lf 3211577)) (node (lf 7895918115861830975622) (lf 103366643826842) (lf 15101305037) (lf 86871887822876)) (node (lf 1368227) (lf 1646665) (lf 4501501009324950700106) (lf 11677769774)) (node (lf 783720904639398026) (lf 62127843434513) (lf 1892567) (lf 14630600794))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369764960) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 53331750363153) (lf 70926621122649)) (node (lf 113811198697611) (lf 8929061901273753084066) (lf 14564384919) (lf 3260741)) (node (lf 1253401) (lf 33539064438813) (lf 6510338139) (lf 102265050841116)) (node (lf 1384611) (lf 5436416009) (lf 62129722712109) (lf 133052584837166))) (node (node (node (lf 13355786375) (lf 15435907174) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 132506252353681) (lf 16443613373)) (node (lf 3422724115) (lf 16443187381) (lf 123709622509769) (lf 3285391)) (node (lf 102814874558603) (lf 4228341815) (lf 15101305049) (lf 102265185058846)) (node (lf 56628540137479) (lf 58829979623499) (lf 7449731119) (lf 113262180548666))) (node (node (lf 900812294115631238) (lf 11216124826914660876304) (lf 120410819158163) (lf 909375)) (node (lf 10182981059645553156114) (lf 12282388631) (lf 121510733439179) (lf 117657408552976)) (node (lf 414364153013288972) (lf 1745097) (lf 1941733) (lf 12483584058)) (node (lf 7046897705) (lf 14832738507) (lf 132506722107568) (lf 15435874371))) (node (node (lf 918828892453707914) (lf 1466419) (lf 14564368595) (lf 3227941)) (node (lf 100615985504407) (lf 1531963) (lf 53332555702301) (lf 113259898847256)) (node (lf 15100780697) (lf 127007486189767) (lf 66528037642343) (lf 16241279011)) (node (lf 58827831877675) (lf 114912858267791) (lf 66528306159701) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 132505178595533) (lf 576527280542384216)) (node (lf 113811198828687) (lf 1482805) (lf 972895731106496662) (lf 3211591)) (node (lf 1269787) (lf 1548475) (lf 6376087639) (lf 119857237147676)) (node (lf 1876137) (lf 15638012103) (lf 16175177901) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 16107044970) (lf 11208417415) (lf 11208417415)) (lf 97318524477583) (lf 1728595) (lf 16376496316)) (node (lf 12013707411) (lf 1499191) (lf 123709622395033) (lf 3187075)) (node (lf 120407194820755) (lf 4228309023) (lf 1859683) (lf 119857371365406)) (node (lf 127005338443943) (lf 58829174300683) (lf 70926083956785) (lf 12483076154))) (node (node (lf 10403029131) (lf 97318524493969) (lf 133605092909203) (lf 8658034785)) (node (lf 30238650343447) (lf 31339772813337) (lf 120960977617098) (lf 126453501706256)) (node (lf 1302559) (lf 1876181) (lf 57731273252903) (lf 14362001443)) (node (lf 15637749927) (lf 15906611405) (lf 67627817787443) (lf 983107))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 16443449557) (lf 3162407)) (node (lf 100615985488019) (lf 4501284809600976371738) (lf 15101305051) (lf 10201374744)) (node (lf 1843353) (lf 127007083520135) (lf 132506789404841) (lf 100067235512366)) (node (lf 58827831861259) (lf 114363102445710) (lf 16443662517) (lf 14362165334)))) (node (node (node (node (lf 1105927) (lf 868453) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 132506252353743) (lf 576527279736946744)) (node (lf 26939175837705) (lf 4094107701) (lf 53332287348761) (lf 3293523)) (node (lf 50029725442067) (lf 12685107373) (lf 6376054815) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 14027399305) (lf 7584211047) (lf 12214640694))) (node (node (node (lf 1122313) (lf 16107110512) (lf 1122313) (lf 1122313)) (lf 792729753094504590) (lf 63228026216531) (lf 1056891)) (node (lf 14161207443) (lf 279253966913847318) (lf 1008925627905540248) (lf 83572547584016)) (node (lf 120409073868947) (lf 1515697) (lf 1089997568963535010) (lf 10604068894)) (node (lf 127005875364007) (lf 113263389532298) (lf 4722875450107657584688) (lf 131953878499386))) (node (node (lf 13624270987) (lf 132503030849681) (lf 1089990970819895442) (lf 3187075)) (node (lf 30238650327047) (lf 66524279021593) (lf 120410617757850) (lf 9664659472)) (node (lf 87421510402190) (lf 56630151028807) (lf 495453140528185382) (lf 15033720928)) (node (lf 12416524425) (lf 61028331806791) (lf 549502933931802674) (lf 13825253454))) (node (node (lf 113809185431691) (lf 102816619602099) (lf 52232641470487) (lf 3244337)) (node (lf 118208171532423) (lf 102816351084699) (lf 121510733389981) (lf 131951596797976)) (node (lf 352291) (lf 963883583378350214) (lf 59930565173291) (lf 117659421818926)) (node (lf 102815948431499) (lf 44535523123217) (lf 1990887) (lf 123159932829786)))) (node (node (node (node (lf 2582715319200744800263) (lf 16241279077) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26941189349415) (lf 132505178579089) (lf 8255266907)) (node (lf 14026940559) (lf 12148170901) (lf 66526963769417) (lf 3178857)) (node (lf 50031738740763) (lf 12684992669) (lf 576514084926357592) (lf 10469965852)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 7449960527) (lf 131953610063926))) (node (node (lf 9740205152083657170950) (lf 1450033) (lf 102158438002440724053245970) (lf 1007727)) (node (lf 7748434236364146507923) (lf 101717107859607) (lf 4501428942933745877066) (lf 95667175669776)) (node (lf 8043618171440365453450) (lf 680003) (lf 893029) (lf 11677319203)) (node (lf 8486285992611741450374) (lf 7315497035) (lf 132506789224625) (lf 14362001475))) (node (node (lf 7453250302387237781643) (lf 16174686377) (lf 5704933397) (lf 3277077)) (node (lf 87421443301523) (lf 12416639129) (lf 53332555816989) (lf 95667712540696)) (node (lf 15100797081) (lf 98530627489893313900199942) (lf 128108608413863) (lf 868387)) (node (lf 1400875) (lf 4058707078566841466894) (lf 134706483585203) (lf 131955220676686))) (node (node (lf 113810124972175) (lf 102816619585683) (lf 423386199232135190) (lf 3350935)) (node (lf 7896026205551489900690) (lf 103366643761306) (lf 15101304989) (lf 10469269532)) (node (lf 1400995) (lf 5436416071) (lf 4501501009324950700074) (lf 15369355310)) (node (lf 837764100167843978) (lf 62128917192781) (lf 1892535) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 126458870415456) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 62127843385361) (lf 66528306077785)) (node (lf 96217938911367) (lf 8929043885775664726162) (lf 14430134471) (lf 3293509)) (node (lf 396347555212083220) (lf 12685107381) (lf 6510338135) (lf 10469531676)) (node (lf 1482915) (lf 7047028745) (lf 59930564993069) (lf 11677925422))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 4058562945234340462606) (lf 8265082710607389065360) (lf 16443482301)) (node (lf 5570453523) (lf 16443220149) (lf 123709622509721) (lf 3309935)) (node (lf 120407060603019) (lf 4228341807) (lf 15101305041) (lf 10603749406)) (node (lf 88859811084653856798556166) (lf 58829040082955) (lf 110620845065368920025317422) (lf 117660227125306))) (node (node (lf 900812294652502150) (lf 11879702701) (lf 133604958691475) (lf 778303)) (node (lf 86321931657363) (lf 12282290327) (lf 121510733439131) (lf 119856431841296)) (node (lf 12684861595) (lf 1876169) (lf 2007269) (lf 1335363)) (node (lf 11879653543) (lf 15906480331) (lf 1085497268139327664) (lf 868419))) (node (node (lf 918828892453732493) (lf 32439284441139) (lf 14832804051) (lf 3260709)) (node (lf 118208171548823) (lf 4501284810151336230954) (lf 12839352759550854397980) (lf 117657945423896)) (node (lf 1286289) (lf 113812943986823) (lf 66527500754985) (lf 16241680498)) (node (lf 32438747488267) (lf 113813078204559) (lf 66528306159669) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 15033368672) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 123709085573321) (lf 576527280542384184)) (node (lf 6420178585566483398790) (lf 4094074931) (lf 1777753) (lf 3342663)) (node (lf 17044376608779) (lf 103916399665309) (lf 6376087631) (lf 123155772080156)) (node (lf 1482925) (lf 13490512009) (lf 15906480301) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 16241279082) (lf 13355901063) (lf 13355901063)) (lf 96218744414351) (lf 50033618231379) (lf 16376365244)) (node (lf 14161191059) (lf 31339772796967) (lf 1008925627905638600) (lf 3219847)) (node (lf 102815008776331) (lf 4228243487) (lf 63229100089443) (lf 123155906297886)) (node (lf 100616656707719) (lf 58829979607051) (lf 4722875450107926216784) (lf 15369453626))) (node (node (lf 13624254603) (lf 132503030849705) (lf 133605361344659) (lf 8657969249)) (node (lf 47830836387863) (lf 31339772715033) (lf 120960977617050) (lf 9664544784)) (node (lf 10671579287) (lf 125358554317000) (lf 61029808365639) (lf 14362632278)) (node (lf 12416589993) (lf 15906480269) (lf 64329148424243) (lf 117661569302606))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 16443482325) (lf 3260711)) (node (lf 118208171532435) (lf 103916399648939) (lf 14832853205) (lf 15369175064)) (node (lf 1843345) (lf 127008023109831) (lf 132506789159081) (lf 102266258800686)) (node (lf 90067113590792198824411146) (lf 113813011087502) (lf 134706483601589) (lf 131955757547606)))) (node (node (node (node (lf 2617319431) (lf 1876074) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 123709085573265) (lf 8255332459)) (node (lf 216182128902242312) (lf 7852204085) (lf 66526426882121) (lf 3244381)) (node (lf 50031738724379) (lf 12685107357) (lf 6375989279) (lf 10469851164)) (node (lf 1368103) (lf 15638143177) (lf 7584211023) (lf 15369420854))) (node (node (node (lf 13745036271623) (lf 16241328242) (lf 13745036271623) (lf 13745036271623)) (lf 96768768688270) (lf 50033618214931) (lf 1056879)) (node (lf 12013756563) (lf 279253416822489110) (lf 1794139) (lf 85771570872336)) (node (lf 120409073868939) (lf 12617973936) (lf 133056209641634) (lf 131951999451166)) (node (lf 127005338427527) (lf 119860459298954) (lf 132507057856721) (lf 133053390143546))) (node (node (lf 11476885643) (lf 11879686289) (lf 1744981) (lf 3350935)) (node (lf 47830836371463) (lf 11511308765289616048152) (lf 1810525) (lf 85772107743256)) (node (lf 10671595673) (lf 56630687948871) (lf 495452590436827174) (lf 1876131)) (node (lf 15637881001) (lf 61028197556295) (lf 549502383035138098) (lf 15369617486))) (node (node (lf 96216999387271) (lf 100617462112403) (lf 423386749323591750) (lf 3162419)) (node (lf 118209782210711) (lf 846779546229620890) (lf 14832853149) (lf 133051108442136)) (node (lf 417827) (lf 1035941177416278150) (lf 61030076801099) (lf 119858445107246)) (node (lf 102816082649227) (lf 62128917192783) (lf 1990871) (lf 15369715802)))) (node (node (node (node (lf 9597689991) (lf 16242221170) (lf 9597689991) (lf 9597689991)) (lf 61026049810471) (lf 132506252353737) (lf 8255266875)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 66526963769369) (lf 3211625)) (node (lf 102815008792731) (lf 1548461) (lf 576514084926357584) (lf 10940039198)) (node (lf 30239724199943) (lf 1663051) (lf 7449960495) (lf 133053121708086))) (node (node (lf 110511187370119) (lf 26941189365777) (lf 102158438020455122562727954) (lf 1007711)) (node (lf 15944596496403) (lf 12416639143) (lf 4501428942933745877018) (lf 100065222246416)) (node (lf 1286173) (lf 811075) (lf 958565) (lf 11678277678)) (node (lf 8486322021408760414342) (lf 5167996941) (lf 132506990739664) (lf 14630469699))) (node (node (lf 15944059559947) (lf 132503030800529) (lf 7852499029) (lf 3293461)) (node (lf 100615582834835) (lf 12416622745) (lf 51133398294557) (lf 100065759117336)) (node (lf 1302673) (lf 98531217785703672605851654) (lf 15503777959) (lf 1335402)) (node (lf 32438747504683) (lf 4058707078016750108686) (lf 16309182643) (lf 133054732320846))) (node (node (lf 113811198713999) (lf 133603213631667) (lf 119311441748167) (lf 3178821)) (node (lf 7896026202252887867526) (lf 102816283967642) (lf 14832803997) (lf 10940022812)) (node (lf 1466531) (lf 5973286983) (lf 4501501009324950503466) (lf 126455514972206)) (node (lf 837765199679471754) (lf 53331750395921) (lf 1761463) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e636482430ef1 0x20ee2ca85970fb1 0xfaa41ec391069d 0x1dfa41fc3ef0712) (w 0x1e0a420c8270b32 0x210642085950b46 0x155a421c06b0445 0x159440748458342)) (q (w 0x127c37a4847900e 0x1eaa424c8351016 0x12a41a7484b823a 0x21362b2860c8953) (w 0x1b32427c50b0a41 0x20f2428c8270812 0x21561f688538786 0xca42bc35108ed))) (q (q (w 0x88242cc3e3072a 0xfc4290485b8342 0x217e13f82f890bb 0x21863fe84dd0e31) (w 0x1482431c5630c19 0x187c3d448658812 0x166c41348678c3a 0x141c3f148698b26)) (q (w 0x14343fa486b8a0a 0xfba435c86b0fca 0x142c396485590aa 0x1444397486d8a0a) (w 0x88a436c86d0fea 0x1c84392886f83d2 0x21ce249852090e3 0x21d60bf82810025)))) (q (q (q (w 0x55233bc6ad0ced 0x15742b840f781ee 0x15942aa4877871a 0x21ee2b2861490f3) (w 0xe241bb840d069d 0x82c107862c90fb 0x220620a85be90ff 0x4a441c2df0329)) (q (w 0x2343c648858e9e 0x142c28f48878eda 0x222e286872c9113 0x4a446c3250e49) (w 0x4a091c123024e 0x1d5400941278ea2 0x22463a28012911f 0x19ac1a086570d11))) (q (q (w 0x225627c834e9127 0xb84441489789f6 0x13cc1d884d09107 0x128e25184a89133) (w 0x1f42254c1b50465 0x1f4244dc777011a 0x1f4a44ec1270106 0x1f9244fc88f0106)) (q (w 0x1de2450c5090a26 0xad2451c7d3011a 0x2343ba48a58596 0x229e45185070f9e) (w 0x1f3a454c40b069d 0x1caa455c7290a2a 0x22ae45585170a26 0x4a3abc7570025))))) (q (q (q (q (w 0x1fda456c12d0262 0x203a457c8050a0a 0x99417448b18c22 0x15142a3862a9167) (w 0x17cc1e5862a916b 0x2c408148b7869e 0x22ee3a180129173 0x1e8245ec4f3069d)) (q (w 0x22fe3c9878f0926 0x60c33d86af0cc5 0x230604681548cf7 0x1dd4183824b0329) (w 0x8443d387e90e9e 0x231604682369187 0x231e3f4874f0329 0xbe2464c67f0681))) (q (q (w 0x18b2465c17d02fe 0x220c466c5450a8e 0x165c39448839196 0x168c2b448cb8e6e) (w 0xb1c11d48cf8b32 0x60c32b866a91a3 0x19ae1d984d08caf 0x1cba469c0b5099d)) (q (w 0xbe246ac5150a0e 0x235e18483370412 0x1e9a46cc30d05f5 0x223a46dc7ab0a0e) (w 0x1dca46ec77903ee 0x49a46fc0830102 0x2386099812f0256 0x4bc471c08102a9)))) (q (q (q (w 0x4bc095801291cb 0x23a6129833691cf 0x1cdc475c41f112d 0x10d425f48ed8e62) (w 0x107c3eb889691df 0x23ac3ce48f1882a 0x193439d48eb8f2e 0x193c40748f38e5e)) (q (w 0x19343d048f58c96 0x14543ba48f78f26 0x15404748f98e42 0x1fa247dc3ed07d2) (w 0x1fea47ec7310a2a 0x219e43387b30c42 0x1dba47fc47b0ee9 0x1c92480c7210652))) (q (q (w 0x2406480832f064e 0x240e3b985170e41 0x1f8a445c88b0e55 0x222e44585150a22) (w 0x1cd2482c3b30999 0x1cd2483c7370b26 0x8ca484c7290b3a 0x105412485c3041e)) (q (w 0x1cec28888009217 0x1cec28a87f2921b 0x11ec1ee87ce921f 0x244e39f80129223) (w 0x1caa48ac74b0025 0x245e46a87e50a16 0x2466403850b0e65 0x246e39c852f0e69)))))) (q (q (q (q (q (w 0x203448ec52f1011 0x201248fc91b0a16 0x1c7a490c7310a16 0x20aa491c7550a16) (w 0x8da492c8070c9a 0x24a6042892783ee 0x1712495c32f0449 0x5ec0de487d90fa)) (q (w 0x17041c98570925b 0x1654416492f8b86 0x92c11c49318b36 0x1c5249ac1a91267) (w 0x24de3d887330222 0x23d4405864d1069 0x24e613a82f891eb 0xe5c2e2493b860e))) (q (q (w 0x167c3c1493d8722 0x164c3c0493f905a 0x1e1a49fc93f0b32 0x20224a0c7750926) (w 0xe724a1c7790b3e 0xad24a2c4110ad6 0xdcc1f6494781a2 0x252e0f482ea9293)) (q (w 0x25360c4818f05c5 0xa1a4a7c4990c21 0x254617c82fd016e 0x202a4a9c26f05d1) (w 0xf141da49558b82 0x2344abc4cf09aa 0x256e10d889b12b3 0x1fe24aec0890025)))) (q (q (q (w 0x12324afc7910342 0x13541d883e70946 0x17424b0c44b01c2 0x127c3084963885a) (w 0xe74220834e92cb 0x183c2478563091a 0x18e41d883e30c22 0x77413282f892cf)) (q (w 0x25ae11e822292d3 0x25b607a80ef0025 0x25be26a81550766 0x25c62fd85f71051) (w 0x25c43f585f50fe1 0xa6415082fa92e7 0x554244896e92eb 0x25de0f4822692df))) (q (q (w 0x7ea4bcc6470c86 0xbec17f897b8416 0x20c04488e712fb 0xbfc029897a92ff) (w 0x143c3fa497b85f6 0x25fc09989818fa6 0x194a4c1c75512f6 0x1433089858d5a)) (q (w 0x78c0f589878306 0x1c9403e86c083d7 0x22444f49898f4a 0x22843e989830502) (w 0x33415a49838bee 0x4b422589569317 0x20404387f5111e 0x1de41e8850f1142))))) (q (q (q (q (w 0x112c4ad498d9146 0x1dcc0438915025a 0xaca4adc8df1136 0x191c31f85d508ea) (w 0x1e9c046897e88eb 0x142448b874f0f9e 0x9f44bf498f8a0e 0x56c16986ea92ff)) (q (w 0x256c3944991901e 0x20ac2fd87f292b7 0x20dc2fb87f29327 0x1e3c2fc87f0932b) (w 0x17fc2fb879e932f 0x194c0024997932e 0xe241bc46538caa 0xfbc1f585fd0cab))) (q (q (w 0x1c00683b301fe 0x3cc07680129333 0xc2410483369337 0x267e0ff81fb133b) (w 0x26524d0c265056d 0xad415b82d304de 0x259616989649347 0x5524d2c2530b89)) (q (w 0xbc1f649999332 0x4b44698154934f 0x2666098899891a7 0x223a4d4c2d30569) (w 0x19541f549ab825a 0x223c1d9865587de 0x7f24d6c0dd01c6 0x26644cd49af8412)))) (q (q (q (w 0x26bc11c49b181ca 0x6843ba49af8476 0x99415949b392e6 0x26de0cb82b4936b) (w 0x26e60bd817d0475 0x14bc2c049af935e 0x6ee0bd81ba9377 0x26f63dc81e90f0d)) (q (w 0x26fe40685090fbd 0x27063c985090f19 0x270e40785090fc1 0x1f424e2c133099d) (w 0x26064c085050a12 0x18424e3c1a10569 0x10441a749c985a6 0x18fc13782ec9397))) (q (q (w 0x68411349cd8c8e 0x21ac2ff8790939f 0x21ac2fb87fe93a3 0x9bc17f87aa93a7) (w 0x126445849d584ca 0x17fc4ea87929163 0x109a4eac5f7101a 0x275e2e085c30726)) (q (w 0x276640588470c1d 0x276e3e985070f9d 0x18e420482430b69 0x23643d549dd8c86) (w 0xac24efc26504de 0x142c39449e18342 0x145c39749e38a12 0x18aa4f1c9e30fa6))))))) (q (q (q (q (q (q (w 0xc411c49e58bc6 0x27a60cb82b093cf 0x18ba4f5c26f0561 0x1224f6c5e30602) (w 0x120c019839903a2 0x27be32389ea8907 0x2004169815b0dd1 0x142c37549f193a2)) (q (w 0x71c0de49f38db2 0x2ec0aa82c9011a 0x114c19b8009016a 0x135426884ef0c52) (w 0x6f62ff85fd0bf2 0x27d63c9850b0e45 0x14d24fbc26f0bad 0x88a29ac5f90bfa))) (q (q (w 0x27ee3f789f98486 0x133445ec4ef1179 0xdac45684d493fb 0x22844ed48ad890e) (w 0x191c32189ce93b7 0x2214283888e93ff 0x4a500c48b005e 0xe442464a039246)) (q (w 0x28161a7836307d2 0x281e0c785f310fd 0x133409a84ef03fa 0x11b42f94a0989aa) (w 0x12340c7887f1417 0x17dc09a80b103fa 0x16443164a0d8896 0x142c2c08734941f)))) (q (q (q (w 0x246448f86430c7e 0x284648b85f70bf6 0x18fc50885811011 0x17ec48c891f0c86) (w 0xe7c508c9170bee 0x248c49081dd1412 0x245c436844b0bee 0x284e18682fc9413)) (q (w 0x21b45018a09026a 0x13dc09184ce9413 0x285606682b28247 0x3842464a1785a6) (w 0x9bc15940e18946 0x1cda50dc2d31433 0x16443184a1d84a6 0x9bc50b4a1f8636))) (q (q (w 0x20343978a218f56 0x5c2511c793101e 0x48c4f18a2580fe 0x25e2091c86d1246) (w 0x48c3904a278342 0x1cd43918725144e 0x3844f98a230a16 0x191c1d883e71412)) (q (w 0x17dc2ff89e31242 0x112c03485fb1232 0x48e4368a03122e 0x2c427784f31409) (w 0x112c09184d5099a 0x248443689171406 0x13cc41e412393c6 0x281626683e909de))))) (q (q (q (q (w 0x1c8c3928a270e41 0x288c504c50b0e6a 0x7ec17e4a238c8e 0x25f4143818f0536) (w 0x248c43684c91446 0x17ec48c85f70bfe 0xa7c3174a23922e 0x254617c89511453)) (q (w 0x18c44a8820f03f5 0x17fc491830d1457 0x128c4f98a230bee 0x24841b88a050762) (w 0x48c00489e30116 0x21b448b848100d2 0x203c510880c945b 0x2886323850b0f26))) (q (q (w 0x1c8c39d82d312cd 0x17fc31785e31442 0x28b400f80270bee 0xec425189f31446) (w 0x22c4908371140a 0x1a4091800913c6 0xc8443689170902 0x288c2678a2d0272)) (q (w 0x28141d884a313e6 0x1a4490886d0902 0x22c48b83710012 0x1de200fc9e30246) (w 0x20243c987ab144e 0x27dc39249679412 0x281631f87230e72 0x1e4c40689f70f55)))) (q (q (q (w 0x247c31f8a050a16 0x281631f85d6923f 0x27962e8858313c9 0xbf2504ca0703f5) (w 0xc345048951098e 0x12342168441123e 0xdc40458027003e 0x248c490886d0246)) (q (w 0x24642fb85ff13c6 0xa1a00fc9170bf6 0x25ec17e81238622 0x1354216891f1443) (w 0x144029808500aa 0x248c436801f001a 0x24642fb85ff13c6 0x254200fc9170bf6))) (q (q (w 0x13144be8a090246 0x11041f783b30996 0x17dc2ff84870896 0x18ac20885908247) (w 0x1c8248fc5f3069e 0x1b224a8c7790a16 0x178c3174a2380d6 0x148c4b284d7145b)) (q (w 0x4d42674a2f893e 0xd3c50184ef1463 0xfb41d8836306e2 0x2484436891707d6) (w 0x280a519c01f13c6 0x128c070848d01d6 0x21b448b83b107c2 0x280a070c9e31242)))))) (q (q (q (q (q (w 0x13541f7813506e2 0x7c4f1886d122e 0xbf42778a08946b 0x13245154a09899e) (w 0x17fc1868a351412 0x278c00f81230bee 0x245c43689211246 0x4dc1d984d49413)) (q (w 0x21b448b81231412 0x7c4f189231242 0xd8c45e89048247 0x28261d983ef090e) (w 0xfbc26683631179 0x202428587349457 0x191c4d18724946b 0x28dc2858a22946f))) (q (q (w 0x27cc24689670196 0xfb407088530826 0x2354277834f06c6 0x17fc4fa81a11412) (w 0x48c2fd891912a2 0x248400f8a2b0762 0x3864f1886d122e 0x1eac209c1e91399)) (q (w 0x104c39248d5901a 0x43446a850b0e72 0x17dc43680e1099e 0x28d448b85ff13ea) (w 0x247a070c12312a2 0x21640dd81890316 0x280c1d884c5069e 0x112c22083ef07da)))) (q (q (q (w 0x17fc0708489090e 0x7c50485f70bf6 0x245c436892113c6 0x18c4153862a81c3) (w 0x104450f891e8247 0x84c31541bb869e 0x63c50385f3046e 0x13140ddc3ed0376)) (q (w 0xec42fb84870882 0xd3c1b181ba8a17 0x84c11b41bb8bee 0x84411b4919841e) (w 0x2464318891f8416 0x26bc179823a92a3 0x12340588a03005a 0x2824318862b08da))) (q (q (w 0x245c49089e3003e 0x259e43684cf01c2 0xb4317846d0919 0x28340fe8a0305e6) (w 0x16442dd82370472 0x282449183e112ce 0xec40dd850b099e 0x245c49089e310da)) (q (w 0x6ee00f80e112a2 0x6fc4b3c1c7046d 0x28cc1b889af03fa 0x248c4a881bb07da) (w 0x142c50485fb0bfe 0x24844f1801f01c2 0x6fa0ddc91710da 0x8dc11d81c7005a))))) (q (q (q (q (w 0x27340ee8a10939b 0xd8c1f68853091a 0x142c0dd84ef069e 0x17fc491839f0762) (w 0x24844f1801f0bf6 0x386070891710da 0x3841f784871455 0x21b449089e3003e)) (q (w 0x1d5c515401f922e 0x5542438131025a 0x1d42070c3710916 0x1dda0ddc7550a0a) (w 0x27bc0cb81a1135e 0x14144e987a913a2 0x68411d87768a17 0x142c02b89ef032e))) (q (q (w 0x274c3fc89f10f52 0x239c2fd850513a2 0x7c24581550376 0x1d4602b823a8a17) (w 0x190c2ab486d935e 0x24864368778922f 0x245c491c1970342 0x1e4c403880d0a5e)) (q (w 0x6ec473850b1012 0x17ec2ff837101c2 0x122c0aa83510bee 0x22b41a740e1803e) (w 0x22b63aa88050a17 0x14243a587d70a15 0x133427784f3115a 0x121c00f80e11302)))) (q (q (q (w 0x121e15385f281c3 0xf1c285c6310c56 0x1f5c26483490e97 0x1642fb8981076a) (w 0xd241e2874a915b 0x1d2e2fb88af076e 0x26e439f852f1089 0x1d7c3a1875b0ece)) (q (w 0x142445683710026 0x17dc2fd85ff0c86 0x1643a5812d06a2 0x7c245815501c2) (w 0xc446a8920915f 0x4cc4048793111e 0x1643a5812d115e 0x122c0aa810d01c2))) (q (q (w 0x3862fb85ff003e 0x6542f1831b0c5d 0x21b44a881ab0c22 0x123446a848f0ef2) (w 0x203c447896d1322 0x18e43aa88090f26 0x43407085f70bfe 0x22d400f812d0266)) (q (w 0x23562c1857a915f 0x1234429846d0c56 0x190c31f80f5122f 0x22b41f688b5003e) (w 0x132426588af0a12 0x3841cf80590e96 0x4c4dc89129243 0x1643a5812d1242)))))))) (q (q (q (q (q (q (q (w 0x25b448b4921803e 0x18fc49084130e8a 0x7c099810d0c86 0x142445683ed116a) (w 0x1d2c26484cb115e 0x274e070839f00b2 0x16ec0d082370f01 0x8542c882b103fa)) (q (w 0x1bcc317862b05a6 0x1234251885308da 0x278e3d9896d04de 0x191c4e9875f1062) (w 0xec445a801f0266 0x22bc28488ad07da 0x1643a584c90996 0x104c49049d381c2))) (q (q (w 0x17ec4e988250f62 0x1643a58133021a 0x7a42bf4413803e 0x18bc18082e89243) (w 0x9bc246885308da 0x14bc3ad87b112da 0x4342fd86470c7e 0xfb445a801f0266)) (q (w 0x132c4578509115a 0x38402c874b0992 0x278c41244138826 0x191c209875f1062) (w 0x22d400f81330bf6 0x142445683ed0762 0x1d2c26484cb115e 0x1e12209c0e100b2)))) (q (q (q (w 0x7f42dd82371242 0x18ac2c182150b22 0x1234429846d0c5e 0x20bc3b387b712da) (w 0x4cc2fb86430c7e 0xfb41d888b5003e 0x132c4578509115a 0xe7c02c874b0992)) (q (w 0x14bc48b485381c2 0x1e6c3a1879912da 0x22b41f688530826 0x132c45a88af0a12) (w 0x18fc02c874b0992 0x17ec2ff801f0c86 0x2742209c39f01c2 0x1e4c4b7874b8a0a))) (q (q (w 0x17fc00f87431382 0x27c44e3877690a7 0x17ec00f86470ff2 0xb4c4e348ad8a0a) (w 0x270c3ec86e50ee6 0x191c28488ad12de 0x273442980e70196 0x3d4077801300b6)) (q (w 0x17ec00f841302aa 0x264415948ad8bfe 0x16c45689d5115f 0x3bc06586470026) (w 0x214c00f815501ea 0x6844d148ad8826 0x1b6c17f89130e8a 0x5f40bf875b1372))))) (q (q (q (q (w 0x3d442988ad001e 0x55406580ef01ce 0x11cc00f86470826 0x122426a40e78bf6) (w 0x142448a441382aa 0x27a40194489911e 0xd3c372839905a6 0x123423584f30946)) (q (w 0x14243eb8647099a 0x175a1ccc26f07de 0x14bc1378399085a 0x14243ed87d90f4a) (w 0x17fc4e085fb0c7e 0x4cc2fb89bf1386 0x4c4096848901ea 0xfbc4c0801f0826))) (q (q (w 0xac21ccc0e101ce 0x26443d5826f1246 0x104c0998399100e 0xfbc4c089c1137e) (w 0x17fc00f864701ce 0x38607085f70bf6 0xb4c073c15b0dcd 0x13bc22184cc8733)) (q (w 0x13342ec862a8913 0x12241a784f30796 0x21b44a587748913 0x236c31780310602) (w 0x4c40998469110a 0x234c2688453021a 0x1fa424488bd099a 0x7c323863f0fda)))) (q (q (q (w 0xfbc1f5838910d6 0x1de2429c0e113b6 0xc4180886d1296 0x11a400988db0c5e) (w 0x114c08681310266 0x22f426688d309a2 0x1d5440288090912 0xfac1c488530a0e)) (q (w 0x7c323863f07de 0x122607089db10d6 0x214e321863f1375 0x7a44038489073e) (w 0x236c404886d0ef2 0x21ac00f81550266 0xa6c14148ad81c2 0x17ac48bc62f0bc2))) (q (q (w 0x22b440685f91247 0x14cc1a781330996 0xc41b9836702aa 0x4c40283b11402) (w 0xecc3aa801f11a6 0x1224070886b13b6 0x132c491834e915b 0x4c1d8815510b2)) (q (w 0x17e41f683b311a6 0x248e4d486ea90b3 0x68442c80cb135a 0x7c32389af0ef2) (w 0x22b443589db0766 0x14cc40785f90f26 0x201c2448755100a 0x216607085070bea)))))) (q (q (q (q (q (w 0x276248bc5f9122d 0x178c2f5834f0822 0x5542658991122e 0xec431c8859005a) (w 0xecc00f88d30026 0x276c45683ed10d6 0x203c2fc879301c2 0x12243aa88050a66)) (q (w 0x164242cc5070bea 0x25f4315841112a2 0x110c2ef85d9069e 0x7c42c8133099e) (w 0x21ac24483b30762 0x22b41f688050eaa 0x216607089db0a0e 0x11a448bc30d0c5d))) (q (q (w 0x234c09984cf08a6 0x8dc49087789297 0x7f42c885bb1243 0x18bc3158583042a) (w 0xec41cf86430c7e 0x1d5443584890766 0x22b41f68809100a 0x25be07088db13b6)) (q (w 0xcda4d4c46908a5 0x7f449049bf85b6 0x18fc2c1858d0b76 0x12241d9839f0c86) (w 0x20243aa886b13b6 0xca490c0e111b6 0x7340ec86011362 0x65412e85c10ada)))) (q (q (q (w 0x274613784749387 0x2484318831f1385 0x252c4b785f1100a 0x234c00988ad07da) (w 0x276c24483b30eaa 0x216400f80e110d6 0x57c00f49218a0e 0xfb41a289210856)) (q (w 0x141c4ed83b1115a 0x2486070886b0912 0xec42c8818f0be5 0x3844ed886b0912) (w 0x121c31849c3900a 0x24841a784111386 0xfb442c894b12de 0x12241d8801f115a))) (q (q (w 0x2014070886b13b6 0x22c437544878a0e 0x203c2f18639135a 0x5544d887931322) (w 0x121c26489db0eaa 0x7c070886b0912 0x274440648598a0e 0x1e4c4c888590bea)) (q (w 0x121c26481551362 0x21ac00f84890eaa 0x38446d850713b6 0x104450748598bc6) (w 0xa0c1f6818f0536 0xecc1d880b31402 0x5544d88805117a 0x141c3aa84870992))))) (q (q (q (q (w 0x276c435801f0912 0x1782456c85901c2 0x2032458c5f50a66 0x264445688b11432) (w 0x131432388db10b2 0x26c43c980cb100a 0x1d5424384c902aa 0x276c435801f0912)) (q (w 0xfb242cc50701c2 0x28042c888ad8822 0xbec17e80b3041e 0x276c1d983b10c52) (w 0x5542838805117a 0x21ac24484870992 0x22c642c801f01c2 0x2164490c30d0c59))) (q (q (w 0xa7c14348b19162 0x189c17d85db0166 0x5544d888591162 0x141c3aa84870992) (w 0x3844ed886b003e 0x16ec2c844878912 0x7ec31682390b77 0x265242cc18f053e)) (q (w 0x216414385c9145e 0xb41f686e707e2 0x2cc0098a0101c6 0xec431c82fb05fa) (w 0x1e3c3f487e50766 0x1d3c09981551362 0x276c435801f0912 0x4a42cc0e1090e)))) (q (q (q (w 0x2162458c0e301ba 0x26bc4d94859861a 0x268c159819704de 0x264c29789949297) (w 0x236c323894a92df 0x26c43c780cb10b2 0xecc3a788b10dce 0x7c244886b13b6)) (q (w 0x1dd24a5c48701c2 0x268c0cb81a1135e 0x191c4a582d31326 0x1e3c065885911b6) (w 0x1d3c45886e71362 0x122443589db0766 0x22c60708487003e 0x15fc18085830c61))) (q (q (w 0x191c321863f05d6 0x6542dd81229297 0x8dc01881ab07da 0x7a43ba886d12a2) (w 0x1d3c3f487ed03ba 0x4b426480131296 0x236c4588155021a 0x121c3f6874f10b2)) (q (w 0x12241cf83b10766 0x7c070886b13b6 0x18fc4b184ce81c3 0x122631f85d0890f) (w 0x21662fe89650f1d 0x1fc4244852f0fd6 0x18e4267842d089e 0x4c09687ed0fca))))))) (q (q (q (q (q (q (w 0x276c041874f0112 0x1fcc00f886b01c2 0x218e31c88628913 0x17043f7856513b9) (w 0x229c3f2833310c6 0x276c03e86c51142 0x1fac3f9801f01c2 0x18e4244862910b2)) (q (w 0x12263f287f3093e 0x1fcc3f2863912c9 0x1041f3839c90b3 0xcdc2df825d037a) (w 0xfc416585630fde 0x148c308860d109a 0x21643c785fd0fd6 0x135c27788bd0962))) (q (q (w 0x4c09687e90c72 0x21ac041874f0112 0x7c07089db00fa 0x1f9408287f3093e) (w 0x25143f541bd8912 0x121c02085910a5e 0xd3c258818b031e 0x113c22285f30fe2)) (q (w 0x133c318862f07ce 0x1fb424481bd09a2 0x4b444c807d0fd2 0x20c3a780890026) (w 0x276c435801f01c2 0x65c2b041bd820a 0xd3c2c889790ad6 0x2ec2228215131e)))) (q (q (q (w 0x1a4267862f0c56 0x226445080e1114e 0x276c435801f025a 0x1040e58560890f) (w 0x148a0e5c9450ad6 0x72c3f784898812 0x135c27788bd0962 0x4c3f68639090e)) (q (w 0x41443580830112 0x3844ed807d0d8a 0x127c0de85e3003e 0x1fa42fa85370fca) (w 0x72e4c987eb0e9e 0xf9c1b288bd09a1 0x4b43f487eb0396 0x20c3a780890026))) (q (q (w 0x7c43580e113b6 0x191c32189f88397 0x9741558194890f 0x1714314858d066a) (w 0xe3424387ef0b7e 0x178c362806907ca 0x1fa445e80af037a 0x263c0f4807d09a2)) (q (w 0x21ac09684d50176 0x20c3a780890026 0x229c3f687e513b6 0x2be00f88a101c2) (w 0x2bc1f4841113f5 0x2ec45e898f03d2 0x191c32184d509a2 0x1fb445088a700d2))))) (q (q (q (q (w 0x224009812d0fd2 0x1f9443580830e9e 0x3844ed807d0d8a 0x18fc2c040af803e) (w 0x284c3d341bd8c86 0x228445381dd03d2 0x224009812d0fda 0x3844ed80830e9e)) (q (w 0xac2155c01f10d6 0x27fc4cb448784ca 0x228445380690a5e 0x72c00f80e10fda) (w 0xe7c15581bd0556 0x7c07387ed015e 0x14144708a12815f 0x242fd88070f62))) (q (q (w 0x24f424640e7803e 0x90c1f388bd0f6a 0x262422584d5099e 0x284c3d487a50f5e) (w 0x7c07780e1029a 0x1424282823d015e 0x4b447087a88397 0x2400f85050396)) (q (w 0x27544c882b08397 0x8940e587ab11ce 0x1a432386430342 0x7c008800901c2) (w 0x284a073c0af01ce 0x44073878911ce 0x2bc2ff801f0012 0x2704041895c81cf)))) (q (q (q (w 0x17fc51041cb8e86 0x14243d542ab8bee 0x14404182ab0f4a 0x148e070801f0026) (w 0x6ec3a2813305fd 0x22720ddc01f02fe 0xf44044889f0a0a 0x2243d247439302)) (q (w 0x7c3d585230a12 0xaaa291c1bb01c2 0x7c3a185230266 0x39c0ddc1bb01c2) (w 0x7a4073c0af0436 0xb4c4f542ab83ba 0x258450986f30f66 0x20c0448013025a))) (q (q (w 0x14240d087fb0fb6 0x20c4412882f0a0a 0x20243af88170f36 0x7c32381dd0556) (w 0x17dc2fd85ff01c2 0x27fc41242ab815e 0x17fc07080690f36 0x1a44ff45238bf6)) (q (w 0x16fa3a2c0e10556 0x1714413474f8b06 0xe5c111823d0486 0x190c40986cd117a) (w 0x216607080690c8e 0x265a431c23d0b89 0x17ec42c874510a6 0xf8c03e839f0556)))))) (q (q (q (q (q (w 0xf141da83e7091a 0x1354070800d099e 0x2bc225801f01de 0x148e15580af0a46) (w 0x1d160708069144d 0x214e40385050ff1 0x1fea3a5c74b0f25 0x1d2c3a288090a0a)) (q (w 0x17ec2ff852310a6 0x27fc3a54523815e 0x7c291812d10a6 0x17ec2ff80e100d2) (w 0x39e07382ab015e 0x281c291c46f0c61 0x644105887f041e 0x3400880e703f6))) (q (q (w 0x39e10d80af0bee 0x4cc4bd818f050d 0x5f402981ff03f6 0x1f6a0ffc5f70bfe) (w 0x202428480130112 0x201c28487d88e8b 0x4c0448a270e97 0x72c2fd80690e8a)) (q (w 0x1d0c0ff81bb0bfe 0x6ee10d801f01c2 0x7c04189ff0e95 0x7fe2fd80e100d2) (w 0x7fc0dd89ff0eb5 0x7c15580e70396 0x17ec2ff80e100d2 0x1ab434840e7815e)))) (q (q (q (w 0x16fa0e5c67f0377 0xe5c244878311aa 0x135c45e849f091a 0x1b741cf83e307ce) (w 0x14bc4b084d5099e 0x1af44b6812d0896 0x1dfc48987810efa 0x1f439f87850f0e)) (q (w 0x226c46f8089011a 0x2634282850912b6 0x2bc2fd85f701ce 0x534321863f0c72) (w 0x1842057c0e1003e 0x289c46d40e78bc6 0x202403486011306 0xab42a485070436))) (q (q (w 0x144c0708473114e 0x6f20ffc01f015e 0x10b426a82ab873e 0x2034297886b025a) (w 0x25fc46d81e90bf2 0x4c10d81ff0f26 0x1d544ed80830112 0x11cc45385071012)) (q (w 0x7c057851301c2 0x20342978a048913 0x20240ff87930bf2 0x122624480af0a0e) (w 0xb64497858d0329 0x90c164880b05b6 0x89c1118197047a 0x201403486470c86))))) (q (q (q (q (w 0x266c2a4807d0d92 0x1e4c4bf88db03d2 0x224009821b03fe 0x20243aa89db0106) (w 0x38423988a70a0e 0x99400f80af0a26 0x344159407d8912 0x277c0ad86eb03ff)) (q (w 0x26442fa880d0c8e 0x2243aa8013025a 0x21ac07089db0106 0x201c2fe879308e6) (w 0x2bc283801f00fa 0x1f606886ea803f 0x1852057c4150a55 0x5f44be40e18ac6))) (q (q (w 0x8f42d9448985fe 0xe3c1c681da8d23 0x1d0e24c86148e7f 0x183a3a2c63910f5) (w 0x13b4267474b8bc6 0x22401681548eab 0x216622484d490a7 0xd3a435c36f07dd)) (q (w 0x1594307489b89d6 0x1232450c2d3113b 0x2341f548a78062 0x236e1b183e89163) (w 0x14aa46fc12d02a9 0x74c2b848e7912e 0xd3a4a2c5bf0b86 0x170a4a5c4a1094a)))) (q (q (q (w 0x252c246495d882a 0x258e05d84ce92c3 0x226a4b6c3c5099d 0x1bc111489b89d2) (w 0x175613785d492f3 0x16c24bdc9e50af5 0x103c454497d8aca 0x25fe04683ee9153)) (q (w 0x4a4c0c41507d1 0x261433f46db8db6 0xdc002c341000a 0x42406180bf0076) (w 0x9b44c3467f820e 0x614009498384ce 0x261620f834e830b 0x8924c4c5650b69))) (q (q (w 0x263e362898d8486 0x60a4cdc30905f9 0xfec2d948939126 0x26b6236862a9347) (w 0x26c63f181170e15 0x26ce3ba850d0eed 0x14ca39fc73f06f1 0x13b431745338a82)) (q (w 0x1db403586be9383 0x274631f84789387 0x13524e9c4d70a39 0xbc409c496d92da) (w 0xb5408442f1816e 0xeac00249d58072 0x44417549d98742 0x277602c83b493b7))))))))) (q (q (q (q (q (q (q (q (w 0x17ca4efc4cf099a 0xbea4f1c29f0bba 0x1e2439189e58266 0x18324f4c327065e) (w 0x9742e049ef8bc6 0x27ce08e84c093e3 0x10be21b842f0009 0x10de25684ab069d)) (q (w 0x1302256c41b1309 0x261630e83a90226 0xbe24fac3a90b01 0x14824fdc29f054e) (w 0x127c30a49ff87f2 0x8ea501c5651403 0xa447d496792ce 0x1441f54a0587da))) (q (q (w 0x16943244a0780b2 0x283e4208648941b 0x11ea508c3f70b5d 0x1b41ef4a1f81a2) (w 0xfe41ed43df8d7a 0x288e06c847a9443 0x1472513c4dd0a39 0x71c4964a2b893e)) (q (w 0x28ce1ab847a945f 0x1db2344c6890681 0x288c3b64a35865a 0x21364268782946f) (w 0x210451cc5650aa1 0x285251dc77f0f06 0x20c0aa4a15865a 0x28fe1f8851e947b)))) (q (q (q (w 0xf62426c84d0efd 0xfdc2904a4186ae 0x29160b686dc9487 0x291e1f5802b07d1) (w 0x2722524c2cb0c1d 0x105452349c98932 0xfa452383789497 0x293e0b08900949b)) (q (w 0x12fa528c0cf08f5 0x193c5084a53823a 0x29561ab84769423 0x295e1e683cb0a55) (w 0xcb452cc1610e41 0x1a1c34c86a894b7 0x240252ec3410bd2 0x250428e4a5f861a))) (q (q (w 0x1a0e341834094c3 0x29163b682d31489 0xd02531c11d05d9 0x192c30646878d0e) (w 0x1b41ed4a658aca 0x29a603683dc94cf 0x10fc0e5c1cb0681 0x29b609b84d494d7)) (q (w 0x170a4f9c62113e5 0x45c2604a3f947e 0xc943b74a6f8c42 0x28d651a872094e3) (w 0x18aa539c4f90c55 0x135c28f4a7589ae 0x29e6180833694ef 0x29ee266839f07b1))))) (q (q (q (q (w 0x1e1a53ec8970c55 0x1b435e4a7f8c96 0x14ce0c085329503 0x6e2144c17f0511) (w 0x151c2f941b982f6 0x14de0c085368be7 0x7e2143c17f050d 0x5f40fe41f982fa)) (q (w 0x7ee0be81fa83fb 0xa2a0dfc17b037d 0x150c43b428b82fe 0xa160bf828490ef) (w 0x1642141c17f0505 0x150c2b945918a8a 0x15c62a185708ae7 0x14d2505c5471415))) (q (q (w 0x151c4f141818302 0x15a629d85688a6b 0xd822f4c53f0bd1 0x5dc13943618672) (w 0x162629e858884e7 0x10f221fc33d087d 0x5d40f7443d867a 0x5ce0b981a683df)) (q (w 0xd720d3c33906bd 0x5e4298435d8672 0xd7e29d88ce82f3 0x16ea298c64d12c9) (w 0x193c43245bb8a8a 0x220e186888290cb 0x267a1ccc3990fe5 0x26e44e648cf82fa)))) (q (q (q (w 0x2666041899892cb 0xada438c90110e1 0xcb450b499f864a 0x7ae0ba81ea9373) (w 0xaca241c4850905 0x141c23d49cd865a 0x276619d89d893c7 0x14824edc32913b5)) (q (w 0xcf42174a838a12 0x2a1628284be885f 0x280a534c51714d1 0x125450f4a038c9a) (w 0x22de45a88b6943f 0x244247fc8f911fd 0x19840c149119156 0x198e33181828cc3))) (q (q (w 0x60a332c6650305 0x19a40c146678cce 0x19a634083408307 0x169a1a0c6850681) (w 0x1ac432845a78d4e 0x194635986508d03 0x1a2a342c6ad0d35 0x1ab4336468b8d5a)) (q (w 0x19ce35686728cdb 0x19a2331c6af0cc5 0x1aac33246698d5e 0x1a0e35586828ccb) (w 0x199a337c6a50cdd 0x1a941a046678d4a 0x197e34c865e8683 0x1a1a34ac6990d29)))))) (q (q (q (q (q (w 0x19f432c46878d32 0x5ee0bd80128cb3 0x4a0c3c1870025 0x5fc009417d82fa) (w 0x19f63a3801282ff 0x4a34cc71f0025 0x1d9c009469b8eb6 0x1a9e3b180128d4b)) (q (w 0x4a355c6ff0025 0x1d7c00946ad8ed6 0x4e35d80128d5f 0x652005c00b0329) (w 0x440ca400f801e 0x14e419f81788023 0x6562a0853682f3 0x14d229bc1cd10ed))) (q (q (w 0xf2c2dd453588d2 0x16ee19589e88a73 0x288a358c51113e5 0x296c3b646b38a2a) (w 0x1bfe1a883e88d77 0x29f238fc3a91481 0x1df42b285af0b06 0x1c7a3a3c7810b36)) (q (w 0xfc420a87730b36 0x1d1e3a387828e3f 0x1d6e007800b02fd 0x1d1e1f8841b0e8d) (w 0x19223afc59b0c91 0xea425e47638c3a 0x1dae02b81fa8ecf 0x21de17d80570275)))) (q (q (q (w 0x27a600680b90911 0x1e0a4f9c0d108f1 0x290620d8a2394fe 0x225252dc3b11499) (w 0x17e435d48958efa 0x26cc3bf859b0c92 0x1e043bb861d0bee 0x17dc38f877494fb)) (q (w 0x119445985e08e3f 0x1c0408b871f0a56 0xc0418683210ede 0x1e0c44b85eb0c5e) (w 0x187453e863b0c96 0x1dfc3c087771366 0xd3c3c385f70a66 0x1d0c36e471f8efa))) (q (q (w 0xc3405b82829167 0x18bc4d9c5e10636 0x110c27484cf0bd6 0x14cc3be834f0e3e) (w 0x162c4a2471f8bf2 0x29043258783150f 0x290638f87870efa 0xf0c26685d90e8d)) (q (w 0x23fa3a3c4eb0f0e 0xd5c0ae872101b2 0x14ac3b9848f0966 0x29f4275874714b6) (w 0x1dd438f83491482 0x1dfc2fc85f70eda 0x1d1e06c89cc8e3f 0x1d8a1efc16f07bd))))) (q (q (q (q (w 0x24fc32448ff8b3a 0x29f62ce86489483 0xfb41f48055076d 0x2a2e10a85909513) (w 0x29ce5398a8d8c5e 0xf6a53eca7d0f01 0x2a061f884251502 0x7ea533c3fb14cd)) (q (w 0x2c4894a8f80a6 0x4f2548c00f0022 0xe7c1ed413d8012 0x2a5618686309527) (w 0x192253cc2cb14f1 0x133254bc76f0c3e 0x17d438f4a998786 0x10ee21d89d88e3f))) (q (q (w 0x12fa54dc61911dd 0xde41f64a9d822e 0x2a7e1db8055000e 0x1264550c0cf08f1) (w 0x1a462c186909547 0x2a9607980ed1225 0x1c82553c4690c5d 0x1b7424c81611542)) (q (w 0x2aa621a8aa182da 0x1aec2ff8aab8eea 0x1dd42fd8a0e955b 0x1e1455686191552) (w 0x5ea507c7870e3e 0x18643244aad8052 0x2ac62cb8648955f 0x1dfa555c4a11555)))) (q (q (q (w 0x1dfa559c5fd14aa 0x2aca55ac76d0bfa 0x1aec0b686dd0932 0x2ace21a80af0ee6) (w 0x11f406b80d313b1 0x44c32484c307ae 0x5740b287210e02 0x1dec24c84970dba)) (q (w 0xf5c23b40d38e7a 0x1c0408986490986 0x34c0ae81650e42 0x3441ab8ab481af) (w 0x35c36e847908ee 0x186421a8ab301a6 0x1aea069c0af0ee6 0x17ec3bf40d78bfe))) (q (q (w 0x2bc3b986490b42 0x34c3ba80d70c32 0x22543be834f08ae 0x2952069c71f0f0a) (w 0x2aac06940d7886a 0x1e1c3be834f141e 0x2132069c71f0f0a 0x17f452f89c10bc6)) (q (w 0x18aa0b2c4cf0266 0x59423489c11516 0x1b742ff87750932 0xd3c52786bb02da) (w 0x1ddc3c388950efa 0x10b423b416581a6 0x12641ab8a7b08af 0xfc436e85ff0eea))))))) (q (q (q (q (q (q (w 0x2bc295877302da 0x1aec2fe877f0c8a 0x2136297857a892f 0x14a44a287810b06) (w 0x125c23284cd073e 0x59435d85fd0efe 0x1df41a786410c8a 0x1c7c3c28787112a)) (q (w 0x29020b2c0d30eee 0x192224bc7810c2e 0x125c3c249d98c2e 0x244a507c71f092f) (w 0x132e2658a07148e 0x1842507c165141d 0x1db452282b30b9e 0x2a8c3bf85fd14ab))) (q (q (w 0x1c8424c80cf1466 0x1e140b681610dba 0x225405787730e3e 0x16845408a5894f7) (w 0x13342fd839f0efe 0x1dcc53d87750882 0xd3c50780af0a56 0x1ddc3c388950efa)) (q (w 0x1922069c16501a6 0x295423c4a0f8c36 0x19242cd877f0bfa 0x185c0b08721019e) (w 0x12ac3ba86dd0f02 0x594069848f0942 0x1e143c3877d069e 0x144452c40d38e3e)))) (q (q (q (w 0x58448141658eee 0xc1c13183368957 0x3240c5818f0546 0x3243a584708193) (w 0x1dfc52281390aca 0x25842fd85ff0162 0x5b40b4816111f2 0x13341f080590efa)) (q (w 0x14ac20b80af0f06 0x3260b284cf0956 0x1104255c16111f1 0x12aa064c1650192) (w 0xd3c06980c90942 0x3263c388950efa 0x17ca069ca8d0c55 0x186425e4165854e))) (q (q (w 0x18ac0b286308957 0x12f63be8a9082cb 0x15a20e5c1cb0879 0x14041a74895838a) (w 0x195c351450189fe 0x240e23589ac8d47 0x158c3a749ad82ca 0xe341c485be8e9f)) (q (w 0x170c1c985c094ab 0xaa6154810a94b3 0x183430a82970bd1 0x29ee1e383b4852f) (w 0x2a2e315846902c9 0x225630688950c21 0x139a34fc6690d3e 0x1dfa273c6830d2e))))) (q (q (q (q (w 0xa7c2f946838bea 0x19c633881728d2f 0x1e02546c5e314c9 0x2a4653e87850c2e) (w 0x177631785dd05f5 0x1e02555c5f51521 0x28da559c76f0c3e 0x133c09987210bf2)) (q (w 0x2aac559877f06ae 0x29f43ba89411522 0xd5c22b894113a6 0x25043ba8aab0efe) (w 0x1ddc30e878088af 0xa1a22bc45714fa 0x28de17f82fd0536 0x115e22b85f71521))) (q (q (w 0x280a53ec3f70a3d 0x49417e4aab85a6 0x134405c8452824b 0x2ad622984cc9567) (w 0x114c4f4c0bb13d1 0x2ae61ab8682956f 0x134255dc58b02c9 0x3405c8abd876a)) (q (w 0x185255fc9df08a6 0xea41ed4ac18596 0x2b162fb87749587 0x2b1e22b81610ef1) (w 0x115e22b816d0ef1 0x12640678ab908f5 0x2a443c384570dba 0x2a445628ac70e42)))) (q (q (q (w 0x13d4278834e88af 0x10b41cf897a89e3 0x20f227ac4cf09a2 0x133241ec46b0792) (w 0x19404f497b9566 0xbf405b82869523 0x19cc0f74ab385f2 0xd2406441ef8cc2)) (q (w 0x163c3184661868a 0x10ce219843a8ce7 0x18ba21dc3f10b89 0xf1c2664ab9842a) (w 0xf241a74ac5879a 0x2b262c6862c958f 0x1bfa565c309066d 0x10d423b46ff873e))) (q (q (w 0xfa41c58a4c959b 0x2b461d8897a959f 0x2b424f9c49513e5 0x1d7c3bf4ad38692) (w 0x132e05c84ca95ab 0x2b5e34683fd0cd1 0xd7256cc6690d19 0x12f256bc51f15ae)) (q (w 0x140a56dc31f0636 0x6c56b4add868a 0x1e0c51d85650aa6 0x11cc22b87710ef6) (w 0x147424d849d0a5e 0x28ee2fd877f0b36 0x159e2b3819d0aa5 0x154c56bc2af0c1d)))))) (q (q (q (q (q (w 0x2b8618682f895bf 0x16fc2c1857d03ba 0x2b7c2b1851f07e2 0x174c132826f0ede) (w 0x14bc30b859b1476 0x17fc3b685fb0efe 0x1a404c86bc95bf 0x8041f483ef0832)) (q (w 0x15f41cf83bb077e 0x19642c3803d0af6 0x1a3434786690cc6 0x154c1a8801b06ba) (w 0x2b7c2f386070aa2 0x126c24f8a3b0ace 0x166c297851d093a 0x1db43bf87810c2e))) (q (q (w 0x1dec23985ff0bf6 0x115c3b9873d0ee2 0x29843c287870ef2 0x15e42eb403d8ef2) (w 0x80605b84ce8133 0x272a24dc75f0f01 0x104446d449d881a 0x15e61b18a888acf)) (q (w 0x27c22c3c29b0505 0x13fc31746078ada 0xf42fb8a6089ff 0xe0c34f403d8ef2) (w 0x133a32cc5210c1a 0x17ec3ba4663888a 0x1a3c24d877e8d1f 0x126e3bb87850c32)))) (q (q (q (w 0x2a22347c3491575 0x290426b868f10ae 0x1ddc21a803d0c32 0x115c3b9849b0f0a) (w 0x11cc4a0877910ba 0x1dba24dc7790936 0x18bc180830d05d2 0xf0432c85e30b9e)) (q (w 0x1dec32485210b26 0x185c2a487790ee2 0x17ec3ba84310f02 0x10b4267810d0f0a) (w 0x1e1c24d803d09ae 0x19660e381b88937 0x1dbc137809905cd 0x1db430b8301061a))) (q (q (w 0x178c34e88948133 0xdf40d3862f0d16 0x11e423b809901b6 0x29042d485210c92) (w 0x1de42fe87870eda 0x115c2a4803d09ae 0x1e0430b85fb0eea 0x17ec4a0849b0f0a)) (q (w 0x185c3af40998ef2 0x1e1404c877f0f02 0x36e06c89d08133 0xa5e34386a9052d) (w 0x1e0430e85f515a9 0x164224dc7770132 0x17dc04c469d8692 0x226426584cc8d3f))))) (q (q (q (q (w 0x17d404c475f8762 0x22564d984ce90af 0xecc0fd82ff152d 0x22542ef84cb09a2) (w 0x115c3b987810bf2 0x2174315862f042a 0x14cc01e84d70ef2 0x126c04c87810b36)) (q (w 0x2b82265c8570efe 0x1dbc30882cb119e 0x176c48286490c3e 0x1dcc01e84d70bb2) (w 0x126c3c0859b08ae 0x1e1c2f188570efe 0x1a7c4a080990996 0x10d423c403d8ef2))) (q (q (w 0x126e43a82fa8133 0x1232265c0cf0131 0x23ec004802708aa 0x13ac568469f86c6) (w 0x1ddc49f8aae89d7 0x225c34748578f0a 0x217601e877d0192 0x22561a1838b1511)) (q (w 0x1984454885710ba 0x1df422b8773007a 0x21761b28ad490af 0x225c27d87811512) (w 0x1e1430c88570a56 0x115c3b986611152 0x215e3bb803d0efa 0x1e04544861d10b9)))) (q (q (q (w 0x1ddc42b871f0686 0x115c3b986611152 0x2b5242bc03d0efa 0x185c0ca8a050ac2) (w 0x26c1cb87850f02 0x32449e838b07da 0x13b429584970ebe 0x1df433088a910ae)) (q (w 0x58401e84570ee6 0x178c4e040c9807a 0x17e45228611061a 0x14ac0648787091e) (w 0x1984454885709da 0x1df422b8773007a 0x1e042cd8682807b 0x1e0401e8a9688af))) (q (q (w 0x1e1a01ec0c908ae 0x115e3bc80c98c9a 0xf224bc4dd0981 0x25a330c78314fe) (w 0x195c1b080610032 0x19a434482d50d1a 0x178c26f83f50c26 0x18cc26083db051a)) (q (w 0xccc2a483df097a 0xea411e81d304b2 0x162c3c085c3128a 0x252c03681130772) (w 0x1b7439087010d7a 0x5840b4816f0eea 0x225c3c28aa902da 0x1df42b183970e3e)))))))) (q (q (q (q (q (q (q (w 0x18d439e87710ef6 0x123c01e87870c6e 0xd862f6862e812f 0x1dd42928aa90f0a) (w 0x9744a58adb097a 0x16fc2e2858b0b1a 0x25e3c3877d012e 0x1e021efc5ed0c59)) (q (w 0x135c3908701130a 0x25c295816102d2 0xf422b87730eee 0xea43c040978cc2) (w 0x25c0b087211502 0x1dcc3bb86370cc2 0x12aa04bc03d08ae 0xf342df4457886a))) (q (q (w 0x32401e44ab869e 0x1dd4347894a8caf 0x1df438f87851552 0x1e1c32587830eee) (w 0x225c32b8779007a 0x192c3c18415112a 0x25c01e877d0f0e 0xfb2330c6570ef2)) (q (w 0x2aa43ba83630d3e 0x225c27c87770f0a 0x19840b781610a56 0x1e1c32b87790efa) (w 0x1bfc23d4669812e 0x1dd424c80cf0982 0x1c8408986690bee 0x1e1c0b681610dba)))) (q (q (q (w 0x14ac26b84fd0e02 0x19843bb803d0c6a 0x198632b8779012e 0x288a334c26f133d) (w 0x25c01e8661082a 0x277a04bc6570ef2 0x19862c5834f08ca 0x26b2341c0bb08a5)) (q (w 0x13b43be871f0cc2 0x1dd42168aa08cc3 0x19841a184a513be 0x13b43c3864b0f06) (w 0x25c01e86570ef2 0x15b41bc88fa8caf 0xc3409c85c50012 0x24142678adb0666))) (q (q (w 0xd3c23684651382 0x252c0b7816902c2 0x1df427684150ebe 0x27ec09c84ce8cc3) (w 0x270446785ed1352 0xcd41d98009097a 0x23ec109825d0666 0xe2c49e85bf1302)) (q (w 0x5bc4a58661072e 0x10543af816102d2 0x192c3bc878309da 0x1df432b87870c9a) (w 0x14aa32bc097007a 0xf4064877909da 0x1332064c657012e 0x18dc550842d1526))))) (q (q (q (q (w 0x584390806d07e2 0x1af43b9809709da 0x3243258783084a 0xf43c3864d0ef2) (w 0x1dd422089de8cc3 0x13b4256841b0cc2 0x193432587790f06 0xf43be80c90f0e)) (q (w 0x13b405740c9812e 0x192c3bc87830cc3 0x195c06487870c9a 0x18b201ec03d012e) (w 0x18ec29040978426 0x195e204851e8193 0x28d2344c63b0a39 0x1e6a346c15b05ba))) (q (q (w 0x274c268469f8c3a 0x1e6c2ce878c8dff 0x1c860fb82fc8e3f 0x147a39ec1dd0445) (w 0x14843c9475f89ba 0x215e24f85208ef7 0x217624a85070a41 0x135246dc27b0015)) (q (w 0xa6c17f49418266 0x22ea4e5c2fd1367 0x28163cb8011001e 0x1afa511c4f90c61) (w 0x4a417e4a3b87f2 0x29162ce879a9483 0x21540ca822d0ac1 0x166c3b687990bea)))) (q (q (q (w 0x1e5c3cd893d0b3e 0x1e341c58397068a 0x8b432c4a45948a 0x1e742e286598052) (w 0x1e6c0ca85930ac2 0x164c522879c94c3 0x17d45304a458f36 0xfb43cd859b0f32)) (q (w 0x29863cd859d0f1a 0x1634317831b1409 0x12bc235846d1206 0x1e64530856d0bf6) (w 0x29142c9879d0b36 0x167c3b683ed0116 0x12be3cd859d0f1a 0x29143cb868f069d))) (q (q (w 0x29fe29285930f3a 0x4d40fe82530465 0xd242328a89099e 0x156c485852514fe) (w 0x167c3b6808b1176 0x1e341f683e900aa 0x164c3ce8a610b3a 0x12bc3cd859b0f32)) (q (w 0x1e6c2cd87990bea 0x242e26e8a84895f 0x8ca502c00b1409 0xc5c3184a618ab6) (w 0x2a0603b823894ff 0x190c31b848f0a41 0x1e7420a879307e2 0x16743c684af0b26)))))) (q (q (q (q (q (w 0x2141f744af8f36 0x1e742c9879a9527 0x2a86566879e952f 0x8ea554c55f0471) (w 0x1dea557c967037e 0xfac1f88a97082a 0x2143218637091e 0x2b462af823a9577)) (q (w 0x166c3cc805b095e 0x2aee0428abb0f36 0x190c24785f51541 0x167c3cd4aa186a2) (w 0x8d255dcabb0eda 0x7f44d2855d0b72 0x167c3b689030b1a 0x166c3cc85930f3a))) (q (q (w 0xf841f38abb0f36 0x29141d8834f095e 0xd3c2328a310f2e 0x22ec52287970762) (w 0x1e6c2cd879906e6 0x133211acabb095e 0x8d4481c4d10172 0x166c3cc83731176)) (q (w 0x22f455d84af0f36 0x8ca11aca450f2e 0x2a843c74a4583fa 0x1e6c2cd879906de) (w 0x8d611a8791095e 0x1c7a257c2550471 0x11942674235846a 0x2341f64aa188d6)))) (q (q (q (w 0x14cc2f086009577 0x2b7e1e183b695ab 0x2a0a571cabb07de 0x4ac45d4ae587f2) (w 0xd1425a4ae7825e 0x1e5c50244b18962 0x281614082fa896b 0x1e82574c5fb117d)) (q (w 0x1fc11c4aeb893e 0x15641c6857095db 0x2bc62af81be95df 0x2bce10882130c61) (w 0x2bd6017848b01fd 0x12d257bc1cd037d 0xbe257cc309060e 0x1e4a57dc2fd016e))) (q (q (w 0x28ea57ec6bf07f2 0x28ee3b6888700f6 0xd3a57fc3a90981 0x17ca580c89906ca) (w 0x17a2581c5d908d2 0x1aa614985e98d52 0x133a582c1e90af9 0x10441f44b07917a)) (q (w 0x2c2e2c1857c9613 0x1602586c29f050d 0x9244974b0f83d2 0x211c2da4b118312) (w 0x237e07788de9627 0x2b1a58ac0b302fd 0xe2426a84d108ce 0x2b7e56f83ec962f))))) (q (q (q (q (w 0x2c66406852f0aad 0x26ba58dc1f7146d 0x5ec11d4b1d8366 0xdbc4bf4b1f82fa) (w 0x8dc0e4805b037e 0x49a590c08d0472 0x202a591c0f501de 0xd442aa4b258b8a)) (q (w 0x2ca61cf8580964f 0x1b124d5c1311355 0xd442ab4b2b8812 0xfbc58b83ea965b) (w 0x18b41e68502962f 0x2b641ae4b2f8c5e 0xf24215435d8672 0xa1c14f862c95b3))) (q (q (w 0x2cce0d085549663 0x154a59ac2591595 0x2ce60d08b378a5e 0x55259dc1e905cd) (w 0x134259ec12d016a 0x2cfe536845308ce 0x2d06003800d01fd 0x114a5a1c2130b21)) (q (w 0x6844034b4588ce 0x22b61b388ac968f 0x2d261a78443160d 0xd142778aa7160d) (w 0x2d2e0b0801e954f 0x15f25a6c0891291 0xd9444b4b4f8a5e 0x2d4e1c5837896a3)))) (q (q (q (w 0x261a5aacb4b1115 0x50a030c05f00c2 0x1ae208ac115017e 0x1b0a4c3c06f00e2) (w 0x261e4c3872900d6 0x16d25abc3f70d85 0xcac3914b5987f6 0x2d1c3c94b5b865e)) (q (w 0x2d763278a42968f 0x1c225afc0d908f1 0x2d863d287290222 0x1c62508c5971421) (w 0x2d8e3da87370222 0x125e3238641092d 0x207c007800b0d49 0x160c26b8a9496cb))) (q (q (w 0x92c123800a96cf 0x92c123875a96d3 0x2db610581fc96d7 0x2dc619b8b6f8466) (w 0x1ebc007800b1121 0x1ea4192879096e7 0x2236446872296eb 0x8ca538c32b14e1)) (q (w 0x3c005817d02f6 0x8dc040873096ef 0x1cc25bcc1f7001e 0x2df60058b7b82b6) (w 0x2df45bc875716ed 0x423abc4b5065a 0x12d4196875716f6 0x14457d86988eaf))))))) (q (q (q (q (q (w 0xbf411b82330052 0x1445564b7983e2 0x7c4556c2370466 0x2df621a8a8496f7) (w 0xbf40f88afb16f5 0x1d5c1848b7b83e2 0x1d5e17082df05ba 0xb740ad8b5b0d19)) (q (w 0xca43c4468d8eae 0x445b94757865a 0x1d5c0ad888c96e7 0x125a346c2dd0d1a) (w 0x2d6c51a4b7f8752 0x2d6e26b8630946b 0x2232346c3350d19 0x2bec55647578eae))) (q (q (w 0x2dde0088b769703 0x2dda5c0cb8105f9 0x11525c1c73116f6 0x1a625c2c4c708ce) (w 0x44398800b001e 0x11bc2f94b878e62 0xbe25c4c6310c5a 0x18ec44e4b8b8576)) (q (w 0x2e3e1248aac971b 0xbde11982b905ed 0x2e460408087030d 0x13525c9c3f90a3d) (w 0xfe45614b958176 0xbe25cbc6470c8a 0x7241194b998542 0x83c5c54b9b839e)))) (q (q (q (w 0x2e7e3208b7c973b 0x11425d0c3151565 0x148c2f9445188ce 0x2e8e43f820f0a47) (w 0x131c55ccab90c55 0x16345884ba58a6a 0x2ea60438154974f 0x2eae0f8891f05f9)) (q (w 0x2e625d6c4dd1725 0x10243ee4b998532 0x6cc11d4baf87f2 0x4bc095888e9763) (w 0x2d5c2904bb38f56 0x2d5e323863b10ca 0x1ed45dac64710c9 0x127c36b4bb78d82))) (q (q (w 0x127c5134bb98e3a 0x2ef625685c49777 0x27fa5dfc3fb07b9 0x127c5e0c6470c76) (w 0x2f1643287b49787 0x1c124ffc9ff0f49 0x21925e3c7ab09ba 0x14dc55d4bc9893e)) (q (w 0xfe42e282390f1a 0x14843b683f11476 0x17ec3cc8a030f3a 0x58435f8793093e) (w 0x1b7c3d0833502be 0x191c31d8325064e 0x14de2ff868d0596 0x8cc04381c9037d))))) (q (q (q (w 0x2344ff4bcb846e 0x127c53886470c76 0x6fc00381fc93ff 0x2f2c4ff82390392) (w 0x1e24538894d0bf6 0x14dc37087b90bfe 0x94c5e249ff8d1a 0x1e24538864713fe)) (q (w 0x1b843dc849f0bfe 0x1ec24ffc68d0a6e 0x5843d54a718bf6 0x1b024ffc53713fe) (w 0x14de29b89ff02be 0x21c03d80810025 0x2f160af801293ff 0x2f140fb8335046d))) (q (q (w 0x2f164ff853701ea 0x191c31d8a2b0da9 0x1b1c08f86b709ba 0x58435a86c90266) (w 0x2f140aa868d02be 0x289a4ffc53713fe 0x1b1a5e2c6470c76 0x2ec24f8bc512ae)) (q (w 0x1adc36482fb0daa 0x1ad40ac833102c2 0x3bc0aa808d00f6 0x1a344ff800d0256) (w 0x3d45d449ff8a6e 0x112c4ac88de9753 0x7dc0998ba902fa 0x11bf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028448957264014187361744988487686),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,1835103),(30,95663820357678),(48,16616688715103144019930474951534026758),(62,8264825944947636494359),(75,134153036505261),(76,4243174525351855054870),(87,1085491220020134095),(100,436900846807679039),(105,134156526518476),(107,34760417766588171598618703),(109,4538295406734017486879),(112,1049409090042396728),(115,1103452285570842680),(123,968374535870169230),(138,3394610770115943407635),(145,15839494325),(146,846779545692643467),(147,981864992377716826),(158,8043618171440365387911),(178,133056746455252),(185,10847144907794660253702),(188,194620672491619),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,15302680759),(193,14905419600110310195234),(194,92918531571846),(195,99515601338502),(202,1982691),(211,12027736546106405347334),(220,819750800968704134),(221,3187027),(222,481939042574352426),(223,1035927981128999046),(229,2312442308819152052944432278290450),(245,2170465435547780508135207559380998),(247,2028384577127457100133599765872650),(252,102266259734699),(253,95669055742090),(254,102266125508746),(255,3210012722792375926809),(256,990912328639078547),(282,119309226336310),(313,11289920815357093109778),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(324,1089973376486105234),(325,1089973376620322962),(331,21270102386402460536704071311141961794),(340,74054676273597726984421512),(341,914289554805743658),(376,6973675491067398676618),(379,465521978879489530049099808922),(416,14794739153262386675778),(430,247614002861602096447494873094),(431,13282155690358707970088),(432,133605428265141),(460,963857737203523639),(495,133606502006965),(521,8080642289266014240910),(535,2028466291749516060052333485178886),(537,2332724719933924086383570313297926),(539,1026944424662892697),(541,132506721845329),(542,12470512451469814947858),(543,12470512453668838203410),(552,995415378779332754),(555,4243174525901812195402),(570,35063091947850996377903154),(577,537330963343554408828233695367),(579,806178421918326822),(580,842270998531358858),(587,3579078218551902052378),(589,8965964399367460831366),(590,1085492868750647503),(593,1026940026482163865),(596,1040432131049119914),(597,72846340947973834312122568),(598,1085492869623087313),(599,1085463728604979342),(600,123159866687640),(602,819754099772031030),(606,810743601982406702),(613,34760085711682396609568793),(627,247616118703174372530829410332),(629,73148314107924214735036621),(632,1026942225773822109),(634,544759811656337898989312368738),(639,134154714316957),(640,125359158263965),(645,1090000867498361044),(657,1103514965451964596),(664,544999333096251417),(665,1884387),(666,16443400371),(667,968376186882482239),(668,130306155094188),(691,1085485721589465289),(692,13282160193960348811304),(696,128108541313192),(697,131957033337000),(700,8043748804420351656137),(707,851282596369686674),(708,1639371844329504812),(712,131957301805228),(723,122105640351707897185026094),(733,8080520681082233282607),(746,4501528034769327579191),(750,8966108527751958323354),(756,1819518578539003956),(761,134706416484532),(771,132506990731433),(808,1819525176011653216),(809,14351864145614343323654),(810,8486466158039661658246),(811,4722875442960161013777),(812,100067437764751),(815,3318037),(816,1085491219953025231),(817,990912328840200339),(818,14647165183078376472610),(819,14794739135668052885538),(820,517946396431925270),(821,990912328437547147),(822,3186983),(823,3285287),(824,14905428604010761609222),(825,120960037912749),(827,3186995),(829,11548112178695171801122),(830,80273610948675),(831,136127569817955574348880391086603411529738),(832,1801510777502171232),(833,1089988771796639923),(834,3187043),(835,14942313105852063088706),(836,436900847076180031),(837,3187015),(838,12416393279),(839,133057081999565),(840,8744553898448700424272),(842,3318099),(843,134706416484531),(844,711649014735487006),(845,1035908187906162790),(846,131957301878956),(847,100063813263414),(849,13466573562360965169186),(850,1089951383434608754),(851,1080944184179867760),(852,1819518578539003955),(853,702641815480746012),(854,80273610948728),(855,80273610948714),(856,414381198463688735),(857,396364600662482975),(861,1013409983393947694),(877,684627416971264024),(895,66196141802131443843579992),(911,113261912383542),(912,846779546028163211),(926,6309281903255759478798),(927,569517102945257209550647640198),(929,4722911475605000618009),(930,4464621029226829250616),(931,391843957598208031),(933,1103452285570973752),(935,132505110683753),(936,788221204657979531),(938,123709756686490),(939,102266796490815),(941,8412526043962317013138),(943,4722803383716654219293),(945,4722861937658837033022),(947,36876185524866912287866959),(949,95669055742107),(957,67706561089774499316498486),(1052,8264925050529462878257),(1053,126457662546031),(1054,125359158403281),(1055,113813011112078),(1056,131956831797359),(1057,33247747651866065744683025),(1058,4058747620858488348719),(1059,1035951067181686880),(1060,1080987066072694873),(1061,8264979067335235330075),(1062,36876480744838482845556810),(1063,576514084523606047),(1064,8855473062466563088465),(1065,932336942758183047),(1066,8412692695292820635790),(1067,4722911471757179879449),(1068,1094495120404332698),(1069,33249260347934903160397866),(1070,576514084456497177),(1071,1094478076094898346),(1072,8855419025868775497821),(1073,132506722107441),(1074,508960090515767313),(1075,14631256187),(1076,131956831281259),(1077,1040449725315760270),(1078,837765749099683982),(1079,33249407921889691860066318),(1080,460566288716981280709896552462),(1081,4722911471757179936848),(1082,1094477525801844870),(1083,539798683541831705747122258066),(1084,4464621033075656671270),(1085,4722911480553876947000),(1086,596757225119620152176533700742),(1087,16375980203),(1088,1085497268139466959),(1089,102816753746073),(1090,963850593868234838),(1091,6715330993791345016878),(1092,576514084792041503),(1093,119861130018911),(1094,837769596852756510),(1095,1008886590141939808),(1096,837749804301860922),(1097,2028448957264014187371642338213922),(1098,981904029738721481),(1099,125359426871496),(1100,120410416455834),(1101,1026944424931451080),(1102,4722911482203815600184),(1103,67705712620638843091812430),(1104,38690090862213657396699161),(1105,8264857495984155508782),(1106,833200019615301654),(1107,7969961829222340280455),(1108,1026944424327389391),(1109,117661569892447),(1110,1085481323139809415),(1111,67705712395414326200385558),(1112,936862535503962271),(1113,430849077575369167178534682670),(1114,1876188),(1115,8929215040155704426676),(1116,7896026205551691227270),(1117,819735405792378934),(1118,125359158419656),(1119,1008923976489705526),(1120,932341340804694166),(1121,7896057741189812011054),(1122,932341891634380959),(1123,963869287847886934),(1124,14315123807345938333762),(1125,1080977170870689822),(1126,1876156),(1127,101166748098698),(1128,824254950485975182),(1129,990912325216264334),(1130,8744306190573187645514),(1131,102816686686381),(1132,12550815898),(1133,73450656099157882072006791),(1134,67706745750898610778406958),(1135,8080642281020750913695),(1136,842260551895662682),(1137,788217356300238987),(1138,842269348257251467),(1139,1026944424595816648),(1140,132503769120943),(1141,8302030243598126940214),(1142,8302030243596516327454),(1143,36876480672772091640733722),(1144,1085491220087185486),(1145,123155906568222),(1146,16107962497),(1147,123157517180982),(1148,963865988372881454),(1149,62871780463815627174445190),(1150,125908443971679),(1151,4722848419712927916094),(1152,102266259619903),(1153,120960977551507),(1154,990912328639307915),(1155,131951999442974),(1156,113260301770782),(1157,4501442453182267760666),(1158,119857371611231),(1159,117658348355679),(1160,4340945734234271602232791088152590),(1161,783706608773414958),(1162,927821796849270862),(1163,16376365243),(1164,130303873360014),(1165,1089957978155278366),(1166,1008869545362612320),(1167,103915594293390),(1168,16376496315),(1169,554643081245540164553937305622),(1170,126458870636646),(1171,842269899086741643),(1172,932347939015483531),(1173,4058499894839288782862),(1174,1035923583082487942),(1175,8892393619499202773160),(1176,16107036775),(1177,96218610188430),(1178,100617059377294),(1179,8486340030308973068315),(1180,846779546565255338),(1181,102816619602090),(1182,132505715417264),(1183,16107552879),(1184,986403780672577695),(1185,123156980162656),(1186,8892393619499203035336),(1187,3210012722792375828505),(1188,1040445877024571527),(1189,1026944424662982860),(1190,101717040799896),(1191,4722911482202070384665),(1192,120958024523918),(1193,36876480528639309231087642),(1194,8707908161061572706400),(1195,986403780940742794),(1197,64987363506908916447821854),(1198,1085497267669557424),(1199,8486484158686758821927),(1200,68917073721256414553882774),(1201,990912326558498963),(1202,8486322025257252348046),(1203,96218677321870),(1204,103366642786347),(1205,6530642832140206948366),(1206,120410617782426),(1207,65977879126102),(1208,14429339750),(1209,7651246166),(1210,102816753819802),(1211,33249407921889691792883726),(1212,33248374904215516744073233),(1213,8929215044004330766538),(1214,38690090848701209583083568),(1215,932356186829086879),(1216,1085491219147604166),(1217,16616688732438838669006218255830958086),(1218,32342234076958386618097693),(1219,927828394320977935),(1220,38690090848701209247350832),(1221,2287648496958237302809),(1222,34156212967058508257304590),(1223,4340792216068984735397028978540558),(1224,1008893734148317239),(1225,8053899350),(1226,8053997654),(1227,7651115062),(1228,8080637788415165923467),(1229,102815948423322),(1230,102816686645419),(1231,265742617940377622),(1232,806178421851078678),(1233,38689795687284129889910801),(1234,132506722107567),(1235,936862532081139847),(1236,1103514963975757970),(1237,8265127720761850642528),(1238,133056746455257),(1239,837765749099577482),(1240,8043744272225300602907),(1241,851283146058317978),(1242,806178421918326806),(1243,752135226389880854),(1244,544965794837291033),(1245,36876480744837932821069866),(1246,837765196256469035),(1247,103366375375017),(1248,134155519877308),(1249,6715398548333900587023),(1250,990912328639144095),(1251,3800308533151081553942),(1252,4722911482202070376473),(1253,102816485294234),(1254,252231819058208790),(1255,33249260347934903093248014),(1256,553991138517336086),(1257,995365892903387224),(1258,4464508405146586365969),(1259,72846488503903778604712080),(1260,4722884457307113766974),(1261,4501275802401184669725),(1262,113263389532315),(1263,990912328639299788),(1264,3800308533151081578543),(1265,436897548205604886),(1266,986391685037965471),(1267,896313094615187591),(1268,116011027513491),(1269,4243030392569445408806),(1270,14764908605),(1271,1103452285570973784),(1272,132506990739625),(1273,3579091736498885025817),(1274,36876296263881448235851818),(1275,4501523521823851372599),(1276,34156212967058508525740046),(1277,134702725243050),(1278,1026941125658230984),(1279,7932933213844108992528),(1280,4722911475605671706649),(1281,4464621029226963206169),(1282,1094478076094660755),(1283,114363102093451),(1284,8412701704141342359691),(1285,134706416525492),(1286,4722915973706533027887),(1287,4722884457306241089595),(1288,508966138500882511),(1289,12550750362),(1290,252231819058208793),(1291,4464391319254533922841),(1292,4243030392569445408790),(1293,36574249073735101912915990),(1294,797233351916126238),(1295,3579091736498079719449),(1296,33249039131134402605752334),(1297,129757473317052),(1298,67707483638682556216574095),(1299,4722803383716654284829),(1300,120958897004723),(1301,4722911471757179977753),(1302,14765490293),(1303,1035925232752582790),(1304,990912328639144083),(1305,3800452665933491200022),(1306,100067236364351),(1307,8929066404872709161106),(1308,4464621033075656900678),(1309,55011991501149145550733358),(1310,932332544376094859),(1311,72846488287688108356124764),(1312,986391685037899933),(1313,4722875442960160981071),(1314,6862981525173181923466),(1315,114363102478471),(1316,833236307928842344),(1317,1085491219147604103),(1318,8486466158589753508040),(1319,123707541798975),(1320,3468384250458057990169),(1321,36875705900513246224801823),(1322,132506990485703),(1323,130307229155533),(1324,132506990485680),(1325,69521315265630145689002184),(1326,289712427268365160154757873716),(1327,103915527061567),(1328,1049465718582927530),(1329,36875595084923220812709919),(1330,544999334170386520),(1331,34156213111191290935238673),(1332,4058644027621698166801),(1333,2312442310028077872559061452996626),(1334,986403780672577675),(1335,3468402267055859392541),(1336,118209983070266),(1337,9003092095590653927628),(1338,16376496221),(1339,995365892903387216),(1340,11811659833),(1341,130305953980554),(1342,4722875442960161013839),(1343,129757137559709),(1344,792729752825897095),(1345,576514084523606095),(1346,4501442453732627988506),(1347,8892366596800584982728),(1348,981899081869263046),(1349,133056746455251),(1350,1103448436743397464),(1351,95669055742095),(1352,4219246330294658328979492876402824),(1353,932356186829086859),(1354,15839494331),(1355,131953610055734),(1356,990912328639324365),(1357,4243174525901812195354),(1358,36875705900513246224801821),(1359,569518312424587249826945130696),(1360,120411087610010),(1361,4464535452036943306777),(1362,6752292044734167334958),(1363,1026941125859442842),(1364,1040440927142142094),(1365,4464621029226963197977),(1366,792729753094414482),(1367,8486322025257252274310),(1368,4722915984152900263998),(1369,8929070911221921120426),(1370,73148129640483477639479442),(1371,8929188018558074314926),(1372,16376365229),(1373,936862535235526815),(1374,8117553794013985980554),(1375,73148129640483477639512268),(1376,833236307928744024),(1377,33249408066022474269712398),(1378,130306826453197),(1379,1026942225304133832),(1380,134156593365165),(1381,102816686669997),(1382,4243174525351855054918),(1383,8486479672687237652682),(1384,1040440927074992270),(1385,8929215044004330725581),(1386,9003047053546394927282),(1387,38690090862208706373115943),(1388,8855446083207178027152),(1389,103915527143470),(1390,8265136760399987286172),(1391,8043712772873949134986),(1392,12550815914),(1393,65894095012852749934117002),(1394,576514084523597841),(1395,6899902026121131114550),(1396,1040454671439437878),(1397,819708464468508697),(1398,932341891634348177),(1399,15637995688),(1400,896316392680513670),(1401,14765400237),(1402,896316391606640786),(1403,1049465169229701254),(1404,851283146125410358),(1405,103366643761299),(1406,8264961079324334219318),(1407,36876185524866912287842330),(1408,69823878784447326914666650),(1409,16443400372),(1410,36876296268389996135145519),(1411,1026941125658214554),(1412,1085481323207401670),(1413,8744306190573187645482),(1414,1103514961828012178),(1415,36876296263881447094837295),(1416,8892393619499202764973),(1417,569520122640048795794501402672),(1418,98416425255046),(1419,8412701699742960402574),(1420,599230682918788110292481523750),(1421,73146911988719982226849931),(1422,6863013050368560021639),(1423,788210208669253766),(1424,4361230627880907853331649226956934),(1425,8043748777478558138458),(1426,8560298170878784307296),(1427,896276805966422054),(1428,7489927593560938135594),(1429,7895855044022946676817),(1430,896276805899272230),(1431,9003020034147788226716),(1432,8929287084553790709906),(1433,4058752127206894788655),(1434,132503702012077),(1435,4243246591743059877926),(1436,34760676079559146520109103),(1437,36876185380734129878220847),(1438,986404327542382734),(1439,599229175598864247485581377675),(1440,963870386017198219),(1441,131957301805233),(1442,1089992620221554834),(1443,8486511180284925698087),(1444,8966144560948097646746),(1445,1302623),(1446,1040445877024710791),(1447,36876480744838482845556778),(1448,8523422706478744199367),(1449,1035947225669755014),(1450,14631485535),(1451,7600707138843593867327),(1452,38689795687281930866655249),(1453,15839232093),(1454,508960090515767375),(1455,3468384250458863493151),(1456,7600896314770914394139),(1457,8855274911783164182555),(1458,8929034874177625145458),(1459,12550250589),(1460,1026919682966675591),(1461,8412526043962652614802),(1462,103916332474506),(1463,6973707026161670078602),(1464,6863017554520158027914),(1465,8412553066109837049914),(1466,981886985562701887),(1467,8412526042313250930856),(1468,56826413396900891879260190),(1469,846779546095444141),(1470,36876480686282890522845210),(1471,32342344752912631104512026),(1472,846779546095444138),(1473,465521978694990563564387024926),(1474,1089992620019769490),(1475,810742502202261534),(1476,133056746193076),(1477,846779546699489450),(1478,4464634545523806167096),(1479,8892118868581959295122),(1480,815247750492995727),(1481,4722803383716721319953),(1482,986399381082292371),(1483,32342344752912631104413710),(1484,102816753819818),(1485,101716571013289),(1486,8744603470485026955437),(1487,34760196396652087761952794),(1488,8929066404873380405418),(1489,1089974475997683883),(1490,986404328884773019),(1491,1085493969335738541),(1492,968370137823658119),(1493,842269349196808334),(1494,38689205319406831297339409),(1495,1080977166776803345),(1496,824254950485901447),(1497,8264857502583775559738),(1498,508960090112909329),(1499,72542412014244848996966458),(1500,702645111263797276),(1501,38690090776634818310676505),(1502,8892375604000980631728),(1503,34156213111191290666688526),(1504,436897547668676625),(1505,4464548958436503789585),(1506,436899197540098077),(1507,8264979100320718872634),(1508,4464621025928226742289),(1509,69520060742900351029821599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539506,get4 s2539506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a4acc33105f5 0x2f363ff880d172e 0x27d43748bc31001 0x2f3e34686450c82) (w 0x256c5e8cbbb0e11 0x18ec5e787e10dca 0x1fd24adc68d0c8e 0x14bc4ad87d313ea)) (q (w 0x1a45e686450c82 0x1f645cb880692b7 0x17ec034895b0ff2 0x2f361fc885692b7) (w 0x1f6c41886f31012 0x191c31d816112b6 0x27fc10d814d0d1a 0x23429b88df03ba))) (q (q (w 0x3bc0aa895910ea 0x14dc0fb8ba902fa 0x1ff4501880092b7 0xb2c37487f50ff2) (w 0x1fec5d68808979f 0x191c31d87db0e2e 0x2dfc5dc8a82975b 0x201a541c63b07f2)) (q (w 0x2a0e3228a831632 0x1ffc497852f1615 0x191432087f9179e 0x2f443e94b0b8d1a) (w 0x2c2c54187e10dca 0x1a34323863b175a 0x1f4c5e887d09507 0x191c31d87e10dca)))) (q (q (q (w 0x280437b4b0b8d1a 0x18ec297854b101a 0x201a2a5c68d0596 0x25bc2a5871516fe) (w 0x191432083a90b02 0x152e2fd85f708e6 0x1ba43fa8bcd1001 0x191c31d8b0b0a96)) (q (w 0x10cc542454b8d1a 0x20bc26e8355092e 0x1c5c3fd8809104a 0x152c3ae88150fb6) (w 0x17ec2fb80150c82 0xb8c57181931506 0x8e40cb81c90062 0x1a342ff85f70bf6))) (q (q (w 0x237c0fb81dd13fe 0xcd40b0817d0a6e 0x256c08681510256 0x560ac853703ee) (w 0x17ec171824b1795 0x17fc34680151732 0x4cc17e40158a6e 0x25d414382fa86ab)) (q (w 0x1ddc19587908867 0x244c19588ba8a97 0x1de419587929227 0x27fe2fb843292b7) (w 0x14dc2ff8913025e 0x7ea489c331002a 0xbf417d827d129a 0x244c095800d0d1a))))) (q (q (q (q (w 0x244e19880150a6e 0x1e1a541c63b0c21 0x18ec36e87011776 0x289a585c68d0c8e) (w 0xcac36f870315d6 0x17fc4ad854b1616 0x5434686470c76 0x27fa00ac16102b2)) (q (w 0x2400a81330bfe 0x5629b83311226 0x14de3ce832b0f05 0x244e3c7832b0ee9) (w 0x1e324ffc06f07b9 0x191c3444a2786ae 0xcac36e84950d13 0x244c0b0895b0d1a))) (q (q (w 0x2ec4d44b0b802a 0x18bc17d85dd8bba 0x13742a58133099e 0xcac3808b0b09ae) (w 0x540b0895b02b2 0x133c2ee862e9617 0x13742a581330b76 0x1c0c28e876d09ae)) (q (w 0x1b7c24a863b02b2 0x191c0b0895b1616 0x16ee34680151226 0x1afa2eec5fb0f31) (w 0x10ba585c6bd0656 0x16421d0c3ab0742 0xeae317862d079a 0x2c6645d832d0d31)))) (q (q (q (w 0x2b52344c4d70d11 0x18ec4d14bad8bea 0x15843004bb98c8a 0x278a5e5c1951777) (w 0xcb43c94bcd81a2 0xcb439b4bcf8e5e 0x18ec5154bd18f3a 0x2e345e84a2b8c8e)) (q (w 0x2f4e2fa8532971b 0x281650280b90bc2 0x11425eac2a50755 0x17842fb8451898e) (w 0x2f5e0db8238898f 0x5f45c381ab1501 0x5ea540c1f103ee 0x8dc119807700e6))) (q (q (w 0xb411c40739502 0x9245c34a81804e 0x11bc5634bd9849e 0x2f6e1a48426958f) (w 0x7f25eec731112d 0x2e6c5efc23900a6 0x2f860e781c90312 0xcda520c3171481)) (q (w 0x19344394be3861a 0x18b4563863090e7 0x163412c8a58958f 0x2f9e02c813897cb) (w 0x1cc45f2831f158d 0x188454e4be98b1a 0x2fae3b58974953b 0x2f8a5f6c4ad0a55)))))) (q (q (q (q (q (w 0x10d42eb4bef84ba 0x240418d88e897e3 0x2fd64c3822297e7 0x2fca5fbc41902e1) (w 0x4ea5f9c88d05b2 0xbe417d8057140a 0x26940fd4bf984f6 0x2fee17c82fb00ae)) (q (w 0x9d414c88e91469 0x2ffe1d4872c97fb 0x18bc2d488ed17f5 0x30064e9862e97f7) (w 0x1cbc24f88f30622 0xd3a601c73b0db2 0x2fec6014c058846 0x4a42674bfb8622))) (q (q (w 0x2fa65f485c29807 0x224e01d80391125 0x301e3dc84990dc1 0x302636f85ff0dcd) (w 0x1fcc24f81610fc9 0x1e4a605c5ff0e56 0x1d5c5758c0d82c2 0x1b7a605cc091816)) (q (w 0x1cea607c7a10932 0x125424c880f02c2 0xc9417283291816 0x124c0b086ea9823) (w 0x302c60886d90df2 0x302e192832905ca 0x304624984990dd5 0x304437c8495101d)))) (q (q (q (w 0x1f9424f86e69827 0x305e1ab8554982b 0x3066096813102f5 0x306e6098c150fe5) (w 0x203260ec4dd1539 0xcda60fc6f7092a 0x8ca610c247063e 0xfc42954c2380a6)) (q (w 0x309e0ad8c0a984b 0x17fc39d84930e55 0x302c0b6872f1853 0xb946138329111a) (w 0x302e6118238911b 0x308e12e8259170d 0x309e20a8425130d 0x8e2615c5f50e71))) (q (q (w 0x20fa0e9c1d3039a 0x1cd2616c343076e 0xbda617c32d02c2 0xb6c16c8b7703e2) (w 0x20449342f7866e 0x30c61ab89e2924f 0x150429981ad16ed 0xbf40fb8b149867)) (q (w 0x96425a4c3585f6 0x167c3244c3784ba 0x30ee2f8834e9873 0x22ea61ec59f10dd) (w 0x60261fc0dd01c6 0x84c29c41818a82 0x150605c8b848a73 0x2ba2578c03115e1))))) (q (q (q (q (w 0x304460a4ae98bfa 0x3960728c3e970b 0x1aa23adc0110eb5 0x14545af46a98b9a) (w 0x3046286809896bf 0x26125d3c191174d 0x143c06b49858a1e 0xe461c8889481af)) (q (w 0x2d6244ac64f14f9 0x187c5824a7d8b2e 0x287e2838a1e960b 0x72a54dc50d1535) (w 0x1c59041cb867a 0xd361a68aa69643 0x299a52dc34314b5 0x14545514a678a2e))) (q (q (w 0x2a9e28684c29547 0x2942265c5110995 0x144c23b4a518a2a 0x3056326852096b3) (w 0x147227ac61709e9 0x240804c3f8a0a 0x141c4f940fd81fa 0x27ce2868acc8203)) (q (w 0x281244ac5091129 0x167c5824a058502 0x14262848b5c959b 0x2c6a582c1911621) (w 0xa6c5fe4b11801a 0x27d62ce89f49637 0x299a47fc50f11fd 0x2345714a678b2e)))) (q (q (q (w 0x115e286845695c7 0x27fa5aec20f0b21 0x141e283835707f2 0x1d6c58c81ab1265) (w 0x28d417e8bab03ee 0x12d415283369267 0x2be457d81f10452 0x253456549ff835a)) (q (w 0x1a5e2ed869697fb 0x310602c84c9076d 0x4e25b9c7af16e5 0x28e2621c0070012) (w 0x5843bd4a398b2a 0xc9444686470c76 0x2aba3bdc2e50eae 0xf2445b4c4586de))) (q (q (w 0x29642e1818b0692 0x2df245bc92f13ae 0x311e26e8b7d822e 0x4f25bec64116f9) (w 0xcda09ec155000e 0x28244cc4c49929a 0x1e742048c0c9413 0x312e12882530d7e)) (q (w 0x57c35f4c4d8472 0xc9c626876c989f 0x1dec19282e50eae 0x57c0b08afc989b) (w 0x1dec19282e50eae 0xc42ae8af695fb 0x1afc20487928abb 0x17143ce815f02c2))))))) (q (q (q (q (q (q (w 0x1dec1f883ed0aba 0x1d5c1928afd0f1a 0x1d5c6258c4d05ca 0xc94193876d05ca) (w 0x28ec6064afd8ef6 0xb943ab877b15fa 0x12f2192c325064e 0x170c2a1821516ee)) (q (w 0x18543c3477b8b8a 0x2234193863b0596 0x29341cf857a9477 0x17fc3bf87850a5e) (w 0x17f43c0856f0bf2 0x1dcc51d833715b6 0x190435e877907f2 0x17142b183250c8a))) (q (q (w 0x57c0b085c30b06 0x29123b9c3f1064e 0x1e0649a81a90102 0x28ee16c831b066d) (w 0x16343c08a4596ee 0x2b6e10781fc8f03 0x170c2a187810ee5 0xfc419282e50b8a)) (q (w 0x8cc6058ada8ee7 0x2bf616c833695b7 0xb645bb4c0d96ee 0x6a45bb4c4b85b6) (w 0x170c2c68bf315b6 0xb943b989010e62 0x1dce1f883250652 0x31360c8820f125d)))) (q (q (q (w 0x8e40da8935046e 0xb6c16c84bc98a3 0x223432380c898a7 0x58419387790ee6) (w 0x150c2a285c08193 0x24d46288a450ee7 0x22da62ac3250192 0x5843c085fd0bf2)) (q (w 0xc94172808d00f6 0x326064877318aa 0x17f415f8adb125d 0x22de07085c08f03) (w 0xca439882db0f01 0xb9419280c91202 0x82c2548b048f03 0x6a449744a9842a))) (q (q (w 0x2f7c1194b05836a 0x12a43988b0517bf 0x24043c0833715b6 0xb9419483250192) (w 0x6a45f98b76960b 0x1e0419b84a9160a 0x24041948731064a 0x2d62064c2e50192)) (q (w 0xd5c5df4781885a 0x2b8c6168378960b 0x2fce02d8654977f 0x1ddc5bec4dd16f9) (w 0x1c043bc87850eea 0x2ebc3684701864e 0x191c31d852116ae 0x1af443287788eef))))) (q (q (q (q (w 0x315602b8aac96af 0x1cca62bc5fd0649 0x18ec39b873b10f6 0x3166064888d0652) (w 0x1b244518b050fc9 0x1a419386470c8a 0x3244468777160b 0x1f6428488068eef)) (q (w 0x202a3bbc88d0eee 0x1ddc36887dd1782 0x1ee03d808d02c2 0xcdc60582e516dd) (w 0x2dbe18d8b868eef 0x1ddc165807b18b1 0xc9444682390bfe 0x2f0203dcc570192))) (q (q (w 0x191c5194777911a 0x1cbc0b786b89467 0x316e1fb83fb18b3 0x1f4c62ecb271575) (w 0x211c40386c907f6 0x1ec0da81970c8a 0xfc40af8161064a 0x1b0c2b28c5c98bf)) (q (w 0x21441fb84090daa 0x65c064864518be 0x57c192807b036a 0x17e4419485187e2) (w 0x4b43f787fd16fa 0x1a9c07688c10bfe 0x234458823700b6 0x1c6440586d1175e)))) (q (q (q (w 0x6cc06483f110a2 0x5640b0832500f6 0x1484405485182be 0x18ec44680c902c2) (w 0xde262ec8510c8e 0x15c1f7883f01ee 0x27cc406437980b6 0x17e429087e50fea)) (q (w 0x2234323863b06a2 0x17fc096885102c2 0xde40bd80ed02aa 0x6cc0da808d046e) (w 0x4b4571832500f6 0xde40bd80ed02aa 0x6d40d9808d046e 0x1f921bcc32500f6))) (q (q (w 0x211c40387d3182e 0x18ec2ff85210c8a 0x6d40cb888d0c8e 0x21440b0832500f6) (w 0xcda1bcc37918ba 0x14aa428cc2116de 0xd141a484670852 0x6a416588508853)) (q (w 0xde4194832500f6 0x1594446863b0c2a 0x1ec0da87330e76 0x3241bc8737064a) (w 0x57c5ab407b8652 0x24044468647149e 0x3241bcc78305ca 0x18b203dc32700f6)))))) (q (q (q (q (q (w 0xb9452740c98be6 0x293e04488ac90a3 0x61c5abc2770591 0x26645528a4f125a) (w 0x223434449998bfe 0x1a2619388510ef2 0x162c55f8999069d 0x18c42fc85ff0be2)) (q (w 0x12f4629877d0c5e 0x1c024ccc25904ba 0x315c4cc85f90bfe 0xccc192815910a2) (w 0xb94480815b00f6 0xc9c1bc8689064e 0x21b40d98b1e864f 0x2c7a1bcc4c911a6))) (q (q (w 0x2302344c0ed01e6 0x234503805b11a2 0xde436347019162 0x23040ac86b716fa) (w 0x1b4c36287010d12 0xc9417285f90bfe 0x94435c88b1011a 0x1b0c193832900f6)) (q (w 0x1ec20483f704a2 0x1f4a1bcc3f1064e 0x584428c6c907f6 0x1ec192870104a2) (w 0x1c061bc83f1064e 0x1904468c435154d 0x26ac0d9886c9333 0x230408689990fea)))) (q (q (q (w 0x21444588689073e 0x201c4068b050fca 0x1ec172825102c2 0x17f41bc83f1064e) (w 0x1c0419285ff0bf2 0x26ae14482c88e03 0x8b4552cb2707d9 0x191413b82c9032e)) (q (w 0x91c5c382d907e2 0x1ae41fd87290496 0x1594193807b04a2 0xc942fe87330e76) (w 0x1a62116c3290e02 0x9de1f583b3163a 0x2a9e04580850d31 0x1bec18d84fd0c5d))) (q (q (w 0x266453281170bc6 0xfac13b839f0e5a 0xfc444682e5154e 0x1ca41258247170e) (w 0x1ec12886b907f6 0x1ccc1bc872f064e 0x1cec2fc87390bfa 0x1c0419285ff0e56)) (q (w 0x1d5439642778652 0x32c05880b51822 0x1ce43958277045a 0xc9444685f90bfe) (w 0xca41bc87010e5e 0x9de04589a6845b 0x17f439989890e75 0x1c06293862e86f3))))) (q (q (q (q (w 0x18ec1bc49998636 0x8f419283290c8a 0x2c4a1bcc22d00f6 0x1ec11e86450c76) (w 0x148419285fd045a 0x8b444686470c76 0x20a42b28836845b 0x2c4e0088b1e960b)) (q (w 0x91c1258b69001e 0xde40b0822c964f 0x3c00886ac845b 0xb641bcc8230016) (w 0x1f925b7c1cf048e 0x2df640687f51822 0x1a9a60bc0cb02a9 0x234098812d163a))) (q (q (w 0x2e7c3f74b1d84a6 0x17e42ff84dd1066 0x8b412981611016 0x1ff4192807b064e) (w 0x94c1728719163a 0xc9403d8327045a 0x1ff258ec159021a 0x202c38c83b3178a)) (q (w 0x1a240b081590caa 0x2c7407b815501e6 0x8b4192888d011a 0x1ec193825318ae) (w 0x1ddc0b0880a81ef 0x3dc3ee82510da2 0x8b403d832704a6 0x1ec193822d143a)))) (q (q (q (w 0xb6c5c1407b8652 0x1c9412982d90662 0xbbc16440f780f6 0xc1c5bb81a90466) (w 0x1dcc07b88e91596 0x8b603d872504a6 0x1c94192c25317c5 0x127c541432780f6)) (q (w 0x7c45c782fc8653 0x158c50047778012 0xa940708bfa911b 0x1c9416586470c76) (w 0x1a3436c849f00f6 0x524073862e943b 0xbd450e807302e2 0x1ec39282cb0c76))) (q (q (w 0x1b645e7873b093e 0x2e5c3964a838d1a 0x18442f1862f09ee 0x5c4034808b0e52) (w 0xbec03989330d72 0x1cec24f8a8312ea 0x18ec00487771702 0x1a3436c82cb0ee6)) (q (w 0x2f3c12983310e6a 0x52a039c07b0e4a 0x18c0b884110a02 0x8e42c5809d0122) (w 0x72405685c10b8a 0x7dc1718b1903ae 0x1dcc17e897505f6 0x4840b840638d1a)))))))) (q (q (q (q (q (q (q (w 0x171411c8a83013a 0x1c940eb81c91736 0x2872056c68d00f6 0x18c0568b831636) (w 0x2f3c19882530e76 0x1ce039807b0e4a 0x94c039858d17d1 0x2b64e4872a80e7)) (q (w 0x15ac1c6848d0c01 0x13e45fc8541069e 0x25d431789c10a4a 0x1dcc0eb8b77054a) (w 0x14060b4833104a6 0x774499c3a90afd 0xb8c4ef8b9b0e5a 0x18bc39482a51606))) (q (q (w 0x14042e288ed082a 0x191432085830b16 0x1cc5bc87350b52 0x94c116868d0662) (w 0x272603d8725064e 0x272454a88ed0b85 0x16a4116832700e6 0x8b603d872504a6)) (q (w 0x25d40fb80b10275 0x17140eb8b771732 0x1dcc2d488ed09da 0x302c0138090864f) (w 0xa9417181c90472 0x1214193862f015e 0x1a3411680fd04a6 0x1cc0b4833102de)))) (q (q (q (w 0x1ce03d872501ee 0x1ddc17e80b101f1 0xcc407b807303e2 0x1ec392822d0d1a) (w 0x94c03d872517c6 0x1dcc18682f680e7 0x6a45b940f784a6 0xcc418c831d16e2)) (q (w 0x2b6c45b40fd80f6 0x23a43dc82cb057a 0x34129863b01fa 0x1b8407887a7092a) (w 0x2c407b807b01be 0x6d461887b081fb 0x27420c82390f4a 0xc6c3bd422d80f6))) (q (q (w 0x86c0d482bd11d2 0x8b42e18adb04a6 0x1eac24a80fd02e2 0x3dc37087a704a6) (w 0x37c06580b101e2 0x2b6c2e140f180f6 0xb1c116c25301fb 0x2dcc15388e885ef)) (q (w 0x11c462889351896 0x149c29484ad0122 0x94c3b9807b082a 0x3dc07882f702de) (w 0x2c400682531502 0xc92054c0a9016a 0x2cc058875712b2 0x44c5bf40a98152))))) (q (q (q (q (w 0x3de3468be281e3 0x7c444842f784a6 0x312c15e82331816 0x94c540877300f6) (w 0xc661cd8046857b 0x1ec44882c71815 0x2f8c05482531502 0xaf60548253057a)) (q (w 0xaf43ab80f701f1 0x2a61298a810152 0x1d5a07bc2f70ead 0x25845e542bd861a) (w 0x149c3178b030bd6 0x17141e58773177a 0x215c3c942c78b82 0x1e842e283f1058e))) (q (q (w 0xac15e88e903ae 0x18ec0c581ab0472 0x1b7c05482530c8e 0xaf6039832d01ee) (w 0x149c163c14902e1 0xa942e2862f12ea 0xc7631d8a0085ef 0x1c4ba89c10275)) (q (w 0x5a417182a50012 0xbdc2b1831d179e 0xb2c36f823900ee 0x3dc12982e30f42) (w 0x1d5c15e8af911d2 0x140217bc073065a 0x171218ec5710686 0x23a4129831d0e02)))) (q (q (q (w 0x3c445e8790864f 0x1dcc2e284230c5e 0x2a421cdc32d0f36 0xe6c2b885b70686) (w 0x1dcc497870302e2 0x1afa242c32d0f26 0x1e4c24281671786 0x6dc0148023064e)) (q (w 0x1c36f80a905ee 0x1ddc17182a50f42 0x2be447480f704a6 0x1cc1968757057a) (w 0x171427f849c85ef 0x22b42b844858ee6 0x17142428bf689ff 0x8e40db832709fe))) (q (q (w 0xa9417b878d0116 0x2be4474877705c6 0x1cc1968253057a 0xaf607b87570152) (w 0xbde20c841502e1 0x27a032c3cf00c9 0x303c30a432780fe 0x5c418e85fb0f1e)) (q (w 0x158c18c8065064e 0x18ec17b85c50b86 0x1e8416580f70152 0x7c415e81f704a6) (w 0xcb43ab8af911d2 0x22343c9431980e6 0x1e8418c8169090a 0x4447482a50596)))))) (q (q (q (q (q (w 0x94c3b9863b15f2 0x1cc19680f70dbe 0x1d5c0fb8b1903e2 0x18c4744319857a) (w 0x18e18581690242 0x7dc58c81f104a6 0xc9218ec2bd0eae 0xc7417b85c503ae)) (q (w 0x1d5c07b82530632 0x74c2ad81be8633 0x94c0b780910472 0x28043d0431d857a) (w 0x158c196863b0596 0x1d5c18e8793064a 0x1cc19680f70dbe 0x4d422284d2863b))) (q (q (w 0x108c3c88623069e 0x1e4c0b880f10736 0xcb4381879b0ee6 0x1d5c2e085c50796) (w 0x7244ff81be81e3 0x149c048862f0472 0xc341da80f102de 0x17042e283cb17c6)) (q (w 0x2c6407b8253063a 0x1e3415e875703ee 0x18c039832d0632 0x94c0fb81f11632) (w 0xbf2031c2bd0eae 0x2c62039c75700a2 0x1d5c185807315f6 0x1ce1298237057a)))) (q (q (q (w 0xbdc2e28a6115ed 0x14450940f184a6 0x94c03182370eae 0x27418e85c48617) (w 0x1cc078830b0122 0x94c0318233046e 0x242031c2bd01ee 0xae417c407380a2)) (q (w 0x18c11988e901e3 0xc1c5bb40f784a6 0x2a6c3fa42b98612 0x6a415c80f6857b) (w 0x18c12987730466 0xae40d482c881ef 0x7c462588e905de 0x2a4129877301ee))) (q (q (w 0xc6c5b940a980c6 0x2a403d80630352 0x18c12988e90952 0x23a207bc063057e) (w 0x94c605823316da 0x2a605480f70573 0x83c185c5fd125d 0x1dcc0548c4b05b6)) (q (w 0x94c07b823300c6 0x308c19784bc8153 0xc6605882fa81ef 0x24ec18ec76b05f5) (w 0xb22192c307031e 0x24058839b925a 0x12162768a94879f 0x28d44808b1b0649))))) (q (q (q (q (w 0x9744df44a98152 0x96412e80f689ff 0x2e1a07bc4a90152 0x28d46298501865e) (w 0x1712380c4a90152 0xc2c51a476b81c2 0x1c0407b858d0322 0x140425e430b8152)) (q (w 0x2a4480830b1596 0x2f8a185c0f70952 0x240418584a985b6 0x2a607b80a9146a) (w 0x3de2c685231591 0x28ca185c4ed0c61 0x3c411845018932 0x1c065b78c4a81e3))) (q (q (w 0x5ea3bbc2750eb5 0x8a419b477b8022 0xc1e183893b10af 0x1c0a446cc2f0f35) (w 0x1e4245bc6fb065a 0xfba476c72d065a 0xcda480c08b13ce 0x16409d49598496)) (q (w 0x1ca24b0cafb05fa 0x1e3a4dfc78d065a 0xcb435f49c9981e 0x2a45e88c5b07f6) (w 0x1ccc196879893cf 0x4d45ca82fa93ff 0x1cac06885009403 0x140636c87230e76)))) (q (q (q (w 0xfdc4f3816f179d 0x1824f3c0a917a2 0x5140a180bf0182 0x28760d782c8817f) (w 0x1ae2519cc1b0a39 0x18ec0704a7d94fa 0x2e1c1058ba29507 0x2a462fc82db05b2)) (q (w 0x26fa57cc18f17a9 0x17dc4ff8a4d0a02 0xf3431785f30bea 0xd0c1a483cb078e) (w 0x140651a80630b22 0x27fc39585650e85 0x18b429185f50bee 0x2e0c0c4873b0a02))) (q (q (w 0x2f4419a833115f2 0x1c9431d8a3500c6 0x1a3436c82cb00f6 0x148e1848b868a03) (w 0x2a4417c8b9905b6 0x1ec39285010576 0x14d42a0862e8a03 0x12c629284b08e87)) (q (w 0x18b24dfc4991821 0xb8c1a182a516ba 0x17ca2b9c1d70ae6 0x1a761d58b890d3a) (w 0xc341d585e31719 0x1ec3928c2100c6 0x2b2548ca350a02 0xb4c54887330bf6))))))) (q (q (q (q (q (q (w 0x178c39d87230c76 0x3084031830d0756 0x28d403d87250a02 0x17ec439872a815b) (w 0x2f3c204873b0c8e 0x1ae405686d902da 0x1ec3928be304a2 0x28d40318bd10a02)) (q (w 0x21cc4c489fe90e7 0x1b640b68bcf0812 0x2f44322863b015a 0x94435c823d00c6) (w 0x140403d872517c6 0x2582031c73b146a 0x2f6411940ad8992 0x258605882fe90e7))) (q (q (w 0x148e0d483110a45 0x2bec17f80b10592 0x1c94031827d0a02 0x297c57d498980f6) (w 0x2a4613e82f893ff 0x1ec392898913fd 0x1c942918a5e9313 0x1ca291c06300f6)) (q (w 0x2e1c1268aa7004e 0xc4418a8aad0476 0x262403d872514be 0x18c28085230592) (w 0x1ce03d872505fe 0x1ca2291c5830b61 0x8f4126856514fa 0x8ec1198733154e)))) (q (q (q (w 0x6a443987370bfa 0x18ec39883150eee 0x18c13a89890e76 0x297c03d872500e6) (w 0x1ec49c872480e7 0x1cda126c07300c6 0x21ce39d85650152 0x1a7449cc2131711)) (q (w 0x8f42918b889313 0x1404322863b17c6 0x1c94031807310be 0x2a439b824d00f6) (w 0x90c35c407390e6 0x1cc2fe8732849b 0x7c434e407380c6 0x148e039807b0e4a))) (q (q (w 0xcdc104822903f5 0x1c9418680730a02 0xc34392487380f6 0x2a341d549ff80f6) (w 0x1a6407486d90932 0x1cac4ff82fb0162 0x17fc46b87330e76 0x1c9443982c90bfa)) (q (w 0x1cdc031850100f6 0x7c446748738152 0x1cc28087310eee 0x1ec392806310e6) (w 0x9fc05485228a03 0x21cc03982ef04ea 0x7ec03d872500c6 0x140603985010312))))) (q (q (q (q (w 0x148e029805b07d5 0x1c94280805711b1 0x1a72439c07300f6 0x9fc28081f50152) (w 0x1cc177806304ea 0x18e439807b0e4a 0x2ab2039c25d12b9 0xd5c394427f826a)) (q (w 0x21ce16989468a03 0x7a4a3c31105f5 0x4436d495d89da 0x1bbc00586ef001e) (w 0x3c00586ae93ff 0x5f252fc8170022 0x245253ec0110016 0x1f5c008800f0016))) (q (q (w 0x1f640d0878c922b 0xbae03d82ea951b 0x2ce222dc45b06b9 0x167c4124aa78b3e) (w 0x1ec3b74b198b46 0x4443864b1b807a 0x2db603d8c3c963b 0x18d430b851d1019)) (q (w 0x14bc5664b6f803e 0x1ea406b87a696e3 0x15fa5bcc7b70f62 0x2e0e30f81e90b3e) (w 0x2e363e983a90fe9 0x2e3e03d832b0f11 0x2c724a9c61b12a5 0x6844f54b1d823a)))) (q (q (q (w 0x1dcc5bb4b958656 0x2e7e03787de972f 0x2f0e30d86170f65 0x2f1606c80cd0dcd) (w 0x1c6c38b8b710e29 0x2f565b887f89797 0x3c008800b111d 0x27ae03d89ea911f)) (q (w 0x1c01481fd046d 0x45c08e86fa97b3 0x143c288872897d3 0x2fe65ec81be97ef) (w 0x1b8439280cf0f4d 0x1b7c067878e97f7 0x1ec1114c2f978a 0x315e00780129897))) (q (q (w 0x1a6a447c805111d 0x204c00780110016 0x2d960088b649027 0x132a62dc1a11255) (w 0x1ac6254c5d8932 0x1e840d0882a9897 0x167c0f48c4a98bf 0x20bc369873918c3)) (q (w 0x319620c85c498c7 0xba2633c0d90569 0x68463342e980f6 0x31ae0d0887298d3) (w 0x18a2eac4350ba9 0xea44124c6d865e 0x31be1ee83db06ae 0x31c62d2859f0fb5)))))) (q (q (q (q (q (w 0xf72639c46d0965 0x42263ac3570b42 0x30bc50c40198032 0x8e263bc07b0f1e) (w 0x1ac3954c798356 0x31f604589ae98f7 0x231a63fc1110e15 0x1922640c24f0492)) (q (w 0xb844634c8380f6 0x321e2058a5a990b 0x3052275c34909d5 0x1f9400f87f31836) (w 0x322e60d86109913 0x323614d829911d1 0x1faa647c59512e5 0x1fb456d859b035a))) (q (q (w 0x324e24e85c49923 0x1fb464ac61f1905 0x326652c88bc992f 0x1fb257bc02915ed) (w 0x6b464dc7eb0b36 0x327e454852a993b 0x2a741df80c30395 0x4560a28143022a)) (q (w 0x231a0a1c61b1905 0x13b444541458b1a 0x1ec4a941cb803e 0x254e13782e8877f) (w 0x58c650cc1b10c9 0x94436282530fde 0x1642651c7e5003e 0x1f8c4bd8ca5878e)))) (q (q (q (w 0x18c42f685f10ebe 0x7c3f9864b0c5e 0x1c2c3f787e50812 0x92c463831b1946) (w 0x94c12886c5048e 0x20fc56c83ea9947 0x102453b8ca295b3 0x944362801f0fca)) (q (w 0x1fcc12987ef0c96 0x1fc40b68c769947 0x329e18d862f0bda 0x32a6169816d0dcd) (w 0x231c3958ca3194e 0x1e3c3f982470496 0x31dc6478648994f 0x1f8c310816d00f6))) (q (q (w 0x32a465381cb09da 0x192c3c7872b1946 0x323e3f982530fde 0x178c0ad83991915) (w 0xc6c3f9864b0c5e 0x7c3f2840914ee 0x1b14123824b118e 0x94c3f7864b04a2)) (q (w 0x1e9c64781610fe6 0x28b46454a778f1e 0xc840b183370596 0x28b63f287f30c9a) (w 0xcdc645c2a50c5d 0x28fa651c31b191f 0x188426e8c831922 0x324464b4ca78f4e))))) (q (q (q (q (w 0x275a648c7a70c56 0x74c1e183e3013a 0x2c0c4f885c3099a 0x329c3f18c910c4a) (w 0x1f943f9864d003e 0x147a0e9c31f118e 0x32743e78aed1656 0x1fb24ebcc830b2e)) (q (w 0x187c3f64b2b8b26 0x19345958c969923 0x1fbc3f987e5003e 0x1c2c65181d31657) (w 0x74e3d38a77145a 0x18c45958be10289 0x74c19b87a71946 0x3284362414594ee))) (q (q (w 0x1f9400f815f02b6 0x28b60cb8bde83a7 0x30bc3d3807b056a 0xc7c0b686e705a6) (w 0x1e3c3f9814514ee 0x2f841714b2b8e56 0x2cac0b683371946 0x5140b0814514ee)) (q (w 0x329c45e87e2828b 0x275a595c7e914b2 0x1f94326801f1922 0x1c2c59587ef0fe6) (w 0xc7c1908629118e 0x135c53b87a70636 0x1fcc326801f028a 0x135c51949d78fca)))) (q (q (q (w 0x1fcc3f2864d003e 0x135c2c68a3e9467 0x28fc32b87ee947f 0xb840b588c70d8a) (w 0x275c19b8a3305be 0x7c0a284d714ee 0x195e3f987e50c9a 0x72c3588c770229)) (q (w 0x1b9c26b87e70e56 0x1a54061843c822b 0x67403081830282 0xad43f5826d034a) (w 0x1fc42fa8a9d0566 0x30bc63b8303060a 0x72c08a86e70d8a 0x5840b6816f0e56))) (q (q (w 0xdec3f189b11952 0x13f444b84ed0e16 0x1ef40a284d70cae 0x1ec3a687e90fce) (w 0x30e3f9878f0f4e 0xd3a08ac5831599 0x5062e1893d079a 0xb9a0a2cc2f0569)) (q (w 0xf3613782e780f6 0x260a21ec26118c9 0x77c0f3819f0332 0x79e03d8c3883bf) (w 0x5e232bc1a112e5 0x167c3f641798d0a 0x192406187750d0b 0x193400f87a700f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c64887e50fe6 0x1d362f5862e8d2b 0x1b124d8cc2f0e55 0x584395806b02de) (w 0x506235814093af 0x131e2f080b9098d 0x5163c7807b0289 0x5b40a281610e55)) (q (w 0x32a43c7826f0cae 0x30c3ba878f0f4e 0x1b9a061c7f30d2a 0x1e3c395816d1372) (w 0x10542e241458fe6 0x30c0b081448caf 0xc041df40c38d2a 0x1a5603589f8828b))) (q (q (w 0x18b220ec41d1809 0x16224fcc2a50542 0x108c2e245898d46 0x274c31844238ad6) (w 0x274e2f688c68d47 0x2092519c46913bd 0x1f7a498c8691262 0x49251fc82f0b3a)) (q (w 0x15b4632412583ee 0x2a7610782fc94ef 0x11f2595c08b0471 0x2f5a602c339067a) (w 0x12e44e84bd78116 0x2144b344b98a3a 0x274621689d09873 0x1ff263bc08b0475)))) (q (q (q (w 0x164c3ee4c918b26 0xfdc3684c978b3a 0x1b621fbcbaf0d86 0x2ebe2398c2f01a2) (w 0x20ba53ec00f14f9 0x304264ec6190c3a 0x2c643244ca181b2 0xc54188888e9947)) (q (w 0x30fe26e8c3e994f 0x2192654c35113e5 0x18744044cab8926 0x340fd8afa995b) (w 0x185c3ef4caf850e 0xc7417c4cb18fb6 0x2d9640f8b64863b 0x1f6a54ec3151539))) (q (q (w 0x7ea659c7d10c3a 0x14d454e84d300b6 0x4a431782fb0c62 0x290652084f7062e) (w 0x29ea54ec56f0b89 0x1ddc18e4cb580b6 0x32e630b8816996f 0x32ee38c81130ff9)) (q (w 0x9bc15b821f05d9 0xd5c5994cbd81b2 0x32fe61587329667 0x14fe29f853b0c19) (w 0x1ffa634c2cb18d1 0x327664e87fb0c2e 0x330600380090275 0x315e005801118ad))))) (q (q (q (q (w 0x1e22661c29f0eb5 0x16443184cc5823a 0x26f64de8830998f 0x1ce212fc25f14ed) (w 0x32743244a778c2e 0x2c00886aa9993 0x283c39c46ab801e 0x332e27b8630941f)) (q (w 0x3c00580110d4d 0x2fc61378bf0999b 0xb5a05cc0b905f5 0x268417c42d78cf6) (w 0x268621880048cf7 0x297a531c1e914c5 0x20ba667cb730c3e 0x33465e187b70c3e))) (q (q (w 0x233434e825d0eb5 0x185c3f64cd3861a 0x33443244cd58fe2 0x336618f80f699af) (w 0x336e40489d91019 0x2f8a66ec96b066d 0xea45334cdf9106 0x20b444e883099c3)) (q (w 0x7a44ed4ce3904a 0xc7c18d8cce99cb 0x1ee430f8830999f 0x1cd430f872499cf) (w 0xc7c18d837899d3 0x63c18d83aa99d7 0x20c430e880099db 0x936126873699df)))) (q (q (q (w 0x30f63d28c3d0fb5 0x33c63c4861f0f35 0x33ce3da81e91059 0x33d60c5818f04c5) (w 0x1c92631cc630f6d 0x28d267bc7a500e2 0x186c39c4cf982b6 0x31fe63f87a699f7)) (q (w 0xeaa67ec3af0095 0x34060c78cff8bda 0x1b1a681c26515c1 0xcda682c7fd10ca) (w 0x125425c4d0784b2 0x49a25cc0cf0c92 0x49e008800f0016 0x342619b826102e1))) (q (q (w 0x1fba666c81b1999 0x1f82521c7cf1486 0x1cd2685c6e5093e 0x187457f4a7794ee) (w 0x200408e87b895ff 0x49e3fb81269a1b 0x2b82687c49f0f71 0x1b2c62b4d1194fa)) (q (w 0x343e68786e098af 0x1bc2000c001087d 0x47c17e4d13892a 0x20b430f87b49a2b) (w 0x84c66581709a2f 0x3362665c33704ae 0x33446514cd9831e 0x17f458c4ca38bfa)))))) (q (q (q (q (q (w 0x17e46368ca29a33 0x4a416c8d089947 0x1ddc17c82fb14fa 0x342618688cd19b2) (w 0x23343bb83250d39 0x2d7417c4d1b861a 0x332c5c482bb0b1e 0x86c6848d1b031e)) (q (w 0x17e418681050a32 0x336465b4ccb9946 0x332265bc30d119a 0x332c65b85fd1082) (w 0x31b410d8ca30bf2 0xbec1a686829997 0x1a0e09484f71806 0x17f442084b91a0a))) (q (q (w 0x2f8c12d825d02e2 0xb6c651830d0bf2 0x86c23984951996 0x12e60828c6d0a32) (w 0x127c601c5ff0fe5 0xc9613a83249997 0x1b52682c31f1a0d 0x2c3bd4c4b9896)) (q (w 0xc6c514477b801e 0x2fbe16d8bee9453 0xd140b24cb7996e 0xfc42be8583128a) (w 0x14840f4852f09ae 0x33443d387ed0a3a 0x1fa43f58cb70b46 0x17fc2fc85fd132e)))) (q (q (q (w 0x332c25c821b055a 0x25c1d54d078972 0x17cc2c78a32812f 0x290a519c62f0c62) (w 0x341c25c8ccb0bfe 0x68c271835c9487 0x59c2a985510e16 0xff456686c50b56)) (q (w 0x147429784030812 0x1fbc3d387ed0a42 0x21043f387f10fd6 0x2f1c3d441a38436) (w 0xf442ff81a287fb 0x17e42fe8a431996 0x1fca0d1cd070972 0x100e3f587ef10f6))) (q (q (w 0x100c4c482cb17c5 0x17f418685ff064a 0x68c2fc8ccb0436 0x283a0d1c4b91a0e) (w 0x31b42d187250bf2 0x100e0d185fd0e66 0x1ae412b825b1a35 0x32dc39b8be310ca)) (q (w 0x68c10d84030bf2 0x1cda25cc1a31852 0x1ccc2fc8cb710f6 0xb2c39d849f0bfa) (w 0x86c0d184030972 0x100e10982628347 0x1aaa25cc52f09e9 0xc9453e45ab8e26))))) (q (q (q (q (w 0x233459a877715c2 0x100c5c446ab861a 0x86c2fc86ab19ea 0x1aae651830d17c6) (w 0x974389c5f91311 0xc345f186ab0316 0xc944ff46ab9946 0x1aac0b5825704b6)) (q (w 0x328c0d1821b17c6 0x17e44ec86f684af 0x95c16e86f30b3e 0x1e9a0d1c1a318da) (w 0x1c2a12bc6e1092a 0x1daa355c6d7092a 0x2e7c369476b87e2 0x27661e28c408fcf))) (q (q (w 0x2eba032c21700c9 0x1ec1764217855a 0x144e2898c7485db 0x3072507c2a115f1) (w 0xc346674a438a0a 0x27d630e89f495f3 0x141a18cc0b30631 0x192c4be45078b4a)) (q (w 0x2cee30f8b3a92fb 0x29ca497c773125d 0x63c07b4a7389f2 0x10a6232842881ef) (w 0xf3a0f7c17503dd 0x20c50443cf816e 0x175630c85d49413 0x77a0f3c61f03cd)))) (q (q (q (w 0x168459941df82ee 0x186630c8bf09667 0x1622531c61d14c5 0x1dcc43e453d8a7a) (w 0x21f632686108b13 0x88a2ddc5bb1469 0x14346374b9f8b4a 0x5de0bb89828a1b)) (q (w 0x2624c1c5171419 0xcac15b40998a0a 0x25de2cf8976941b 0x1a0a282c5050ebd) (w 0x2b417e4683862e 0x1d7e28b8ab0815b 0xa5a558c59b1375 0xcb463342978a7e))) (q (q (w 0x286603d8a18975f 0x2bfa4bec59512f9 0x1ec59d450f8a1e 0x29ce2f58a7295ff) (w 0xc1a531c07b14c5 0x1dcc0a0430785b2 0x260e19789828283 0x2f6a558c6171561)) (q (w 0x3b40be4b3b868a 0xd2455e4bdb81e6 0x2af64ab845308ce 0x334a5f8c209151d) (w 0x284c17d820904ea 0x334c17c4c1d861a 0xc945c4821303f6 0x137435b4c29861a))))))) (q (q (q (q (q (q (w 0x147443088650d8e 0x30740978c289883 0x30765f181a30436 0x3102633c20f14f9) (w 0xbe41aa87770b1a 0xb645c48c1b18ce 0x57c0ad8c1d05b6 0x23340d1851902b2)) (q (w 0x1d6c6884c1d861a 0x31d667a898898df 0x2dca485c1171215 0x231c5b285ab188e) (w 0xf244a24c47824e 0x18b423785030686 0x1fea1e4c1930c62 0x13743fc87ff16e2))) (q (q (w 0x14741fe8bcb9796 0x146462383c90b06 0x86c63a85fd19a2 0x30062f98c008793) (w 0xe6a651c0ed16ad 0x2afc2298a4f01da 0x147426b84cf1452 0x64c351858b069e)) (q (w 0x9741e4834d1802 0x86c63a8d050bfa 0x56c60d815f02b2 0x307419b85190346) (w 0x135c2f9862e81db 0x31041a6c51d069a 0x22642c88a8a8737 0x135c267852107ee)))) (q (q (q (w 0x28aa351cc410a3a 0x1ec3dc86e107fa 0x160c5e54a2b8a32 0x14841fe83f10b86) (w 0x17f428c8c1b0a3a 0x1fb425c87ea9517 0xb2406584790fe2 0x15bc1a784450512)) (q (w 0x133c21685c5039a 0x148426b83f10d1e 0x17f458c8a8b0a3a 0xc7c3518333031a) (w 0x56c60d80ed0636 0x68c0ac815f0a32 0x14bc34d44b9983a 0x13d4008800f0016))) (q (q (w 0x17f428e84d7116a 0x311c5b28a5f0b3e 0x56460e8cd10972 0x14640d1815b1836) (w 0x3b6076831f0636 0x2dca25cc07b176d 0xd3462344f581ee 0xb64198839b01ee)) (q (w 0x307466880ed05b6 0x56c60d815f02b2 0x612076c5190346 0x4c40968289143a) (w 0x24fc25c8648869b 0x57c60e821b19a2 0x14640d1815b1836 0x9741a68a8a8737))))) (q (q (q (q (w 0x53c0ad81590316 0x30741cd81a301da 0xc6c1e48afc869b 0x306c0af8159188e) (w 0x33440d1851902b6 0xd341cd8d05183a 0x135c45a800a8793 0xa24164851d125a)) (q (w 0x18bc3478c3a8513 0x2afa25cc193117a 0x61c25c85f1149e 0x147426b862f0d1e) (w 0x4b42fe82890636 0x56c60d83c90262 0x68c076814f0a32 0xe6c6828c1d0436))) (q (q (w 0x320c27a40ed869a 0x3b416d82d90662 0x30741cd8cd11a32 0xc6c67a8afc81db) (w 0x1fbc1218b6c8347 0x8240fd42898fda 0x17fc2fc80ec869b 0x50e0a187aa81db)) (q (w 0x3dc1928bef111d 0x160c4be439b861a 0x60c2c288088793 0x16d420084070d0e) (w 0x179c2f282d512fa 0x20e44238a650c2a 0x1f040af86c91016 0x200c3a986eb101e)))) (q (q (q (w 0x20343f2815b1826 0xb560b085fd100e 0x168c16a839b0285 0x86c40685fd100e) (w 0x50e2fc80ed02c2 0x336a16ac5010e65 0x334c254439b81da 0x284c17d8c67041e)) (q (w 0x10061868b89119a 0xbdc5ae82bb15c1 0x295c2958be313be 0x4dc50589a91852) (w 0x5a427681351382 0x10041868b8902da 0x86c6648407864a 0x335c0a18c6d0736))) (q (q (w 0x2f8a0a1c14318da 0x186c370439b847a 0x34640a144a98dee 0x1bcc30f86e08287) (w 0x50e2fc814289eb 0x2a52280c5830909 0x161627684eb1686 0x1fe22f3cc070f4d)) (q (w 0x11ec60886a386ae 0x200e60287bc8ea7 0x20e65c288470c29 0x24b63f684990de5) (w 0x1fe250ecac30f51 0x1eaa545c715022e 0x5c2515c07b1456 0x21943d54b4380ee)))))) (q (q (q (q (q (w 0x2ede03d87b50d82 0x2f2e3d384930f55 0x1f725dbc07b176e 0x20ee41d88270b42) (w 0xb225f7c4931821 0x8a40fb813b0162 0x1bc2600c2f905f6 0x20a2602c7eb0932)) (q (w 0x1ec2603c82f0b36 0x1c5a60ec7b30b36 0xd72614c7150b36 0x1b321aec5530036) (w 0x201a61dc8270486 0x5a437886cd1792 0xfaa623c16302ce 0x11242664c758456))) (q (q (w 0x1ecc50e87a49993 0x332e18082ea943b 0x22ca3ecc59d0fb1 0x262456582cb05ba) (w 0x159418683250d3a 0x1dd43bf87870f06 0x1dfe2fc85ff0286 0x1dfe3bf85f9196d)) (q (w 0x1004633815101e1 0x2f8c57e82db1712 0xb22078c30d119a 0x1ddc4a38307029e) (w 0xcd4123824b1312 0x3c618688cd01e2 0x1fbc3ee80d70ff9 0x1b545dc87e08803)))) (q (q (q (w 0x100441948b392fa 0x311c41344019166 0x9dc32484011056 0x327431885830a72) (w 0x306c0b886830292 0x94411e893101f6 0x4a200c0b1061a 0x237435386ad1956)) (q (w 0x86c20080e9110a 0x24ec0fb825101e2 0xcd418382c90162 0x91c3bb8989128e) (w 0xc34466877f0496 0x2afc56286308027 0x5a4600858509da 0xb2405889a90026))) (q (q (w 0x1ddc4a383070be2 0x91c1258989012e 0x3c418688cd066a 0x319c5c540138efe) (w 0x2f8c57e82db1712 0x17fc18688cd0026 0x94c5d38c0c8027 0x17e400940e989fe)) (q (w 0xc34466877f01d2 0x3c643887348027 0x201c4048847166d 0x50a200c80b101a) (w 0x50e0098b1b0bfe 0x161603d8bb70f71 0x1a240aa81b31831 0x22d4504808d135e))))) (q (q (q (q (w 0x310429084d707ee 0x228c11c46838a3a 0x28e41d583570666 0x299429781970bc6) (w 0x201c40788090802 0x1a0c3f2880b101a 0x5840af815b1836 0x5640a18c210436)) (q (w 0x10062fc80131262 0x1a0c4058839101d 0x57c60d81590596 0x50c0b0840105ba) (w 0xecc0fe42dd8026 0x6cc15f86551842 0x1fc5158239046e 0x1e942c2825102ce))) (q (q (w 0x1ec43d38bfb1862 0x1ec3dc8bcb0f56 0x16160d48bde8803 0x1ee4200816b176d) (w 0x92c2c2440180f6 0xc6c4f783aa8b0b 0x1594610858516e6 0x5b42f38ac10f6a)) (q (w 0x1ed43d885650802 0x50c009807b0f72 0x124c44742dd85ba 0x1922200c8c706f2) (w 0x4c4988cd105ba 0x1a0e67d872485bb 0x1a265b9861b16c9 0x1dfe3d5861b1019)))) (q (q (q (w 0x202a41cc61b0f69 0x21c641a87ef0926 0x1ee21e4c3c90c61 0x187c49648a39796) (w 0xb72459c5e719ce 0xb2c50142dd8bf2 0x1eac30f880893df 0x2fa458e872c9457)) (q (w 0x17fc16e4ac185d2 0x2ede2c28b7685bb 0x94c5d387731476 0x4e00982dd0286) (w 0x13320a1c06f16d9 0x17f400942dd89da 0x3ec0588c348027 0x2fee0f88a7c9797))) (q (q (w 0x302a600c05b046d 0x9f40be4c0d8352 0x207a620c2fd05f6 0x17e464e4c479972) (w 0xd5c3ef4cab826e 0x19e2068066996f 0x1a6e34d859b0d5d 0x304423d8cb71051)) (q (w 0x2a1e543834e996f 0x2512606c24f1819 0xfa41a1834b078e 0x103454349459512) (w 0x6a41194cb98692 0x1c846204ccf849e 0x31063148c988e43 0x42a54ec49d1539)))))))) (q (q (q (q (q (q (q (w 0x20921c7c38b071e 0x185c37b47d98fb2 0x185c4124c998de6 0x93c2e24cd39052) (w 0x166c2d087da99af 0x166c39a47d98fb2 0x28bc2e24cdb8e66 0x2dc1e782c9039a)) (q (w 0x14432a4cfb8162 0x143c3944d0780b2 0x10e44d04d098e6a 0x26861cf89ba8873) (w 0x344639a85150fd9 0x2fdc39685170fa1 0x1cac035828897ef 0x190c5948b168513))) (q (q (w 0x14bc45588fd0c7e 0x17e439c85fd0e66 0x5a46214d199696 0x23e439281e91a32) (w 0x2d2c00f85151a22 0x2bc6218aa09a33 0x22b454381cb02d2 0x22ac47e801f082a)) (q (w 0x347614486c49a37 0x346c68c87a702de 0x2d2c00f88f90bfa 0x346e5948a4a9a33) (w 0xf2426883211885 0x9340de839f0396 0x346c39281e90e6e 0x1ce439981e90a5e)))) (q (q (q (w 0x18fc32185150e4a 0x1e447c85fd121e 0x22ac00f85f91a32 0xaac52541bd9696) (w 0x1b1429781e90512 0x6f44cb87eb0f4e 0x17f4156801f1a22 0x2d2c455807911f2)) (q (w 0x6cc63e40799a32 0x2d2c455800700f2 0x6f6203801e80f3 0x9365a585f900f2) (w 0xc445818345160d 0x18c4315816505e6 0xa265ae88fd0396 0x7c2fe8c870bf2))) (q (q (w 0x93403c81b318ee 0x12e2155cb4b1156 0x22b4127800b0622 0x31dc11c81f10556) (w 0x17e412681b30116 0x1e45a588ab11fa 0x1cc428b87d680f3 0x8ec0e78bfa849b)) (q (w 0x17fc03c41cf8472 0x1444399407996aa 0x14443fb42ab8ff2 0x17fc03c43c98e62) (w 0x101e0988a3c80f3 0x1cda28bc1f705fd 0x1b62525c7fd0a22 0x1a62583c6e90a22))))) (q (q (q (q (w 0x1cca34cc8850a2a 0x1cda5aac7eb0a2a 0x1c925fdc7ef0a2a 0x190c28a891b161e) (w 0x34743d3463f8c7e 0x7c0de816f0c7e 0x6f647c8d111116 0x18fe09a827d0911)) (q (w 0x72c481839f0379 0x17e403c86991116 0xafc56d41bd96aa 0x190e2c88c21048e) (w 0x17c418f85850021 0x190c315863102ca 0x9f414482fe8c87 0x7c45584eb026a))) (q (q (w 0x23f40e586431116 0x7c2fc88ab09d6 0x6f403c86991116 0x24144d480d2837b) (w 0x7c45584eb0396 0x2cfa0e5c00d1116 0x114a144c00d026e 0x7c26a84d109d2)) (q (w 0x341d98d0709d3 0x1e40de85f91116 0x123c61241bd9156 0x63c10a8a328c87) (w 0x277c22081650b22 0x6f248dc01f09da 0x282c4e041bd8bfe 0x13b44d6818f042a)))) (q (q (q (w 0x13b44d685911467 0x6f2587c01f09d6 0x198a0dec01f02c2 0xf1c4bd4663825a) (w 0x17e4274497b8692 0x1e434c83b3140e 0x222c0de801f082a 0x2a840eb8cfa89d3)) (q (w 0x319449e8a870ae2 0x2cfe1f688fb0136 0x94c186831b176d 0x28cc5a98b3f01d2) (w 0x1e427680af0bf2 0x6f400f841511fa 0x2a1a03cc4e91116 0x1054074c4a1094a))) (q (q (w 0x5842ff8078837b 0x15142df4079803e 0x2d2c45544e98a86 0x2db4392407980f2) (w 0x1e62ff8078967f 0x281e1d98a0709a1 0x26b25a9c44b1461 0x1c92612c94b0796)) (q (w 0x1e267dc7a70a2a 0x2a644ef40798bfa 0x59452b891a9533 0x1204562491b803e) (w 0x120600f894b135a 0x2a6422084ad1235 0x93400f84810a56 0xec44a5424d9156)))))) (q (q (q (q (q (w 0x133423f83e88903 0x93400f88b50902 0x1e3a23fc01f0a56 0x246e03c87230a2a) (w 0x12e419183111885 0x15842b5856d0016 0x18044a483730052 0x2c3c519819500f2)) (q (w 0x93423f88fd003e 0x286c36c4323899e 0x33ec28a82170e72 0xc8c34c8a310186) (w 0x10dc48d80790c8e 0x7c2758a07121e 0xc8e126847f11fa 0x24f41f686591775))) (q (q (w 0x119425983970716 0x10dc0ca8b0f0646 0x11fc27588fd00f2 0x7c295801f049a) (w 0x7c0b481388647 0x31242c844378162 0x5b41868a950a72 0x241403c843708ff)) (q (w 0xf84246840b082a 0x11042678c25099a 0x7c19188b51152 0x5a400f4437849a) (w 0xb4c0b686d889d7 0x11c42f184750c8f 0x9bc27581390156 0x30c67d85150e72)))) (q (q (q (w 0x243c454891b00f2 0x23f41918415161e 0x133c126801f086e 0x72c205807908fe) (w 0x7c1918415086e 0x102c0698469049a 0x23f419184151152 0x2ae126801f086e)) (q (w 0x1e439185110f21 0xb4c0b68b068397 0x7a0e5c1cb003e 0x1d14525424d837a) (w 0x72c2fd82ab049a 0xf24445852b091e 0x2ac486801f17ee 0x18e43a580d2849b))) (q (q (w 0xaac2b2840b0396 0x292c486888b0bf6 0x2fdc00f824d082a 0x72e2fb80ab8156) (w 0x5b436c85150dcd 0x93648d801f05a6 0xad410bc2171361 0xccc46d82f88557)) (q (w 0x7ec5b68cfb04ba 0x344445588f911f6 0x26c0348253047a 0xe2c49e885515e6) (w 0x22ac2fa8a07150e 0x14ac05588b50396 0x51c178409b803e 0x17ac550862f15aa))))) (q (q (q (q (w 0x1d120a3c5f50886 0x51c04d8bfb049a 0x123c2fa8a0716aa 0x7c05580790a56) (w 0x1e60e5890f1156 0x10542058a731151 0x22d40e588ab00f2 0x222a03cc0ab003e)) (q (w 0x1e605580790bee 0x96453e409b92ba 0x225c27d85788157 0x2fdc4458079003e) (w 0x7c293809b0792 0xc04173401f80f2 0xd2422189de80f3 0x7e5a5801e8137))) (q (q (w 0x1020a3cb4102a9 0x1062e2839d03a2 0x41c08480c11125 0x7f40c48af08183) (w 0x7dc55741cb935e 0x936044815483a3 0x20b2178c01f0c91 0x1bca191cc970b2e)) (q (w 0x261438243c985a6 0x102e3d487a50f66 0x147a21bc01f14a5 0x7c5374471803e) (w 0x11fe00f851c88eb 0x2e4a275c0f51629 0x16743e84511803e 0x1d9c39a45158ff6)))) (q (q (q (w 0x147e00f8c828a3b 0xc8e64b83230fb5 0xb46168819d0569 0x12fa2bcc01f097d) (w 0x147225fc01f17d2 0x202228ec01f086e 0x108a31cc7d30b3a 0xd0c56e464984aa)) (q (w 0x1d1631084368d33 0x1d9e3f0864b0fb9 0x222e418864b1059 0x224e400864b0ff9) (w 0x22ae3e9864d0fc1 0x236e447864d06f1 0x23e639d864b0e6d 0x7a44de864d1011))) (q (q (w 0x23f600f82e51636 0x2436400864d0fe9 0x209a487c2590b8d 0x1b5248dc82b0c96) (w 0x225a4a4c64b07f6 0x1634487495d894a 0x1b340d086be921f 0x9ec0f8875a9363)) (q (w 0x126e092849a940f 0x281e17e8a0705f5 0xbe250dc24f18f1 0x126c43a812102fa) (w 0x58c1714121824a 0x47e08f8ba8824b 0x2fd224dc1f702f9 0x6843ce4a4b847a))))))) (q (q (q (q (q (w 0x7c3b14a53904e 0x1bcc0d0898a8ec7 0x2ff24c5c735104a 0x29be18683ab012e) (w 0x29ce379861d0dd1 0x2b8234fc69f0f21 0x1c8a43bc30d10ee 0x2ffc39a4a99930a)) (q (w 0x94c5bd888295bb 0x2aa578c30d11d2 0x167441840ab84ba 0x7c23b4b078fc2) (w 0x148600f852088ef 0x1302432c01f10c9 0x7c28d44c1803e 0x11ee00f847a8a37))) (q (q (w 0x11e223ec01f08f9 0x7c2614479803e 0xf6e00f83da8987 0xf621eec01f07b9) (w 0x7c01e43d9803e 0x2c3e00f8c14807b 0x32525a5c01f1791 0x7c58d4b55803e)) (q (w 0x79e00f81e69637 0x23ba076c01f01d9 0x7c50e48ef803e 0x2b0e00f8ac2943b) (w 0x28823a9c01f0ea5 0x7c4014a21803e 0x4e00f80129007 0x1bfa5bdc01f196d)))) (q (q (q (w 0x9c11d401f803e 0x1bfe13e82c302fe 0x2a7a5c9c0271761 0x10542e18a4d078e) (w 0x30bc10b8722953f 0x2ec60688478842f 0x2eee29483350b89 0x2f263b982530079)) (q (w 0x11ea5fbc42d08ed 0xd4423d4bfb81a2 0x30560d08a0c97ff 0xf2612c42d08f1) (w 0x1a461381970472 0x18ec31b85130aaa 0xbaa2aac35707e2 0x1d1c3944c27822e))) (q (q (w 0x1e62617c7cf0f1a 0x320e3f587330e8e 0x325636c87470dbd 0xb5423e4c978dce) (w 0x89c1ed8a8c996f 0xf6a67dc63b0c6e 0x34662668d11873e 0xa611b8029037d)) (q (w 0x1c5268dc0910471 0x1c563d8873313b6 0xbaa68ecb1d05d5 0x347e68e872d17d2) (w 0x2bde1198af7046d 0x14361d4850d0fd9 0x2a341d4898b0f35 0x18ec31b822719f6))))) (q (q (q (q (w 0x1e3c62d87ea9317 0x31ec3624cfb8e56 0x34864e7873298f7 0x348e31d86370445) (w 0x3496363806b0e59 0xf72289c06d0a25 0x1d41f64d2786a2 0x34ae1f884709a53)) (q (w 0x1714696c3f10a41 0x118405180049a5f 0x28e2b18b32800b 0x37607180dd0d49) (w 0x38e17082df16c9 0x892230c1df0569 0x3462a4d3183be 0x28465828a1098ab))) (q (q (w 0x1fc4699c493106d 0x17ec3f84d358bf6 0x31b42cc86949a6f 0x193441b4695829a) (w 0x258269dc84f1a73 0x2b7c1f74d3d84fa 0xfac033805c95bf 0x19e2598a5680bb)) (q (w 0x7dc4b38bab001d 0x34fe1f88b0e9757 0x17426a0c26f0e8d 0xd4452845d18c6a) (w 0x2c5894d439302 0x18dc534400f801e 0x27c02780649627 0x3184397404f87d6)))) (q (q (w 0x20aa04fc6c91012 0x18d44188837109a 0x31d40fd484d8c6e 0x31d61048523076e) (w 0x7f4003808517e5 0x2d445444bf383f2 0x35165cc8ab296a3 0x2ec2014c0290465)) (q (w 0x2b3401e4d47886a 0x174629785d0959b 0xa226a4c38d1511 0x2eb2144c1fb00b6) (w 0x2afa0c0c5e10302 0x13ec3474bad89da 0x35366128ac49a97 0x6a7c06d07b5))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12470512453668838203399),(2,16617236399593237087901235419493253126),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,1499264),(10,118209916428351),(12,3246946743334427869191),(15,8080583716080498516056),(20,8486322025807343861928),(30,11677450286),(32,4888635183947949998675866315522182),(39,586846450401634976841080094856),(46,40047192331988312521137636160897663115),(48,16616688715103144019930474951534026758),(49,10603716638),(50,130302598029450),(51,71637156810886830148354200),(57,1085497267669557417),(60,851247403742150698),(61,516155),(62,8264825944947636494359),(75,134156526256305),(76,4243188036150737166358),(77,1094495670428672206),(79,67705675718117652861157423),(81,8596646656944328073263),(84,16174530623),(85,1085492866602901675),(86,66800641758581733673123996),(87,1085491220020134095),(92,950362888019001491),(95,136128234229114510654125435729395507666950),(96,1115157053278122909712430984547846095248736273),(97,117660227911766),(100,1090000866424357044),(105,134156526518476),(107,4243215057748501389391),(109,4538295406734017486879),(110,8928940288138948984946),(112,1049409090042396728),(113,1089972826193207410),(114,716156463526002742),(115,1103452285570842680),(116,72846267160999738832773328),(118,100613904670767),(120,56221470790647125033336846),(123,133057081737389),(126,8892267494516890919078),(128,436896998114123801),(138,1067411942136045615),(143,7932942221043364503687),(144,8965964399368870273158),(145,15839494325),(146,833265998702641309),(147,981883686357368922),(158,65893320073950822701056135),(160,1085489020795486384),(161,3947959048583220944913),(162,851243555451494426),(163,64684246680382504472526987),(178,133056746455252),(185,10847144907794660253702),(187,2028404386284037923462673126735878),(188,213862125977699),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,1099011914104193202),(193,14905419600110310195234),(194,92918531571846),(195,99515601338502),(202,1982691),(209,1080964528030990480),(211,12027736546106405347334),(220,819750800968704134),(221,3187027),(222,72846267160999738832773327),(223,1035927981128999046),(229,60150922534374572320473226),(231,68915671633582329186009230),(232,69520134529876093897367686),(233,1008923974946398294),(239,247607957310063223079140941863),(243,70375925309487),(245,2170465435547780508135207559380998),(247,247605539200129040543652315146),(252,102266259734699),(253,95669055742090),(254,102266125508746),(255,3210012722792375926809),(256,990912328639078547),(267,963870386419859479),(278,1085481871889260710),(282,119309226336310),(294,932332544376094855),(299,7896044216647773003834),(303,1085494517682217105),(313,11289920815357093109778),(315,936862533691826311),(319,8080516174183870578843),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(324,73148092724462486126166187),(325,1089973376620322962),(331,2596448045215144054438988616368194),(340,74054676273597726984421512),(341,529893348768790931808471932966),(348,1085469777127137446),(350,67707889196802111028518938),(355,8265136727411349717136),(360,4464575970687882436630),(362,8486430102296889712670),(363,297135834677144667480610062360),(366,123709756686538),(371,549472143847866410),(372,549472143847866394),(373,549472143847800858),(374,549471593488007194),(376,70376932360254),(379,8892272009660182266008),(387,842273747780362407),(389,129757473366204),(396,103366643605651),(398,846779546229653676),(401,16107815023),(402,102816619602094),(403,62871780364736984255660168),(404,4464634536725028732953),(416,14794739153262386675778),(422,97318457401482),(426,986391685037899935),(430,149741523498493934636067505367655941472327),(431,13282155690358707970088),(432,133605428265141),(444,98967590600824),(455,7416487435122425118868),(456,119861331747017),(460,963857737203523639),(461,12550864945),(464,2028466291749516073564784185065478),(469,134156526256300),(479,517946946456313882),(484,684613670927802423),(486,4501523500931586908202),(487,69520023853914703256576147),(492,495439944778072134),(493,495439944778072078),(494,495439944778039310),(495,133606502006965),(507,1080977169931051089),(510,8265123232005697019962),(512,8265105214309727010905),(513,8855504605810728960144),(515,986402128519151755),(517,65894058065310957129121823),(521,8080642289266014240910),(526,1085492868750647441),(529,1085494517279621265),(532,8855450582408893153424),(535,2028466291749516060052333485178886),(537,73146948904731627220058258),(539,4501419935184131153951),(540,19109680895795185690677187267669344262),(541,132506721845329),(542,132506722099345),(543,12470512453668838203410),(552,995413179554291858),(555,517964540790104138),(557,2373289537630070148210128476233734),(560,16616688739867688015055100915583639574),(568,70375254491216),(570,414381198463688733),(571,48384350765126),(572,48384350765078),(573,48384350666774),(574,47834259308566),(575,70375254491224),(576,68917073739274662092333259),(577,537330963343554408828233695367),(578,129757473366203),(579,806178421918326822),(580,842270998531358858),(587,3579078218551902052378),(589,842269349062525062),(590,1085492868750647503),(593,1026940026482163865),(596,1089973374606598168),(597,72846340947973834312122568),(598,1085492869623087313),(599,1085463728604979342),(600,121510599245976),(602,819754099772031030),(604,8929309619595565826229),(606,810743601982406702),(607,47758325808418587962654779),(608,549489738181591066),(609,549489187821797402),(611,9003105606939358675099),(613,4243161012903637934105),(627,247616118703174372530829410332),(628,16175112400),(629,968372336846889098),(632,1026942225773822109),(634,102264782938136),(639,132503769112745),(640,123709756498029),(642,576514084724932637),(643,3800466176182080364561),(644,62128917250127),(645,1090000867498361044),(646,569517099661317876882403319822),(647,481935743771074586),(648,576514084792033297),(649,3800421136337515831313),(650,119860592762970),(651,842270998598467723),(653,53332488683600),(654,47757071294713036532211771),(655,70376932360251),(656,70375254458448),(657,114363102224523),(664,544999333096251417),(665,1884387),(666,16443400371),(667,1080963977804906559),(668,15906513073),(670,33853944681719847509622818),(671,70376865177688),(672,133055739748507),(677,981884786002575423),(682,40047557432693547284176723239672406095),(686,128106460790951),(691,1085485721589465289),(692,13282160193960348811304),(696,128108541313192),(697,72544146206394546119860376),(700,549489738181656602),(706,837770147750314153),(707,851282596369686674),(708,72846340956976084891861126),(712,131957301805228),(723,122105640351707897185026094),(725,810742502202245148),(733,6936818046562150498367),(744,4759782451802939383890),(746,4280162589091381600311),(750,118209714634806),(755,963872585039945786),(756,1819518578539003956),(761,134706416484532),(771,132506990731433),(780,4243192539750297198647),(796,123159127646304),(799,8080516178032093978762),(801,123709822804049),(803,8301746468434701901854),(804,1085494517279613073),(808,1819525176011653216),(809,14351864145614343323654),(810,8486466158039661658246),(811,1085495068646301872),(812,100067437764751),(815,3318037),(816,1085491219953025231),(817,990912328840241299),(818,14647165183078376472610),(819,14794739135668052885538),(820,517946396431925270),(821,990912328437547147),(822,3186983),(823,3285287),(824,14905428604010761609222),(825,120960037912749),(827,3186995),(829,56826413369817163788238870),(830,80273610948675),(831,136127569817955574348880391086603411529738),(832,1801510777502171232),(833,1089973375009251358),(834,117655193960495),(835,14942313105852063088706),(836,8929061900173704495227),(837,3187015),(838,12416393279),(839,133057081999565),(840,8744553898448700424272),(842,508932599234945041),(843,16443408563),(844,1008927827197239452),(845,1035908187906162799),(846,1090003063836934316),(847,119858982248502),(849,8486484108109022879815),(850,1089951383434608754),(851,1080944184179867760),(852,1819521877275213875),(853,7895909108658951888924),(854,80273610948728),(855,80273610948714),(856,414381198463688735),(857,396364600662482975),(861,1013409983393947694),(877,684627416971264024),(895,56524034381555443589898378),(896,8412548564159678480504),(905,1080967276944326833),(906,569508638951760762621363978282),(911,113261912383542),(912,6936818045462168944774),(926,6309281903255759478798),(927,569517102945257209550647640198),(929,1089987120918323355),(930,414381199000559647),(931,391843957598208031),(933,1103452285570973752),(934,133605428469948),(935,132505110683753),(936,788221204657979531),(937,69521277926219656408457238),(938,123709756686490),(939,102266796490815),(941,1026919683100868776),(943,4722915984151893491743),(945,576521232624345150),(947,131955220815950),(949,72844274462222632201363512),(953,16175112368),(955,8412557571359201657000),(957,1026919682631073959),(959,1089994267609227360),(960,950307905725915206),(1004,15436726383),(1011,8929151952371149299727),(1025,14361845782),(1033,1035926881885814886),(1052,1080966173405634672),(1053,131956832059503),(1054,125359158403281),(1055,113813011112078),(1056,131956831797359),(1057,33247747651866065744683025),(1058,4058747620858488348719),(1059,1035951067181686880),(1060,1080987066072694873),(1061,8264979067335235330075),(1062,8929260030516272136266),(1063,576514084523606047),(1064,8265069165717538734161),(1065,932336942758183047),(1066,8412692695292820635790),(1067,846777896760860839),(1068,1094495120404332698),(1069,33249260347934903160397866),(1070,576514084456497177),(1071,1094478076094898346),(1072,8855419025868775497821),(1073,132506722107441),(1074,62128917250065),(1075,14631256187),(1076,131956831281259),(1077,1040449725315760270),(1078,837765749099683982),(1079,33249407921889691860066318),(1080,1080987070233444441),(1081,4464503913093844484121),(1082,1094477525801844870),(1083,8043622687134822138002),(1084,4464621033075656671270),(1085,4722911480553876947000),(1086,544999333096521784),(1087,16375980203),(1088,1085497268139466959),(1089,102816753746073),(1090,963850593868234838),(1091,6715330993791345016878),(1092,576514084792041503),(1093,16107184234),(1094,123707272806463),(1095,1008905284121591904),(1096,837749804301860922),(1097,131956026122330),(1098,62128917282895),(1099,125359426871496),(1100,120410416455834),(1101,1026944424931451080),(1102,4722911482203815600184),(1103,67705712620638843091812430),(1104,38690090862213657396699161),(1105,1008923976758140986),(1106,833200019615301654),(1107,7969961829222340280455),(1108,1026944424327389391),(1109,123159127793742),(1110,1085481323139809415),(1111,67705712395414326200385558),(1112,936862535503962271),(1113,963872585040224345),(1114,1876188),(1115,819742004069523484),(1116,7896026205551691227270),(1117,819735405792378934),(1118,125359158419656),(1119,1008923976489705526),(1120,932341340804694166),(1121,7896057741189812011054),(1122,932341891634380959),(1123,963869287847886934),(1124,14315123807345938333762),(1125,1080977170870689822),(1126,1876156),(1127,101166748098698),(1128,4501523517975896342554),(1129,990912325216264334),(1130,8744306190573187645514),(1131,102816686686381),(1132,12550815898),(1133,1008905284121591937),(1134,67706745750898610778406958),(1135,8080642281020750913695),(1136,842260551895662682),(1137,788217356300238987),(1138,842269348257251467),(1139,1026944424595816648),(1140,132503769120943),(1141,8302030243598126940214),(1142,981884784928833599),(1143,4501523518525920698394),(1144,1085491220087185486),(1145,123155906568222),(1146,16107962497),(1147,123157517180982),(1148,131951999590430),(1149,62871780463815627174445190),(1150,1008901982700134443),(1151,576519582283063358),(1152,932356185352691847),(1153,120960977551507),(1154,990912328639307915),(1155,131951999442974),(1156,113260301770782),(1157,4501442453182268006429),(1158,123159933100122),(1159,132506722107565),(1160,4340945734234271602232791088152590),(1161,963870387493060671),(1162,927840490828922958),(1163,16376365243),(1164,130303873360014),(1165,131956831428710),(1166,1008869545362612320),(1167,103915594293390),(1168,16376496315),(1169,554643081245540164553937305622),(1170,126458870636646),(1171,842269899086880907),(1172,932347939015483531),(1173,4058499894839288782862),(1174,963853891262038105),(1175,1085497268004847784),(1176,16108011631),(1177,36876296268389995665547306),(1178,100617059377294),(1179,8486340030308973068315),(1180,1089974475997716653),(1181,102816619602090),(1182,132505715417264),(1183,16107552879),(1184,986403780672577695),(1185,123156980162656),(1186,8892366591303026860230),(1187,102816485359770),(1188,648589272425308239),(1189,1026944424662982860),(1190,101717040799896),(1191,4722911482202070384665),(1192,120958024523918),(1193,4501523500931586908186),(1194,8707908161061572706400),(1195,986403780940742794),(1196,103366442475689),(1197,1008906383766847551),(1198,1026944424931434711),(1199,8486484158686758821927),(1200,842270998262898835),(1201,990912326558498963),(1202,8486322025257252348046),(1203,96218677321870),(1204,103366642786347),(1205,6530642832140206948366),(1206,120410617782426),(1207,65977879126102),(1208,14429339750),(1209,7651246166),(1210,102816753819802),(1211,3947882487389488463886),(1212,33248374904215516744073233),(1213,8929291605748087439565),(1214,544997684567400496),(1215,932356186829086879),(1216,1085491219147604166),(1217,576527827814703135),(1218,3948017612972643049501),(1219,927828394320977935),(1220,1090003063836934321),(1221,2564866120744506415767477652625595172301127694),(1222,34156212967058508257304590),(1223,4340792216068984735397028978540558),(1224,1008893734148317239),(1225,8053899350),(1226,8053997654),(1227,7651115062),(1228,134155519795381),(1229,102815948423322),(1230,102816686645419),(1231,265742617940377622),(1232,61357486868970853215559722),(1233,38689795687284129889910801),(1234,132506722107567),(1235,936862532081139847),(1236,1103514963975757970),(1237,599219200853962210131911557266),(1238,133056746455257),(1239,837765749099577482),(1240,8486322008206566809616),(1241,851283146058317978),(1242,806178421918326806),(1243,752135226389880854),(1244,544965794837291033),(1245,36876480744837932821069866),(1246,102266259308587),(1247,4464630029828476837910),(1248,134155519877308),(1249,6715398548333900587023),(1250,990912328639144095),(1251,3800308533151081553942),(1252,963870386016690230),(1253,102816485294234),(1254,252231819058208790),(1255,33249260347934903093248014),(1256,950327147246575638),(1257,9039999088486419595350),(1258,4464508405146586365969),(1259,1013427569674280975),(1260,14832722075),(1261,4501275802401184669725),(1262,113263389532315),(1263,990912328639299788),(1264,3800308533151081578543),(1265,436897548205604886),(1266,986391685037965471),(1267,819741999036489791),(1268,116011027513491),(1269,517946396499173414),(1270,14764908605),(1271,6825840304956765904921),(1272,132506990739625),(1273,517963990832963654),(1274,481939042305957930),(1275,4501523521823851372599),(1276,15839207605),(1277,134702725243050),(1278,1026941125658230984),(1279,810742502202212376),(1280,986399381686542483),(1281,4464621029226963206169),(1282,1099011912359174291),(1283,73450656103665879947215002),(1284,8412701699740074705035),(1285,134706416525492),(1286,247725470450499606),(1287,16107643061),(1288,73148498102431458639224911),(1289,12550750362),(1290,252231819058208793),(1291,4464391319254533922841),(1292,517946396499173398),(1293,1085463728806281351),(1294,65894058065285667556376590),(1295,436896997308817433),(1296,4058720588815631785998),(1297,129757473317052),(1298,67707483638682556216574095),(1299,7600878270131204579382),(1300,14765433011),(1301,123157785567328),(1302,837766299459616807),(1303,1035925232752582790),(1304,990912328639144083),(1305,1089994819580403885),(1306,100067236364351),(1307,8929066404872709161106),(1308,544997684231815238),(1309,12282405040),(1310,932332544376094859),(1311,133054732320879),(1312,120409074024605),(1313,436899197137412125),(1314,8412539553112133042344),(1315,114363102478471),(1316,833236307928842344),(1317,510084796982914326715280252970),(1318,8486466158589753508040),(1319,1085481323139948679),(1320,396364600662286361),(1321,8855473083357954695207),(1322,132506990485703),(1323,130307229155533),(1324,132506990485680),(1325,8486488679886492393677),(1326,289712427268365160154757873716),(1327,98967590600810),(1328,1049465718582927530),(1329,3948013091778883608607),(1330,544999334170386520),(1331,508950193568473105),(1332,4058644027621698166801),(1333,2312442310028077872559061452996626),(1334,986403780672577675),(1335,1099010263024582808),(1336,118209983070266),(1337,119856968982552),(1338,16376496221),(1339,133051511169054),(1340,11811659833),(1341,130305953980554),(1342,1026919682631098536),(1343,129757137559709),(1344,96768768532615),(1345,1049405239536902200),(1346,4501442453732627988506),(1347,8892366596800853442760),(1348,981899081869263046),(1349,8486484144393913065499),(1350,8486430115490425069607),(1351,95669055742095),(1352,846779546565165203),(1353,932356186829086859),(1354,15839494331),(1355,131953610055734),(1356,450657930817770810888325349405),(1357,517964540790104090),(1358,72846193301955953277927593),(1359,596756620472197869228625821872),(1360,120411087610010),(1361,544983389170819097),(1362,62871780211578860045393958),(1363,4243233079294842822703),(1364,1040440927142142094),(1365,4464621029226963197977),(1366,792729753094414482),(1367,8486322025257252274310),(1368,517972787932512298),(1369,8929070911221921120426),(1370,73148129640483477639479442),(1371,8929188018558074314926),(1372,16376365229),(1373,936862535235526815),(1374,73148092724472930144239754),(1375,73148129640483477639512268),(1376,65892287042753198345904178),(1377,4058765631409378418702),(1378,130306826453197),(1379,1062974870412394684),(1380,134156593365165),(1381,102816686669997),(1382,6419953385241129238587),(1383,8486479672687237652682),(1384,1040440927074992270),(1385,8929215044004330725581),(1386,9003047053546394927282),(1387,38690090862208706373115943),(1388,72543814313632103021019278),(1389,1067455378080784550),(1390,981871585487577118),(1391,981898531508961418),(1392,12550815914),(1393,8043712770123626700938),(1394,576514084523597841),(1395,6899902026121131114550),(1396,127008626122806),(1397,819708464468508697),(1398,932341891634348177),(1399,15637995688),(1400,132503701938329),(1401,14765400237),(1402,896316391606640786),(1403,8597218666330316988586),(1404,12684951675),(1405,103366643761299),(1406,103366375415984),(1407,481918149437308975),(1408,69823878784447326914666650),(1409,16443400372),(1410,1089997561312190569),(1411,13825409135),(1412,1085481323207401670),(1413,819750799357239312),(1414,1103514961828012178),(1415,66526963761232),(1416,8929066404873044705419),(1417,4759620302422661128209),(1418,98416425255046),(1419,8412701699742960402574),(1420,15435948079),(1421,12483674158),(1422,981870484633411611),(1423,788210208669253766),(1424,532376785629993634439898587275),(1425,8043748777478558138458),(1426,8560298170878784307296),(1427,1026919682966675598),(1428,7489927593560938135594),(1429,932341891634348167),(1430,896276805899272230),(1431,9003020034147788226716),(1432,8929287084553790709906),(1433,3837386685927263756335),(1434,132503702012077),(1435,4243246591743059877926),(1436,34760676079559146520109103),(1437,1008923428546789520),(1438,986404327542382734),(1439,56220880265119100404219918),(1440,963870386017198219),(1441,67706302970499545359835271),(1442,1089992620221554834),(1443,8486511180284925698087),(1444,8966144560948097646746),(1445,544997683828563985),(1446,1040445877024710791),(1447,36876480744838482845556778),(1448,571997215223593969414028517580),(1449,990912328974688403),(1450,70376127029307),(1451,6789226077373867409555),(1452,396364601467985990),(1453,15839232093),(1454,131957301805227),(1455,396364601467789343),(1456,7600896314770914394139),(1457,8855274911783164182555),(1458,1089970077414260850),(1459,12550250589),(1460,1026919682966675591),(1461,8412526043962652614802),(1462,481917598943272974),(1463,8929233005619100483672),(1464,4243237584543737667631),(1465,837768498281513018),(1466,981886985562701887),(1467,8412526042313250930856),(1468,599232500292496182946831130682),(1469,73148498516750528387145750),(1470,73148277209932459902959638),(1471,32342344752912631104512026),(1472,846779546095444138),(1473,486447588594638895),(1474,1008923974476701785),(1475,810742502202261534),(1476,133056746193076),(1477,846779546699489450),(1478,8265123242997524987979),(1479,102266795712559),(1480,815247750492995727),(1481,824254950485975175),(1482,4243215040154167599151),(1483,8892141388229699272872),(1484,102816753819818),(1485,101716571013289),(1486,8744603470485026955437),(1487,2914864813214439653390),(1488,8929066404873380405418),(1489,1089974475997683883),(1490,986404328884773019),(1491,132506587619501),(1492,968370137823658119),(1493,68915671611061580860604555),(1494,73148314107924214735028428),(1495,391843957598109727),(1496,396364601467789337),(1497,8264857502583775559738),(1498,508960090112909329),(1499,68915634731086982579347628),(1500,4169450592853052227601),(1501,1085495068646383801),(1502,8892375604000980631728),(1503,4665494015382181712954255909929094),(1504,436897547668676625),(1505,12483256435),(1506,963853886832238615),(1507,8264979100320718872634),(1508,132506519584814),(1509,529895163227535145601818878086),(1510,3579064714900315496473),(1511,1008906382693105727),(1512,1080963976731164735),(1513,1990883),(1514,569518308771681508286483882031),(1515,1040445325188653191),(1516,6862981525173181931655),(1517,824252750724522122),(1518,1013431425616298014),(1519,837766299459616934),(1520,102266997956777),(1521,12550865072),(1522,16174882989),(1523,7490215850328657715346),(1524,711654509138894875),(1525,6899915549015916511403),(1526,8892357587952868196564),(1527,4464630033127280664598),(1528,97318457401487),(1529,8486466158038588162219),(1530,510079054068609174386283765802),(1531,116004383023174),(1532,569508639837294579293726507175),(1533,396364600662482969),(1534,842273197688987800),(1535,109407313256470),(1536,914327493124669579),(1537,12281905238),(1538,8486466127797655748697),(1539,133056342933615),(1540,83568655515672),(1541,96768768655499),(1542,1085468127255666827),(1543,819738701038542902),(1544,517963990832963606),(1545,123155503587415),(1546,463901001544753174),(1547,87421510336535),(1548,986380138286637190),(1549,123159664853081),(1550,126456320352314),(1551,8929233021562488823895),(1552,12349464749),(1553,1085466478122352670),(1554,116004383023126),(1555,4501415414540529909789),(1556,126454307086364),(1557,127004197142558),(1558,981898531710288010),(1559,64685132227683028017020978),(1560,3800466176732373311510),(1561,8375632554165831827623),(1562,6936818041062713122950),(1563,1085467577835462710),(1564,932341341543014539),(1565,8855473062466562695215),(1566,62266542250263681467539470),(1567,576514084724998173),(1568,8892357585753777610928),(1569,837756402579759239),(1570,532376786146502467953674535046),(1571,16242221179),(1572,846776797316358296),(1573,356563003147327393031738703903),(1574,8892366568210933571752),(1575,100066228879376),(1576,8892154899028581392526),(1577,833266548055834670),(1578,96768768565387),(1579,810742502202146832),(1580,86867861291024),(1581,33249260316405857410867214),(1582,4464630029828476887065),(1583,1035927977906790439),(1584,3947868970543292342289),(1585,73146874987128398635466799),(1586,1085495067438088337),(1587,1067478468093370536),(1588,55916619578303039630860319),(1589,36573806464468972835561497),(1590,10603716655),(1591,1026923531458674856),(1592,13825335343),(1593,1103501220080320664),(1594,8043717278673002700971),(1595,932341341542989959),(1596,792729753027199111),(1597,7895918111459421577231),(1598,7637789812264853913735),(1599,7896044218846057586715),(1600,8892294512816187367510),(1601,69521130654046725679284274),(1602,7896039728446342111318),(1603,8486515704233438339277),(1604,1008923974476415056),(1605,120958897037493),(1606,132503299317935),(1607,120958897004720),(1608,1080983764786307162),(1609,8892375604000108175536),(1610,55011954648187895542071320),(1611,64684246675877798890323992),(1612,133051108515864),(1613,126458199400534),(1614,16242131067),(1615,8412728728488490205391),(1616,4243161012903638130719),(1617,6789226077373867483283),(1618,131957301797036),(1619,1008910232930549856),(1620,896279553872953431),(1621,842273746035236987),(1622,123153557487707),(1623,599219805427547978290001461420),(1624,133054732394574),(1625,119860592861262),(1626,130305953980587),(1627,69520835398016121264390166),(1628,8892366596800517873864),(1629,8855419025868774957083),(1630,20273059687673372149474858573051977754),(1631,86869069840414),(1632,981871590655615111),(1633,1103507265045233832),(1634,6863008500583537827867),(1635,1080984870539722924),(1636,1094495670428688586),(1637,851247403742085146),(1638,1080962878159519856),(1639,1085468127255675049),(1640,16241868923),(1641,133056343007334),(1642,133055269265494),(1643,1085495067505189033),(1644,16242319533),(1645,126454441304094),(1646,56826302419136743351861262),(1647,102816149766297),(1648,4169446095851568226321),(1649,8855473053671409664056),(1650,36876185371726380062203933),(1651,12483256440),(1652,102265185591326),(1653,12684951672),(1654,16376529077),(1655,14630740088),(1656,102266796204086),(1657,1080966172666880043),(1658,1080963428250927248),(1659,7600896314764337471503),(1660,100067236323391),(1661,4665484102188652799301685520752654),(1662,32342123171278224502128651),(1663,1094506663464313004),(1664,133606770442421),(1665,12550750259),(1666,16174743725),(1667,8486466158036507517062),(1668,7600770177693101834266),(1669,927825092632322126),(1670,981886981401468955),(1671,837753100084912186),(1672,914291202865094670),(1673,8486186877131357364311),(1674,846779545692659869),(1675,131953878589552),(1676,66499000698525289649135630),(1677,510084495378747827149696221318),(1678,65892213102620431249391647),(1679,65892287042753198345904170),(1680,4665345431140046061065999055306766),(1681,580990743364321294),(1682,8043492064049366425615),(1683,896276804355612686),(1684,936862535235281035),(1685,114907555831900),(1686,114907555831896),(1687,8892375575407167807576),(1688,149740858133952791611862970866698400653326),(1689,1089933788496732247),(1690,1089998111067873369),(1691,133056410042454),(1692,133049564938337),(1693,8928737595365163401247),(1694,842273747041968275),(1695,114907086069848),(1696,4243142982560129671199),(1697,596755108650768437417288654873),(1698,8929070911222122463402),(1699,4243161012903638130713),(1700,8597164637430520316105),(1701,133057082040525),(1702,8744743091962569744406),(1703,4058644027621966602257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a6a8c06d1a21 0x162c4ef4d538752 0xa2614481f89aab 0xf6a589c3571625) (w 0x130a6abc52b07e2 0x135c6ab44c3823a 0x5526abc3a90a1e 0x2f8401e4d59816e)) (q (w 0x356e16582e5172a 0x1ea26aeccc10865 0x198a22bc7b708ae 0xbc2331c34f117a) (w 0x166c4044d5f8c2e 0x195433183b69ac3 0xb4c0704d63830a 0x19ce18a867281c3))) (q (q (w 0x242286c50d07b5 0x359649a81a91816 0x359e3258cd90fdd 0x11fa6b4c4190b85) (w 0x15b42e24d6b89ae 0x7ec54781469adb 0x2a3e2048470828f 0x7c418482471701)) (q (w 0xdd601583748613 0x35be3c782170565 0x88c0fd823d17f9 0x2b8417d81dd00ae) (w 0x1b9c1698a1504ca 0x30c18687f30f1e 0x21f25fec72b0eea 0x1d8c3f14d718bc6)))) (q (q (q (w 0x11c45b385b28ec7 0x1b141218b678812 0x30c327859902be 0x33541784d738eea) (w 0x1b9c16987f29aeb 0x5ac10b82b502d6 0x6844898d7318f6 0x1dd26b9c7750f1e)) (q (w 0x275e6b987e513ae 0x30c0af839b19f5 0x275c3ba85490b32 0x1e3c0d089d7131e) (w 0xe6e3ba85991226 0x74a4c7cb4b0fe5 0x1cf455941d382c2 0x90c5f1830d19ea))) (q (q (w 0x244c2d486c518f6 0x17d40e987750b32 0x1cf61cd87eb0186 0x1f9432785991ae9) (w 0x244c2fa873d02de 0xe6e1cd87eb0eea 0x135c27688950fc9 0x275e05d82868e7b)) (q (w 0x88c2fa81dd1a89 0xe6c2cc891319f6 0x53463d80c3061a 0x2d2e3ba86c50486) (w 0x263267dcba31a89 0x16640b586c518f6 0x17d43f581a10556 0xb2c3ba89130f1e))))) (q (q (q (q (w 0x1f924c6c14d0736 0xbc42e6853102de 0x1e3c3f9864b142a 0xb2c3ba85991226) (w 0x1b9c1cd898d0fe2 0x33ec44145cd9696 0xe6c4c685cd05be 0x1caa1cdc0c3061a)) (q (w 0x1f922e6c39b02b6 0x1f924c6c1611406 0x57c3628161131e 0xe6c39585cd0dce) (w 0x173648982f08737 0xbc24c7c2df1909 0x6dc63b4b4b8b26 0x1fb430b8b4a990b))) (q (q (w 0x35ce32587f29697 0x178c3f983990651 0x1f940ad86e70756 0x91c196872b02c2) (w 0x86c2d482e51186 0xca62f183289187 0xcdc16587f314de 0x1f940ad86e70b52)) (q (w 0x230c196872b02c2 0x35d6061878f0736 0x30c6b98b4b061a 0xb2c50189949697) (w 0x1b9c3f2830d066e 0x230c395815b02c2 0x17d43f5878f065a 0x230e061839b0fe2)))) (q (q (q (w 0x56c37383991319 0x274c04b43998fe6 0x121c570498d848e 0xcdc165888303e2) (w 0xb8419b4487931a 0x24c0b884870496 0x4fc28c85a90732 0x5ac16582aa8733)) (q (w 0x1e3c128815f066e 0xaae5a588c30736 0x92c19b89ef0fe5 0x281c0948762890f) (w 0x1c2c0b186e7090e 0x1e3c15586c50732 0x1fac3f685930fd2 0x30c1cd87f10bea))) (q (q (w 0xc343278b4b1186 0x192c45042ab8186 0x16a453787f30bc6 0x5b437385f50fd6) (w 0x2d2c3f882ab0fca 0x2482155c0c30f1e 0x35cc3af43998b06 0x121e3c7832d19aa)) (q (w 0x1cf44418ba50999 0x2da419b82cb1ade 0xea43f1848704f6 0x1b143e78a67073e) (w 0x2dc442807718ee 0xe6c3f4826505ea 0x1fb415581970186 0x1cac3c7832d00a2)))))) (q (q (q (q (q (w 0x1fac2f1889c890f 0xbc466a85f50756 0xcdc16587f30c96 0x121c17c81f10456) (w 0x164c061839b0b52 0x1e3c395832d0fda 0x92c5248336890f 0x17b4325856514fa)) (q (w 0x1fa41d587f30bc6 0x7c42fa87eb0b52 0x1cf61cd80c305f2 0x2dc13d8b6b0461) (w 0xe6c3f4873d05ea 0x121c15581970186 0x33546b982f08463 0x1e3c395832d0462))) (q (q (w 0xbc2118c7ed0b26 0x18742c98d731aea 0x30c3f681330fc6 0x285437342318462) (w 0x92c19b82cb131e 0x9943f4878f140e 0x8c417e81f105f6 0x74c39580c30736)) (q (w 0xeac14f869c83a7 0x74c243c1f10557 0x16a411882fb05fa 0x30c18680c30736) (w 0x17141f2856083a7 0x15b40d682318472 0x18b21cdc8c71902 0x2e221f2c31113f6)))) (q (q (q (w 0x326c5a7473d93f2 0x33543f687f10fd6 0x2e143b585208ebf 0xa9458147638fca) (w 0x1d8c27689c113be 0x1f3c2bf83a90fc6 0xb2c5788cd50fda 0x162c2c18b8103ba)) (q (w 0xc3412983370e7a 0x225c2b586568ed7 0xa9448b8763110b 0x33643f4876b0736) (w 0x94c19b82cb15e2 0x2e1423f4763861a 0x245c26b88850fca 0x16743e7839b054a))) (q (q (w 0x1cf42c1875f0ec6 0xc3419b8b8103ba 0x1fa466c825315e2 0x30c0e987ef0fda) (w 0x1d8e15289168ebf 0xcdc3f4839b110a 0x35521cdc30d04a6 0x4d44e084ed1352)) (q (w 0xbec2bf83a90fc6 0xe6c3e78a1504ca 0x2bc43738cd50fda 0x2e040ee83370596) (w 0xc3412981610e56 0x2d3c3f5439b8b06 0x1cf40ee85830736 0xc343f283371702))))) (q (q (q (q (w 0x18dc3268d6704a6 0x33543f687f10f1e 0xe6e06181d30fde 0x1d7a373cd6b122d) (w 0x157c1f7439b8736 0x13e42b58bbc8ebf 0xe241ba476b912e 0x6b46b682390ac2)) (q (w 0xe6c3f943758ada 0x1a142e6839b832a 0x173666a839b0eea 0x35140eb8beb05c5) (w 0x33642e28be31106 0x19641f64685861a 0x2fac5cc478f8ac2 0x58463d8bfc8f9f))) (q (q (w 0x1dd4489816d02de 0x19343f286370736 0x1d321cdc5cd0fe6 0xfc46448bbd0a4e) (w 0x75c17087e90b8a 0x231c186825d066e 0x74c3f780c30736 0x9642fa892e8b9b)) (q (w 0x1fbc1cd81890b1a 0x281422841d383a6 0x17b44a389170302 0xc340e985cd04f6) (w 0x24ca061c0c30736 0x216a0e9c59d0c3a 0xb7c474439b8b46 0xc4c1878b7688a3)))) (q (q (q (w 0xc4e0b488f4861f 0x1bc0b08c6101e1 0x1db418e86bf0f12 0x8f4129825904c2) (w 0x288c34b88eb0b86 0x1e7431b862d0c62 0x1e6c47b87a10c96 0x1c0c0b08a9881e3)) (q (w 0x13b43c884d702d2 0x272452887228b9b 0xd8c36f81610186 0x2a240b6889706a2) (w 0x13b447585cd0f1a 0x162c3cd88f70f2e 0x17363d0864b0f3a 0x1db418e8b6d0f11))) (q (q (w 0x1c8c11e82531386 0xd3c34b8161127a 0x1e5c0b780af08da 0x162c2c6879b11ee) (w 0x1734317864b0f3a 0x21bc3c4474d8f42 0x1db418e86bf00de 0x30dc12982611452)) (q (w 0x1dd62c6879b047a 0x2eec3c881131aad 0x2c0c03681d713be 0xa9435f8723096a) (w 0x1dd419b816f02c2 0x1734317874d0f1a 0x18ec31b858d0b16 0x192c3ce81690e06))))))) (q (q (q (q (q (q (w 0x17363cd88f70f42 0x1e345448a55112d 0x3c427684fb11d6 0x23dc3cb85cd0c62) (w 0x3c63d0864b0f3a 0x4440368d570f21 0x14a4581872313be 0x1e3435f862b02c2)) (q (w 0x1cc212841b11d6 0x1e240b487030b86 0xc7c25a879b061a 0x1e74078831b186e) (w 0x18dc47b87a10c96 0x14a40368d5680e7 0x5842e286bf0e46 0x2c6c56d81cd02de))) (q (q (w 0x1c0c1d481171706 0x160c3cd878902d2 0x1db467287228837 0x654300837502c2) (w 0x1e5c25684430882 0x1e240b487030c6a 0x106c3c889df0f36 0x18a4180830d0f1a)) (q (w 0xc7c25a80730b16 0x1e74078831b186e 0x18dc47b87a10c96 0x24f44a584b28b9b) (w 0x277c2e6852b08ca 0x1e5c3c6841b0f22 0xc7c25a816d061a 0x18dc47b831b186e)))) (q (q (q (w 0x18a4325879d0b16 0x106e07887a100e6 0x2b6c1cf8b830ed9 0x252c6b681cd149a) (w 0x2bc20a85c5127a 0x160c2c586290836 0x30dc25a879b00e6 0xc3418d831f0f12)) (q (w 0x23dc325879d01e2 0x3522039c7a10f2e 0x2bbc4c040f18686 0x112c22482868837) (w 0x1d36039847e8b9b 0x13b457484d70f26 0x176c03986e68eeb 0x30c0b08793092a))) (q (q (w 0x1b7c18682fb09d6 0x323404b47e981ca 0x2c345f1818f028e 0x1fa42758433050e) (w 0xc3417d80b31426 0x1e440398c3e89d7 0x13ac02d8b410826 0x56438181531426)) (q (w 0x1b7c0b0879315d6 0x2bac3a644eb82b6 0x1fa64a580ae8e9b 0x22ea42dcccb066d) (w 0x17dc07a80ef1622 0x2c442fa896490df 0x189c4e2488583ee 0x2342fa8181177e))))) (q (q (q (q (w 0x19542cd89a0913b 0x185c17f81dd0f32 0x22ec05a889d0f3e 0x1e6c4378c35162a) (w 0x2b9c460808d110a 0x1dd44df87909143 0x30443c848c38f42 0x22844e488c3138a)) (q (w 0x1b7c05a889d0f3e 0x30c07288bb162a 0x32c4378885186a 0x3960468ae71182) (w 0x21be2fa81950ac1 0x214c4d784eb1181 0x48a442c007011a 0x254425a8bd90a72))) (q (q (w 0x132400389af0356 0xc41f78abb15be 0x2344428007135e 0x227629c8ac6896b) (w 0x23411c8c2d0f2e 0x2b8c0188c7705e6 0x221425a80070266 0xe7c5ad84c09143)) (q (w 0x228463a83eb078e 0xc463b823905e6 0x4cc3c88ae30c3a 0x2214086879b096a) (w 0x2aba25ac08d000e 0x72a442c08d15a2 0xfb41f5888500b6 0x2ba44f148a1811a)))) (q (q (q (w 0x2fcc061815d0f26 0x7cc065848b15ea 0x72c0068057147a 0x3940468351110a) (w 0x1dd40df41cb896a 0x26bc1db818911a6 0xf0c02d81fd1176 0x228404681cb07de)) (q (w 0x234a0f9c4b501ca 0x122e45d83b70eea 0x10d4381890b0f25 0x2d043c8815702ba) (w 0x122c02c8a3d0766 0x17d42fd879f0186 0xfbc1e181f3155e 0x23467888a10396))) (q (q (w 0x39625a80e50f12 0x2fa0abc4dd08e9 0x14941ce40bf89ae 0xbc20e5c527112e) (w 0x16741ed41f38b42 0x56c36f439d8752 0xf0e0b0879315d6 0x1cc0728ae50f19)) (q (w 0x313c1e181610f26 0xf0e1fc8b0e81cb 0xffe1ff84051191 0x72202c3af085d) (w 0x178c56a448b806e 0x99415a854d0c26 0xb4c2168a51142a 0x85c4138aa30932)))))) (q (q (q (q (q (w 0x17e42fa87ef0f3a 0x20d437a87370bee 0x18c410380be896b 0x15f41dd85830a7a) (w 0x694416852f0b02 0xad416881dd021a 0x1ed41868ae105f6 0x2854132826904de)) (q (w 0x1d843e482d3019a 0x28cc65240bf9032 0x13b4266852b135a 0x26fc55187fd085a) (w 0x20d42ff87ef040f 0x2fc3ce83f11066 0x1cdc38c88351066 0xb4631a86370c76))) (q (q (w 0x33c1ddc5ff0fdd 0x18dc05f879d05a2 0x20d437a87190e6e 0x5bc36884b51066) (w 0x18ec0b0816902da 0x33c10340bf8c6a 0x2fc41385fb0fde 0x18ec1f884b51066)) (q (w 0x5b437a81610e6e 0xbea05fc80b106a 0xc3448b84cf0a6a 0x32ec5b1820789da) (w 0x133a168c737021a 0x7225ac4cd17ce 0x2e0200ec037034a 0x14bc2e985e3012e)))) (q (q (q (w 0x9944198cab105a 0x2bec17c885f0d4e 0x6cc39081b5104e 0x8a451d8a7c806f) (w 0x6a440d803703e2 0x14f618a8ccc806f 0xde0d480370622 0x4a390c8571521)) (q (w 0x84466647618c76 0x1dd615082331736 0xa8615082db0a79 0x2f8a29ecb8b0591) (w 0x9d413e8b6b0576 0x1dd429e42bb9036 0x14f601b82bb0592 0xaec01b82a10591))) (q (q (w 0x1dd6507869c8543 0xb2429e81f10542 0xde01b85f90576 0x14435342a18582) (w 0xaee01b823b1726 0x206c48f8311001d 0x6a40d986a700a2 0xdc69e82ff0576)) (q (w 0xb0c5b582328577 0x34f440d82bb04ea 0x14437f4275806e 0xbe417e82c30476) (w 0x2f2a13ac03704ea 0x9c35385ff01be 0x37e01b81f717b6 0x13b43ee8855193d))))) (q (q (q (q (w 0xeac43b8b130be2 0x193405f83130da2 0x2c9c009825111ea 0x209c05886a7005e) (w 0x17f416282fb0fde 0x7c441a881b0bfe 0xdc0fb8bdb0e6e 0x8e413a830d01be)) (q (w 0xde13a830d01be 0xdc0d987210d4d 0x9d415081f7061a 0x37e1e38a94806f) (w 0x1640d9c9d9076e 0xedc1e280de80b3 0x37c02d8a1281bf 0x189c267405980b2))) (q (q (w 0x37e2ed85d905f6 0x21fc17e84c90c5d 0x1de213ac0590bb6 0x1cbc5e788d718d2) (w 0xbec17c813303e2 0x17d4403805904ea 0x17dc3f285f90f26 0x96447a82f080b3)) (q (w 0x9d603d82cb066e 0x201c2cd8b550f55 0x24ba150c8090bea 0x62447a858d04b2) (w 0x79c3bc42bb8bea 0xa8615d82a08583 0x166150831500b1 0x250c2c98a6112a9)))) (q (q (q (w 0x1ec6af42a19012 0xb1666c88f48587 0x246453083e31649 0xb0c01e86390b26) (w 0xb144048b8903ce 0xc7c55987ab00f6 0x16440685fd031e 0xc7c02c818f1746)) (q (w 0x15ec2c18b888627 0x14bc2cd8617031e 0x203418f8313100e 0x24e402c8809073e) (w 0x1660c78059063e 0x250c2c982491015 0x4c4ad43139012 0xc4c17843c58c76))) (q (q (w 0xaec1624313878a 0x176c31643138626 0x1eac40682f90a7b 0xc4a313c61f0c2e) (w 0x84c1048627048e 0x147a189c8090422 0x1cba313c5c9058a 0x3dc40546ff8e8e)) (q (w 0x172440486270b26 0x202415082c28c4f 0x65c11982c08543 0x14bc40588470aa6) (w 0xa84403892f0b36 0xc4c4048189058a 0x189c10582150b92 0x159410a89548543)))))))) (q (q (q (q (q (q (q (w 0xab459c8ab30ac6 0x8562cd85c9031e 0x1de410a80130f25 0xa843d582c5101e) (w 0x202440385c90626 0x85418a8b80842b 0x85618982a10f56 0x63c10a85fd1741)) (q (w 0x85615087ab0b92 0x250c160c3c505e1 0x1eac162821503e2 0x89a10ac5c90542) (w 0xfc403485af0aea 0x1f4c1a883e907de 0x684599855310f2 0xa862cd8779078a))) (q (q (w 0x178c3d582750c1d 0xa4105887f03e2 0x1640c488470542 0x1e4c40782bb0626) (w 0x166c2fb87e50bf2 0x85440685f5100e 0xa416040599012 0x164405892f041e)) (q (w 0x17e415d88070b36 0x62410a880d0bea 0x24ba02cc3131012 0x2f8a10ac1890b1a) (w 0xd5439780d9114a 0x6840c48ca7041e 0xa86165833684eb 0x21fc13a80290079)))) (q (q (q (w 0x1e4c0c48ca70c5a 0x211c150874b100e 0x203c3f282151016 0x17e465385f50bee) (w 0x18743d5880d0fea 0x18d4320861f0c2e 0x20240c4831300b2 0x9d61b6856080b3)) (q (w 0x188c27b89c102e1 0xb4c36a42a18c52 0xbdc5ae42c18d6a 0x2b842958ac513be) (w 0xb0e18684ed0c62 0x1b82162c49917f5 0x1f1a189c7ab10ba 0xdb619d833f0af6))) (q (q (w 0x34da1e2c49308fd 0x36423e455381b2 0x183e51f82f08aeb 0x20da313c32d00c5) (w 0x1fc437b87219546 0x133c216844b02da 0x16ba3a5c4ed0e72 0x17ec4ca8b050c96)) (q (w 0x2a542c183f108e6 0x2652423c8331886 0x4dc66882f10c96 0x14ac23988470d4a) (w 0x2fb4419859702d2 0x207c27684411296 0x4c3cf48478fbe 0x134242ac63b0c4e))))) (q (q (q (q (w 0x165c42a88471aa2 0x5bc41983f10da6 0x207c4a58bed0a56 0x110439c84ed0fbe) (w 0xd2452b8164908f 0xeb433f485589da 0x1e7c06682d314ce 0x5a4325871b0026)) (q (w 0x352c37b882f1066 0x215424784a7106e 0x1d941dc816f0da6 0x1ce43ef881d0f96) (w 0x13344818846875b 0x2772253c3ad09da 0x211a253c4a7075a 0xeb425384cf0e96))) (q (q (w 0x1c8439c43ad89da 0xeb43f8816d0dee 0x255a253c9df085a 0x19fe006813513d2) (w 0x1c8612c825d16c9 0x1d2e49080ed1619 0x4a18bc3171a29 0xc640aa48478c6a)) (q (w 0x50641e814090ab 0x201a42bc2490eb5 0x3274178485d923a 0x13b427d83b690bf) (w 0x19ce27d8672876f 0x21461fb88511015 0x1b3639988430d99 0xde4629864d01d9)))) (q (q (q (w 0x21e616d82d9111e 0x202243fc0990ff9 0x132c40648859586 0x1bac3f2872f0fea) (w 0x1cbc47980ec9143 0x20240378976914b 0x312a461c7ab0d92 0x193431b87b9137a)) (q (w 0x1eaa469cb1b01da 0x98445288d3013e 0x27e58d8a3b047a 0x26f447e864d0f55) (w 0x29f2485c22311d7 0x21ba489c1c912ea 0x16ba48cc1ad0ada 0xbc22d7c37d0702))) (q (q (w 0x230248ec14d0c4e 0x2abc47081f71646 0xdbe046836f06e2 0x1ba41b78a1f0185) (w 0x1ea40b0815b0fea 0x25fc1a882ad00f6 0x57c1298ad886df 0x226c44880310472)) (q (w 0x1334098812d0f5e 0x25fc03d84d51282 0x2f3244dc08d107e 0x56c3d586e104ae) (w 0x22441b880c302c2 0x1ec3d78b170262 0x2302470c351055a 0x2384099815b15ea)))))) (q (q (q (q (q (w 0x25fc156889b167a 0x11c43d5489b811a 0x1ec0ac816107fa 0x226c45883f10c76) (w 0x31145a048e180c6 0x1aaa48fc02f03ee 0x3bc06189e30a0a 0x32c017891f163e)) (q (w 0x5641a8808d0c76 0x141603182ad02b6 0x94c29c8ad90c61 0xc411d823905e6) (w 0x23940958b1f0d57 0x25fc046850502aa 0x226c1b788b107e2 0xdbe031816102be))) (q (q (w 0x23403d86ab1765 0x5840af88b112fe 0x30d41998aa88a0b 0x2c7c0778bbf005e) (w 0x1414460802f123e 0x226c470815b06de 0x18c04682ad12fe 0xbec503848686df)) (q (w 0x2a0411d82530496 0x53c0468c3510a6 0x24a4540817a8a0b 0x10aa355c08d0472) (w 0x141413b83470696 0x1aac1298333186a 0xd1e0a7816102be 0xd1e1a3830d0631)))) (q (q (q (w 0x55447281330365 0x11c20d9c08d068e 0x1eac204863b07fa 0xd1e03d86c10f6a) (w 0xccc1a383b1198d 0x94c123815902c2 0x125c3d4434784a2 0xd2e03d810d025a)) (q (w 0x230407782570a41 0x2a3c3d542578696 0x94c3da863b02c2 0x135c03d82510d82) (w 0x27643184347868e 0x7f4429820f0416 0x16c11c807b1122 0xd2e0468347046e))) (q (q (w 0xfb43da855d0b89 0x1c1412b83f10812 0x57c0ac815b0d82 0x8e41a581610f56) (w 0xdbc1cf81b3068e 0x18c31d807b011a 0x342c29041b3855a 0x1f4c0af863b07ee)) (q (w 0x1e9212bc15b02c2 0x7a1a3c07b061a 0x21f42f18b2f0266 0x17142e08b3b14f6) (w 0x342c16983471506 0x5640af863b0fc2 0x56c37281610fa6 0x1ec3d28253124e))))) (q (q (q (q (w 0x7e03181b304ae 0x97418e827b0979 0x1e1a0d9c2590666 0x1de467c86dd093e) (w 0x21943c1425782c2 0x2acc0558988868f 0x35ac514434b861a 0x18ec1a5818f063a)) (q (w 0x95c0b087790efa 0x1dbc1868015066e 0x6cc1a3434b80f6 0x1af400a83370696) (w 0xc340b0877902be 0xd1e12b807b0ede 0xc340d98329012d 0x2f8a0d9c07b0ede))) (q (q (w 0x1b7416981b30b76 0xc340b0877919f2 0xab4195807b0ede 0x26720d9c32b0f0e) (w 0x152c1aa82890b76 0x3440d987850132 0xc3412b83470186 0x33e436e81610ef2)) (q (w 0xab4195801f0ede 0x33e200fc06300f6 0x16ea0d9c63b0026 0x233c50943298662) (w 0x3403d87890652 0x28f2194c01f0ec2 0x1e2419488bb09d6 0x7c3b0878d00f6)))) (q (q (q (w 0x13ac0aa432980c6 0x1ec3c483290112 0x18c3b0801f0f1a 0x1e4426e874c8653) (w 0x1e4c38183290266 0x1e2436f816102b2 0x18c03d81b30ec2 0x39403141b3803e)) (q (w 0x341a00fc1b3003e 0x1d8400f41b3800e 0x14e44ec8a94803f 0xbec017827707de) (w 0x33b40fb829f030e 0xc3418c823b0472 0xc6604288ba84ef 0x9de11c8277164d))) (q (q (w 0x284c51481490159 0xb8a056c30d15c2 0xcdc3468a0f0392 0xeaa194c30d0452) (w 0x2bec5c08b6b053e 0xc34054832915c2 0x2bec18c43298612 0xfaa18ccc770476)) (q (w 0x2d721a3c83f113a 0xd1c4ec8a95078e 0x8e4593829f05f6 0xd2e18683090756) (w 0x1a742e4894f132d 0x1a3450786df0f42 0xd2c11583370596 0xca418c83ab0bc6))))))) (q (q (q (q (q (q (w 0xc343cb80a90c76 0xcbc3b6814d0612 0xc66196807b0f12 0x4c00f832d0f1a) (w 0xca6178801f8c76 0xdbe666864b06f1 0x4c1fec16f11e9 0x125e1328afe8857)) (q (w 0x12f601e89bd0d29 0x8cc19b81dd1995 0x44425e81a90496 0x5a40b0871d0e76) (w 0x18d432587b90daa 0x332a275c8f505b6 0x5a419b81dd05a2 0xb6c0d4824b0466))) (q (q (w 0x33cc4dd42d1829a 0x13b4266839f1116 0x2a8c265842d1126 0x18dc31a82d1007a) (w 0x246c2fc88330f6a 0x17fc3f784990bfa 0x20d447a816d0dea 0x14160b088f885a3)) (q (w 0x7c47a84eb05a2 0x1cea168c42b0026 0x224c21a8161086e 0x23d431a84d709da) (w 0xafc11984bc89d7 0x83c0b083370e76 0x1ee4275863115e6 0x17e432588371806)))) (q (q (q (w 0xe7c42644bd91ea 0x160c454852b159e 0x23d431786310be2 0x10d421b44eb9046) (w 0x13ac26b84ed1126 0x12f41bc81610e76 0x33ac36a8c03106e 0x17fc31a864b0f72)) (q (w 0x10de47a85f90bfa 0x224c2768c87198d 0x58447c80cf137e 0x1fbc41a8ccd0636) (w 0x12f647a816d0dea 0xcdc15f82331599 0x18c45798583041e 0x2a2215fc31f0f6a))) (q (q (w 0x13b445488931952 0x14bc15f84f909f6 0x1bd424c84bd1116 0x20d43f7883302da) (w 0x17f448d84371036 0x1d9c47a85ff0bf2 0xb442158013003e 0x27c469888e857f)) (q (w 0x1b2432686d4813f 0xcdc11e809e85a3 0x5644528cd910f2 0x13fc2fc803d02ce) (w 0x33ac66e409f8642 0x2492215c0130c6e 0x18d42fe83471342 0x4c41888230c6e))))) (q (q (q (q (w 0x33ac19b842b00d2 0x4c2fc8d390c9a 0x73408a85c08857 0x844d541158a5e) (w 0x76c20880430012 0x8612e818b0b8a 0x200221bc4970f71 0x1954504839f02ae)) (q (w 0xb240a980f31ac6 0x842b78cb9086e 0x34e40af815b022a 0x17f441888230f72) (w 0x17fc27f830104ba 0x86009864d0bf2 0x229408ac11110b5 0x17f412e89250042))) (q (q (w 0x1ee438e89bd0856 0x27c31a803d0c9a 0x26aa010c8790026 0x62c00481af01e6) (w 0x17fc594865482af 0x162c2b78662835f 0xf9c2e185c5128a 0x3104481442b87c6)) (q (w 0x10dc61387f4886f 0x55c0d7889f0856 0xc0442e811511e6 0x18d427f825d0bfa) (w 0x1eac40280130c6e 0x202415f85f9101a 0x54c5ab889e82af 0x5542ff81b2835f)))) (q (q (q (w 0x53c594805c82ab 0x6bc651818702aa 0x12e409e405d945e 0x17e40448a4f01e6) (w 0x217402e40898636 0x2242fe8809101a 0x984364884311e6 0x55c4478a3b047a)) (q (w 0x21e40fc80210e1e 0x18dc31a85f9007a 0x4c475801f013e 0xafc2fc8cd9057e) (w 0xe342fe85708043 0x58447d405d87da 0x17420d83e702de 0x195c2e1858d0016))) (q (q (w 0xb6c16c841509d2 0x31cc317405d866a 0x23ea044c3330bfe 0x2a840e68c430e7e) (w 0x252c1a78571153e 0x195c2e1858b0bfa 0x5a444b80af0112 0x17420a84e902da)) (q (w 0x12d2044c16102de 0x23ec31780091352 0x24f4252838b0666 0x5bc20a85250722) (w 0x12646a1409f82c2 0x20043f186e90e5a 0x1b1463087ec81e7 0x10d425f413d8e56)))))) (q (q (q (q (q (w 0x179c2654155827a 0x55437087250f4e 0x3cc6318155807a 0x1fea079c03d00aa) (w 0x55e5b687350d62 0x55c6928be90981 0x55c22b87a682af 0x5fc07983eb073e)) (q (w 0x105401e80fb0592 0x340478c2c81e7 0x1714517823d01e6 0xe341b2836706c6) (w 0x2bc33084d71512 0x5840448343013e 0x5a40b6805d02de 0x4c31a8021082a))) (q (q (w 0x8615f801f0bf2 0x245402ec5f901ed 0xbac51d830109fe 0x1f6c61e81e9047a) (w 0x2d8415f80130c6a 0x5844c387a502d2 0x8400f803d02de 0x1f4c45580ec8113)) (q (w 0x7c01e80210112 0x2ddc2fe82148043 0x94c3b982d905b6 0x1dcc6108a448113) (w 0x2eda044c2530112 0x1dcc044818b0312 0x8615f802104a6 0xb22044c8f50025)))) (q (q (q (w 0x2b84183822b04ee 0x2f8c125877706f2 0xdc32583091046 0x208c18487010026) (w 0xdc00987670c96 0x2e745c440378042 0xb6c1b7830d0bf2 0x27e00983fd0346)) (q (w 0x27c076c71317c5 0x4c1fe830d0346 0x233a01bc0370042 0x29f402b82d911d2) (w 0x23343bb8ae105f6 0x841868cd909fe 0x10542744021806e 0x862fc8020806f))) (q (q (w 0x2b4a04fc4930a41 0x22c45640f389e6 0xbec09a86a501f7 0x17cc34b834f054e) (w 0x277c2348abe82af 0x144436941a38d1e 0x188c4068a5904aa 0x18d426b88bd09da)) (q (w 0x23a20d7cc47193a 0x277c58182a7054a 0x327465881af0d1e 0x55c29189fa835f) (w 0x3a0abc5f3093a 0x1a9404589511436 0x17c42348a31120a 0x55a0fcc68f02ae))))) (q (q (q (q (w 0x6bc0fc846f09e6 0x55e6688c47193a 0x245a0d7c24f16c9 0x33520abccd102ae) (w 0x203426b8837078a 0x18d464e815709da 0xc540d78c4083f3 0x144465841af8622)) (q (w 0x171420e849d0da6 0x18d45b2824f0ade 0x203427788bd09ae 0x55c0d780f709da) (w 0x9de64e8c4719a2 0x12342a08c8d05f5 0x6bc45e81f906d6 0x32746238cd102ae))) (q (q (w 0x28043528a8104ee 0x6bc5c081f70282 0x334464e8c4702ae 0x9e407d817e83f3) (w 0x7e44ec83b505f6 0x22f42798b8103ee 0x311c6688157035e 0x3ee1298277193a)) (q (w 0x16c2448a29050d 0x55e26784d113d2 0x4dc17980f703f5 0x63c5d040f782ae) (w 0xc7414f8ab282af 0x3dc0bfc1570c5e 0x3274276830d01ef 0x6be42380fb19a2)))) (q (q (q (w 0x334407d884701ed 0x7e6668830d193a 0x334434286351a55 0x6bc406884701f6) (w 0xf920d7c1f909ae 0x9840ee80f70542 0x18f4111830d0e42 0x190401e8cd1193a)) (q (w 0x8f407d8105029a 0x9de31a8013035e 0xa8603582610da5 0x6bc320803d04ee) (w 0xa8401e427781f6 0xa8607d81af0c82 0xa9e406849316dd 0x135c1538c5b12e5))) (q (q (w 0x18f418680f702da 0xf44178cd1193a 0x3ec0d7823d0c82 0x1e7c15082770dee) (w 0x13b415340f7906e 0x4c07b427789ae 0x16c51b40f78c6a 0x1e3a150c67f076a)) (q (w 0x135415084111602 0x6543008ab70ad6 0xecc1a68a12854f 0x4cc27982a70ace) (w 0x7e445e84ef108e 0x1ce464e8cd1188e 0xafe07d81af01ee 0xa8451b8bf10825))))))))) (q (q (q (q (q (q (q (q (w 0x211c15382bf0cfe 0x334407b87390266 0x22f427980fb035e 0x32740fc84ef188e) (w 0x3ee4a58bec81ef 0x3ea0d7c1370d49 0x1cf419b40fb89da 0x280c41941f9861a)) (q (w 0x189417c42a181ee 0x34c0b28b0d16ba 0x1642069c3450686 0xa8215fcb5d02ae) (w 0xaa431642a185a6 0x3ac186873d1712 0xa8437b803f0946 0x265406984ed101a))) (q (q (w 0xafc0048c47193a 0x30c66880f70686 0x34a01fc973055a 0xab401f883704ee) (w 0x3dc4178cd1193a 0x211c3cf403f8012 0xafc54a403f807e 0xfc45e80f701a7)) (q (w 0x3ae6688c9d188e 0x22f4668897b1529 0x34c64e8c47007e 0xfc45e80f719a2) (w 0x334213bcc9d188e 0xc340bf42a1952a 0x3ac150858f03f6 0x311c01f88bd000e)))) (q (q (q (w 0x17ca075cc9d19a2 0x241a48b0d128e 0x22f426883c70c56 0x334464e8c47007e) (w 0xdc41d883ee82ff 0x284440642a18116 0x17ec54a83ad0b06 0x5fc09982a11962)) (q (w 0x22f407b883319a2 0x9dc64e8c47007e 0x3dc66880d301d6 0x3274623803f117a) (w 0x1a9201fc6350026 0x4d40d740d38c7e 0x9e467d8aca81d7 0x1a9406981fb069a))) (q (q (w 0xc3417d8a130436 0x3274668803f01d6 0x188c3a5880c81a7 0x7d426883ab09da) (w 0xbec069800d00b6 0x3dc31a830d1426 0x3274668803f01d6 0x284c24382fa81a7)) (q (w 0x3ac069803d061a 0x334464e8641007e 0x93455e403f81ee 0x11e453b80cb0266) (w 0x24b44a785cb1546 0x334464e863519aa 0x34e64c803f0c2e 0x2cc2075c30d19a1))))) (q (q (q (q (w 0x133a07bc2fb057e 0x2d0a0bfc2fb13ae 0xb8450d84690586 0xcdc34e85f31416) (w 0xbd435781fb16d2 0x4d40998129026e 0x2acc1078c6702fe 0x32c20bfc917152a)) (q (w 0x25ec15086cf1346 0xafc11e82510d5e 0x2f8c09a8137105a 0xa9417d831d11d2) (w 0x160c0bf818f053e 0x18f431a8a95122e 0x211c0758c47193a 0x5fe668803f0c2e))) (q (q (w 0xb2c069838d0919 0x94c2e28a811062 0x3ac15f88e915e2 0x11fc247888907e2) (w 0x1abc27988bd0a82 0x311c4238135026e 0x135c668813314ee 0x32740bf84ed1012)) (q (w 0x34e31a803f0c2e 0x8ac128834707ed 0xc7406981f904a6 0x222426480eb15c2) (w 0x4cc53b84d7188e 0x5fc276880919a2 0x18d401f8617193a 0x291c1fc8cb081a7)))) (q (q (q (w 0x33b45f182610d9e 0xfc40698b0d0532 0x132453b86af1112 0x18d409a8133026e) (w 0x202426b884719a2 0x185c64e817f09da 0x334a0d7c18f007e 0xa9c01e85fb0736)) (q (w 0x2f8c07b823d191a 0xbec4ba81dd04f2 0x3ac32081af1426 0x13cc66888470f36) (w 0x5fc2778c47117a 0xfe01f8617193a 0xafc63380ab1539 0x3450083b51712))) (q (q (w 0x22f427982fb050e 0x2acc64e817f09de 0x3ac01f8c47108e 0x83c39e40f799a2) (w 0x3dc17a80d311ae 0x3344423803f1566 0x1514633403f81d6 0x3ae249887c81a7)) (q (w 0x23ea07bc31b1a01 0x187c367417f9a52 0x10b44ef41af8d82 0x1c1430f871683eb) (w 0x93665687f483f3 0x7a13bc0a917a1 0x1aec01e42a193ce 0xaa6279868e854f)))))) (q (q (q (q (q (w 0x2a3a161c32b0735 0xe4c07843078c9e 0xc465bf801e81e3 0x4a1a3cbc1003d) (w 0x6242c2436b8c9a 0xe6e31084c28723 0x28d20a0c7730281 0x2334563425784ae)) (q (w 0xec65dc801e875b 0x88a1f5cc31003d 0xcbc11343f7865e 0xcb619682b487fb) (w 0x1f3a197c32f1085 0x1c0bf4413831e 0x106e0978baa82ff 0x10e21bac24f06e9))) (q (q (w 0x188428e442b867a 0x10e618a8cfa886f 0x355a22bcc6d0d99 0x1ec6ad44898b3a) (w 0x12f645e8d18892f 0xf225fc14d1315 0x192c43d425784ae 0x13ae4458ce28993)) (q (w 0x10da20dc0810835 0x63c21c4437829a 0x13ce1258d648873 0x69a288c5f70185) (w 0xadc2a685690a12 0x1a4c345843f014e 0x1a1c1a088c90d42 0xe0423f84e508b2)))) (q (q (q (w 0x253c2f18180887f 0x148e2fa88248a3b 0x17822a5c5f5007d 0xd5c2ba40df81be) (w 0x16160458c788ad3 0x16ee539894f19dd 0x1fe2291c523007d 0xd5c291861d0bea)) (q (w 0x11ec1a88ae31966 0xfc0978cef0932 0x211c099869f01a2 0x148e46c813314e6) (w 0x11e421680e70301 0x18d4677849905a6 0x1a7c0688473007e 0x51a073ca73108e))) (q (q (w 0x4cc4f282ff062a 0x11cc423852301ce 0xc3418e40e782b6 0x205430f87ac828f) (w 0x1f1c30f87a2862b 0x39c0808cf08a47 0xb4c6b845cb908e 0x11cc01f8ce70302)) (q (w 0x10b424a884719e2 0x172e07385cb092b 0x39c2e5815b09e9 0x172c0b08a2a8b97) (w 0x12545af40e781ce 0x39c674884719e2 0x245c5e984c6892b 0x16ea263c30d05f6))))) (q (q (q (q (w 0x133631a8cb5099a 0x164429583430965 0x4840b88bbd1152 0x75c266858515da) (w 0x2f8c16588830392 0x83c069831d0496 0x233457080e7152a 0x17ac2f685e3061a)) (q (w 0xfc23984c70bb2 0xfa424c8bfe8243 0x13b42938cef14e6 0x11cc10b8aed02e2) (w 0x5c42768cc0899b 0x23722ddc1490122 0x9322e5c6ad10fa 0x172c09a8cef10fa))) (q (q (w 0x16ec03b816f1826 0x220c0e48239099a 0x86c1258be30596 0x39c423831d14fa) (w 0x178c5708057119a 0x52401f84c70bda 0xc3417d812113b2 0x1e8462f8bae80ef)) (q (w 0x5b402c80eb0e76 0x7c417182cb007a 0x17d403b818911ae 0x2b8426385e30bda) (w 0x39c423803f0c82 0x714000843e80ef 0x138c1ff81bb0c22 0x2d7c23d847f0a42)))) (q (q (q (w 0x58c0d781f90c1a 0x1724320863502d6 0x12dc2918315007e 0x624980d910ce) (w 0x1dc67384930929 0x6042f180008243 0x48427a80db085a 0x33c4239803f0926)) (q (w 0x339c0738ce9108e 0x18d428e400180ee 0x13d41698473007e 0x339c0008a2b02da) (w 0x2744423807719e2 0x4515816d1166 0x1dc6788ce901b2 0x60738473108e))) (q (q (w 0x145a03bc5690fc1 0x65c19640db826e 0x1cd430e872c81cf 0x18c42c6831c8243) (w 0x7164a688d68377 0xfc42380010a21 0x13b45fb84ce8003 0x24dc63f870f06ae)) (q (w 0x18ba0fcc10d029a 0x93619084f70346 0x13b41ab81f508ed 0x1eac3d387b103eb) (w 0x13b4253431587a2 0x4440fc43ff901a 0x1cca0fcc63510b6 0x2c6c0f481f90ba2))))))) (q (q (q (q (q (q (w 0xcc40b08333176e 0x22d466c85fd0042 0x174440341f98636 0x68c216862f03f2) (w 0xc541e8824d13be 0x8400985fd0552 0x936037822683f3 0x201445e833314b1)) (q (w 0xc560fc84ed0c52 0x10fe406816107fd 0xaa401083d1062a 0x841e8843e862b) (w 0x23ac4bc86c8887f 0x23a411e82611636 0x13b444782d915fa 0xc5427f843f03f2))) (q (q (w 0xaa466c863b0c6e 0x20920fcc0210026 0x7e440487ed03ea 0x841e882a90bfa) (w 0x1c2c08a872a83eb 0x1744602411583d2 0x10b42fe81f5125a 0x4c32683ff02da)) (q (w 0xf4415489df02c2 0x1e9a0fac4ed0042 0x2a8c3784115822a 0x1fb20fcc5550e66) (w 0x7d430181f9022a 0xcc41998bb71636 0x1194317852b0636 0x4c31a8bad0346)))) (q (q (q (w 0x22d40b48cd90bfa 0xaa427689df085a 0x5840b6802107a2 0x3ee22080fa822b) (w 0x3ec0d189170229 0xf4427688b513be 0x11da08ac2a90042 0xd5c40485d10c0a)) (q (w 0x193440687e5100e 0x7d627f888e8347 0x8421685f90345 0x27d20d1c5fd0026) (w 0x223c3d5839111fa 0x2024010831b061a 0x7e446a863083f3 0x203442e8809171a))) (q (q (w 0xf443fa85f919b2 0x4c31b86350042 0x17fc0d141f98bfa 0x841e882a913be) (w 0x68e00985f911ea 0x4c47a864d03f1 0x2f8c0fe41a38346 0x2ddc16d8c0d199e)) (q (w 0x17f41298ba71476 0x20ac2838c0283f3 0x208c0fc87870bfa 0xc5636a8021101e) (w 0x66c33286750489 0xbb4113828f060a 0x44403883f705d6 0x57c0b3873b0e3a))))) (q (q (q (q (w 0x1ee447e83150126 0x16a441087690042 0x20ac31d86370c6a 0x7e43c380130bfa) (w 0xc3402e419b9046 0x174192837880bb 0x7e40cd830d09fe 0x242a0cdc0891046)) (q (w 0x1bc11e863705ca 0x8451d82610d92 0x193440281f9007a 0x224009863b0336) (w 0x91419287aa848b 0x4c326880503f2 0x7d2122c0890336 0x4c326830d00ba))) (q (q (w 0x176122819b0112 0x19341228059111d 0x11d20fac19b0026 0x230a122c7f5171a) (w 0xe5420e81db032e 0x13bc45e856f0b8e 0xc84314870f048a 0x7d416d84ff04ba)) (q (w 0xf402e87ab1012 0x18ec326880503f2 0x68c26b80890026 0x17601083d10336) (w 0x190c528408989da 0x26a20cdc3571626 0x162c6aa80fb0bf2 0x245c45a802107a2)))) (q (q (q (w 0x81c09a8089152a 0x14d44ef41a380ba 0xdbc069867315c2 0x174009802107a2) (w 0x68c0448a95122e 0x32d42ff8ab481a7 0xf442f8893b0bda 0x7d654a89170042)) (q (w 0x7d406982db01d9 0xc3410381350346 0x114a069c08900ba 0x53425a84290bfe) (w 0xf4404480d302d2 0x17e402e816f0042 0xf6c2d680be81db 0x68e01e80711256))) (q (q (w 0x2ec16484f3032e 0x146401083d1016a 0x534009863b0c6e 0xe7c00482db02de) (w 0x17404480ed1206 0x65c0d481a283eb 0x133c05880b70592 0x3b4481839f03ea)) (q (w 0x18dc28c802105b6 0x17404480130c76 0x68e4a480be81db 0x3c09183c713bd) (w 0x133c2fe83cf1842 0x2404880ed116a 0x841e8800d029a 0x174044890302de)))))) (q (q (q (q (q (w 0x111453d81648353 0x841e881a9089e 0x5960448903001a 0x44318858f0769) (w 0x240c0b282d90662 0x22d401083d1001a 0x1ee2076c0ed0112 0x2d8c325871d0222)) (q (w 0x192c3684165829a 0x2a8c1dd41a98daa 0x192c21686f5106a 0x17f448d83571806) (w 0x3b425a81a914d2 0x18dc28c80210346 0x5b40a680890026 0x1740b780d302d2))) (q (q (w 0x277c2fc868e81a7 0x3ec0cd87f281db 0xaa437c86d51056 0x5b445a8013022a) (w 0x5bc06985fd01da 0x841e8805d0112 0xb5423b40d38bf2 0x10b45f6872b091e)) (q (w 0x454076809b0892 0x34c39d88f90bfa 0x4c04488b502c2 0x22602e802107a2) (w 0x17fc395849901ad 0x1cec01085f90e72 0x17f4044872d0e66 0x1740b0816d0db2)))) (q (q (q (w 0x138426f868681a7 0x33c2fe8b7a81af 0x17e43f886f70932 0x1ffa067c02107a2) (w 0x2240b680cf0bf2 0x20b2067c05d01a6 0x33a05fc0bf1586 0x31744ff40cf8bfe)) (q (w 0x1f8a076c8c7024e 0x45628683dd0d46 0x1fb43798c5d0ff5 0x2de458e82eb03d2) (w 0x49e2e4852b091e 0xfc409386290b85 0x5b40448021022a 0x18d4069805d02d2))) (q (q (w 0xc0412e85fd0c6e 0x13fc1868391007a 0x49e2ff863b019e 0x102c0aa8b6d0ff5) (w 0x55631d803d0c6a 0x32c5bc87530279 0x28a429582c9091e 0x65c1f8815509ae)) (q (w 0xf41928225022a 0xc6c51d88e9047a 0x49c2ff80ed05b2 0x841e88cd90bfa) (w 0x5a40b0816d0112 0x18dc069805d02de 0x33e06785c90c76 0x192c06780bf1125))))) (q (q (q (q (w 0x17404485190042 0x338444540bf8c6e 0x5bc36a8021106a 0x22405f880100ba) (w 0xfd406b40cf81a6 0x44c1d4850f1a9e 0x33c2d486511062 0x208438e86d51002)) (q (w 0x8431b80bf0f9a 0x5bc0b480890a32 0xd82044c0d300ba 0x22400940bf8636) (w 0x28ec6288b768113 0x4c0d48253126a 0x1c403686bd0d96 0x5bc069808900d2))) (q (q (w 0x31ba009c05d0042 0x1c62010c30d119a 0x1ee202ec71d0c96 0x1d5a044c7b50c96) (w 0x1d6a067c013122e 0x5ac02240d39452 0x90c19740d78216 0x49e066832c81db)) (q (w 0x4f6004800d0121 0x5563188691066d 0x66e3fa88850fa5 0xf6c40083a91061) (w 0x66c17888ab0c9a 0x10741c484268337 0x7d62e085c50b16 0x25620fcca150de9)))) (q (q (q (w 0x1d5a103c1891106 0x33ac31742458026 0xaa61278856851f 0xb263fb861d102d) (w 0x135216cc5f71939 0x147a16dc4d1168a 0x36439943158b3e 0x186c3cf43258f32)) (q (w 0x20f425543618f12 0x4c061437988d6 0x2d7c51383248723 0x11dc16a847908ee) (w 0xe5603182f0864b 0xa2a1ddc03f05e1 0x191c39140b38166 0x295c2c843c78e76))) (q (q (w 0x1ed42c987b2879f 0x3262fb80c887eb 0x1ea40898be90e09 0x9746b643ff963a) (w 0x286453c83be884f 0xefc4f685d48853 0x11263258836887f 0xe72229ccc50f21)) (q (w 0x23e4178447580da 0x129e0b08626892b 0x5cc0f0823f173d 0x197433686530cce) (w 0x117414880c50cb6 0x29c08389d5056a 0x2854551835706b2 0x1c44383806d14a2)))))))) (q (q (q (q (q (w 0x5bc35b88b70dfa 0x12640b086fb019a 0x12ae009870305a6 0x3140d3868b0cb5) (w 0x42422e82910076 0x126455180a7020e 0x69e50b87028077 0x184c32f85cf0bd1)) (q (w 0x1174148854d018a 0x2a8c0538107056a 0x1bec06688b7034e 0x1c0c169849902c2) (w 0x6401d41a78026 0xb4c24c80cd142a 0x5bc35b81a70033 0x4c38181610df6))) (q (q (w 0x33424c847b0956 0x4c38181610df6 0x69e1ae85508077 0xa4601f827b0001) (w 0x144a1aec6ff0f25 0xe1400244ab87f2 0x28e05185c4800b 0x2c3a1c2c4931a7d)) (q (w 0x124c23b44cd8926 0x1b44035873689e7 0x20ac04f880689ff 0x34ec406409f8fd6) (w 0x1be4265873a8a0f 0x14363f988371002 0x1482013c027134d 0x2cfc39a45118812)))) (q (q (q (w 0x145e32688308a27 0x746003808503a1 0x21da28ec4930991 0x26ca05cc30d0172) (w 0x106e61a841b03ee 0x1d3a29acd13100d 0x2e3c58d454d87e2 0x1bac439880e8aab)) (q (w 0x313457b456f8f26 0x49e16981268b1f 0x306060845d020d 0x1eda22ec12b0d49) (w 0x1e122d6c07b11b2 0x4c3cf84870656 0x1ec3db85a905de 0x1ec3db8a130b5a))) (q (q (w 0x1ffc26e83068b5b 0x4cc406871b0da6 0x189c253815902be 0x1ec3db80130f3e) (w 0xc4441743078b5a 0x203408681330ffe 0x1c6c03d87b7094e 0x4c3cf80a902b2)) (q (w 0x2364188c3071066 0xfaa2d6c07b0f6e 0x1fc460d882901a2 0x6545b2801506ea) (w 0x323417781f111d2 0x20340ad86f70b5a 0xf4403d87b7094e 0x2a4009879f003e))))) (q (q (q (q (w 0x1edc50983071066 0x1e7a183c31100f6 0x1e1419583118026 0xfae1788307860e) (w 0x1e142d6c59f105d 0x172e01f83ea8b77 0x5844068d390b76 0x17460ee832e8b77)) (q (w 0x17a61838d390775 0xb4c41b46038b4a 0x5b437b8605942a 0x18143cf4613901a) (w 0xc1c15946058026 0x185e009879f019a 0xc1c310c5ad05e1 0x1e7c30987851a72))) (q (q (w 0x4c2dd873904ca 0x336418e45bb807e 0x172a31fc30d0c27 0x190641987850b32) (w 0x5bc39c80ed0da5 0x203457081dd02c2 0x16642dd86411a72 0xfaa076c7851066)) (q (w 0x5844064641993a 0x191e0b7880c8c87 0x16b63c285ad0c81 0x1886183803f0c41) (w 0x3b62dd863f01d9 0x8fc0bb8cfd105d 0x6640ef822300c2 0x9b4133832d033e)))) (q (q (q (w 0x1c6c30b806b019a 0xb4c369873917d2 0x1bdc0b7816102d2 0x20743e5876502da) (w 0x1edc009879f060e 0x203441b86370ffe 0x77e07687851a72 0x16b22ddc4491065)) (q (w 0x180c3c241df83be 0x180e69888428b5b 0xe8c24c80c11545 0x5dc030804b106e) (w 0x67c10e82af12e6 0x33408887650342 0x8fc120826704da 0x207418385a50c06))) (q (w 0x49c41b40618f96 0x4c3cf860500c2 0x1b4c3f387390e36 0x1bdc0b7816102d2) (w 0xf442d6880d02da 0x18607687b70f0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458299),(2,136128400686889749762659555718424179056646),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,183),(10,118209916428351),(12,20106642457451568556877350998296961041),(14,255036806323886042834280759303),(15,639039),(16,102816418201768),(19,114363102060679),(20,8486322025807343861928),(27,132506520920271),(29,8301737461237460205593),(30,11677450286),(31,1982587),(32,4888635183947949998675866315522182),(39,586846450401634976841080094856),(44,15033802848),(46,131951865372700),(48,133052584837199),(49,10603716638),(50,130302598029450),(51,71637156810886830148354200),(57,12214870070),(59,62264107392649688668102687),(60,851247403742150698),(61,516155),(62,8264825944947636494359),(68,131953878638650),(75,134156526256305),(76,4243188036150737166358),(77,1094495670428672206),(79,8486511197879259676752),(81,596749969571891085759901786159),(84,16174530623),(85,1085492866602901675),(86,914333540841504926),(87,1085491220020134095),(89,1089973376620322967),(92,8043730778475023548572),(95,16309256373),(96,1115157053111969410239316500434870212713693201),(97,14362787926),(100,1062967723788042420),(103,134155183833151),(105,1026941673333424296),(107,534850550051423518200377278598),(109,986391134678147211),(110,8928940288138948984946),(111,73450582456313818746601626),(112,8596759265627313987609),(113,1089972826193207410),(114,100067303481398),(115,752131927787692054),(116,72846267160999738832773328),(117,544999333096513592),(118,133053457743986),(120,128107736064201),(121,1089991520709894349),(123,16309420213),(125,72846193360509346443321548),(126,8892267494516890919078),(128,436896998114123801),(138,69521278372088113676279822),(143,7932942221043364503687),(144,119857371635742),(145,15839494325),(146,833265998702641309),(158,927828394523099279),(160,132505983983792),(161,3947959048583220944913),(162,851243555451494426),(163,102816284000428),(170,66497856883309027164799056),(171,1089973926376087722),(178,8855274910681839951899),(185,10847144907794660253702),(187,2028404386284037923462673126735878),(188,213862125977699),(189,91819019944070),(190,94018043199622),(191,7674777888649368551563),(192,1099011914104193202),(193,14905419600110310195234),(194,92918531571846),(195,99515601338502),(202,1982691),(205,554663031657627418446212349966),(209,8855085744651869233231),(211,18278994567687247880379334151325188168),(212,131951060066320),(215,102264246067216),(217,1035945575932190859),(220,819750800968704134),(221,8892321538812669214894),(222,72846267160999738832773327),(223,1035927981128999046),(226,842273197823205528),(229,8560316194626163228808),(231,68915671633582329186009230),(232,8486434621845811880075),(233,486447589735653418),(239,133055538118770),(243,70375925309487),(245,2170465435547780508135207559380998),(247,247605539200129040543652315146),(249,576527829425578046),(250,596757225045815161483655962800),(252,72541157491510106468532255),(253,95669055742090),(254,102266125508746),(255,3210012722792375926809),(256,990912328639078547),(259,846779546028286105),(266,132506587627693),(267,963870386419859479),(278,1085481871889260710),(280,596757225156504630374375481510),(282,119309226336310),(290,12483543103),(294,33248374904214966652682257),(299,100067235799086),(303,1085494517682217105),(313,11289920815357093109778),(314,8560329705973458714759),(315,100066162245695),(319,8080516174183870578843),(321,837769598330101906),(322,1089973376620331187),(323,1089971177462849682),(324,8929210537653239644331),(325,1089973376620322962),(327,134155183915128),(328,12550840443),(331,2596448045215144054438988616368194),(336,100066161991743),(339,123707273363502),(340,8892357563211104788655),(341,1090003063836926124),(348,1085469777127137446),(349,133605696577665),(350,67707889196802111028518938),(351,8929305125891811532982),(352,684626312023171088),(353,463901001410535466),(354,544983388365709337),(355,8265136727411349717136),(356,15369715835),(360,123154967044112),(362,8486430102296889712670),(363,297135834677144667480610062360),(364,14631493755),(365,8929210537655118545042),(366,123709756686538),(371,549472143847866410),(372,549472143847866394),(373,549472143847800858),(374,549471593488007194),(376,70376932360254),(379,8892272009660182266008),(387,16241279039),(388,12550791341),(389,129757473366204),(391,68915745429563624255717533),(392,16241279030),(393,67706708771832171680366650),(394,576527829693849647),(395,102815747006621),(396,113811667804191),(398,846779546229653676),(401,16107815023),(402,69520835506141545387188306),(403,62871780364736984255660168),(404,70376932360270),(406,252231818252902422),(407,4058499894839557218321),(416,14794739153262386675778),(419,53332220043281),(421,594280135266494881679354937486),(422,97318457401482),(426,986391685037899935),(430,67706561224883587581935666),(431,13282155690358707970088),(432,1089973376619864118),(437,12281913441),(438,67077592154179),(439,1080962878159519873),(442,72846304045474638944657577),(444,8892375604000712237256),(450,114907086069847),(455,7416487435122425118868),(456,1753174),(458,711639118056898590),(460,16376094829),(461,409872651033993247),(462,481935193277063182),(464,2028466291749516073564784185065478),(469,134156526256300),(470,129756399468732),(472,508966135749017617),(475,123709890846858),(477,133049497796670),(479,517946946456313882),(481,544988887132004369),(482,576527279267217495),(483,1013409982320156702),(484,684613670927802423),(486,4501523500931586908202),(487,1080994217798074540),(492,495439944778072134),(493,495439944778072078),(494,495439944778039310),(495,133606502006965),(498,129754922918058),(501,1089941486756053102),(506,131953878491194),(507,4058499894839557218318),(510,4058495388490882342926),(511,8043618172539943247899),(512,8265105214309727010905),(513,8855504605810728960144),(514,17780452909914999316148473416552562694),(515,986402128519151755),(517,65894058065310957129121823),(521,102816753819822),(525,564557181653276972079543050374),(526,1085492868750647441),(529,1085494517279621265),(531,132506654998697),(532,6493771860342193995798),(533,2332724718724998253256490438705158),(535,2028466291749516060052333485178886),(537,73146948904731627220058258),(539,3394610782213927034911),(540,1089973926577488045),(541,132506721845329),(542,132506722099345),(543,66495163239816956612108314),(548,133049564938353),(552,1085470876437438617),(553,8043618185727237677083),(555,569500175954307449571674284074),(557,2373289537630070148210128476233734),(558,73146911885126194607210610),(560,16616688739867688015055100915583639574),(568,70375254491216),(570,3948013103325701726225),(571,48384350765126),(572,48384350765078),(573,48384350666774),(574,47834259308566),(575,70375254491224),(576,68917073739274662092333259),(577,537330963343554408828233695367),(578,129757473366203),(579,73148867370619991951270059),(580,68010046828697926813040654),(581,21157603908407698936414215),(586,8855148791199301091358),(587,6826056478838391005239),(589,842269349062525062),(590,1085492868750647503),(593,1026940026482163865),(595,15100010551),(596,1089973374606598168),(597,3800466176182080233489),(598,1085492869623087313),(599,1085463728604979342),(600,121510599245976),(602,66499000698567076326113426),(604,8929309619595565826229),(606,564566854351290597663310471182),(607,2564866120744384664353128734252758905469001742),(608,549489738181591066),(609,4501415426636164587551),(611,134156727574706),(612,544997684231733304),(613,4243161012903637934105),(614,66526963753040),(627,247616118703174372530829410332),(628,16175112400),(629,1080990362191609912),(632,1026942225773822109),(633,544988887064920134),(634,102264782938136),(639,8855148803294063091727),(640,123709756498029),(642,131956495884318),(643,8929233000670022991903),(644,62128917250127),(645,1090000867498361044),(646,73148055830958394311639128),(647,481935743771074586),(648,576522881220673553),(649,6862900390552511168526),(650,119860592762970),(651,8657911905),(653,53332488683600),(654,4464621029226963460152),(655,70376932360251),(656,70375254458448),(657,12483256387),(664,544999333096251417),(665,1884387),(666,8486511163792654278743),(667,1080963977804906559),(668,15906513073),(670,133606502006963),(671,70376865177688),(672,133055739748507),(677,1892475),(678,132498466873425),(681,8929264525865199591447),(682,102266796621887),(686,128106460790951),(691,1085485721589465289),(692,3800421137437027655711),(695,67706561197861989817761830),(696,128108541313192),(697,72544146206394546119860376),(698,391858252256043039),(700,549489738181656602),(706,932341891634372743),(707,851282596369686674),(708,72846340956976084891861126),(711,596757527350867870458148397224),(712,131957301805228),(723,122105640351707897185026094),(725,810742502202245148),(727,4722875450107925962823),(733,133057014145138),(741,133049497829486),(742,8080642294215360282803),(744,6309281895559110844433),(746,4280162589091381600311),(750,118209714634806),(755,963872585039945786),(756,133048558272609),(761,134706416484532),(771,132506990731433),(775,8929151943575593697342),(777,8929309602552263098542),(780,4243192539750297198647),(784,133049497829423),(787,10603716663),(796,123159127646304),(801,133051578204256),(803,133050638680160),(804,1085494517279613073),(809,14351864145614343323654),(810,8486466158039661658246),(811,1085495068646301872),(812,100067437764751),(815,3318037),(816,1085491219953025231),(817,8412701698093558784147),(819,14794739135668052885538),(820,517946396431925270),(821,990912328437547147),(823,3285287),(824,14905428604010761609222),(827,3186995),(829,56826413369817163788238870),(830,80273610948675),(832,1801510777502171232),(833,1089973375009251358),(835,14942313105852063088706),(836,8929061900173704495227),(842,508932599234945041),(843,16443408563),(844,1008927827197239452),(845,1035908187906162799),(846,1090003063836934316),(847,119858982248502),(850,1089951383434608754),(851,1080944184179867760),(852,1819521877275213875),(855,80273610948714),(856,414381198463688735),(857,396364600662482975),(877,684627416971264024),(883,1098981122006327384),(906,569508638951760762621363978282),(911,113261912383542),(926,133056746193081),(929,1089987120918323355),(930,414381199000559647),(931,391843957598208031),(936,788221204657979531),(938,123709756686490),(939,102266796490815),(941,1026919683100868776),(943,1040445326933418126),(944,1499199),(945,120958829928629),(947,131955220815950),(949,8892371100401353334960),(953,16175112368),(954,1090003063836975276),(957,1026919682631073959),(959,1089994267609227360),(960,950307905725915206),(967,574474002033364376239985836209),(1004,15436726383),(1012,72846193360509896199102668),(1025,14361845782),(1033,1035926881885814886),(1052,1080966173405634672),(1053,131956832059503),(1055,113813011112078),(1056,131956831797359),(1057,33247747651866065744683025),(1058,4058747620858488348719),(1060,1080987066072694873),(1061,8264979067335235330075),(1063,576514084523606047),(1064,1080987069696835665),(1066,6936818032266620067982),(1068,1094495120404332698),(1069,6789194519733701263386),(1070,1035951067315855456),(1071,1089990965181923390),(1072,8855419025868775497821),(1073,132506722107441),(1074,62128917250065),(1075,14631256187),(1076,131956831281259),(1077,1040449725315760270),(1078,837765749099683982),(1079,127558852591782),(1080,1080987070233444441),(1081,4464503913093844484121),(1082,1094477525801844870),(1086,544999333096521784),(1087,594277109557407122685283721238),(1088,1085497268139466959),(1089,102816753746073),(1091,6715330993791345016878),(1093,16107184234),(1094,123707272806463),(1095,1008905284121591904),(1097,131956026122330),(1098,62128917282895),(1099,125359426871496),(1100,120410416455834),(1104,599230686903766745614201389144),(1105,1008923976758140986),(1107,7969961829222340280455),(1108,1026944424327389391),(1109,123159127793742),(1110,1085481323139809415),(1111,67705712395414326200385558),(1114,1876188),(1116,7896026205551691227270),(1118,125359158419656),(1119,1008923976489705526),(1120,932341340804694166),(1122,932341891634380959),(1123,963869287847886934),(1124,14315123807345938333762),(1125,1080977170870689822),(1126,1876156),(1128,4501523517975896342554),(1131,102816686686381),(1132,12550815898),(1133,1008905284121591937),(1135,8080642281020750913695),(1137,788217356300238987),(1139,1026944424595816648),(1140,132503769120943),(1141,1008908582790373419),(1142,981884784928833599),(1143,4501523518525920698394),(1144,1085491220087185486),(1145,123155906568222),(1146,16107962497),(1147,123157517180982),(1148,131951999590430),(1149,62871780463815627174445190),(1151,576519582283063358),(1152,932356185352691847),(1153,120960977551507),(1155,131951999442974),(1156,113260301770782),(1158,123159933100122),(1159,132506722107565),(1160,4340945734234271602232791088152590),(1161,68915671633577930871070874),(1163,16376365243),(1164,1085494517078286505),(1165,131956831428710),(1166,576527829895143455),(1168,16376496315),(1169,554643081245540164553937305622),(1170,126458870636646),(1171,842269899086880907),(1172,932347939015483531),(1173,4058499894839288782862),(1176,16108011631),(1177,36876296268389995665547306),(1179,8486340030308973068315),(1183,16107552879),(1185,123156980162656),(1186,8892366591303026860230),(1187,102816485359770),(1189,1026944424662982860),(1190,101717040799896),(1191,4722911482202070384665),(1193,4501523500931586908186),(1195,986403780940742794),(1197,1008906383766847551),(1198,1026944424931434711),(1199,8486484158686758821927),(1200,842270998262898835),(1201,990912326558498963),(1203,96218677321870),(1204,103366642786347),(1205,6530642832140206948366),(1206,120410617782426),(1207,65977879126102),(1208,14429339750),(1209,7651246166),(1210,102816753819802),(1214,544997684567400496),(1216,1085491219147604166),(1217,576527827814703135),(1218,3948017612972643049501),(1219,927828394320977935),(1224,1008893734148317239),(1225,8053899350),(1226,8053997654),(1228,134155519795381),(1229,102815948423322),(1231,265742617940377622),(1234,132506722107567),(1239,837765749099577482),(1240,8486322008206566809616),(1242,806178421918326806),(1243,752135226389880854),(1244,544965794837291033),(1246,102266259308587),(1248,134155519877308),(1249,6715398548333900587023),(1251,3800308533151081553942),(1252,963870386016690230),(1253,102816485294234),(1254,252231819058208790),(1255,33249260347934903093248014),(1258,4464508405146586365969),(1259,1089987120515678387),(1260,14832722075),(1261,4501275802401184669725),(1263,990912328639299788),(1264,3800308533151081578543),(1265,436897548205604886),(1266,986391685037965471),(1269,517946396499173414),(1272,132506990739625),(1273,517963990832963654),(1275,4501523521823851372599),(1276,15839207605),(1277,134702725243050),(1278,1026941125658230984),(1280,986399381686542483),(1283,73450656103665879947215002),(1284,8412701699740074705035),(1285,134706416525492),(1286,247725470450499606),(1287,16107643061),(1289,12550750362),(1290,252231819058208793),(1291,4464391319254533922841),(1292,517946396499173398),(1294,65894058065285667556376590),(1295,436896997308817433),(1296,4058720588815631785998),(1297,129757473317052),(1298,67707483638682556216574095),(1300,14765433011),(1301,123157785567328),(1302,837766299459616807),(1304,990912328639144083),(1306,100067236364351),(1307,8929066404872709161106),(1308,544997684231815238),(1311,133054732320879),(1312,120409074024605),(1313,436899197137412125),(1317,510084796982914326715280252970),(1320,396364600662286361),(1321,8855473083357954695207),(1323,130307229155533),(1324,132506990485680),(1325,8486488679886492393677),(1326,289712427268365160154757873716),(1327,98967590600810),(1329,3948013091778883608607),(1330,544999334170386520),(1333,2312442310028077872559061452996626),(1334,986403780672577675),(1335,1099010263024582808),(1336,118209983070266),(1337,119856968982552),(1338,16376496221),(1342,1026919682631098536),(1343,129757137559709),(1344,96768768532615),(1346,4501442453732627988506),(1347,8892366596800853442760),(1348,981899081869263046),(1349,8486484144393913065499),(1350,8486430115490425069607),(1353,932356186829086859),(1354,15839494331),(1355,131953610055734),(1357,517964540790104090),(1361,544983389170819097),(1362,62871780211578860045393958),(1363,4243233079294842822703),(1365,4464621029226963197977),(1366,792729753094414482),(1367,8486322025257252274310),(1368,517972787932512298),(1369,8929070911221921120426),(1372,16376365229),(1376,65892287042753198345904178),(1380,134156593365165),(1386,9003047053546394927282),(1387,38690090862208706373115943),(1389,1067455378080784550),(1390,981871585487577118),(1392,12550815914),(1393,8043712770123626700938),(1394,576514084523597841),(1397,819708464468508697),(1403,8597218666330316988586),(1404,12684951675),(1405,103366643761299),(1409,16443400372),(1411,13825409135),(1412,1085481323207401670),(1413,819750799357239312),(1414,1103514961828012178),(1415,66526963761232),(1416,8929066404873044705419),(1417,38991658103708128400105489),(1418,98416425255046),(1419,8412701699742960402574),(1420,15435948079),(1421,12483674158),(1423,788210208669253766),(1424,532376785629993634439898587275),(1429,932341891634348167),(1430,896276805899272230),(1431,9003020034147788226716),(1434,132503702012077),(1435,4243246591743059877926),(1437,1008923428546789520),(1440,963870386017198219),(1443,8486511180284925698087),(1444,8966144560948097646746),(1446,1040445877024710791),(1447,36876480744838482845556778),(1448,571997215223593969414028517580),(1449,990912328974688403),(1450,70376127029307),(1452,396364601467985990),(1455,396364601467789343),(1456,7600896314770914394139),(1458,1089970077414260850),(1459,56522004942434021105074193),(1462,481917598943272974),(1464,4243237584543737667631),(1465,837768498281513018),(1466,981886985562701887),(1467,8412526042313250930856),(1469,73148498516750528387145750),(1470,73148277209932459902959638),(1472,846779546095444138),(1475,810742502202261534),(1480,815247750492995727),(1482,4243215040154167599151),(1483,8892141388229699272872),(1484,102816753819818),(1485,101716571013289),(1489,1089974475997683883),(1492,968370137823658119),(1495,391843957598109727),(1496,396364601467789337),(1498,508960090112909329),(1502,8892375604000980631728),(1505,12483256435),(1506,963853886832238615),(1507,8264979100320718872634),(1508,132506519584814),(1511,1008906382693105727),(1513,1990883),(1514,569518308771681508286483882031),(1515,1040445325188653191),(1516,6862981525173181931655),(1518,1013431425616298014),(1519,837766299459616934),(1520,102266997956777),(1521,12550865072),(1522,16174882989),(1524,711654509138894875),(1526,8892357587952868196564),(1527,4464630033127280664598),(1529,8486466158038588162219),(1530,510079054068609174386283765802),(1532,569508639837294579293726507175),(1536,914327493124669579),(1539,133056342933615),(1540,83568655515672),(1541,96768768655499),(1543,819738701038542902),(1544,517963990832963606),(1546,463901001544753174),(1547,87421510336535),(1548,986380138286637190),(1549,123159664853081),(1550,126456320352314),(1551,8929233021562488823895),(1552,12349464749),(1553,1085466478122352670),(1554,116004383023126),(1556,126454307086364),(1557,127004197142558),(1559,64685132227683028017020978),(1561,8375632554165831827623),(1564,932341341543014539),(1565,8855473062466562695215),(1567,576514084724998173),(1572,846776797316358296),(1578,96768768565387),(1579,810742502202146832),(1580,86867861291024),(1582,4464630029828476887065),(1583,1035927977906790439),(1586,1085495067438088337),(1589,36573806464468972835561497),(1592,13825335343),(1593,1103501220080320664),(1595,932341341542989959),(1596,792729753027199111),(1598,7637789812264853913735),(1601,69521130654046725679284274),(1602,1040445325121503367),(1605,120958897037493),(1606,132503299317935),(1607,120958897004720),(1608,1080983764786307162),(1609,8892375604000108175536),(1610,55011954648187895542071320),(1611,64684246675877798890323992),(1614,16242131067),(1615,8412728728488490205391),(1616,4243161012903638130719),(1620,896279553872953431),(1623,599219805427547978290001461420),(1626,130305953980587),(1627,69520835398016121264390166),(1628,8892366596800517873864),(1629,8855419025868774957083),(1630,20273059687673372149474858573051977754),(1631,86869069840414),(1632,981871590655615111),(1633,1103507265045233832),(1636,1094495670428688586),(1637,851247403742085146),(1638,1080962878159519856),(1643,1085495067505189033),(1644,16242319533),(1645,126454441304094),(1647,102816149766297),(1651,12483256440),(1652,102265185591326),(1653,12684951672),(1654,16376529077),(1655,14630740088),(1656,102266796204086),(1658,1080963428250927248),(1659,7600896314764337471503),(1660,100067236323391),(1663,1094506663464313004),(1665,12550750259),(1666,16174743725),(1668,7600770177693101834266),(1670,981886981401468955),(1671,837753100084912186),(1672,914291202865094670),(1675,131953878589552),(1677,510084495378747827149696221318),(1678,65892213102620431249391647),(1679,65892287042753198345904170),(1680,4665345431140046061065999055306766),(1681,580990743364321294),(1683,896276804355612686),(1686,114907555831896),(1687,8892375575407167807576),(1689,1089933788496732247),(1690,1089998111067873369),(1692,133049564938337),(1696,4243142982560129671199),(1698,8929070911222122463402),(1699,4243161012903638130713),(1701,133057082040525),(1702,8744743091962569744406),(1705,4243233072696968011855),(1708,806231754541260942),(1710,40213568903309280098977600626853298311),(1712,123152752238688),(1716,1085497266461343889),(1717,121504625598552),(1718,1085494517749383337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33645b2831b0971 0x195c414856d0ad6 0x8f440688330342 0x2db469c8695044e) (w 0x20bc310859f03d2 0x1ac009879f060e 0x1f7c07687b70f0a 0xfaa030c1df00c2)) (q (w 0x20bc2cf880d1a72 0x18439c8161007e 0x34e432340618f0a 0x1e1403086d30c42) (w 0x3b6699897280c3 0x1b4a093cd1109a9 0x14245728833095e 0x77e69c80610fbe))) (q (q (w 0x307c0ef8d2d004d 0x21c07a802d0fe2 0x37469c851900c2 0x77e129823881bb) (w 0x1a940958b1511b1 0x106c03040dd81ba 0x374097881f000e 0x40c2fd81d081bb)) (q (w 0x374003800d00c2 0x34e4183860f0026 0x2c544b040dd807e 0x28fc6038c850d4a) (w 0xfc69c806107d6 0x2c458a8946843b 0x8c2133c0dd0d4a 0x8c62b681ad049e)))) (q (q (q (w 0x1840f8826716c9 0x301c2c988330462 0x8744178195147e 0xfc17880dd00c2) (w 0x20ca06ecd39060e 0x164c01385610b7a 0x20bc0ca8a3f180e 0x184540802d005e)) (q (w 0xc1c06e82f1004f 0x3e2016c03f1a72 0xb4406801302da 0x7dc509812f001a) (w 0x2c446c402d80c2 0xb60168b150d4a 0x16ea013c5cb004e 0x9c0308a8104a6))) (q (q (w 0x8c44194027805a 0x20bc51f8b650b26 0xb603081f1032a 0xcc40308c2116c9) (w 0x3f42ad8c06805f 0x1482058c0610b8a 0x166c20a880d01da 0x3761f8882f147e)) (q (w 0x2c2076c5f10c5d 0xb94030825301ba 0x39c56d40dd8a3e 0x1bdc39c89f9019a) (w 0x2f84071816116ca 0x18412988e90596 0x4c3cf8d39101a 0x3741728ccb19b2))))) (q (q (q (q (w 0x6240e68bde81bb 0x334516832c81cf 0x37601f80dc81f3 0x7360f8801302ad) (w 0xb45eb82790d49 0x24a417e82fb180e 0xb4603421d80c2 0x136c1be8296805b)) (q (w 0xf1423d884f09b2 0x171441b85630926 0x15741f642678f96 0x94c419426d8472) (w 0x17a4030882f0b26 0x25c433180fe852f 0x1ffc05888990822 0x37408681171182))) (q (q (w 0x23140ee881f05ca 0x2302058c71b00c2 0x184013892708ba 0x9b613685c4804f) (w 0x9c3db81590161 0x166c5eb81b51066 0x8e44178c070b26 0xa5c2f48061011a)) (q (w 0x9e0ad85e9147e 0x13c42b584110b8d 0x83408e814b0ffe 0x7f406e820b041e) (w 0x2c60ee881f0f6e 0x31c058830f0439 0x8c40138739103e 0x65441785931066)))) (q (q (q (w 0x28fc6038bd70d4a 0x251a058c0610bd2 0x2f5c352802d04f2 0x1842f48a3f180e) (w 0x1edc08880dc818f 0x1ce4058871b018e 0x20bc2c98833004e 0x278a058c1dd0bd2)) (q (w 0x1fc41a885531a66 0x6d42fd83ef0f3e 0x2c4605808500b6 0x28fc013873900c2) (w 0x34b202dc5e9180e 0x287c3cf40b19a72 0x8e41f681b506a2 0x301c37b8a3f00c2))) (q (q (w 0x3843cf40c78bd2 0x29441a885fd0ac2 0x2c441b80c7045e 0x1ce469c8519183e) (w 0x301c37b8195004e 0x16c4b980610bd2 0x16e2f4882f0b36 0x8cc69a855b1a5d)) (q (w 0x301c2c9883300b6 0x17a469c8061105e 0x2c660385e880b7 0xf041be826714d5) (w 0x11fc23d845907e2 0x20cc69a8b5f0a42 0x1e7c06c882f0b26 0x2842fd87f10bfa)))))) (q (q (q (q (q (w 0x20743e58bd70d4a 0x315401387391a72 0x2c403085e900b6 0x141c1ea86b280b7) (w 0x17f469a89730f3e 0x152401387390a32 0x17a402d87df0162 0x15244b94027852e)) (q (w 0x286013864280b7 0xbe19b831b005d 0xbc058c2cb175d 0x1ce40308197035a) (w 0x4c3cf805b0142 0x19e43378172818f 0x1b4c139801b0072 0x5bc053847b0212))) (q (q (w 0x1bdc1468aa30932 0x38c5b282e5106e 0x20342a4821b03fa 0x2ebc6058233004e) (w 0x1e7c39c80d90566 0x28402d8013018e 0xe6030802f060e 0xbc01c816d1299)) (q (w 0xe6013880d0026 0x192c1a889191065 0xb424c82f108f6 0x5b40fe88370dee) (w 0x2034183818b0312 0x1ce406c803f004e 0x31c60582330f3e 0x28402d801300c2)))) (q (q (q (w 0xbc1658038805b 0x1124178402d805a 0x164c017c03f060e 0x20bc03082531066) (w 0xc6c1d6402d805a 0x14e4125824716ca 0x11d43ff403980c2 0x11a420a89df0fbe)) (q (w 0x295c15285f30b22 0x2f8c54a81cd122e 0x20341f8882f00c2 0x315409c405b804e) (w 0x1ffc1cf890309a2 0x184036839d07b6 0x10542dd40a18e72 0x172c02d80a10fbe))) (q (q (w 0x149c29487390da6 0x20340b4816102de 0xe41f8882f004e 0x11b448b80e68073) (w 0x207c0a08a870ae2 0x18412985c5005a 0x203440f88e70072 0x20ca01cc039004e)) (q (w 0x10ba017c039005e 0xd8c03487f1003a 0xe941f4883f06a2 0x13043ef839f075e) (w 0x3340898579130a 0x5840b787390da6 0x9c406881d0eca 0x761bd802d1052))))) (q (q (q (q (w 0xe2c3f88a8916f5 0x135c295848f094a 0xfc01684b7003a 0x3340b4871b105e) (w 0x5b437b81610e72 0x76013880d0686 0x13b429584a50c01 0xab4016801d0ffe)) (q (w 0x265200ec027101a 0x20a40b087391626 0x103c3ef83f1005a 0x20cc32584210da6) (w 0x172c017801d083e 0x247200ec027101a 0x301c00e4027807e 0xca200ec311005a))) (q (q (w 0x1bd432586f30b36 0x1be437786e5037a 0x1204664402d8de2 0x1bbc44b802d05b2) (w 0x142a016c6e5094a 0x28e444b85af0b06 0x159453285e5034e 0x123c23986ed0c96)) (q (w 0x1bbc4a583b9094a 0xbe00e86f90942 0x1bd201cc6ef1971 0x742978039005e) (w 0x1294378859b005a 0x1bcc37786e51296 0x17dc00e402d8bf6 0x11cc2538c08805f)))) (q (q (q (w 0xb42ce82f10073 0xfc37c86f50c96 0x1b5a016c6f30bee 0x17ec074405b82d2) (w 0x1bbc250802d095a 0x18625382f0805b 0x1bcc4c281610db1 0x13b437484d70dca)) (q (w 0xb45f684fd0dae 0xd8c4a240a18dde 0x2fb444b84ed0142 0x28601686ef095a) (w 0x160c36b8a7f0dc1 0x12242bd8113023a 0x3274379852f0752 0x16842fb801d0dd2))) (q (q (w 0x1ad436c806d0de2 0x2bc372852b084a 0x29e01680a109f2 0x1b405384410979) (w 0xfc41a286ef0db2 0x1bc405786e50b42 0x13e429584250d6a 0x17ec0b0802d0142)) (q (w 0x28625482f0805b 0x29bc2f18ad70ba5 0x1bcc01f852f166e 0x7400986df0c96) (w 0x1bc42b285950bee 0xb437a86f90bf6 0x16542fb80a0814f 0x29c01c85fb0de2))))))) (q (q (q (q (q (q (w 0x1be401686f50c96 0xf412a8c64805b 0xe62ce859f0dca 0x2322050c5f50039) (w 0x1be2063c4d909b6 0x192c37c40dd8c9a 0x38e12980e18dea 0x282c17180af06e9)) (q (w 0x18043b58917054a 0x65437c864b0dea 0x1bac01680e3066e 0xc3400986ef01ba) (w 0x8c42fd837481c7 0x65421c82e30d3a 0x4c01386de81d3 0x38c030402781c6))) (q (q (w 0x164c01f80130dbe 0x18612986f50de6 0x164c0308b670dd5 0x94437a86b50de6) (w 0x186071823d04a6 0x1b6c48081d30dc9 0x5c44f2812b0dd2 0xc9a071c5190de6)) (q (w 0x16dc2b58bd7008e 0x166c01c86e50de2 0x2a436c80270b3a 0x10e43ba86f302be) (w 0x245c0a480650316 0x7dc39e8975054a 0xc3403083371a8a 0x1dac30040278026)))) (q (q (q (w 0x9c07186eb005a 0xa9448b814913b2 0x160c37789750532 0x35140fb81dd0e7a) (w 0xcdc00984390eea 0x2d3a013c30d00c2 0x3a437880398b36 0xfc2c181dd004e)) (q (w 0xcdc39e8d450de6 0xc34009801d00c2 0x21c43a88d8804f 0x1f640cd404782a2) (w 0x5c40fa81291232 0x2ef41f8809d093a 0x17ac17181d70b8a 0x4c05484c7054a))) (q (q (w 0x40348337119a 0x1861868b8105ea 0x203c36a85111069 0x19647a8c1b129e) (w 0x19e2c8834300cd 0x13040d283a50809 0xbc204ec8931236 0x2084196809d0632)) (q (w 0x11f424c89c90ed2 0xd441bd809108f6 0x135c0e588971982 0x13ac0338a95090a) (w 0x1940b485f51262 0xbd400081f70596 0x17ac2f18b810ae6 0xeac15282e303aa))))) (q (q (q (q (w 0x233418480c300c2 0x85c086830d066e 0x24743d040658026 0x1fc47a8323129e) (w 0x4165806502de 0xeac2f18b8105ea 0xcdc18480c300c2 0xe52032c013061a)) (q (w 0x19404ec90711f2 0x1845c082f50002 0x192c48e4065861a 0x1be437986d90b26) (w 0x19400086f50dbe 0xc345c082f500c2 0xeaa030c5f70026 0x320a032c30d0bb6))) (q (q (w 0x19448c8a5106ae 0x99464a8a15181e 0xcdc16585f70186 0xaca032c013061a) (w 0x30bc032872300c6 0x99443a8b2b0056 0x8bc03088d9140e 0xc245c081f70596)) (q (w 0x85c1868337119a 0x131a015c5f70026 0x72417a80210bda 0x18618688cd1226) (w 0x18411c80470055 0xcdc1848b8103ee 0x1b43c6402b861a 0x220c01540478d7e)))) (q (q (q (w 0x18618683370612 0x92c1238cff0041 0x186186806104a6 0xeaa032c8650d7d) (w 0x2f3a071c253061a 0xbc400f8277112a 0x27cc3fa41138026 0xcc068835113c6)) (q (w 0x1a6402480e5163e 0x53c09580271836 0x524089815b0266 0x30c030801d09ae) (w 0xec440541138026 0x3444f1885f0d92 0x2c7c01980e506a2 0x4ac0138c1b0092))) (q (q (w 0x1840ad8133029e 0x39647a80130186 0x9dc3138065179d 0x554438406585e2) (w 0x16441a180e500ca 0x23d40898a950b06 0x94411e801310a2 0x8ac0fb8001066a)) (q (w 0xa7c17d89fb0452 0x38c1298323061a 0x2002032c24b0042 0x126441887e10a1e) (w 0x132c44940e58186 0xc8c00e885f11f2 0x23b4023839c8227 0x189c44680630542)))))) (q (q (q (q (q (w 0x135c0728113003e 0x19c0138a95090a 0x184032816102da 0x94c12880130186) (w 0xa7c17d810d0be2 0xc34125802101c6 0xc34466834a804f 0x8ac1148027008f)) (q (w 0x92c01080e313f6 0x1d7c11c402784a6 0x1940a88a2480cb 0xa9448b89d90292) (w 0x220c30080e912ea 0x18401383370026 0x1dac3b14065861a 0x195c0eb86010042))) (q (q (w 0x4c3ba88cd00ca 0xc340308027066e 0xc34466876a80cb 0x193428640e3922e) (w 0x23bc28a40e59836 0x44e01f801d10be 0x12e408980e50579 0x30c05481710846)) (q (w 0x6dc58f40e5803a 0x3940a8812b0472 0x245c26b814901c6 0x3a44ba82a5021a) (w 0x35143ba888303ee 0x18401383370026 0x4c3008065061a 0x7c40ab402780c2)))) (q (q (q (w 0x9e0098061004e 0x2e8a030c0dd0dd5 0xc340098157031e 0x4c1048c4880cb) (w 0x285c67740e3861a 0x396539869f0242 0x17d4529864b18bd 0xbc40d4806b044a)) (q (w 0x86411e80e5092a 0xf40b78a6f0c46 0xbe41328013146a 0x4ec0268027127e) (w 0x266c1868afb02d2 0x3122026c06501c6 0xc340098a950806 0x5bc02680e58312))) (q (q (w 0x5bc07284ed004e 0x253459a404d804e 0x584009816d009a 0x30c0758058809b) (w 0x39600982cb009a 0x23d413283c506b9 0x245c56484c709ae 0xc3406180e50bc6)) (q (w 0x56c009804d00ca 0x17d462f404d8596 0x1343d0873b175e 0xf403280c30596) (w 0x56c013801319f2 0x2f8c109853c809b 0xc3402688d701cb 0x39417c404d80ca))))) (q (q (q (q (w 0xc34032804d01c6 0x63c0c4804d05c6 0x2bac36f404d8026 0x14dc585832b176a) (w 0x33d45f1406592b6 0x4c5598d4501c7 0x25a44e640e5861a 0x26c443940eb87ee)) (q (w 0x44e03586b50daa 0x317c0d082d30de1 0x3ae089892b01d6 0x1c8c39d8c6b0e65) (w 0x68405841138db2 0x3ac11e8c3b066e 0xe62058c0130226 0x90c30685b10bc6))) (q (q (w 0x1e743cc85650c96 0x2c460787a10d7e 0x5841538a35042e 0x9c18680c31082) (w 0x176c48b40b18026 0x18040bf831d076e 0xd5c3c682f71302 0x1b7c3cc8a5106a2)) (q (w 0x13418680c3181e 0x58401381690162 0x77433d40b18026 0x3ae0d085a307fa) (w 0x3ac03582c10569 0x99418e41138342 0x20ac37882d3142a 0x13418680b10226)))) (q (q (q (w 0x85c0138a35054e 0x271a058c01302c2 0x2c43918733078e 0x5841538a35042e) (w 0x2c60b78013004e 0x44e2f6827b098d 0x1802090cb470add 0x35ac00989170bb6)) (q (w 0x2c409088f51836 0x4c0618027007a 0x9c026830d063a 0xd5420381fa8243) (w 0x1bd4068879c8253 0x256c28485368277 0x9c0098121003e 0x2c2a090c0b11836))) (q (q (w 0x2a44ad815f068e 0x374290414b8026 0x1ba20aac0b11836 0xfe43728129187e) (w 0x1ad436b80dd02aa 0x9c0588c1b009a 0x57c18681590196 0x1e420aac013042e)) (q (w 0xfe43c68129187e 0xc340ac8703009a 0x1afc29080270026 0x306c0aa80d111ee) (w 0x57c06580c30162 0x1e4a094c013042e 0x4c061812900fa 0x248c3c9407d8162)))))))) (q (q (q (q (q (q (q (w 0x52c01e880f168e 0x4c0588c1b0242 0x8203ec07d004e 0x10f419b81d70826) (w 0x2942094c30d04c2 0x135c28d40198032 0x17142ed83f1122e 0x97419b81d7063a)) (q (w 0x4c30081130042 0x4840268027061a 0x1f603e80b11836 0xc72058c28906a9) (w 0x135c1f8842701a6 0x219423f85210f3a 0x9c18688cd0d7e 0x30c607807d009a))) (q (q (w 0x48600987a10c9a 0x17d40a5c2ab0639 0x4a403e830d02ab 0x9c026878d0242) (w 0x174439141218026 0x5842cc824301ca 0x4c35f876d0f3a 0x260414480ac81cb)) (q (w 0x294426583510f22 0x58421387230042 0x13401380e5082a 0x7436f80c3181e) (w 0x4843c9807d0bea 0x1e4c0b780130f1a 0x2b92072c0130242 0x584090c79311ee)))) (q (q (q (w 0x39400980c3181e 0x2c3c16e87928253 0xe7c1e983a10f22 0xd641a987950e82) (w 0x7840c14157885a 0x1a1c087805f0096 0x84218842b051a 0x1e742fa8427003a)) (q (w 0xfcc1fd81690076 0x28841ed879307e2 0xd4c1ac89d502ae 0x85c3918a511546) (w 0x1d0403e804d0252 0x30c60787950f16 0x1bc2d286df0f42 0x39401380130eda))) (q (q (w 0x8201dc0130d7e 0xcdc1f88413084e 0x14243ce82610a42 0xec0b7879311ee) (w 0x4c0618c0f01ca 0x1f40268027061a 0x17e4da831c8077 0xc3412d83370596)) (q (w 0x34a072c013146a 0xc340a5410f9ad6 0x85c07280210226 0x4c013803b02be) (w 0x104c19b4129809a 0x394010812904c2 0x9c186815f042e 0x39601d8013009a))))) (q (q (q (q (w 0x4a639780990e59 0x6626580190d8d 0x640abc4cb1001 0x5ce60886e88033) (w 0x55a00cc9830031 0x22840b980190c9a 0x4fc5208c9d0252 0x30c51a8171007a)) (q (w 0x1f42a48013004e 0x7460d80e50076 0x21f42f186e68033 0x4a604c880105a6) (w 0x4a43268c111001 0x4a404c86e88253 0xec00980c316fa 0x2c4089801d1836))) (q (q (w 0x9c18681130032 0xd444374019809a 0x72402f895b13c6 0x9742b683370596) (w 0xc3406180190042 0xec009804d004e 0x109a00ccc1b00fa 0xc7202fc0dd1a5a)) (q (w 0x37402f88cd021e 0x306c00c80d10dd6 0x134013830d0186 0x6601d807d0026) (w 0x200201dc4ed16a1 0x11f421a86e90932 0x8c020405f88f6 0x21bc29388970396)))) (q (q (q (w 0x24842dc805f06a2 0x34c14f84b109da 0x30c0c5841317c6 0x58410b80e5119a) (w 0x1f42fa801d0026 0x9c026831d0032 0x17d418e8caf061a 0x134013830d0026)) (q (w 0x17d403e401980fa 0x6418680270296 0x285c36a4019809a 0x202c09d887e8047) (w 0x261c63882248083 0x44c66084b9115a 0x71c01082630372 0xf40b181970cb2))) (q (q (w 0x2f8c11e801319f2 0x134441815b02d6 0x17e00c8027061a 0x1f666082750971) (w 0x22e41c7837901ad 0xf942dc856100fa 0xc7417a8a29053a 0x97401081130c02)) (q (w 0x2f8c0b188cd0026 0x134441805f02b6 0x17e00c8027061a 0xc741d585db0295) (w 0x17c013830d009a 0x2dc2ed8b0c80bf 0x17c5e9819480fb 0x2c64d882b680bf)))))) (q (q (q (q (q (w 0x166406ec64f16cd 0x39635c87370e5e 0x1afc06c81550161 0xf418680130d2a) (w 0x23641328a1303ba 0x13fc49f83f68163 0x284c0ee803d0162 0x2c611e803d01ca)) (q (w 0x1a64081846b01ad 0xd3414480070a06 0x9e414e89210b16 0x2ac0698113053e) (w 0x284c46c80b104ba 0x5b40b5815b00be 0x33e40b1888317c6 0x2334013804d0032))) (q (q (w 0x6600980c3061a 0x6bc515849310c9 0xb42026cd1719ce 0x17e58d88eb065e) (w 0x97457c88cd021d 0x4026849304b2 0x17c1788ce71456 0x2ae11e80130aaa)) (q (w 0x28a414180b712c5 0x2c6433800109da 0x35e1698461142d 0x584072ca170e69) (w 0x2024009879b0c76 0x4c3cd826f0a2e 0x1cd406680d68207 0x4c3cd863b02c2)))) (q (q (q (w 0x145c40487c7102a 0x35c0b686f281af 0x202410d87b3137a 0x39437940d78a2e) (w 0x20c4132816d02c2 0x4c3cd863b15c2 0x77406b85171012 0x39610d88ea81af)) (q (w 0x67c138826903d5 0x18ec15a82b30332 0x1e7432587a0821f 0x1f450941138026) (w 0x23d40b68a6f15c2 0x7a404481dd0026 0x17d43d8412981ae 0xad408781a1003a))) (q (q (w 0x5b437089bd05a6 0x18ec3d687a301ca 0x43e06b81e90436 0x7740a5cd031429) (w 0xb1c0694155821e 0x2f8c340825d0a32 0x7744118ae11426 0x414049814d0b52)) (q (w 0x43c1658b3505a6 0x78c16686670252 0x554167817501ae 0x2084169814a8127) (w 0x24e08781dd0126 0x2492053c16d014d 0x3ac053814b8bf6 0x1ac049830d0032))))) (q (q (q (q (w 0x1b22049c10f0c76 0xb0436a816d0c9a 0xacc1658be304c2 0x24c31d8ae104ca) (w 0x24e09481dd021e 0x112075c01300e5 0x1234085838f004a 0x5242c581710946)) (q (w 0x34c3a183e5053a 0x97413085f70042 0x284c5708b3517c6 0x2492012c30d119a) (w 0xb2c6a285f513c2 0xc345708265004a 0x32c0a6863b014e 0x24c06c80c3019a))) (q (q (w 0x4c0ee812901d6 0x3940b686e0804b 0x3ac04980cd004a 0x3512012c0d703d2) (w 0xc3400980458bee 0x342439640938032 0x2f7426b84ed0ace 0x97461180d3015a)) (q (w 0x4340498b3517c6 0x1cc400c8ae11426 0x7a409481610e4a 0x24e01281dd01ae) (w 0x6842978b2d0919 0x17ec597892508d6 0x17dc14f801d0e86 0x97412c802101a6)))) (q (q (q (w 0x35c09480eb0c6e 0xd544668ae1062e 0x284c0a78019061a 0x9447980e503ba) (w 0x1145f140258126 0x4c1868019004a 0x9604980e503ba 0x2a9a022cc110039)) (q (w 0x145c40440938ac6 0x2b60ad8060814f 0x8f431d86370441 0x34c0d0814a81a7) (w 0x35e009802511ee 0x36406880ad11e5 0x35c061801311ee 0x2cc6ac40ad8026))) (q (q (w 0x4c03485f50516 0x18ec31b8c5f0446 0x18ec15b40b38026 0x17c05988f281af) (w 0x23dc06b821b0c6e 0x2ce01282650026 0x193402f88af11e5 0x18ec31b80190166)) (q (w 0x98411e82650436 0x17ec056801311ee 0x2b406b81a1124a 0x17e132801311ee) (w 0x261a056c23d1a45 0x88c059c06907da 0x98411e863b0c6e 0x239a06bc99902c2))))))) (q (q (q (q (q (q (w 0x85c399894b06d2 0x18ec15882b30342 0x4c0b0872302da 0x1c8c39d86d905a6) (w 0x5840b682650026 0x1ac01186b481cb 0x4c31d80ad1386 0x8e0b682610436)) (q (w 0x64c4cc80e501ad 0x8c61182650046 0x330a011c16104ca 0x162c31940d78a8e) (w 0x17c012802309f6 0x8e12e825901ae 0x210a016c0cd0059 0x6a202fc63b0c6e))) (q (q (w 0x18ec31b816f1086 0x8c11e802511f2 0x8e01188f502c2 0x170a06bc16505d9) (w 0x24c49240e5875a 0xa1421c8cae8127 0x182085c2990026 0x23dc31d815b03fe)) (q (w 0x43e00980c30596 0x30c087874711e5 0x4c47b810b0bee 0xcdc16582650436) (w 0x90c0fc410f8046 0x23e408981a900be 0x5840b682cb004a 0x17dc64b405f82de)))) (q (q (q (w 0x18dc50a8d208253 0x261c09480730c76 0x17d417181d70cae 0x5840b7810b00be) (w 0xb2c14c810f02da 0x9410d8013066e 0x89a011c02304ca 0x267a02fc63b0c6e)) (q (w 0x30c48d80d90342 0x58447c81130112 0xc3414285f70bea 0x8c14d82650026) (w 0x4442186ca8217 0x8f412e82611846 0x1c92087c63b0c6e 0xc04132863505ce))) (q (q (w 0x8c186802502c2 0x18d468e8a1c8253 0x10541f880250c6e 0x85c60a87148297) (w 0x18d42fb807302da 0x9940a58d6d0026 0x1d6c09487550602 0x2dc0b0810f0ee6)) (q (w 0x161c05d80250642 0x42c009830d050a 0x42e011829b063e 0x30c0b782c10e8d) (w 0x1ac2fb807302da 0xc3414281290216 0x8c14d82650026 0x1eac32687b88217))))) (q (q (q (q (w 0x18d418682e7021f 0x8c085830104ca 0x18dc4e74023804a 0xb0c039410b8c76) (w 0xe342c4823d08ae 0x5bc0b0803b06ce 0x9400986371512 0x13ec44b84f909da)) (q (w 0x8f43b58a8c8077 0x261c39483f707fa 0x4c31b816f02c2 0x13a447880250076) (w 0xfdc289403b91e2 0x252c639838b0166 0xccc2c5831d0c5e 0x5842df890f047a))) (q (q (w 0x10540b780af0cae 0x9410d863702da 0xfda039c8b50046 0x5844c3872910c6) (w 0x2442059c63702de 0xd442fd80c30932 0x160c2be852d0ac2 0x8f40cb8a8d0b82)) (q (w 0x1b94066832f07fa 0x1e3431b863502da 0x1f844c387290026 0x2cc21286c307e2) (w 0x9403987db02c2 0xe9c02540738076 0x4240608177012a 0x126455187a516c2)))) (q (q (q (w 0x1f543dd80c30032 0xb4c50a87090e92 0x1ca4009878d019a 0x9040cf8a8d0bf6) (w 0x261c19783fd047e 0x5a40b786e50d86 0x1f6c0b0872902da 0x4c31b87e10f1a)) (q (w 0x17ec0de404b804a 0x23ea04ac0af116a 0x18042b6800b0ab2 0x6043178ab90636) (w 0x2542598c7308ca 0x5bc0578161072e 0x1cc025816d082a 0x86c009803b116a))) (q (q (w 0xc6c076403b8046 0x16342c588db069e 0x84446d404b916a 0x1ce31885c30246) (w 0x2fc2e281950f1d 0x12c46d856b06ca 0x4c21380730b1a 0x2564e7892480e7)) (q (w 0x9431d863700e6 0xec455801311ee 0x30609188da8167 0x9431d86370129) (w 0x1ac04ac01311ee 0x3b601d88f305a2 0x1c32060c6070181 0x474088816309a2)))))) (q (q (q (q (q (w 0xf841b98043021a 0xb2c2b081db10b6 0x9bc5068747032e 0x30c00c80d9021e) (w 0x14e42db804b0bf6 0x740ca8cd90182 0x4c47b80250c6a 0x1ac05980ed0822)) (q (w 0xec45588f305a2 0x3412021c0ed0bea 0x4c0c78189024a 0x30602580c080d7) (w 0x10c18d8261191d 0xff4034804e81db 0x24940d0863702ce 0x3b446d825f03b2))) (q (q (w 0x10f46b484190b1a 0x94479804304c2 0xec455801311ee 0x2cc0348aa48087) (w 0x109c2b189250342 0x4c47b86370b8a 0x13e12e803b1156 0x18aa059c637166d)) (q (w 0x2d1c059801d0bd6 0x158c2b685b7124a 0x10b45d840b38026 0x3b60c080c31836) (w 0x43c5b8801d0bee 0x29c011830d0c4a 0xec030801311ee 0x2dc400e41258b06)))) (q (q (q (w 0xc74317810f0bd6 0x8c10d8925024a 0x17042c1815b0312 0x22d41a7864d0166) (w 0x10c0278411081a 0x97401d88ab014e 0x21bc0d88184824b 0x4a61a886631412)) (q (w 0x344608847b0fea 0x17ec00e80c31836 0x193405981250bea 0x18400988f7014e) (w 0x22d41a7804302b6 0x22ac0278411081a 0x4a440040b38076 0x15244c98c1108f6))) (q (q (w 0x1e603c8336824b 0x264c60d80d10249 0x15b42fa801d0bf6 0x22d400988f70a92) (w 0x1e2092c15b00c2 0x97431a826f092e 0x17dc2f580ec80f3 0x4c47b8079003a)) (q (w 0x51c087407980c2 0x2cc092892500f2 0x13c2068411069e 0x9410d818902b6) (w 0x22d401d88ab0046 0x17b400e40438086 0x160c2c68b7111b6 0x2494675828f0c62))))) (q (q (q (q (w 0x33ac0dd810f014e 0xec10d80230086 0x18c4208804a809f 0x22ac675804f00e6) (w 0x2492027c0430076 0x742088b7100e6 0x48c05f85830096 0x22ac053805911b6)) (q (w 0x13c32680430076 0x18460d8d46809f 0x1ce00980c311ee 0x1e618f831b11b5) (w 0x1e40dd804f021d 0xec011821b0086 0xb2c06983368087 0x17ec49281a1172a))) (q (q (w 0xec47b8079004a 0x1724300404f8026 0x34e009804f0167 0x15ac1b281b90ac1) (w 0x233424e834f169a 0x1cc48684ef01e6 0x17240ca804f01a6 0x10c455821b0026)) (q (w 0x13e01d815b00f2 0x1ce2f68c2515a9 0x306c15d80d111b6 0x8c2fa85f70186) (w 0x56c030801311ee 0x71418e40d38076 0x74027810f01db 0x86c009815b01a6)))) (q (q (q (w 0x13e01d80790046 0x4c47b826f1829 0x496531890c81a7 0x15ac1b2878f0b89) (w 0x4c27788bd093a 0x1e446681250253 0x49600988f704de 0x14ec1c083bd08b5)) (q (w 0x15f42c085d30bae 0x36406a8aa70aae 0x24940d0852f01a6 0x18dc31a826f024a) (w 0x34e455801311ee 0x6540698613021d 0x8c012821b0b92 0x23cc03c8043014e))) (q (q (w 0x62069c03b009e 0x5ac05540d58bee 0x30c46d82df066e 0x4c31b85f70576) (w 0x1ca055c0d500f2 0x236c06182171836 0xaec2fa85f70156 0x23cc00980230436)) (q (w 0x34c00e803b009e 0x75c2338c92809f 0x18a4311833715aa 0x1ce12e818d0026) (w 0x1274237846715a9 0x17dc2fa80730b86 0x1ce12e818d0026 0x23dc4f886070125))))))))) (q (q (q (q (q (q (q (q (w 0x351c48640938026 0x17ec09480c31836 0x43c5b88061124a 0x18a419b831d05c2) (w 0x23dc05380930b06 0x9740c681890026 0x13c0398195003a 0x8c01d88ab0086)) (q (w 0x72419b403b8436 0x13e5a789248087 0x1ce2e18a590759 0x18dc20e824d05a1) (w 0x4c47b81a10c76 0x4c05188f68127 0x306c3c040a384ba 0x2cec2f5816b0bc2))) (q (q (w 0x30c1ab80a30126 0x8c01280130bee 0x14cc0c6803b07a2 0x57c16840938a92) (w 0x28e038806f11e6 0x24e04985f51249 0x2ae31b86350afd 0xc0418683cd021d)) (q (w 0x34e00988f70c6a 0x349a021c04310dd 0x35b402183f10c6e 0x28c08589250ada) (w 0x974049801d01a6 0x4c47b803b004a 0xeb445e804a8087 0x17a025c079119a)))) (q (q (q (w 0x42c492886f032e 0x12c1c4801311ee 0x9405583a9121a 0xe4c02180a70076) (w 0x2ac1d4890d0096 0x10c053803b004a 0x15ac4b585c48097 0x12c012863b0c6e)) (q (w 0x18d44994093812a 0x336406040d38c6e 0x1724069890d117a 0x10c053803b004a) (w 0x12c04a84e90126 0x2b2025c0950142 0x1cc01d80a3004a 0x1e4051804b0b06))) (q (q (w 0xb8a021c03b0086 0x12e009833702da 0x5845c3409387be 0x96462b8843012b) (w 0xf7c049823d04c2 0x2dca049c63b0c6e 0x28e52f8c570286 0x85c1fb85f5196d)) (q (w 0x10b40b68161130e 0x17b42fb80c30302 0x8f413080d50146 0x163401180130c6e) (w 0xec1e880430126 0x10dc4af4093804a 0x32dc03883fd0816 0x1dac0b68161042e))))) (q (q (q (q (w 0x30c00c8181085a 0x270426b84fd0bee 0x4c31b85ed017e 0xec1e88023004a) (w 0x24c02588cd0086 0x12c02140938086 0x20c408186f28147 0x2b601d8be90a1e)) (q (w 0x160c0568bd50ff5 0x1ec467b810a815b 0x5b4056831d0f12 0x135c27684fd0ed6) (w 0x9410d8013191e 0x151401d83d10046 0x28c02181610b1a 0x2fd2051c093003a))) (q (q (w 0xf44012863b0c6e 0x98411e81610076 0x292a051c0430146 0x17cc4fc833702c2) (w 0x18ec31b8a230c5a 0x5bc01d83d1004a 0x24e04980a30086 0x2dcc31a89db0129)) (q (w 0xc8418f831b0b56 0x940498301061a 0x1bc62c40938086 0x282037c51900e2) (w 0xbac173893704de 0x28e53880958c6a 0x76c16980350211 0x15b43dc86e10bce)))) (q (q (q (w 0x28c10b8715012a 0x97400986350342 0x1bc02f80eb032e 0xc840b681610662) (w 0xec0128301061a 0x257a01ac0930086 0x11a44fe886f097e 0xf74317839f06a2)) (q (w 0xfc420f852707b6 0x4c31b85c5177a 0x17c0cb818d07a2 0xcdc0eb82cb004a) (w 0xd40b6825d00e2 0x17e01d80430126 0x2ac23489df15b9 0x2ef42c1858b0c5e))) (q (q (w 0xf442b686070ed6 0x9740b08735031a 0x17c391803b1a42 0x10c049803502c2) (w 0x9431d86370026 0x10c0b0803b00de 0x5844ed88f8806b 0xd447a80250c6a)) (q (w 0x10e0b087228077 0x17406a803b0111 0xee01a88f502d2 0xb2c47c82170659) (w 0x8f419b816102da 0xb0c08988f50026 0x246c0d0803b0602 0x44c01285f50bee)))))) (q (q (q (q (q (w 0x35a01dc01d006a 0x22413780250c6a 0x9601a81130076 0x6240a388f50a0a) (w 0x5a401a821b0046 0xdba01dc03511ea 0x9202fc31f0636 0x5a40b088f901da)) (q (w 0x23d401d805f02da 0xd4011821b0026 0x1514276862a8047 0x9ac17440258a8e) (w 0x17ec00c40358606 0x15e426b843e8077 0x444214406f886a 0x47431a806e80e3))) (q (q (w 0x1c3c326871c80df 0x23d412980728127 0x25631d8023007a 0x306c0c080d10089) (w 0x18400988f70186 0x22f4233890d0bf6 0x162c1298773069e 0x114447482a5191a)) (q (w 0x8c01e858d11b6 0x11604a88f50c76 0x23cc4a386b1021d 0x1a641d481590292) (w 0xf464680a7121a 0x135c47a863b0046 0x255c5a088e28147 0x2f6460c8479085a)))) (q (q (q (w 0x30c60d8adb01a2 0x13dc0b885fb13ca 0x171420888ab0146 0x23dc02286490ad6) (w 0x18464682530026 0x2542c688db08a2 0x23d431d8023007a 0x236c47482a50c5e)) (q (w 0x8c01e80950b1a 0x2b6a022c8f50c76 0x8c01e801317f2 0x2a0445340a38c76) (w 0xf41298013037e 0x72055c63b0046 0x77405180d5169e 0x18d402289250052))) (q (q (w 0x94c05380130c6e 0x160c31d8023007a 0x11647a80950b1a 0x77400e80e9009d) (w 0x2f841038b9b01aa 0x2542c180450316 0x18d447a88e9014e 0x8c01e80130c6e)) (q (w 0x4f46ae40458c76 0xafc20a89df0122 0x282c58183490a56 0x3540e78c0b0be6) (w 0x5a40b781610026 0x12c0e488cd152a 0xcdc0228917054a 0x13e31d8023007a))))) (q (q (q (q (w 0xf419b8be10095 0x13c022863b0046 0x346a025c3371916 0x2ac02b8cc101e2) (w 0x2e44ba8b990ae2 0xf40eb80270bf6 0x13e14c863b0046 0x13c07e855b0145)) (q (w 0x17142e181d716ee 0x5a40b781610ee6 0xcdc009816d129a 0x8c01e85270a4a) (w 0x11402584ed0c76 0x4c4a68bde809f 0xcdc165832d032e 0xf40b680e1019a))) (q (q (w 0x58447c863b0046 0x2460278113008a 0x9c50785910191 0x13e427d804f0122) (w 0xcdc0b6894d0096 0x18ec011803d0026 0x14042be404b808a 0x68c036839d1126)) (q (w 0x8ac11480470ece 0x222c4fd852f03ba 0x18d42fb801d012e 0x9440d485190c6e) (w 0x23e401385fb1236 0x91c125836f02c2 0xf40258253008a 0x224a023c63b0046)))) (q (q (q (w 0x11cc03780670616 0x23e450b85d312de 0x17c400e826f02c2 0x25c44580f70bc6) (w 0x5b407081130c6a 0x224123824b06de 0xf40258253008e 0x116022863b0046)) (q (w 0x112016c02d1789 0x51402240478666 0x23e42b487668097 0x4f411b404f9236) (w 0x1b631d8023007a 0x224c0338a750e89 0x39c2ec865711f2 0x113422381fd00da))) (q (q (w 0xc3418f800d089e 0x5b40b7842d008a 0x18ec011803d02c2 0x2f640bd4067808e) (w 0xf45f982331872 0xc3418f863b0046 0x182c3f0406d808a 0x18dc1968b5f022a)) (q (w 0x2d62037c0130186 0x1b6439482d50932 0x149c04d806f0e76 0x17145de806907e2) (w 0x8cc57b8237032e 0x30c027816d042e 0x10b402381610026 0x18ec011803d0bea))))))) (q (q (q (q (q (q (w 0x149c04d8d1e80df 0x39c0ee85c5177a 0x30c036804f00de 0xc8418080130c6a) (w 0x10b42fa8045061a 0x18ec011803d02c2 0x17dc033818d008e 0xf45cb805e809f)) (q (w 0xc6c18f863b0046 0x11c027805f808a 0x5dc1ad848a809f 0x1a419682d31042) (w 0x8dc0618803032e 0x7b40f285f70466 0x44417582e903ba 0x3840d488f9005a))) (q (q (w 0x18d402e888b1236 0x11419083010026 0x5840b785f50382 0x8c01e805f02da) (w 0x267a033c0470c76 0x2b6c2f0819704ca 0x17dc2e082170c4a 0x13c0b0806701ce)) (q (w 0xc3400985f50a66 0xf402f816d008a 0x13e023863b0046 0xddc30080cb0919) (w 0x65c5ec81ad133e 0x170420f852915b6 0x4c07386570b8a 0xc7c31d8023007a)))) (q (q (q (w 0x11c02f8045061a 0x19e027801d04de 0x17447c802d00e1 0xc840b0806700bb) (w 0x74023816d008a 0x11045604067809e 0x2ef456d81ad0c02 0x58402e80e70b82)) (q (w 0x13c00e826f00ce 0x18d402f818d02da 0x18ec011803d0026 0x11418683210602) (w 0x134c486404f808e 0x175c1cf84bb085a 0x14bc025810d0af6 0x29c31b863504de))) (q (q (w 0x6b449286290b06 0x23d407385c115b6 0x8c01e8047061a 0x13c02280790c76) (w 0xed404082368097 0x2d242688411196a 0x45c088890d11e6 0xf2c3148773021a)) (q (w 0x1704025801d0b8a 0x11c47a807901ce 0xc3431d8023007a 0x114190804f0126) (w 0x99461285e080bb 0x18460d80d1133e 0x30cc0cb862502b6 0x1e407385c115b6))))) (q (q (q (q (w 0xc7c023831b061a 0x742fb80c3008a 0xf402788f50096 0x17e009863b0046) (w 0x182c1ad882102ed 0x7b40f28b5f08fa 0x1784175836d085a 0x3644cf832d04ca)) (q (w 0x30c02e805f11e6 0x2494025801d0bee 0x2b6c0cb8c33035a 0x39c2e085830c4a) (w 0x18d447a80790382 0x8c01e80130c6e 0xc6c18f83010c76 0x29c0238045061a))) (q (q (w 0xad2023c0eb009e 0x2b6c3928197005a 0x1b842e0816105a6 0x43c3dc816d01ce) (w 0x1e245b9824b0112 0xc7c18d830d008e 0x8c01e8013008a 0xb617880238c76)) (q (w 0x11631380130f41 0x72023c0230a3d 0x9ec00e404b8bf2 0x1762f7801c809f) (w 0x17ca02fc5e10039 0x21d400e40618b92 0x1b62e4828680cf 0x1482037c5c908a9)))) (q (q (q (w 0x8c23f40718046 0x206011861080f3 0x1832044c0230c29 0x110c00e40918046) (w 0x256227801c8127 0x7204bc44d0039 0x8c2d9409b8bbe 0x29e01184708147)) (q (w 0x72055c5c90509 0x8c2da40ad8502 0x30642c801c8173 0x213a064c5c91415) (w 0x8c47f40cb8046 0x3562e48b1081a7 0x10ca06bc5c90a81 0x8c5aa40e18b92))) (q (q (w 0x3ae01181e681d3 0x14fa076c023187d 0x172455940f18046 0x40e2e484b881ef) (w 0x1dfa085c5c919b1 0x1724344410f8b92 0x4562e486828227 0x7208bc0230651)) (q (w 0x17246a54125940e 0x4f62e48d448253 0x7ca0a1c0230625 0x172424341458046) (w 0x52601183c4828f 0x3ca0a5c5c9057d 0x172451b40f38b92 0x5562e48c9c829f)))))) (q (q (q (q (q (w 0x7201fc5c9007d 0x172416d40df81be 0x2fe05f801c82af 0xc520b2c5c906c1) (w 0x172442f416f8046 0x8c04f41738046 0x5d62e489d6813f 0x8e2e480230775)) (q (w 0x720bbc5c90ee9 0x1724309401d8056 0xcdc00a802c8057 0x1c1b88ae282f7) (w 0x1f640db81de82ff 0x50424641818646 0x2f8c152891701ae 0x94c3b9801d16ee))) (q (q (w 0xc240d5815b1752 0x5ea018c0f50062 0x2ab4179813305b2 0x4cc0bf80090302) (w 0x29ba06bc0871752 0xccc11482f900fa 0x2ea42ff803101ae 0xd14037403182b6)) (q (w 0x24019848d0092 0x203c42e8a388067 0x29c024c8071016 0x28c430406f90a2) (w 0x135c31885830092 0x120c019835100de 0x92c42885fb005e 0x8e40ef82f3047a)))) (q (q (q (w 0x5fc0c080310476 0x5845d48133023e 0x21c07a815f02b6 0x2cec0308b2e8063) (w 0x5840eb88c10b8a 0x57c46f8a7d01de 0x2f8c10a897501c2 0x17ec0ac8a13061a)) (q (w 0x4c1298773005e 0x23640a3802e8067 0xce0198a13061a 0xc34009817d01ed) (w 0x4ac018812f030e 0x1eca018c02f0066 0x2002019c7a50b3a 0xf2024c7f50926))) (q (q (w 0x1fea030c6450b3e 0x24c4016406f9922 0x28e26b807880fb 0x28a053c93f0059) (w 0x1e5c4ae8793091e 0x1ec00c878881af 0x3be1fc807081c3 0x57c0b081210d7d)) (q (w 0x3d600f848f146a 0x2f8c11e897d0bb9 0x2a540648583054a 0x3d40188277019e) (w 0x1e243d080e101ae 0x2d3c2ee40cf80f6 0x27ec0ee879b0522 0x245c54a80c90b06))))) (q (q (q (q (w 0x11a064c0d7046a 0x32411a878902ca 0xb400c81648193 0x32606480cf046a) (w 0x202067c0190489 0x18e401640d78bc6 0x6445f288bc81c3 0x844050821481eb)) (q (w 0x42c2c680f50c62 0x3de2b1808881eb 0xb8c0b6869901c9 0x6240c786311a0a) (w 0xab418f82590b1a 0xa2035c06b01ea 0x62014c18903e2 0x189c3d880e58062))) (q (q (w 0x3d6009879900f6 0x2d3a085c6270059 0x27ac019411f83ba 0x1b041fc81428243) (w 0x164c016412b8f56 0x1eac1e186c0825f 0x4aa0a1c16102be 0xe440b0815f02b6)) (q (w 0x4ae00c807b003e 0x168449888810fad 0x64440985450a86 0x1e5a0a3c193031a) (w 0x354c40b4165894e 0x59402585ff118e 0x6440c68193003e 0x943fb88b509ae)))) (q (q (q (w 0x59406987f682cb 0x206a069c817004a 0x34c3eb8037025e 0x940aa8165102e) (w 0x94164802c806f 0x59401b80a1028e 0x24c42d18bc8804b 0x64c0c681911026)) (q (w 0xbc2008078806f 0x20140c8818d0326 0x52446340d3804a 0xb401b85fb1046) (w 0x6340c980d30226 0x135c01288050322 0x64c0c68021116a 0x64401040258322))) (q (q (w 0x1ec3d7818d0326 0x3ac01e4021804a 0xde6b08806804b 0xb2069ca2b0059) (w 0x28a414140eb9286 0x15460041138002 0x51e50c87a8825f 0x225a0b2c021069d)) (q (w 0x8445e417b8042 0x60601088a882ff 0x2a008c0210021 0x8458b400b8042) (w 0x61e010875a8307 0x12720c5c02113f9 0x845bb418d8042 0x4960108124831f)))))))) (q (q (q (q (w 0x1dea007c021001d 0x8407d41918042 0x64e01082a881f7 0x1fa20cac021193d) (w 0x94c07540218042 0x3ae3d5807b1456 0x9603d80251011 0x666009806b0f25)) (q (w 0x31544718b2101fd 0x8e40fe8bd9001a 0x26da07fc08d118a 0x31546058053182e) (w 0x25c061419b83fa 0x5444f58873017a 0x8dc0cb8b9102a6 0xa8c407819b0466))) (q (q (w 0x1bac0cc818f191a 0x1ec1658be102b6 0x1eac01280130f26 0x2314070409781d6) (w 0x3ac01280bd80f6 0xad2070ca2b0f56 0x14c60b81971322 0x3840fe8c551816)) (q (w 0x94009879300f6 0x2f2029c0eb0f56 0x25c19b80530416 0x1eac51580eb004a) (w 0x1eac03d80d2804b 0x94405859300a7 0x1e4a012c0e51012 0x34a04bc0130216)))) (q (q (w 0x2024403859b17c6 0x94c01287930c4e 0x6b456d40bd8026 0xc6c5f1888f0c0e) (w 0x94c47480bd00b2 0x114407c86ea80b3 0x943978be1111e 0x16419882cb04a6)) (q (w 0x2f6009879300d6 0x34e05e85fb004d 0x2e0401f8583023d 0xa4441801d00e6) (w 0x34c403859b017a 0x202412980590662 0x1d8026 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1458299),(2,136128400686889749762659555718424179056646),(5,98967590600839),(7,810744151738220686),(8,98967590600851),(9,183),(10,118209916428351),(12,1753275),(14,132506184966240),(15,639039),(16,8892344074404871397580),(17,7718420542),(18,123157047664736),(19,14362828975),(20,8486344547104082747565),(21,8892177423074233532531),(22,8188182590),(23,1761394),(24,118210050777247),(25,113262180819002),(26,4501523500381428228122),(27,126458870489184),(28,4501523527323087593514),(29,1892539),(30,11677450286),(31,1007731),(32,4868332967907173220560988210397271),(33,123707272380446),(34,10604183615),(35,8188182587),(36,1008926169338945623),(37,1499250),(38,8855446063961361834071),(39,102816485367922),(41,123157785460832),(45,123705258901528),(46,134704470073458),(47,1099002567986659442),(48,11677851755),(49,10603716638),(50,594278925418279503923350331439),(51,842271545871089778),(53,16174653495),(54,819754100241612915),(55,131956025974874),(56,6510280784),(57,132506990379184),(59,62264107392649688668102687),(60,6510313560),(61,516155),(62,131956831371326),(64,66528238829624),(68,66527433523256),(72,66528238960728),(73,120410819158130),(74,120410684416114),(75,1008893186137768032),(76,4243188036150737166358),(77,14161436786),(78,131951999533086),(79,1035951073959657552),(80,1892466),(81,14831853656),(83,131953073274942),(84,16174530623),(85,837769598330101875),(86,102816350888050),(87,1085491220020134095),(88,123707541864571),(89,126458199982195),(92,508967238012370992),(95,14765432946),(96,986406529451376754),(97,14362787926),(99,117269494288334069109948482),(100,119309226369078),(101,53332220182559),(103,14362591295),(106,6899902034917157068915),(107,134698295296056),(109,986391134678147211),(110,6899591250804914651153),(111,68312389427989571186147442),(113,8855279429678120943760),(114,12550791327),(115,1049440979571302569),(116,7382851643),(118,53332421574685),(119,53332220174353),(120,8121000024),(121,986405980031524979),(122,126455582081087),(123,128101225529400),(125,8892344073855115616460),(126,8892267494516890919078),(127,4198919357570044503968526326030488),(128,436896998114123801),(129,8892317041810178744435),(135,1008908579367706720),(137,990894184817901691),(138,837756400364838942),(139,8188182606),(144,62266542416923806252064806),(145,15839494325),(146,6936818041063652671602),(147,66196436950026726450782222),(148,132506252320883),(149,14362599487),(151,111612242813067),(157,8855256894083166822423),(158,6936818046562150465651),(160,132505983983792),(161,6862904934287064817722),(162,67077122154558),(163,65893319875756148904091670),(164,66526963794007),(165,8855504620655008465011),(167,6899902032168378056819),(170,14630740083),(171,8080637785666051260531),(178,14228750536),(183,67077390426159),(185,119854485848126),(186,950359589014364275),(187,1080967277078478963),(188,213862125977699),(189,15101305032),(190,94018043199622),(191,14832853192),(192,123709286916303),(193,986402131404865678),(194,92918531571846),(195,98968060395688),(197,120410617757896),(198,132505379938511),(200,98967590600871),(201,1085466478256726191),(202,1013430876934668495),(217,1035945575932190859),(223,1035927981128999046),(232,8486434621845811880075),(247,247605539200129040543652315146),(254,102266125508746),(256,990912328639078547),(267,963870386419859479),(278,1085481871889260710),(282,119309226336310),(299,100067235799086),(310,72845455409661261185933454),(313,11289920815357093109778),(315,100066162245695),(319,8080516174183870578843),(328,12550840443),(336,100066161991743),(348,1085469777127137446),(354,544983388365709337),(363,297135834677144667480610062360),(364,14631493755),(374,549471593488007194),(401,16107815023),(402,69520835506141545387188306),(416,14794739153262386675778),(431,13282155690358707970088),(437,12281913441),(450,114907086069847),(456,1753174),(461,409872651033993247),(479,517946946456313882),(484,684613670927802423),(487,1080994217798074540),(492,495439944778072134),(506,131953878491194),(511,8043618172539943247899),(531,132506654998697),(532,6493771860342193995798),(541,132506721845329),(552,1085470876437438617),(553,8043618185727237677083),(571,48384350765126),(572,48384350765078),(573,48384350666774),(574,47834259308566),(578,129757473366203),(589,842269349062525062),(597,3800466176182080233489),(602,66499000698567076326113426),(609,4501415426636164587551),(612,544997684231733304),(614,66526963753040),(627,247616118703174372530829410332),(633,544988887064920134),(634,102264782938136),(644,62128917250127),(650,119860592762970),(654,4464621029226963460152),(657,12483256387),(664,544999333096251417),(665,1884387),(666,8486511163792654278743),(667,1080963977804906559),(677,1892475),(678,132498466873425),(682,102266796621887),(692,3800421137437027655711),(698,391858252256043039),(700,549489738181656602),(706,932341891634372743),(711,596757527350867870458148397224),(712,131957301805228),(723,122105640351707897185026094),(742,8080642294215360282803),(746,4280162589091381600311),(780,4243192539750297198647),(787,10603716663),(809,14351864145614343323654),(810,8486466158039661658246),(811,1085495068646301872),(815,3318037),(816,1085491219953025231),(820,517946396431925270),(821,990912328437547147),(824,14905428604010761609222),(827,3186995),(830,80273610948675),(835,14942313105852063088706),(843,16443408563),(845,1035908187906162799),(851,1080944184179867760),(852,1819521877275213875),(855,80273610948714),(911,113261912383542),(931,391843957598208031),(936,788221204657979531),(938,123709756686490),(939,102266796490815),(944,1499199),(1004,15436726383),(1025,14361845782),(1052,1080966173405634672),(1053,131956832059503),(1055,113813011112078),(1058,4058747620858488348719),(1060,1080987066072694873),(1061,8264979067335235330075),(1064,1080987069696835665),(1066,6936818032266620067982),(1072,8855419025868775497821),(1074,62128917250065),(1075,14631256187),(1076,131956831281259),(1077,1040449725315760270),(1078,837765749099683982),(1080,1080987070233444441),(1081,4464503913093844484121),(1086,544999333096521784),(1089,102816753746073),(1091,6715330993791345016878),(1098,62128917282895),(1105,1008923976758140986),(1110,1085481323139809415),(1119,1008923976489705526),(1120,932341340804694166),(1122,932341891634380959),(1125,1080977170870689822),(1128,4501523517975896342554),(1132,12550815898),(1140,132503769120943),(1143,4501523518525920698394),(1153,120960977551507),(1156,113260301770782),(1168,16376496315),(1171,842269899086880907),(1176,16108011631),(1183,16107552879),(1185,123156980162656),(1193,4501523500931586908186),(1195,986403780940742794),(1197,1008906383766847551),(1203,96218677321870),(1206,120410617782426),(1225,8053899350),(1234,132506722107567),(1239,837765749099577482),(1244,544965794837291033),(1253,102816485294234),(1254,252231819058208790),(1263,990912328639299788),(1275,4501523521823851372599),(1280,986399381686542483),(1290,252231819058208793),(1291,4464391319254533922841),(1292,517946396499173398),(1300,14765433011),(1301,123157785567328),(1304,990912328639144083),(1306,100067236364351),(1308,544997684231815238),(1313,436899197137412125),(1325,8486488679886492393677),(1326,289712427268365160154757873716),(1327,98967590600810),(1334,986403780672577675),(1346,4501442453732627988506),(1348,981899081869263046),(1349,8486484144393913065499),(1353,932356186829086859),(1355,131953610055734),(1357,517964540790104090),(1365,4464621029226963197977),(1367,8486322025257252274310),(1368,517972787932512298),(1372,16376365229),(1397,819708464468508697),(1403,8597218666330316988586),(1411,13825409135),(1412,1085481323207401670),(1413,819750799357239312),(1415,66526963761232),(1418,98416425255046),(1420,15435948079),(1449,990912328974688403),(1455,396364601467789343),(1466,981886985562701887),(1472,846779546095444138),(1505,12483256435),(1507,8264979100320718872634),(1516,6862981525173181931655),(1519,837766299459616934),(1521,12550865072),(1527,4464630033127280664598),(1529,8486466158038588162219),(1544,517963990832963606),(1549,123159664853081),(1550,126456320352314),(1552,12349464749),(1556,126454307086364),(1557,127004197142558),(1578,96768768565387),(1582,4464630029828476887065),(1592,13825335343),(1595,932341341542989959),(1596,792729753027199111),(1598,7637789812264853913735),(1616,4243161012903638130719),(1620,896279553872953431),(1629,8855419025868774957083),(1630,20273059687673372149474858573051977754),(1631,86869069840414),(1638,1080962878159519856),(1643,1085495067505189033),(1645,126454441304094),(1647,102816149766297),(1651,12483256440),(1652,102265185591326),(1654,16376529077),(1656,102266796204086),(1660,100067236323391),(1670,981886981401468955),(1671,837753100084912186),(1675,131953878589552),(1696,4243142982560129671199),(1702,8744743091962569744406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539506 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x189c0138023005d 0x164c01280130f26 0x9e404801d1016 0x20244058593012d) (w 0x9400e80271456 0x41c0028108803b 0x168c65f40058782 0x200a012c063007a)) (q (w 0x1663de802781b2 0xce42ba85fb0f79 0x186c4fb4063867a 0x1f0204bc33d067e) (w 0x126424986e302ba 0x1f3419e833908ee 0x18c39385fb0f7a 0xcf419c84f280c7))) (q (q (w 0x57416286e2817b 0xce43e680bd0f82 0x2f40138726817b 0x21143b840278f7a) (w 0xf642a6857a817b 0xcfc19d83390aa2 0x26c4ab40d38b36 0x16439389270266)) (q (w 0xa443df8193005e 0x148c000803f0c3a 0x18c3e283d101a6 0x31e400540598f8e) (w 0x19c0c9806b0116 0x744000803f0522 0x18c02c87bb055a 0x93c146801081a7)))) (q (q (q (w 0x8cc0f7867d0492 0x65c0ce820518ee 0x16040ee85570af6 0xce417281d101a6) (w 0xc3e1833f0676 0x1f143e3859b055a 0x1643dd821b00c6 0xc29181168007)) (q (w 0x18c3e287c70b36 0x1f1c2cd80bd00b2 0xcfc19c80630f8a 0x1f1451c87cc8007) (w 0x1f2419f83390076 0x25c01740038006 0xe01380030f46 0xe00180130f15))) (q (q (w 0x9e26889030271 0x1b202cc49f00f1 0x2aac3da40639452 0x1e2437087b90f62) (w 0x297204bc07b0f56 0x2f600184db09b2 0x7a069c76104ed 0x56c68787b90286)) (q (w 0x1ec3d5807b0152 0x2a407280a902c2 0x1b7419586de81c3 0x3bc58540eb99f2) (w 0x7c0b0895b02be 0x3be054801301c2 0x127c575832b0f0d 0x2a40b0895b01de))))) (q (q (q (q (w 0x2a600980e101d6 0x1b4093806910a9 0x191418688d90b9a 0x57c42885550266) (w 0x584054801f07a2 0x57c0718013146a 0x4c51a8555002a 0x37435f40158152)) (q (w 0x19145f1823d04a2 0xc4009862701a6 0x7c40bb4069802a 0xc340548013027a) (w 0x1e4c1e7848481bb 0x32406e8c2100d2 0x2a400980310c4e 0x56c04b4015802a))) (q (q (w 0x1d5c05485fb02c2 0x225200ac0150026 0x5640b087ab178e 0x1ec3da875716ea) (w 0x540548013003e 0x21940328256802b 0x57c0b08b0b12b6 0x2a451a853719f2)) (q (w 0x2e2032c013003f 0x159406e8be3047a 0xa84069864501ea 0x19401880450026) (w 0x33a00ac5fb002a 0x33a00ac0150256 0x7c00a80e5005e 0x28404b401f8026)))) (q (q (q (w 0x5840ad80150152 0x56009801f0eae 0x54016401f828a 0x11600a81728063) (w 0x202a032c0150565 0x1a626b84ed0292 0x9bc39b8a171069 0x164203dc0150f6a)) (q (w 0x2144034812301e6 0x92c1238251199a 0x21c406c84290196 0x5b440585fb0fde) (w 0x1bd43da8737106a 0x4b409a810d00f6 0x20e401640978f3a 0x1f205cc0150153))) (q (q (w 0x401640c99072 0x2de4988015016e 0x17f404b40cf8142 0x32f43f74097816e) (w 0xf400985fb0f3a 0x4b439b810d012e 0x18f405b81350f6a 0x33a04bc0cf002a)) (q (w 0x5404b81350152 0x133c26b8148812f 0x20d43f78095012e 0x25c3aa802f1016) (w 0x51441340a9812a 0xb42fe883a816f 0x34e2fd883a819f 0x32605480150191)))))) (q (q (q (q (q (w 0x3242fe8ced0155 0x52c49040ab8152 0x25c055827d12da 0x21c2055c0a90176) (w 0x13145af848f032a 0x3263f7842d088a 0x3241f4818110e1 0x3642ba847906a2)) (q (w 0x230439b80130f3a 0x111405a842d012e 0x29a05ac44b0fde 0x5405a80bb0002) (w 0x2d64988030814f 0x1fbc26780691069 0x29c01f80b50bf6 0x1a5a034c0a9012e))) (q (q (w 0x2ac00c8b5308de 0x25e186809705f6 0x1f72053c0a90172 0x25c41c8069016e) (w 0x2ae2fe80150152 0x1e740b6807b0de9 0x1ee05480970156 0x36403883d508f5)) (q (w 0x1fbc39b87dd10e2 0x1a4053807b1016 0x1ec067879c80f7 0x2a404b883900d2) (w 0x34c053407b802a 0x1fba03dc06900f6 0x29c41d813b0bf6 0xb4c50c406980d2)))) (q (q (q (w 0x1ed405486f500d2 0x2ac41a879d012e 0x1e2034c07b02b6 0x202c430880b1092) (w 0x56c034816102b2 0x15dc2a785a680f7 0x643da409787ae 0x23c10d80970c32)) (q (w 0x1a1c3ee841707de 0xd441bf83d70a56 0x137c270839f091e 0x2344608847d09ae) (w 0x24239843511de 0x1c643fe8819001a 0x5a465d8155005a 0x5403d873700d2))) (q (q (w 0x5b437a402d8006 0x1a40aa807c811f 0x1fbc2fd801500d3 0x17ec034402d805a) (w 0x1cdc01680d90fde 0x2f2016c01500f6 0x22403c82930706 0x1a606580650102)) (q (w 0xac203ec0150569 0x5415b4081802a 0x29e00184e6812f 0x1a1a054c0030681) (w 0xc32940ab8006 0xf600a803c816f 0x31a05cc01510e5 0x5401140bd8006))))) (q (q (q (q (w 0xe0018004802b 0xffa002c26500c9 0x2f645ef4023829a 0xae186802a80cb) (w 0xc2063c0610061 0x55a064c03d1632 0x12c2ff83b3001a 0x17fc2fe81b2819f)) (q (w 0x6240df40cf819e 0x1c02b8aae81a7 0x33c04283b310d6 0x15e04283b30306) (w 0x2a4c2af87510305 0x1c04280570caa 0x36433440078766 0x2161d9818280af))) (q (q (w 0x5206ec4ed0cd5 0x3042fd80e19632 0x306003803d0766 0x55c05080070191) (w 0x3261d980c1001a 0x1342ba83511611 0x3246788ce902fe 0x374042808300ea)) (q (w 0x134406780c10186 0x1361d984d5085a 0x13602680c10031 0x6ca03acbc30061) (w 0x13409b8075005e 0x1d6003803d1632 0x1d2041cce9008d 0x5bc39a40858142)))) (q (q (q (w 0x1c94003803d022a 0x30602681370262 0x1c9406080250105 0x1340988137000e) (w 0x1e240308046804b 0x62c21685750f36 0xfbc1a8883f000e 0x1d443580c3004a)) (q (w 0x2f0c06780510766 0x1e0268137010a 0x1c41f880f70b89 0xe42023c2d3004b) (w 0x173c542404d8bf6 0x1aa4139811b09b6 0x197c33b80b70152 0x118c062865b0cba))) (q (q (w 0x41c1c38017014a 0x22403e82930212 0x127c0668a150a62 0x1d606c8bee80a3) (w 0x20e0fe80d3135d 0x26e2042c8cb0061 0x65c04040a584de 0x77419b82330596)) (q (w 0x9bc1df82ed0602 0x2a630d80308103 0x1a9a05bc7d90061 0x70c16b402d805a) (w 0x31612a803c8183 0x326370816f0de5 0x202067c8651059 0x56c39a87b30222))))))) (q (q (q (q (q (q (w 0x58c38b8253007e 0x17ec4988b19007a 0x337c009879b002a 0x24c401e825300d6) (w 0x4c3cd85fb1632 0x2fc52f40d3802a 0x376009879b00d6 0x20c2069c0d3005d)) (q (w 0x1c5c07680e38926 0x1fec06987ed02c6 0x3b600c886681d7 0x1642077c1630e2d) (w 0x308447484931a9a 0x70c318803d05ae 0xc0414a8203043e 0xb2c1df82ed012e))) (q (q (w 0x20543ae80310e8e 0x34c3f680d9020a 0x9bc01f815b0e6a 0x3ac009879b0f66) (w 0x3cc08880ee81e7 0x3be3d9815b0e6a 0x25c0a483050181 0x4446a083bf006a)) (q (w 0x3bc26b84f70e2e 0x36408288150eba 0x56c39a80d30fda 0x1ecc137803f01d6) (w 0x34c00c80130f36 0x3060db8c7c806b 0x2c641f8842701b9 0x1cd401880cb127e)))) (q (q (q (w 0xf426b803502b6 0x124c16580d681bb 0x297c4188c211572 0x1fb426b8035017e) (w 0x335c06740d781a6 0x2abc41883e30926 0x2fcc01380e700ca 0x209425587db000e)) (q (w 0x92c0b586cf0142 0x3ac01a80d70312 0x1fb400c816309ae 0x56c39a801301a6) (w 0x41008112804f 0x3ac23c80dd085a 0x1fb406c801909ae 0x1cd4009879b01a6))) (q (q (w 0x1fb4071802702b6 0x1fb4071807901a6 0x127c418402781a6 0x55a01ac0270de6) (w 0x94c0508c55025e 0x142400f882d104a 0x1c3ed800d006a 0x160028000801b)) (q (w 0x34441882d3001a 0x1e6c01386f30fda 0x158c4d2400d8026 0x1c4044882d07e2) (w 0x342fd88251556 0x4c3cd883105a6 0x3601a80270de6 0x94441688650d9d))))) (q (q (q (q (w 0x94416401f84a6 0x7c41284c9004b 0x1e6c01386f305a6 0x17ec01a88310026) (w 0x1ecc0528734819f 0x34e2678a31025a 0x1e6c01381010de5 0x21c39a40d78026)) (q (w 0x643d9886d014a 0x133c06986af036e 0x1fb400680d7085a 0x1bcc41880a1019e) (w 0x28c009879b004e 0x163c5f9400d806a 0x92043caf701ce 0x34412801f0a3a))) (q (q (w 0xb4c01a80cf0fda 0x1e6c01386f31062 0xb64076400d8026 0x1e6c0238830803f) (w 0x20b401386f30026 0x1b3c204882d04a6 0x1c426e871702ce 0xd400687fb00f2)) (q (w 0x9601f802e801b 0x14450a826f00d1 0x1d740ac8735019a 0x4c3cd82d3102a) (w 0x9c3798831093e 0xf0405340358e2e 0x1e422f8383008f 0xb4c06585310112)))) (q (q (q (w 0x5c0014069893e 0x42403e8b0f00f2 0x1a2001c49f05a6 0x1cd401a8831102a) (w 0x9c37980130f36 0xc200bc71702b2 0xd605586a106be 0xc401e85fb1631)) (q (w 0x1e6c06887ed001a 0x9401386f30026 0x4c3cd80d10fda 0x12012c0270de6) (w 0xe0c038400585a6 0x297c0e08089006a 0x3401e85e31572 0x94002849f05a6))) (q (q (w 0x1e6c01386f31062 0x139427188150026 0x21f400b84d7017e 0x1bcc418849f05a6) (w 0x1e4009879b004e 0x9c3798831093e 0x1bcc02c8830806b 0xac49f4059804e)) (q (w 0x645a9803100c6 0x13743fd8a190f66 0x1401a805909ae 0x20c41698017004a) (w 0x1e6c01386f3001a 0xf5c2ba400d8026 0x20043f084350986 0x31743c8401782aa)))))) (q (q (q (q (q (w 0x51c3c840258e46 0x4c01240278132 0xae04c87a8804b 0x212c3fa40358f56) (w 0xd606c803480b3 0x21c424985931061 0x208405e857880c7 0x124c2488435023a)) (q (w 0xc2034c3910092 0x166c418407d806e 0x166c3cd40899056 0xa612480288133) (w 0xf200bc0170f71 0x3c441040a3846e 0xfc465483e8814f 0x10d41cd8071073e))) (q (q (w 0x2fe26b8a9a817b 0x1a2065c5fb1145 0x10d465085d702f2 0x9bc40781550722) (w 0x1d402640698f42 0x1d1c30485d4819f 0x17ec1c880d39942 0x5243d540d784de)) (q (w 0x164c41a40dd8f72 0x135c06e40e39062 0x53423c842d096a 0x3ae058803081cf) (w 0x1e62076c03f016d 0x43c01840998132 0x3c6498801481df 0xf2079cc1d0061)))) (q (q (q (w 0x3451540f5803a 0x3e600a80a081ef 0x133422c837d008d 0x4fc5af847b01ba) (w 0x14641c880d9096e 0x2023c7b90f5a 0x39c21684d70402 0x146406c8b5f01ba)) (q (w 0x187c0064047808e 0x3f2029c0530062 0x1c41f885c50ab6 0x1e6c54b806104a6) (w 0x146400988bf01f2 0x94c1c2826c81bb 0x4c3cd8a9700c2 0xf04055867081cf))) (q (q (w 0x1e4218837d0036 0x11e4053847b00e2 0x6c15c80628037 0xe44006859f00c2) (w 0x15c0e181970a32 0x3e42a487470596 0x374137839101b2 0x8d43308a9680c7)) (q (w 0x250a053c0130f26 0xf24418401d803a 0xb420a822c8157 0x2ac03085930182) (w 0x15c0cb800702da 0xe44053826f0e8e 0x28407c8063003a 0x25c2e78090805b))))) (q (q (q (q (w 0x3f42e281970ac6 0x36423c84cd07e2 0x4c3c480638926 0x1ecc03083f504a6) (w 0x2e4370409181f2 0x105407e816d032e 0x18412980910f56 0x1e2407c87b307ea)) (q (w 0x1ee405083910026 0x2c1a016c5fb005a 0x31c401e825300c6 0x18e19180130e3e) (w 0x1d1c169816d00b5 0x10a40888063003a 0x9bc06c803d04a6 0xc8c019871f18e2))) (q (q (w 0xb407c8013160e 0x15c0e1801a805b 0x6e13780d9139a 0x202a016c02d0721) (w 0xb202bc7d30b2e 0x1c0a016c0a10bf6 0x3044521821702c6 0x4c45f8791086a)) (q (w 0x20d202dc519029a 0x1a2031c7fd00ea 0x166400d80490926 0xe4402d80630b26) (w 0x15242fd85190026 0xe42024c02d01f2 0x4c3c48519006a 0xb402480cb0bf6)))) (q (q (q (w 0x12605080358a32 0x1e2445f80bd0f21 0x16e1c885190026 0x58c37482d3004d) (w 0x3434011811d0926 0x36400982530852 0x9c030800c804f 0x3e4016804900b6)) (q (w 0x32c01540498722 0xe4402d80d90092 0x2842fd8519005a 0x1f8406787d08057) (w 0x4c01e85a50f1a 0x126015802d01f2 0x16e07c80130e3d 0x132031c31b08a1))) (q (q (w 0xb4015805b004e 0x3e40198049006a 0x23a013c0a10056 0x1e743da8835014a) (w 0x166401380131016 0xe42015c0f9007a 0x114c2fd80af017e 0x4c11a87930f22)) (q (w 0x26e40b680c8806b 0x250c3d9883104de 0xd4030803d0c7a 0x9c01680f90056) (w 0x5b436f402b8142 0x17ec1c88025006b 0x9600987a10f26 0x1bc1fa80d701c5)))))))) (q (q (q (q (q (q (w 0xb40a68027004a 0x3174370404981f2 0x1eac2fd839102da 0x16202dc7b90f52) (w 0x364214802302d2 0xb40138025009a 0xac0248253029a 0x284013802d00b6)) (q (w 0x9bc06980168047 0x1e4c3fa804d002f 0x9c01680f90026 0x317401a40258046) (w 0x1e843c8804d0026 0x96012802d0026 0xb407c80170a29 0xcc02680250046))) (q (q (w 0x5e050802301f2 0x3aa011c61f01ed 0x3440440258026 0x8c00b80b4801b) (w 0x20440018992804f 0x46406680170eb2 0x44461481630de2 0x14d400d4003802e)) (q (w 0x166c61481630006 0x86c00681110062 0x9c1298081002e 0xc04c80308007) (w 0x27a001c0170026 0x1f6401780870876 0x5c00980310b36 0xc0138253001a)))) (q (q (q (w 0x106403f826c8007 0x3400180c68037 0xc00b807c8007 0x5c07980038046) (w 0x228c02387aa8047 0xfc00f802f0722 0x4c00187890046 0xc05880b48007)) (q (w 0x2bda011c0170026 0x3f432b826d045e 0x105400b801304a6 0x9400140278006) (w 0xa012c7d90007 0x5c013803d1632 0xe00b80250046 0x5e00181150109))) (q (q (w 0x1c2011c05701dd 0x1ed436084091a1e 0x960af815b0152 0x9e01f80030139) (w 0xe42015c0c10d4d 0x1c42485fb0082 0x21a42c9807b0056 0x340098015127e)) (q (w 0xc2013c02702b6 0x9c00b401d803a 0x1c2012c025002f 0x9441d85fb1836) (w 0x5c0af885102b6 0x5e0138023004e 0x1b843dc8aab0f61 0xc67480b48047))))) (q (q (q (q (w 0x24c40298022804b 0xc2011c02502b6 0x28449880231a2e 0x28ac00e4017802e) (w 0x336c0184017802e 0x8e0018ce9003b 0x254a012c2531189 0x23a400383011516)) (q (w 0x3fc03280250106 0x18460e8253011a 0x4c01f80150b36 0x8c0ac815b001a) (w 0x12003c01700d6 0x1b843dc803101a2 0x2fcc012806100a6 0x1ac003802f0722))) (q (q (w 0x8c0ad8017001a 0x3441c84007816e 0x339c27a8005005e 0x8c0ad8007007e) (w 0x17ec05c8390800b 0x1841298bdf032e 0x340b186d90062 0x1ac001873b000a)) (q (w 0x18c0b84007802e 0x2f7c00d81ad0322 0xc4030890904a6 0x340018013000e) (w 0x1e00b806b000a 0x23a416580ff0241 0x65c0d681910636 0xc4030825317be)))) (q (q (q (w 0x4c003815b0142 0x5c0358005001a 0x72002c0050a96 0x1400980b10006) (w 0x2862003c00502c2 0xb4c3928013042e 0x17ec001873b0db2 0x1c0028c2b02da)) (q (w 0x22c01e40078006 0x760d5803c802f 0xf2011c2330079 0x94c01e4025849e) (w 0xae0fb803c804f 0xf2016c9670079 0x2e0401e403381aa 0x10613f803c806b))) (q (q (w 0xf2023c1250079 0x3c01e404995ee 0x13606d803c801f 0xf2029c5850079) (w 0x9b401e40578326 0x16e24d803c80b3 0xf2014c0290079 0x335c01e406181ca)) (q (w 0x6e00d803c80c7 0xf600280130f35 0x14032c0e90f11 0x1e82034c03d0026) (w 0x17ec44380c301ce 0xf4403480990b3e 0x1400187230f26 0x192034c03d0026)))))) (q (q (q (q (q (w 0x14034803d0e3e 0x58400340058026 0xc0214007800a 0xe0098007000a) (w 0x277a002c0c50035 0xb94001400781f6 0xc01780188037 0x2ac40a488308033)) (q (w 0x2ec518839f09ae 0x255a01ec0031402 0x272c17f803302ea 0x9e400140338006) (w 0x13e02780028087 0xa032c0670005 0xbd40014067826a 0x1ae17f800280d3))) (q (q (w 0xa015c02b0005 0x2b4001406f861a 0x1d6177800280e3 0xa03dc2f30005) (w 0x28c4001407f9106 0x20e53680028103 0xa042cbe30005 0x28040014035806a)) (q (w 0x1060208002810f 0xa023c0470005 0x53c001404d809a 0x23606f80028117) (w 0xa047c8d90005 0x16c00140919396 0xa6014800280b7 0xa030c0610005)))) (q (q (q (w 0x6c02840038076 0x3e016800e8037 0x20aa016c0f10031 0x94029403b80ee) (w 0x124c01d873a804b 0xee0618325117e 0x9445681030015 0x2dc0168029002e)) (q (w 0x1ec015806702fa 0x592028c001011e 0x5c0c688ad14b6 0x1f40be803b00a7) (w 0x23421680950126 0xbc000802b005a 0x17a03bc53300a2 0x14c005809300ba))) (q (q (w 0x2dc005c02f004a 0x14403b806702fa 0xac01680290002 0xf8402c40518a66) (w 0x14e0a0848d07ce 0x1e4249803d1055 0x30c05d808109ae 0x255c02b805300fa)) (q (w 0x2ec02180870102 0x774016805b162a 0x14403a80690056 0x22b4081403d807e) (w 0x5c004806d00ea 0x3b40168051007a 0x201c2b487d28013 0x30c01d87930e5e))))) (q (q (q (q (w 0x944ab802f085a 0x1d40048065008e 0xb4015805100d2 0x1241f180628013) (w 0x15c008800f09aa 0xcc048806b0176 0x102007c0290116 0xb4004800f004e)) (q (w 0x1f64005869a801f 0x13400080670062 0x6299802900d6 0x61402a809b0105) (w 0x61c01180a3003a 0x4027807100ae 0xb40148009001e 0x2241b580368003))) (q (q (w 0x6000804b002a 0x112004c9310089 0x6c378400b8002 0x20ac3ac88110ff2) (w 0xe409f87990e66 0x1fc2c181dd02e2 0x21403980350596 0x1bc00c801f001a)) (q (w 0xa4000802701ea 0x60168005005a 0x6400087d90015 0x5ea000c0610026) (w 0x4a40108a8906c6 0x840034005882a 0x13b405a81290166 0x2ca003c03f0002)))) (q (w 0x1c0048001000a 0x640038155016e 0xc07080030026 0x32) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h80 h95 h96 h97 h117 h123 h124 h125 h126 h128 h143
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2539506 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4131 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1077 18),Z2027,(R (R u123 Z3068 123) u124 124)⟩,⟨Z340,Z1280,(R u123 Z2199 123),Z3633⟩,⟨Z563,Z1500,(R u126 Z2375 126),Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R Z2726 u181 181),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4149 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1151 u151 151),Z2055,(R u63 Z3140 63)⟩,⟨Z406,(R u82 Z1325 82),Z2250,Z3799⟩,⟨Z650,(R u126 (R u96 Z1542 96) 126),(R (R Z2460 u16 16) u176 176),Z3963⟩,⟨Z935,Z1854,(R u63 Z2823 63),(R Z4048 u124 124)⟩⟩,⟨⟨(R Z188 u66 66),Z1188,Z2091,(R u63 Z3240 63)⟩,⟨Z471,(R u123 Z1377 123),(R Z2300 u173 173),Z3902⟩,⟨(R (R Z693 u16 16) u142 142),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3983⟩,⟨Z970,(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z4085⟩⟩,⟨⟨Z261,(R u96 Z1228 96),(R u34 Z2135 34),Z3488⟩,⟨Z542,(R u96 Z1437 96),Z2338,Z3924⟩,⟨(R u96 (R u80 Z813 80) 96),Z1770,(R Z2643 u119 119),Z4009⟩,⟨Z1026,Z1985,(R Z2963 u125 125),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4136 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),Z2031,Z3087⟩,⟨Z344,Z1286,(R u123 Z2212 123),Z3641⟩,⟨(R (R Z590 u16 16) u140 140),(R u96 Z1528 96),(R u63 Z2390 63),Z3949⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2779 u62 62),Z4034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1156,Z2060,(R u126 Z3223 126)⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),Z2258,Z3848⟩,⟨Z654,(R u63 Z1569 63),(R u80 Z2479 80),Z3969⟩,⟨Z948,Z1866,Z2859,Z4055⟩⟩,⟨⟨(R Z193 u66 66),Z1212,Z2102,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨(R Z506 u66 66),(R Z1388 u95 95),Z2311,Z3909⟩,⟨(R u80 Z701 80),(R u98 Z1739 98),Z2594,Z3993⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z2912,Z4095⟩⟩,⟨⟨Z300,Z1239,(R u98 Z2151 98),Z3495⟩,⟨Z546,(R Z1470 u157 157),Z2356,Z3930⟩,⟨(R u96 (R u80 Z819 80) 96),Z1780,Z2670,(R Z4013 u124 124)⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),(R Z2990 u62 62),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),Z2043,(R (R Z3094 u59 59) u188 188)⟩,⟨Z348,(R u18 Z1296 18),Z2228,Z3697⟩,⟨Z621,(R u126 Z1533 126),(R u63 Z2398 63),Z3953⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R Z2802 u117 117),Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4160 u117 117) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),Z2067,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1363 u59 59) u155 155),(R Z2272 u124 124),Z3890⟩,⟨Z659,(R u96 (R u80 Z1644 80) 96),Z2511,Z3974⟩,⟨Z953,Z1880,(R Z2881 u184 184),Z4059⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1216 96),(R Z2112 u97 97),(R (R Z3290 u32 32) u62 62)⟩,⟨Z522,Z1403,(R (R Z2326 u111 111) u125 125),Z3914⟩,⟨(R u80 Z752 80),Z1746,(R (R Z2615 u59 59) u179 179),Z3998⟩,⟨(R u82 Z1008 82),Z1958,(R (R Z2933 u59 59) u185 185),Z4104⟩⟩,⟨⟨Z320,Z1251,Z2166,Z3505⟩,⟨Z554,Z1479,Z2362,Z3934⟩,⟨(R u80 Z825 80),Z1790,(R Z2697 u124 124),Z4020⟩,⟨Z1051,Z2011,(R u126 Z3010 126),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1126,Z2047,(R u63 Z3136 63)⟩,⟨(R Z376 u136 136),(R u82 Z1316 82),Z2233,Z3756⟩,⟨Z632,(R u96 Z1538 96),Z2435,Z3957⟩,⟨Z922,(R u98 Z1840 98),(R u63 Z2815 63),Z4044⟩⟩,⟨⟨Z158,(R (R Z1180 u95 95) u119 119),Z2080,(R u63 Z3235 63)⟩,⟨(R u65 Z450 65),Z1369,Z2282,Z3897⟩,⟨Z665,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨Z964,Z1905,Z2898,(R Z4063 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1223 96),(R u34 Z2122 34),Z3359⟩,⟨Z531,(R u96 Z1421 96),Z2330,Z3919⟩,⟨(R u96 (R u80 Z806 80) 96),Z1764,(R u123 Z2628 123),Z4005⟩,⟨(R u82 Z1012 82),(R Z1979 u167 167),(R u123 Z2941 123),Z4108⟩⟩,⟨⟨Z333,Z1267,(R (R Z2193 u59 59) u171 171),Z3559⟩,⟨Z559,(R (R Z1495 u95 95) u125 125),(R u126 Z2367 126),(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1796 u97 97),Z2713,Z4025⟩,⟨(R Z1071 u117 117),Z2020,(R u127 (R u123 Z3057 123) 127),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4133,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1081 18),Z2028,Z3082⟩,⟨Z341,Z1282,(R u123 Z2204 123),Z3635⟩,⟨Z564,Z1506,Z2377,Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2753,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1153 u151 151),Z2056,(R u126 Z3220 126)⟩,⟨(R u1 Z411 1),(R u82 Z1328 82),Z2253,Z3817⟩,⟨Z651,(R u126 Z1545 126),(R (R Z2461 u16 16) u176 176),Z3964⟩,⟨Z936,Z1856,(R u63 Z2824 63),Z4051⟩⟩,⟨⟨(R Z189 u66 66),Z1192,Z2096,(R u63 Z3244 63)⟩,⟨Z472,Z1381,(R Z2302 u173 173),Z3906⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),Z4087⟩⟩,⟨⟨(R Z296 u66 66),Z1231,(R u34 Z2137 34),Z3489⟩,⟨Z543,(R Z1444 u124 124),Z2342,Z3926⟩,⟨(R u96 (R u80 Z815 80) 96),Z1777,Z2647,Z4010⟩,⟨Z1027,Z1988,Z2965,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),Z2039,Z3090⟩,⟨Z345,Z1287,(R u123 Z2216 123),Z3642⟩,⟨Z615,(R u96 Z1529 96),(R u63 Z2392 63),Z3950⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R u126 Z2793 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4156 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1158,Z2063,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z437 65),Z1337,Z2262,Z3854⟩,⟨Z656,(R u63 Z1571 63),(R (R Z2482 u111 111) u128 128),Z3970⟩,⟨Z949,Z1867,Z2871,Z4056⟩⟩,⟨⟨(R Z218 u133 133),(R u96 Z1213 96),Z2103,(R u63 Z3269 63)⟩,⟨Z512,Z1394,Z2320,Z3911⟩,⟨Z722,(R u98 Z1740 98),Z2597,Z3994⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z2918,Z4097⟩⟩,⟨⟨Z308,Z1242,(R u98 Z2154 98),Z3496⟩,⟨Z547,(R Z1471 u157 157),Z2357,Z3931⟩,⟨(R u96 (R u80 Z820 80) 96),Z1781,Z2679,(R Z4014 u124 124)⟩,⟨Z1039,(R (R Z2008 u111 111) u119 119),(R u126 Z2997 126),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4142,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2044,(R (R Z3095 u59 59) u188 188)⟩,⟨Z353,(R u18 Z1297 18),Z2229,Z3703⟩,⟨Z622,Z1534,(R u63 Z2399 63),Z3954⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R u63 Z2808 63),Z4041⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,(R (R Z1177 u95 95) u119 119),Z2070,(R (R u126 Z3229 126) u128 128)⟩,⟨(R u65 Z446 65),(R (R Z1364 u59 59) u155 155),(R Z2273 u124 124),Z3891⟩,⟨Z660,(R u96 (R u80 Z1646 80) 96),(R (R Z2537 u97 97) u117 117),Z3975⟩,⟨Z960,Z1893,(R Z2883 u184 184),(R Z4060 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1217 96),(R Z2114 u97 97),Z3317⟩,⟨Z525,Z1404,(R Z2327 u125 125),Z3915⟩,⟨(R u80 Z755 80),Z1751,(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨(R u82 Z1009 82),Z1959,(R (R Z2934 u59 59) u185 185),Z4105⟩⟩,⟨⟨Z329,Z1260,Z2170,Z3517⟩,⟨Z555,Z1481,(R u126 Z2363 126),(R Z3935 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R Z2699 u124 124),Z4022⟩,⟨Z1052,Z2015,(R Z3015 u124 124),(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2051,(R u63 Z3137 63)⟩,⟨(R u80 Z387 80),(R u82 Z1319 82),Z2235,Z3765⟩,⟨Z633,(R u126 (R u96 Z1539 96) 126),(R (R Z2457 u16 16) u176 176),Z3958⟩,⟨Z924,(R u98 Z1841 98),(R u63 Z2817 63),(R Z4045 u117 117)⟩⟩,⟨⟨Z159,(R (R Z1181 u95 95) u119 119),Z2083,(R u63 Z3236 63)⟩,⟨(R u65 Z452 65),(R u123 Z1371 123),Z2294,Z3899⟩,⟨Z666,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),(R Z3979 u124 124)⟩,⟨Z965,(R u34 Z1906 34),Z2901,Z4079⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1225 96),(R u34 Z2125 34),Z3412⟩,⟨Z532,(R u96 Z1425 96),Z2331,Z3921⟩,⟨(R u96 (R u80 Z809 80) 96),Z1766,(R u123 Z2629 123),Z4006⟩,⟨Z1021,(R Z1982 u167 167),(R u123 Z2942 123),(R Z4109 u117 117)⟩⟩,⟨⟨Z334,Z1268,(R (R Z2195 u59 59) u171 171),Z3582⟩,⟨Z560,(R (R Z1496 u95 95) u125 125),(R u126 Z2369 126),Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R Z2721 u181 181),Z4026⟩,⟨(R Z1072 u117 117),Z2021,(R u127 (R u123 Z3061 123) 127),(R Z4128 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4134,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2029,Z3083⟩,⟨Z342,Z1283,(R u123 Z2206 123),Z3637⟩,⟨Z565,Z1508,(R u63 Z2385 63),Z3945⟩,⟨(R u82 Z901 82),(R u34 Z1812 34),Z2757,Z4031⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4153 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),Z2057,(R u126 Z3221 126)⟩,⟨(R u1 Z414 1),(R u82 Z1329 82),Z2254,Z3823⟩,⟨Z652,(R u63 Z1566 63),(R u80 Z2474 80),Z3965⟩,⟨Z937,Z1860,(R u63 Z2826 63),Z4053⟩⟩,⟨⟨(R Z190 u66 66),(R Z1208 u32 32),Z2097,(R u63 Z3245 63)⟩,⟨(R Z484 u2 2),(R u123 Z1383 123),Z2307,Z3907⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),Z4091⟩⟩,⟨⟨(R Z298 u66 66),Z1235,(R u98 Z2145 98),Z3491⟩,⟨Z544,Z1447,Z2344,Z3928⟩,⟨(R u80 Z816 80),Z1778,Z2652,Z4011⟩,⟨Z1032,Z1991,Z2968,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2040,(R (R Z3092 u59 59) u188 188)⟩,⟨Z346,Z1288,(R Z2218 u111 111),Z3644⟩,⟨Z618,(R u126 (R u96 Z1530 96) 126),(R u63 Z2394 63),Z3951⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),(R u126 Z2794 126),Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1161,Z2064,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u65 Z440 65),Z1341,Z2267,Z3866⟩,⟨Z657,(R u63 Z1572 63),Z2488,Z3971⟩,⟨Z950,Z1868,Z2879,Z4057⟩⟩,⟨⟨(R u65 Z225 65),Z1214,Z2106,(R u63 Z3270 63)⟩,⟨Z518,Z1397,(R (R Z2323 u111 111) u125 125),Z3912⟩,⟨Z724,(R u98 Z1742 98),Z2604,Z3995⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2919,(R Z4099 u124 124)⟩⟩,⟨⟨Z309,Z1247,(R u98 Z2157 98),Z3498⟩,⟨Z550,(R Z1473 u157 157),(R u126 Z2358 126),Z3932⟩,⟨(R u96 (R u80 Z822 80) 96),Z1782,Z2680,Z4017⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),(R u126 Z2998 126),(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4143 u117 117),Z88,Z88⟩,(R u82 Z1120 82),Z2045,(R (R Z3096 u59 59) u188 188)⟩,⟨Z365,(R u18 Z1299 18),Z2230,Z3704⟩,⟨Z625,(R u126 Z1535 126),(R u63 Z2401 63),Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),(R u63 Z2811 63),Z4042⟩⟩,⟨⟨⟨Z141,(R Z4163 u124 124),Z141,Z141⟩,(R Z1178 u119 119),Z2076,(R u63 Z3232 63)⟩,⟨(R u65 Z447 65),(R (R Z1366 u59 59) u155 155),(R Z2274 u124 124),Z3895⟩,⟨Z663,(R u96 (R u80 Z1649 80) 96),(R Z2538 u97 97),(R Z3976 u117 117)⟩,⟨Z961,(R (R Z1901 u97 97) u117 117),(R Z2884 u184 184),Z4061⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R Z2115 u97 97),Z3318⟩,⟨Z529,Z1414,(R (R Z2328 u111 111) u125 125),(R Z3916 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨(R u82 Z1010 82),Z1964,(R (R Z2935 u59 59) u185 185),Z4106⟩⟩,⟨⟨Z330,Z1262,Z2183,Z3547⟩,⟨Z556,Z1490,Z2364,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1794 u97 97),Z2707,Z4023⟩,⟨Z1057,Z2018,(R u127 (R u123 Z3055 123) 127),Z4124⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),Z4147,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1130,Z2053,(R u63 Z3138 63)⟩,⟨(R u80 Z388 80),(R u82 Z1322 82),Z2240,Z3793⟩,⟨Z634,(R u96 Z1540 96),(R (R Z2458 u16 16) u176 176),(R Z3959 u124 124)⟩,⟨Z926,Z1850,(R u63 Z2820 63),Z4046⟩⟩,⟨⟨(R Z165 u2 2),Z1182,Z2088,(R u63 Z3238 63)⟩,⟨Z455,Z1375,(R Z2297 u173 173),Z3900⟩,⟨Z669,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3981⟩,⟨Z966,(R u34 Z1911 34),Z2904,Z4081⟩⟩,⟨⟨Z244,(R u96 Z1226 96),(R u34 Z2126 34),Z3417⟩,⟨Z539,(R u96 Z1426 96),Z2333,Z3922⟩,⟨(R u80 Z810 80),Z1768,Z2630,(R Z4007 u117 117)⟩,⟨Z1023,(R Z1983 u167 167),Z2948,Z4110⟩⟩,⟨⟨Z335,Z1273,(R (R Z2196 u59 59) u171 171),Z3613⟩,⟨Z561,(R (R Z1497 u95 95) u125 125),(R u126 Z2371 126),Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R Z2722 u181 181),Z4027⟩,⟨(R Z1074 u117 117),Z2025,(R u127 (R u123 Z3062 123) 127),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2030,Z3085⟩,⟨Z343,Z1285,(R u123 Z2210 123),Z3639⟩,⟨(R (R Z588 u16 16) u140 140),(R u96 Z1527 96),(R u63 Z2388 63),Z3947⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),Z2763,(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1155 u151 151),Z2059,(R u126 Z3222 126)⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),Z2256,Z3824⟩,⟨Z653,(R u63 Z1568 63),(R u80 Z2476 80),Z3967⟩,⟨Z940,Z1862,Z2829,Z4054⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1210 96),Z2100,(R u63 Z3246 63)⟩,⟨Z486,(R u123 Z1387 123),Z2309,Z3908⟩,⟨(R u80 Z700 80),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3991⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z2911 u128 128),(R Z4093 u117 117)⟩⟩,⟨⟨(R Z299 u66 66),Z1236,(R u98 Z2148 98),Z3493⟩,⟨Z545,(R Z1469 u157 157),(R Z2354 u62 62),Z3929⟩,⟨(R u96 (R u80 Z817 80) 96),Z1779,Z2656,Z4012⟩,⟨Z1037,Z1997,Z2969,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4139 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2042,(R (R Z3093 u59 59) u188 188)⟩,⟨Z347,(R u18 Z1293 18),Z2223,Z3651⟩,⟨Z620,Z1532,(R u63 Z2396 63),Z3952⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R u126 Z2799 126),Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1167,Z2065,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u65 Z441 65),Z1343,(R Z2270 u124 124),Z3868⟩,⟨Z658,(R u63 Z1573 63),Z2499,Z3972⟩,⟨Z951,Z1872,(R Z2880 u184 184),Z4058⟩⟩,⟨⟨(R u65 Z227 65),Z1215,Z2109,(R u63 Z3272 63)⟩,⟨Z519,Z1402,(R (R Z2325 u111 111) u125 125),(R Z3913 u117 117)⟩,⟨(R u80 Z751 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2606,Z3996⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z2922,Z4103⟩⟩,⟨⟨Z310,Z1248,(R u98 Z2160 98),Z3503⟩,⟨Z551,Z1478,(R u126 Z2361 126),Z3933⟩,⟨(R u96 (R u80 Z823 80) 96),Z1789,Z2692,Z4018⟩,⟨Z1044,(R (R Z2010 u111 111) u119 119),Z3001,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4144 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1121 82),Z2046,(R u63 Z3135 63)⟩,⟨(R (R Z374 u16 16) u136 136),(R u18 Z1303 18),Z2231,Z3745⟩,⟨Z628,(R u126 Z1536 126),(R u63 Z2402 63),(R Z3956 u117 117)⟩,⟨Z917,(R u98 Z1839 98),(R u63 Z2814 63),Z4043⟩⟩,⟨⟨⟨Z146,(R Z4165 u124 124),Z146,Z146⟩,(R (R Z1179 u95 95) u119 119),Z2077,(R u63 Z3234 63)⟩,⟨(R u65 Z449 65),(R (R Z1367 u59 59) u155 155),Z2276,Z3896⟩,⟨Z664,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2539 u97 97) u117 117),Z3977⟩,⟨Z962,(R (R Z1903 u97 97) u117 117),Z2897,Z4062⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1222 96),Z2117,Z3328⟩,⟨Z530,(R Z1420 u32 32),Z2329,Z3918⟩,⟨(R u80 Z804 80),Z1763,(R (R Z2620 u59 59) u179 179),Z4004⟩,⟨(R u82 Z1011 82),Z1970,(R (R Z2938 u59 59) u185 185),Z4107⟩⟩,⟨⟨Z332,Z1264,(R (R Z2191 u59 59) u171 171),Z3553⟩,⟨Z557,(R Z1494 u95 95),(R u126 Z2365 126),Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1795 u97 97),Z2712,Z4024⟩,⟨Z1063,Z2019,(R u127 (R u123 Z3056 123) 127),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1142,Z2054,(R u63 Z3139 63)⟩,⟨Z402,(R u82 Z1323 82),Z2242,Z3794⟩,⟨Z647,(R u126 (R u96 Z1541 96) 126),(R (R Z2459 u16 16) u176 176),Z3962⟩,⟨Z934,Z1852,(R u63 Z2821 63),Z4047⟩⟩,⟨⟨Z176,Z1185,Z2089,(R u63 Z3239 63)⟩,⟨Z460,(R u123 Z1376 123),(R Z2299 u173 173),Z3901⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨Z967,(R u34 Z1912 34),(R (R Z2906 u119 119) u128 128),Z4083⟩⟩,⟨⟨Z249,Z1227,(R u34 Z2134 34),Z3418⟩,⟨Z541,(R u96 Z1432 96),Z2336,Z3923⟩,⟨(R u96 (R u80 Z811 80) 96),Z1769,(R u123 Z2640 123),(R Z4008 u117 117)⟩,⟨Z1025,(R Z1984 u167 167),(R u123 Z2954 123),Z4111⟩⟩,⟨⟨Z336,Z1274,Z2198,Z3632⟩,⟨Z562,(R (R Z1499 u95 95) u125 125),(R u126 Z2374 126),Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R Z2724 u181 181),Z4028⟩,⟨(R Z1075 u117 117),Z2026,(R u127 (R u123 Z3063 123) 127),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
