import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102265050841116) (lf 90119) (lf 90119)) (lf 12282306727) (lf 1026937276964864194) (lf 134156727763122)) (node (node (lf 1215980696489771014) (lf 105565599039546) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 11409866894) (lf 62128917192777) (lf 2097374)) (node (node (lf 30238650327059) (lf 15435956326) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 1117015867454554312) (lf 3506487)) (node (lf 1288046537603203086) (lf 68723570860077) (lf 7047274535) (lf 3482023))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (lf 7046897705) (lf 7047028745) (lf 139104933028053)) (node (node (lf 44531361898509) (lf 12885729344) (lf 44531361898509) (lf 44531361898509)) (lf 32439284424723) (lf 133055135768770) (lf 3449251)) (node (lf 819742003801809030) (lf 66524816023605) (lf 8389369933) (lf 3547567)) (node (lf 10671595665) (lf 139100906021021) (lf 66528037642313) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 12885426211) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431499) (lf 6241755211) (lf 1693419987324829752)) (node (node (lf 3422740499) (lf 1597552) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 16443449557) (lf 3424537)) (node (lf 2080612379) (lf 136901614280857) (lf 15101321375) (lf 3359063)) (node (lf 15100747921) (lf 175926223011888) (lf 15168258218) (lf 9664225296))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 14027415751) (lf 1711436585663037500)) (node (node (lf 15944596496403) (lf 15369764960) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 66526426882121) (lf 3260709)) (node (lf 711654513434574986) (lf 1414162721943142426) (lf 13060754226330580041762) (lf 3473761)) (node (lf 368681) (lf 1630403) (lf 7584161841) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 10469687324) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 15503794375) (lf 66528306159701)) (node (node (lf 9731956871) (lf 123157785346106) (lf 9731956871) (lf 9731956871)) (lf 35737416572945) (lf 14027432081) (lf 17249018081)) (node (node (lf 47832447049751) (lf 16241279088) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 6241738779) (lf 3440955)) (node (lf 157232243326990) (lf 68723839311917) (lf 6912794663) (lf 3473779))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 15638012103) (lf 9150688575524852891828)) (node (node (lf 10035389090457605750796) (lf 133053792796736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3383707)) (node (lf 48932092846101) (lf 66524279021593) (lf 68725987057741) (lf 3260741)) (node (lf 12953313433) (lf 139101174472877) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 704547) (lf 84122371432583) (lf 84122371432583)) (lf 1532075) (lf 5436448781) (lf 141303956283577)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (lf 8929061900174174208146) (lf 48934106587159) (lf 3391773)) (node (lf 32437673615371) (lf 136901614182553) (lf 1585320401323098192) (lf 3539287)) (node (lf 1008911880251736216) (lf 12953559217) (lf 13429734148748914294828) (lf 15369109520))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 14966939847) (lf 141304224719085)) (node (node (lf 117108257235091) (lf 136354475212896) (lf 117108257235091) (lf 117108257235091)) (lf 16443187381) (lf 53332287332377) (lf 3309863)) (node (lf 1286173) (lf 846779546229620890) (lf 1876069) (lf 3162467)) (node (lf 1417379) (lf 630857) (lf 13577312604388730732592) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 10469900316) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 1646665) (lf 112434676543674628493180980)) (node (node (lf 10671480971) (lf 12483166266) (lf 10671480971) (lf 10671480971)) (lf 11879686289) (lf 1008921229187940496) (lf 3162371)) (node (node (lf 87421443301511) (lf 138554706460786) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558581) (lf 190221015138330) (lf 3326269)) (node (lf 10671546511) (lf 106115557187765) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 11208302727) (lf 10604118046) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 15638012041) (lf 66528306077785)) (node (node (lf 14027202705) (lf 1597526) (lf 14027202705) (lf 14027202705)) (lf 100617462112403) (lf 5973385237) (lf 3244303)) (node (lf 10330573028832560971784) (lf 106115288719529) (lf 123709890928797) (lf 3211591)) (node (lf 15101075615) (lf 7084401006900703232156) (lf 15906660555) (lf 3383707))) (node (node (node (lf 1138699) (lf 1876003) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 14832738507) (lf 141303956185273)) (node (node (lf 10403111059) (lf 827478) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 1540278906820018198) (lf 3408159)) (node (lf 87421711769747) (lf 9150418326558640242840) (lf 1585320401323098192) (lf 3440987)) (node (lf 319523) (lf 17248559289) (lf 15906480301) (lf 136349106503696))) (node (node (node (lf 7453250302387237781643) (lf 123157516910646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 122059750981830) (lf 139104664527037)) (node (node (lf 1237015) (lf 917605) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 103972048106303450790821912) (lf 3326251)) (node (lf 10478164998020038606868) (lf 102816283967642) (lf 958565) (lf 3309929)) (node (lf 1876137) (lf 1679555) (lf 1666395641519816786) (lf 10201464856)))) (node (node (node (node (lf 873787397950750854) (lf 10603487262) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046766631) (lf 5973352521) (lf 136905641320629)) (node (node (lf 10671480967) (lf 12885450816) (lf 10671480967) (lf 10671480967)) (lf 864788446778294416) (lf 7718232147) (lf 3285391)) (node (lf 100615985488007) (lf 66524816023607) (lf 8389402717) (lf 3440961)) (node (lf 122606218076311) (lf 103916399665309) (lf 1908841) (lf 3408249))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 1342096881098178570) (lf 1679563) (lf 1693419988130267224)) (node (node (lf 1812111379) (lf 1876163) (lf 1812111379) (lf 1812111379)) (lf 133602810945683) (lf 14564368595) (lf 3277077)) (node (lf 12416393353) (lf 136901614297257) (lf 139103053717661) (lf 3342667)) (node (lf 12953297041) (lf 1581121) (lf 15839543498) (lf 10939924496))) (node (node (node (lf 1812062219) (lf 1335408) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 15906513101) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 16241279062) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 48934106603545) (lf 3522847)) (node (lf 102814874558603) (lf 33539064487963) (lf 15101272273) (lf 3318163)) (node (lf 1368227) (lf 581699) (lf 7584194665) (lf 10200834072))) (node (node (node (lf 918828891648401546) (lf 12214730806) (lf 918828891648401546) (lf 918828891648401546)) (lf 11476983951) (lf 122059348295822) (lf 1153060608667254972)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 136904298930377) (lf 3326259)) (node (lf 14832345237) (lf 35738222026781) (lf 2007269) (lf 3285391)) (node (lf 1026919682631073954) (lf 1876169) (lf 134706483716275) (lf 86871887822876))))) (node (node (node (node (node (lf 155659) (lf 105563585773596) (lf 155659) (lf 155659)) (lf 11342766215) (lf 1630279) (lf 133605831098546)) (node (node (lf 9731956875) (lf 12482797626) (lf 9731956875) (lf 9731956875)) (lf 1450033) (lf 62128917192721) (lf 17249050873)) (node (node (lf 47830836371475) (lf 133056342933606) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 1008925627771322520) (lf 3522871)) (node (lf 1288046537603203086) (lf 68723570860061) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (lf 7046766601) (lf 99135754527527676485877768) (lf 139104933028021)) (node (node (lf 44533509398543) (lf 15369502784) (lf 44533509398543) (lf 44533509398543)) (lf 63225878470707) (lf 116562394103954) (lf 3482023)) (node (lf 819742003734659206) (lf 35737953443865) (lf 6241755165) (lf 3178821)) (node (lf 12953313437) (lf 106115557138589) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 12886237248) (lf 40133852274697) (lf 40133852274697)) (lf 12550774955) (lf 7315497035) (lf 13872496542763149099064)) (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 14564368533) (lf 3490073)) (node (lf 3959660571) (lf 106115288604825) (lf 1826975) (lf 3408215)) (node (lf 15101075609) (lf 175926222979120) (lf 1941613) (lf 13087408144))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 14966989003) (lf 1711436585662906428)) (node (node (lf 10182981059645284720658) (lf 126458870415456) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685058227) (lf 48934106505241) (lf 3309861)) (node (lf 837756402579759250) (lf 103916399648939) (lf 13060808269526108487714) (lf 3490145)) (node (lf 434221) (lf 1663171) (lf 7583965233) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 12282290311) (lf 13490512007) (lf 68727597867093)) (node (node (lf 10671497359) (lf 12483076154) (lf 10671497359) (lf 10671497359)) (lf 62126769446953) (lf 15101206729) (lf 17249018049)) (node (node (lf 84023517438318590189256710) (lf 16643981424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 190221686292554) (lf 3506491)) (node (lf 1288046537603203086) (lf 68723839311901) (lf 128108608643271) (lf 3506547))) (node (node (node (lf 4764917767) (lf 10604027934) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 14564335817) (lf 9298262528114529304756)) (node (node (lf 10035389090457605750792) (lf 136352327729216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3211529)) (node (lf 10330573011789929414664) (lf 106115288719541) (lf 68725987057693) (lf 3293509)) (node (lf 15100797081) (lf 139101174472861) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 1335382) (lf 92919001391241) (lf 92919001391241)) (lf 1400971) (lf 7315628109) (lf 136905641238745)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 8929061901273685835922) (lf 1540279456911474758) (lf 3490077)) (node (lf 2080595979) (lf 7084382990303170461848) (lf 193520556802136) (lf 3293529)) (node (lf 1008911880251736208) (lf 141300197728433) (lf 13429788191944442740780) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 13624729743) (lf 141304224719037)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 16443220149) (lf 66526963769417) (lf 3326247)) (node (lf 51129237069845) (lf 103366643826858) (lf 827491) (lf 3260771)) (node (lf 1482915) (lf 696397) (lf 1990771) (lf 10201374744)))) (node (node (node (node (lf 1597579) (lf 133051376877596) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 5436416071) (lf 112434676557187076642734132)) (node (node (lf 10671480971) (lf 133053390143546) (lf 10671480971) (lf 10671480971)) (lf 12953460905) (lf 1728595) (lf 3187075)) (node (node (lf 100615985504407) (lf 138555109113976) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136309) (lf 1810525) (lf 3350935)) (node (lf 14966579351) (lf 106115557187757) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 10134610055) (lf 133051511095326) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 8560262142083443769480) (lf 66528306077753)) (node (node (lf 7674638247921714299016) (lf 15033172035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945179827) (lf 7852499029) (lf 3457297)) (node (lf 10268893333) (lf 106115288719513) (lf 139103322218701) (lf 3342663)) (node (lf 10537345169) (lf 9298023808194401697964) (lf 15906660523) (lf 83572547584016))) (node (node (node (lf 1006739467) (lf 15435874339) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 15906480331) (lf 1153058410180968664)) (node (node (lf 12013723795) (lf 1876054) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 1777753) (lf 3440927)) (node (lf 87421711769739) (lf 9150449853405433495704) (lf 15101321437) (lf 3490139)) (node (lf 352291) (lf 17248559281) (lf 1135037413527748780) (lf 138548129792016))) (node (node (node (lf 15944059559947) (lf 12214640694) (lf 15944059559947) (lf 15944059559947)) (lf 11879669927) (lf 114362766901390) (lf 1153060609204256988)) (node (node (lf 17044108140563) (lf 1876080) (lf 17044108140563) (lf 17044108140563)) (lf 1396146674501828646) (lf 136904298930389) (lf 3162419)) (node (lf 10478164998020038606860) (lf 1548349) (lf 1876195) (lf 3244397)) (node (lf 1482925) (lf 1745091) (lf 1666395641519816754) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 7047094345) (lf 139104664576213)) (node (node (lf 1171591) (lf 13087801408) (lf 1171591) (lf 1171591)) (lf 1466419) (lf 5839151123) (lf 3293443)) (node (lf 711652314142883974) (lf 66524279136297) (lf 6510321693) (lf 3473729)) (node (lf 122606218043535) (lf 139100906021045) (lf 66528037642343) (lf 3424633))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 12550774955) (lf 1663115) (lf 1693419988130267192)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 14832804051) (lf 3293461)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 139103053652125) (lf 3211601)) (node (lf 15100780689) (lf 35738222010417) (lf 15839543466) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 14027432077) (lf 1153058409375531192)) (node (node (lf 14161436819) (lf 16643981398) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 53332287348809) (lf 3178789)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 17248821457) (lf 3375457)) (node (lf 1400995) (lf 614467) (lf 7584194641) (lf 10939990040))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 11812552870) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 47830836387863) (lf 16644874360) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 123709622395033) (lf 3359031)) (node (lf 14832607389) (lf 68723839311931) (lf 1892455) (lf 3309935)) (node (lf 1368103) (lf 1745101) (lf 134706483585203) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469531676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15503532199) (lf 56629748359175) (lf 2007157)) (node (node (lf 9731956875) (lf 13087752250) (lf 9731956875) (lf 9731956875)) (lf 35737416605713) (lf 12396716465226405969936) (lf 17249050849)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 1117015867454455960) (lf 3359035)) (node (lf 157232243359766) (lf 68723839311925) (lf 6913024071) (lf 3391859))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 14027399367) (lf 136905641074869)) (node (node (lf 44533509398537) (lf 126456722931776) (lf 44533509398537) (lf 44533509398537)) (lf 63225610002451) (lf 133055068520594) (lf 3514795)) (node (lf 1253401) (lf 66524816023593) (lf 8389369885) (lf 3195205)) (node (lf 15100797085) (lf 139101174472885) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 1335363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11611234443) (lf 6241787981) (lf 141303956283625)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 8929061901273753084066) (lf 16443482325) (lf 3522841)) (node (lf 32437673615379) (lf 136902151184553) (lf 1843297) (lf 3424599)) (node (lf 864778000343957648) (lf 1441187618913452080) (lf 68727060930637) (lf 9664380944))) (node (node (node (lf 10403045515) (lf 16912769148) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 14027415695) (lf 1711436585126035516)) (node (node (lf 10182981059645553156114) (lf 15033303136) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 66526426882073) (lf 3326245)) (node (lf 837756402579759242) (lf 103916399648923) (lf 16309346531) (lf 3514795)) (node (lf 10773348927599370633250) (lf 1728707) (lf 62129722695729) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 15369207836) (lf 1597575) (lf 1597575)) (lf 15503646887) (lf 15503777927) (lf 68727597867061)) (node (node (lf 10671497359) (lf 15369453626) (lf 10671497359) (lf 10671497359)) (lf 62126769446929) (lf 14027399313) (lf 17248821441)) (node (node (lf 87421443301523) (lf 16912449648) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 190221686292506) (lf 3522875)) (node (lf 10671579279) (lf 68723570745373) (lf 128108608643239) (lf 3539315))) (node (node (node (lf 4765048839) (lf 15369224222) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 15638077641) (lf 9298276040562678857908)) (node (node (lf 9731956873) (lf 138551351017536) (lf 9731956873) (lf 9731956873)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3260681)) (node (lf 10330573028832560988180) (lf 101717107974297) (lf 105181121531399715324264476) (lf 3342661)) (node (lf 12953313425) (lf 139100905971869) (lf 1049465172316979368) (lf 3506557))) (node (node (node (lf 756688309946753158) (lf 15033172003) (lf 756688309946753158) (lf 756688309946753158)) (lf 12550758539) (lf 7315496973) (lf 136905641238713)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 1540279456911474710) (lf 3522845)) (node (lf 3959676955) (lf 9150449853405433594024) (lf 193520556802128) (lf 3359067)) (node (lf 1008911880251703440) (lf 17248559293) (lf 16980484301) (lf 9664593936))) (node (node (node (lf 13624369291) (lf 13087719478) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 14966939791) (lf 141304224653501)) (node (node (lf 99516339658901) (lf 15435874405) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 53332287234073) (lf 3244331)) (node (lf 51131384569877) (lf 103366643826842) (lf 860261) (lf 3309923)) (node (lf 1417385) (lf 11953940565911115726914) (lf 64329148555315) (lf 15369175064)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 5973286983) (lf 139104933028083)) (node (node (lf 1171595) (lf 136351925076026) (lf 1171595) (lf 1171595)) (lf 11879653521) (lf 5839167571) (lf 3195139)) (node (lf 100615582834823) (lf 35737953558569) (lf 6510321749) (lf 3375425)) (node (lf 14966579343) (lf 106115557187741) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 1663051) (lf 66528305946681)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 6241820693) (lf 3522833)) (node (lf 12416393367) (lf 136902151184567) (lf 123709890863261) (lf 3424585)) (node (lf 12953297049) (lf 9298010295745849426076) (lf 15906463915) (lf 85771570872336))) (node (node (node (lf 2885787659) (lf 15436374118) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 13758980237) (lf 1153058410180968632)) (node (node (lf 14161207443) (lf 15435874390) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 53332287348821) (lf 3473695)) (node (lf 102815008792731) (lf 9150449853405299277976) (lf 15101321433) (lf 3539291)) (node (lf 417827) (lf 1153027620096901296) (lf 925799) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 15369420854) (lf 42333143965709) (lf 42333143965709)) (lf 11879669903) (lf 122059750981774) (lf 1153060609204256956)) (node (node (lf 30238247673875) (lf 16241279077) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501828630) (lf 123709622493337) (lf 3277107)) (node (lf 12684861595) (lf 35738222026805) (lf 1908965) (lf 3309933)) (node (lf 1876141) (lf 1679561) (lf 1666395641519685682) (lf 136349643374616)))) (node (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 3288670217) (lf 5436416009) (lf 139104664576181)) (node (node (lf 1302671) (lf 12885606464) (lf 1302671) (lf 1302671)) (lf 32439284441139) (lf 102158438002440724053245970) (lf 3326211)) (node (lf 819742003801809042) (lf 66524279136281) (lf 8389369941) (lf 3506497)) (node (lf 999886538786652302) (lf 103916399599773) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (lf 11611234443) (lf 1679437) (lf 1693419988130136120)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 133603213631667) (lf 16443416787) (lf 3326231)) (node (lf 1269787) (lf 106115288703129) (lf 1008927826794610844) (lf 3162451)) (node (lf 15101075613) (lf 1441187618913452080) (lf 129757540335786) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 15906611405) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 16912449622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 66526963769431) (lf 3195173)) (node (lf 102815008776331) (lf 1414163272303001626) (lf 9445746397716005191888) (lf 3408225)) (node (lf 1466531) (lf 680003) (lf 7584194609) (lf 100065759117336))) (node (node (node (lf 17043571204107) (lf 136351656640566) (lf 17043571204107) (lf 17043571204107)) (lf 11812552846) (lf 62128917192781) (lf 9445872510601273245884)) (node (node (lf 47830433718279) (lf 16912449637) (lf 47830433718279) (lf 47830433718279)) (lf 101717107957911) (lf 136904298930329) (lf 3408183)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 57731273482311) (lf 3375473)) (node (lf 56628540153895) (lf 1876173) (lf 134156727894226) (lf 10940022812))))) (node (node (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 12027736542807803314182) (lf 68727597867123)) (node (node (lf 9731956871) (lf 12482953274) (lf 9731956871) (lf 9731956871)) (lf 62126769446957) (lf 15101206733) (lf 17249050817)) (node (node (lf 47830836371463) (lf 138553901154406) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135830) (lf 6241804315) (lf 3391803)) (node (lf 157232243359758) (lf 35738221912093) (lf 6913024039) (lf 3424627))) (node (node (node (lf 4764852231) (lf 10603905054) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 14564270279) (lf 139104664330421)) (node (node (lf 10035244958226898321416) (lf 12885819456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 63225878437907) (lf 1744981) (lf 3547567)) (node (lf 48932092846103) (lf 66524816023577) (lf 68725987057749) (lf 3227973)) (node (lf 10671562897) (lf 106115557073053) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 1597603) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550758539) (lf 7315529805) (lf 141303956283609)) (node (node (lf 5570453523) (lf 16643981379) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 16443416725) (lf 3375389)) (node (lf 2080595987) (lf 136902151184537) (lf 53332555800657) (lf 3490135)) (node (lf 1008893188419813520) (lf 106115557171377) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 14966988943) (lf 14020088509751603462204)) (node (node (lf 86321931657363) (lf 133055940280416) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 66526963769429) (lf 3162407)) (node (lf 837755303000948874) (lf 102816351084699) (lf 8929260084949279064226) (lf 3539297)) (node (lf 1384611) (lf 1859779) (lf 62129722499121) (lf 10201251864)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 15503515783) (lf 1035937878814244998) (lf 112434528969722038816768052)) (node (node (lf 1187983) (lf 126456320278586) (lf 1187983) (lf 1187983)) (lf 12953460909) (lf 15101206673) (lf 1157563659344150720)) (node (node (lf 100615582834835) (lf 136355683172466) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 190221686226970) (lf 3277117)) (node (lf 14966579355) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3277173))) (node (node (node (lf 9597689991) (lf 126454441230366) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 15638143177) (lf 2039929)) (node (node (lf 114910844559501) (lf 704579) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 7852466261) (lf 3211535)) (node (lf 10330573028832560988168) (lf 136901614297269) (lf 139103322218709) (lf 3162439)) (node (lf 15100797073) (lf 139100905906333) (lf 1117020815994978472) (lf 3539325))) (node (node (node (lf 900812294652502150) (lf 15033720928) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 14027432139) (lf 136905641107641)) (node (node (lf 14161191059) (lf 15033172054) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 1540279456911376406) (lf 3359007)) (node (lf 3959644171) (lf 9150449853405433594008) (lf 193520556769360) (lf 3391835)) (node (lf 1008911880117485712) (lf 12953526449) (lf 16980484269) (lf 133050571571216))) (node (node (node (lf 13624500363) (lf 12214517814) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 14966907023) (lf 139104664527069)) (node (node (lf 117110136316053) (lf 15436914790) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 66526963769369) (lf 3309867)) (node (lf 10478164980977407000588) (lf 103366643761306) (lf 893029) (lf 3342691)) (node (lf 1482921) (lf 1646787) (lf 64329148424243) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 7047028807) (lf 136905641320661)) (node (node (lf 10671480967) (lf 138550948364346) (lf 10671480967) (lf 10671480967)) (lf 12953460881) (lf 7718215763) (lf 3227907)) (node (lf 100615985488019) (lf 35737953558553) (lf 6510321741) (lf 3408193)) (node (lf 87421577519247) (lf 139101174472891) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 1486229663507824650) (lf 66527500640313)) (node (node (lf 1543675923) (lf 1876035) (lf 1543675923) (lf 1543675923)) (lf 133603213615283) (lf 7852433429) (lf 3178773)) (node (lf 14563877015) (lf 101717107875993) (lf 139103322218653) (lf 3162443)) (node (lf 15100780697) (lf 9298023808193998979228) (lf 15235375275) (lf 86871082516496))) (node (node (node (lf 5033271307) (lf 917539) (lf 5033271307) (lf 5033271307)) (lf 7315234859) (lf 14832771277) (lf 1153058410180837560)) (node (node (lf 12013756563) (lf 917590) (lf 12013756563) (lf 12013756563)) (lf 3825639445) (lf 66526426882133) (lf 3490079)) (node (lf 102814874558611) (lf 1531963) (lf 141302345441489) (lf 3244381)) (node (lf 811043) (lf 1597507) (lf 24562761830) (lf 86871619387416))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 11879637135) (lf 122059750949006) (lf 1153060609204125884)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 1396146674501730326) (lf 136903762026649) (lf 3309875)) (node (lf 14832345243) (lf 35738222026797) (lf 1941733) (lf 3244399)) (node (lf 1876149) (lf 1745097) (lf 1666395090623021106) (lf 138548666662936)))) (node (node (node (node (lf 2617319431) (lf 102265185058846) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 7047159881) (lf 134706483601589)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 133604958691475) (lf 3350935)) (node (lf 819738705199775878) (lf 35737953542169) (lf 6241820701) (lf 3522881)) (node (lf 10671595673) (lf 139100906021037) (lf 66527500754985) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 12483584058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417387) (lf 5436448843) (lf 13872496542763149099064)) (node (node (lf 1812127763) (lf 917571) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 14832836821) (lf 3375385)) (node (lf 32437673631771) (lf 136902151184565) (lf 1843423) (lf 3342675)) (node (lf 12953264273) (lf 175926223011896) (lf 15839346858) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 4094009357) (lf 15906480269) (lf 1711436585663037532)) (node (node (lf 1220629) (lf 15033213024) (lf 1220629) (lf 1220629)) (lf 7852171285) (lf 53332287348761) (lf 3227941)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 1859683) (lf 3440993)) (node (lf 1859747) (lf 811075) (lf 7584161873) (lf 102264782405656))) (node (node (node (lf 17043571204103) (lf 138550679928886) (lf 17043571204103) (lf 17043571204103)) (lf 11812520078) (lf 53331750395921) (lf 2105567)) (node (node (lf 47832447000599) (lf 16913309820) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 136903761928345) (lf 3424567)) (node (lf 1302559) (lf 33539064438813) (lf 7047274567) (lf 3457393)) (node (lf 10847144904496058220550) (lf 1876181) (lf 134156727894194) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a2e5c56f0b95 0x100248ac5d5011e 0x109423a49178856 0x246e33f891988f2) (w 0x1c5448ec7b10d9d 0x1fba490c185123f 0x1ec438a492389de 0x61448f83c0924b)) (q (w 0x239427787f0924f 0x5340c249299216 0x24b641a88951257 0x11d2497c0d106d9) (w 0x1c7a498c08f0912 0x24ce1e1871f8d4e 0x248e482892311c5 0x1b5c1e186a50e39))) (q (q (w 0x24de09e836c926b 0x1c6449cc79d0f35 0x24f614683c29277 0x1e8249fc14d1111) (w 0x250636c863d0d4e 0x238a4a1c5650b21 0x1e743af49458baa 0x153c4a4c79b128f)) (q (w 0xc644a6c63d1297 0x20ba4a8c879129f 0x166c31c49538baa 0x255e0a6888e92ab) (w 0x1e5a4acc91d0eb5 0xc9c31e495b8f62 0x253e4a7887692bb 0x153a4afc7b10eb5)))) (q (q (q (w 0x1754485496192b2 0x25963d8870492c7 0x120c3e549678eb6 0x120c3db49699202) (w 0x1d64371496b9062 0xfb44b6c1e50e56 0x25c611f81f892df 0x25ce1868307044e)) (q (w 0x23924bac9610309 0x77c2dd4977928a 0x8ac4b8497983b6 0x25c620485970b22) (w 0x175446a497b8af2 0x235c30e897b12fb 0x186c21c84010b76 0x19a44bc85b90af2))) (q (q (w 0x256e4ad86fa92f7 0x25ec4bfc56512f9 0xf9c2dc497b91ae 0x19a44bd898187c6) (w 0x260e187830692f7 0x245a4c2c22b0b5d 0x262623b8987889e 0x10024c5c20d0b29)) (q (w 0x263e244898d891a 0x264608782bf060d 0x1aa44c9c75b0a9d 0x103a4cac74108f6) (w 0x19c2b284791236 0x1c21d85bf0b72 0x17544a849978cfe 0x24124a8c4dd129e))))) (q (q (q (q (w 0x266e48589998baa 0x11ec186897712a2 0x10e42dc84750bf2 0xf401d80370802) (w 0x15e433f840d0816 0x186c34286830c0a 0x19a44bc89970032 0x1b6635386d8933b)) (q (w 0x26324cfc14d030e 0x22423c84770872 0x924140498d8cfe 0x268e341899a9343) (w 0x269633f809b08ed 0x269e08a820b0615 0xc3c19389510fe2 0x1d7c350879b0c7a))) (q (q (w 0x17544d2847b0a9e 0x1fba4a8c4dd0c0a 0x18f41878327134e 0x153c3af86a10f36) (w 0x18144a88969129e 0x644ce898d09ba 0x186c3348979132e 0x253e34289770af2)) (q (w 0x268a4a8c2bd06d5 0x16ba4a7c97b129e 0x165c2dd822b12e2 0x26744a785650b22) (w 0x25e430e86830af2 0x20424a7c66912f6 0x25c4200498d8a36 0x15e42b285b90872)))) (q (q (q (w 0x19a44bc861d0c36 0x1a8438c83c2932f 0xf0c2f1854e933b 0x1e6c35087190ebe) (w 0xafc4b949a38c7a 0x1fbc43b89a5821e 0x13744d183270632 0x15e4480890511c6)) (q (w 0x187434286830c0a 0x265e4cb866912f2 0x175443c89a50fe1 0x18742bc83270632) (w 0x258c4cb866912f2 0x258a4d2c9970d06 0x42449549a98d06 0x26b61bc88109357))) (q (q (w 0x26be09e815106be 0x3c417b8589099d 0x20c404e89af033a 0x20c24d7c67f1356) (w 0x25cc07881171256 0x22444d78879057e 0x1d0412485d5046e 0x1aa436786fb0e0a)) (q (w 0x26a426e863d0f2e 0x18743028579134a 0x1c164cb866912f2 0x1a1438285d511c9) (w 0x92440f4705932e 0x223c2ea889092e7 0x21dc0868306932f 0xc3c19383190fde)))))) (q (q (q (q (q (w 0x269626e85d51346 0x9f414082250425 0x26944cc49a9813a 0xa0c4ce49a58c0a) (w 0x2743cdc27d0f36 0x45c183830f0c7a 0x269448584dd1352 0x1a0c4bb80090c0a)) (q (w 0x25e633489790d0a 0x21dc4cec10f060d 0xc3c19383190fde 0xc1a4d2c9550c7a) (w 0x21dc18789a981e2 0x5344d589a3030a 0x1e5c35486cf105e 0x26642ea84dd134a))) (q (q (w 0xc3c3cd863c9347 0x21e4078807b060e 0x13744d58185030e 0x267443c479b829a) (w 0xc3c19383190fe2 0x1b3c35487970c7a 0x242c41884dd0f36 0x1a1434189771346)) (q (w 0x17e41b58979132e 0x253c38285bb0aca 0x19a44bd866b0c0a 0x153a382c6691302) (w 0x1754452479b8906 0x1c144bcc8a7129f 0x210c30e89710d0e 0x16e421c84010b76)))) (q (q (q (w 0x1a1c382889b0cd2 0x253a4b8c5790c36 0x1c1445389710aca 0x5340c347058d0e) (w 0x25c64c48478929f 0x67c40449898cfe 0x137427787e70a36 0x16524cec54f0a9a)) (q (w 0xb0400c49a3841e 0x123c23b49a583ba 0x1bce3d186f2935f 0x26c60f282ab0db6) (w 0xef24d9c31905e5 0xba431649b586f6 0x18341be8660936f 0x24de1b989369373))) (q (q (w 0xb0a4ddc0f90311 0x9a433a49bd85c2 0x259438a49bf84ce 0xdec1df835b1383) (w 0x271636981889387 0x271e0da81b7113d 0xfb43ab87950e4d 0x272e10685929393)) (q (w 0x6224e6c6150c01 0x7e24e7c3c1123e 0x1eac3ae49d1867a 0x27562a689d38f52) (w 0x20a24ebc3a106d9 0x212c00c49d9836e 0x1aa43d349db9162 0x277e3b2876293bb))))) (q (q (q (q (w 0x278e2a689e18e3a 0x1b3a350c6a10dfd 0x25642a646cf93ba 0x1ea43d5871693bb) (w 0x1d324f3c3c113cb 0x27ae3ad89e98f62 0x1c1a4f6c6a50e15 0x27be36887078f56)) (q (w 0x1e9a4f6c9ed0ea5 0x278c1e049f193d2 0x2194466801893e7 0x226c421801893eb) (w 0x213c45a80189087 0x221441f8018909f 0x1ae43bc86e0907f 0x20824fbc0e303ca))) (q (q (w 0x14bc20049f98386 0xd0c4e8452f8a66 0x2746106827a8a67 0x58a4fdc9e10781) (w 0x10020b1c165001e 0x1ec437d4165890e 0x27f649d863c890f 0xbdc4ffc4870e29)) (q (w 0x280e14d835c9403 0xbdc502c6a50e01 0x15e43394a078dae 0x1e743a24a098aee) (w 0x133c506c6d31417 0x1d063d88740941f 0x1a843694a118f2e 0x1b5c50282f89427)))) (q (q (q (w 0x21b441d8018942b 0x285e11e827c9077 0x2274437831911b5 0x286e106830c9433) (w 0x287643784dd10f9 0x1d043ad4a1f90e2 0x288e3d587a89443 0x7e236bc6a50dad)) (q (w 0xc644744a258456 0x1532513c871113e 0x7e2352c6a50ec6 0x234c42583910526) (w 0x14ca3b1c26b110e 0xe4c1cb88ff10ca 0x28ae04e827c9453 0x1b8415686990de9))) (q (q (w 0x234c42581f88d33 0x28b639183ec9097 0x28be0ed81dd06d5 0x28c62bb85790ce9) (w 0x7e2299ca2f0a66 0x14cc432c8ff10ca 0x1b92299c33d0686 0x25b234fc1e50d3e)) (q (w 0xa02372c3ed05ae 0x28be123896d812a 0x64519c0650501 0xdbc1b580d705f6) (w 0x185432b4a358476 0xf54132836a946f 0x18645124a398726 0x76432b865b0af2))))))) (q (q (q (q (q (q (w 0x28ee2bc85fe944b 0xe5c1b64a3d8ae6 0x2906035836a947f 0x672521c24904f5) (w 0x291e0ae8a458122 0x672524c2490b7d 0x1bf2525c09d0a86 0x18542ff4a4d8e0e)) (q (w 0x29462b285ba949f 0x1a02529c6870d01 0x1eac3a74a558a7e 0x143452cc74314af) (w 0x29762b2860294b7 0x6063a486d90301 0x271252fc4990a19 0x1a0237fc6ff0f3a))) (q (q (w 0xf8420749c58a86 0x298e507818894c3 0x299645e85d51181 0x1bc533c20d0501) (w 0x25423b8475081e 0x29ae24c890294d3 0x29b61bd8379102d 0x29be4478379101d)) (q (w 0x29c640983791125 0x165a539c2470501 0x62253ac3e107ce 0x28cc1b74a77926a) (w 0x5044054a79848e 0x15cc2bc85fc94f7 0x29fe123827c94fb 0x10e411f85d10b79)))) (q (q (q (w 0x804149827e8b7b 0x15d42bc86549503 0x43c15d83069507 0x10ac2278490950b) (w 0x1dfa543c47708f2 0x1b42df46a38d46 0x202c29288ea8eff 0x99c13785be9513)) (q (w 0x15dc22c85d29517 0xfdc1fd8490951b 0x2a462068476951f 0xd3e1a981ef069d) (w 0xd460f681f306a1 0x1e0a1a9c79d0f0d 0x1ec638a87878f62 0x198a549c9e5077d))) (q (q (w 0x1eac37e4a9593ca 0x11ec23b4a978f0a 0xb84173836c9533 0x1e6651187989537) (w 0xd7254ec715077d 0x2a861df8a9f9382 0x1b6c551c7a30d21 0x18ea552c1e5000a)) (q (w 0x182431e4aa78b32 0x2aae277863c9553 0x1e12556c6071069 0x1e0c2f947858f56) (w 0xc743f447838d52 0xbbc4748a270352 0x2ac60d487e6955f 0x12556caad106d))))) (q (q (q (q (w 0x2982348c6930d22 0xec23b4425884a 0x2ace30385f48d27 0x2ad617b895b0c81) (w 0x109623c842508e9 0x2ade40481a10f89 0x2ae618b83190fe9 0xefc55dc9c106bd)) (q (w 0x2afe1da83d4957b 0x1c32560c31710cd 0xc7455546a78d4e 0xbdc078819c8e1b) (w 0x77c2b985669557 0x2b0e4b287a68acf 0x2b16035806d0b81 0x2b1e03380690b81))) (q (q (w 0xa02564c9490c81 0x9f2565c1fb046e 0xdcc33b4acd8492 0xc644104acf8c0a) (w 0x2b4e15185f695a3 0x2b561df89ff05e9 0x19da56bc08f038d 0x181433b4ad985ca)) (q (w 0x19e4175867295b7 0x99c135827c95bb 0x2b86112827c95bf 0x2ac2571c2a306b9) (w 0x2ac61778a19063a 0x1cf639187a30e79 0x1cda572c6050c79 0x166432047378f46)))) (q (q (q (w 0x2ba61cb867695cf 0x11da575c1fb05ed 0xc744554aed8ab6 0x2bc61c1880295df) (w 0x11d2579c4bf0801 0x156c3404af5813a 0x2be60f9829895ef 0x100257dc26b0761)) (q (w 0x7b41aa4afd89f2 0x196c174862a95ff 0x139431e4b018ca6 0x16b2582c6071607) (w 0x2c1e32986570466 0x592584c24b0501 0x27423c41658916 0x1f943ed80189617))) (q (q (w 0x2c363d386648fb7 0x2a8c39146a98d52 0x62551c3ed000a 0x15e458041e783ce) (w 0xaf41864b018ca6 0x2c4615e8370961f 0x2022589c4c10ce5 0x27ec2a54b158286)) (q (w 0x2c5e26285fc93f7 0x2c6632982330cad 0x133234cc69903c9 0xa0c13e4b1b941a) (w 0x2c7e4ac854a963b 0x3ec0c24b21830a 0x2c9615e86029647 0xc1a593c58f0acd)))))) (q (q (q (q (q (w 0x1eac3684b298562 0x104194812e9657 0x2cbe2b285fc965b 0x2c8c598c9ef06bd) (w 0x1bfc17a4b33827e 0x2cd61c583be8dff 0x1d324fec9fd077d 0x153a354c50b0d52)) (q (w 0x2ce62678b379442 0x24ac3a7cb2b0e9d 0x2a8a595c14d0a1e 0x100259dc49b092a) (w 0x2bf227ac4fb09ea 0xbac1b544f389e6 0x25840c34afd85ca 0x2cf609f818492c3))) (q (q (w 0x166c277894b0c81 0x3ec26f8a0e9297 0x14642874b3f9646 0x2d0e38286009683) (w 0xeda570cae10501 0x11d25a2c68d0d0a 0x152a5a3c06d00ca 0x1e2a5a4c50d13d6)) (q (w 0x2d2e3a985f10eca 0x10dc34e87130e71 0x17342dc4b4d800a 0xaf42ff4b4f8872) (w 0x2d4e21d85c096a3 0xdba502ca050e8d 0x284c17a4b5586e6 0x152a5abc1851427)))) (q (q (q (w 0x133c3a2c745128e 0x2d6636c8b22928f 0x2d6e2668a0d0311 0x424507ca0f0309) (w 0x1eac3ae854a96bb 0x146432f87a98f52 0x81c19b830a96bf 0x3be077813a96c3)) (q (w 0xd2a396c72d07d9 0x257c37d4135826a 0x257e4f286648df7 0x197a5b1c47b0a99) (w 0x1a343404b6593a6 0x2da6345868096cf 0x47a3a3c7650e8d 0x1c7c59a4b6b8356))) (q (q (w 0x1c843814b6d8ece 0x100c23d84708e07 0x11d401b847096df 0x2db65b6854a96e3) (w 0x133a5b9c38306b9 0x2dc42074b758afe 0x103c2394b7788e2 0x2de6241854c881f)) (q (w 0x19925bdc9eb0a99 0x4240c249d593aa 0x1da43d1872296fb 0x1d643c8472387da) (w 0x2dfe1f686110e56 0x13325c0c22d0615 0x3541834b839416 0x2e1e1048592970b))))) (q (q (q (q (w 0xacc2ff4b898b52 0x1a243404b8b8c32 0x1c9e39383ec971b 0x264a5c7c40d0b2d) (w 0x26142cb499388f6 0xbac1b649858b22 0x2e4e34286809723 0x2e5634186150ce5)) (q (w 0x10040b2843916ed 0x2e5e09e850e96ef 0x18025ccc22b0b59 0x143a5cdc6190566) (w 0x1cac1f64b9d829a 0x180c172862c8e57 0x252431c4b9f8bfa 0x1cf639e83ec9743))) (q (q (w 0x1d323a9c7650ea5 0x42417a474d924a 0x259e4b3835c924b 0x2e8e320893b077d) (w 0xdc25d2c5b708f1 0xe41824ba7827a 0xcd432b4ba9860e 0x159e1f385669757)) (q (w 0xb22593c3e1164d 0xf9425142c983ba 0x18a62bc86288947 0xb1a315c5790c55) (w 0xf9425042c783ba 0x12961f284a48943 0xb2a109c1d90425 0x77416242cb83ba)))) (q (q (q (w 0xb0e0ee82c2858b 0x18b24dbc579136d 0xf8c4c3462d8af2 0x16b62ba85ac930f) (w 0x174a2d7c5750b5d 0x7744de45d38aee 0x2bd62a18af4937b 0x8e2585c5431615)) (q (w 0x15b42d2423983a6 0x18462b886108b4b 0x184a21bc3db086d 0x15c430746138ae2) (w 0xab60ea82ac8c1f 0xaa2155c1d50555 0x15bc2e442a983aa 0x12761ee849c8b93))) (q (q (w 0x101a0ffc1d103fd 0x75c2b0440787b2 0x158e0eb85628ac3 0x2d825d6c0911611) (w 0x28a42994b61822a 0x28a655888da8a67 0x2d324d8c1d51361 0x4c5344ab187b6)) (q (w 0x2cee1ee8b3a94d3 0x1251ac1e91469 0x1a74002469b8d36 0x1a5634a80048d3b) (w 0x792002c6970009 0x1b740f246978db6 0x1b7636f81e48db7 0x79236fc6e103c9)))))))) (q (q (q (q (q (q (q (w 0x1c941f641e58dc6 0xfb639483ec8dc3 0x175a211c7350845 0x1dec2eb46e38eee) (w 0x1b263d586c88baf 0x108a360c79d0d81 0x1e0435944238f3a 0x1b0e3b286c28d67)) (q (w 0x1ad2365c7650d95 0x1c8436246b58e42 0x1b3639086cc8d8b 0x1cba390c7a30ed1) (w 0x1e8c37347258f46 0x1a563d286948dcf 0x1b8236dc7a50db5 0x1e5400246e18f4a))) (q (q (w 0x1b763ca86dc800b 0x1daa393c7950e4d 0x1de435647298ef2 0x1b7e3bc86de8d5b) (w 0x1aea1f6c77907d9 0x1d643a546bb8eb2 0x1a6e3ac869a8e5f 0x1af2395c7590e55)) (q (w 0x1c4c37546bd8e26 0x1bc638986f08dd7 0x1c4237cc7130df1 0x1c4c34e47118e26) (w 0x7660ec80188d3b 0x620f5c1eb0031 0x76c00c41df83be 0x7760ee801883b7)))) (q (q (q (w 0x620f4c1e90031 0x206c00c4713908a 0x1d2e42a80188e6b 0x623acc85d0031) (w 0x1ff400c476590b2 0x1dae43080188ed3 0x7e200cc7b90031 0x440fc400b8016)) (q (w 0x5600a81f88023 0x15820fcc84703f1 0xf7c2b1456187be 0x15862b585608ac7) (w 0x77a2b1c56b0ac5 0xf5c38941df87ce 0x7e645c81f88e27 0x1d2a39ac8250e69))) (q (q (w 0x23143ac474b917a 0x1d9646087648eb3 0x1daa3b4c8070ed1 0x1f0c00c476b9192) (w 0x1dde0038a688033 0xd723bcc06b0efd 0x50c5b9477b8e0e 0x4400581dc8eff)) (q (w 0x1e560a68b228f03 0x17fa3cec379077d 0xf0a3d1c4a301b6 0x167c4b747a5864e) (w 0x1c7c1e0459d8b3a 0x1eae3a781868b3f 0x13323dcc69b0ded 0x1b423e1c63d1422))))) (q (q (q (q (w 0x24e4320477b8ef6 0x206e0a08b7c8ffb 0x180a422c4bb162d 0x144225ec5ff097a) (w 0x1d3c288484794b2 0x21661c4869e90ab 0x217633289f10a1d 0x21861c185250286)) (q (w 0x29a608c811703bd 0x128a58bc95f0781 0x1b3c0c34b4d81aa 0xa0c1e046cf8cca) (w 0xf0c49d864096e7 0x2ebe24986009277 0x2c8a5d8c00902cd 0xa0c2cf4bb38282))) (q (q (w 0xafc08b8306976b 0x260e14d8982976f 0x2e0a5dcc3231361 0x14325c1c6d309ca) (w 0x176431d4bbb93e2 0x1f0e07f87c2977b 0x14325dfc53f1719 0x2eec3314bc18e9e)) (q (w 0x2f0e1c181431777 0x1dfc5e2c5ef0a19 0x247c1df4bc78cc6 0x2f2e2e185b89793) (w 0x198a5e6c2a316ad 0x14941c589e793ce 0xe8433b4bcf8c0e 0x170413485d297a3)))) (q (q (q (w 0x2e0e07d8b8297a7 0x7625eac0ff0999 0xa6c4d44bd7806a 0x1f0e18e87c29353) (w 0x18f25ecc0fb0999 0x1c7c3cb83bf159e 0x1dd25edc7490e82 0x9845eec5c90e56)) (q (w 0x2cd42928a9497bf 0x2f862c285f0952b 0x2f8e17a85ef0c79 0x25ba5e1c5251785) (w 0x195a5f2c5c70b8a 0x2fa61878be78c0a 0x2f1e2928143178d 0x2fae0a085250a19))) (q (q (w 0x18a25f6c5530d01 0x2d2c2854bef85d6 0x1db428e872a9697 0x19cc5f7867897e3) (w 0x1cf639e849c97df 0x14ee29c853b0801 0x197a589c4bf1625 0x1dcc2e44bf39446)) (q (w 0x2fd6172836c8ee7 0x16e25fbc565173d 0xb643084bf98aca 0x17fa5fdc6390c82) (w 0x1ea43314bfd8c3a 0x2ffe4f0854a8f53 0x10a42c94c01877e 0xe5c1b744298b2e)))))) (q (q (q (q (q (w 0x30161bc89fa9807 0x152a603c2eb0c59 0xb8c1634c098a56 0x30361b8836f1817) (w 0x17fa4eec9dd0309 0xdba607c61d056e 0xc1a608c24d02b2 0xc944da4c1381ae)) (q (w 0x179431d4c158516 0x305e1b986628bcb 0x17042dc82430ba5 0x306e121836e9833) (w 0x30763688a5717d5 0x8e260fc2bd0609 0x1a02610c6dd0dda 0x1a2c1ea4c238d06))) (q (q (w 0xe0c4ea4c25866a 0xb841644c278a56 0x844614c30d0616 0x134c2a74c2b8232) (w 0x30be2698656985b 0x1002618c5a70b21 0x1332619c4ff09ee 0x115c48b4c35966e)) (q (w 0x2fa41df4457897e 0x19e248bc37b0cc6 0x10025f4c5cf1516 0xefa61bc6790b9a) (w 0xdec1e04c3986f6 0x173c1cf86789877 0x30fe1cd8676987b 0xb1a620c6830c46)))) (q (q (q (w 0xb1e1b5836f01ae 0x195a621c2bb0619 0xbac3154c45865e 0x173c1d78678988f) (w 0x312e19c865a9893 0x159c2dc4c4d8b52 0x31461bd89fa989f 0x3112629c3770d2d)) (q (w 0x2dec2854c458c32 0x315e549866298ab 0x316615e824306d5 0x61262dc26f0ced) (w 0xaf41b64c5d81f2 0x186415b860098bf 0x1c8e391856298c3 0xf523d1c7a30bf9))) (q (q (w 0x1c8434b4c638726 0xe0c5e34c658ac6 0x319e11885ac978f 0x2ac439983e9080d) (w 0xac03080bf0d3a 0x1334265850b0a1a 0x1cce10b896e87d3 0x3152634c06306c1)) (q (w 0x1cdc21b4c55886a 0x184a635ca2d0e6f 0x31b62f885f705a6 0x1e3c3b68c6f8ac2) (w 0x2f52638c3ed0e56 0x1846354bd589be 0x31ce1728b9080c3 0x1334265802b080d))))) (q (q (q (q (w 0x18e42ec865e8057 0x12641f44c758c0e 0x31de033847487d3 0x313e21a857b189d) (w 0x1d7c511893918e9 0xf0a63cc5490eba 0x2d9263dc6410bc2 0x181c63c854b0bb6)) (q (w 0x274e4e9866296cb 0x152a63cc6070cc5 0xfdc29e49499292 0xa1c145869e98fb) (w 0xbd2640c3c318ff 0x4240c44c838bde 0xfa4627850a990b 0x313e4f487410932))) (q (q (w 0x11d2643c2cf1361 0x127c2004c89886a 0x1cac3c8860e9917 0x11462288af2991b) (w 0x12be16e84af1919 0x17f2579c43b08e9 0x12bc32f4c8f8c2e 0x181460b44af8cca)) (q (w 0x324621c8470982f 0x1402499c9330ecd 0x198a649c3f507f6 0xb041b84c9586f6) (w 0x1d044f483e8992f 0x14321f4c54b0eb6 0x305c30047ab8f56 0x176c3324c1786da)))) (q (q (q (w 0x326e2ea83e89933 0x313e2a58c4f0eb5 0x17fa64ec72b0f21 0x13742a74c9f8536) (w 0x328e2018a989943 0x1652652c211171d 0x1652653c211081a 0x10bc4c24ca9844a)) (q (w 0x2e842a74cab8b22 0x28b4392802a9743 0x32be3a3878a995b 0x196a638cc71195a) (w 0x30c2658c5a90692 0x11642004c318812 0x32d620584769967 0x132a65bc4990999))) (q (q (w 0x181c4fe4cb98932 0x3ec24c8b5a9977 0x142c52c84d0997b 0x15842d08bf0997f) (w 0x1e5c2f8863918ea 0x1d0c3a087851446 0x10f464884031972 0x2fc624c857b0c0e)) (q (w 0x295263ac9ed06bd 0x188c32b4cc18d0a 0x331631186769987 0x19da663c0f90dfd) (w 0xd1432d4cc98c3a 0x3336260862a9997 0x2f92667c52b0f51 0x1432668c60d0c16))))))) (q (q (q (q (q (q (w 0x15944c24cd38286 0x18b40f985d299ab 0x3540ec46698cd2 0x181c4f34cd78072) (w 0x336664c854c93cf 0x219a66dc5d510ed 0x21dc1bc820f1342 0x336a66ec5d50782)) (q (w 0x3374141827f041e 0x33762a787670e3e 0x73a66fc28304fd 0xdbc4334ce18162) (w 0xe843ff4ce386e6 0x339628c851b10fe 0x3142673c0931075 0x92c2df4ce98a32))) (q (q (w 0x33b62ea887899d7 0x2ce44374cef90ee 0x11d423c847b0806 0x19fc0ce80f10876) (w 0xde414189fa99e3 0x1ffc433827d0a36 0x33c40a9815d00d6 0x153a673c83b19ce)) (q (w 0xdba678c3271266 0x2f44fb4cf3848e 0x96c09484b105ae 0x5cc0b8850d0436) (w 0x1b344f483bf0782 0xde43b3875b0e3e 0x153423d8b468253 0x219c28d8ce70252)))) (q (q (q (w 0x4f40a9815d0ffe 0x20ec33f88731072 0xb3c1698c5685af 0x126434182ab10fe) (w 0xfb44378a1f0dea 0x1434063843f0952 0x25944f4835d0a1e 0x1bd620c887310d6)) (q (w 0x96c22484b10dc9 0x12c60b981710436 0x1c5436383bf0782 0x20e443581430dea) (w 0x20ea363c41910e6 0x170c2df46e582a2 0xf0461d8ce28deb 0x2db62958b6c93ef))) (q (q (w 0x1814671c60110f5 0x1a0c3428a1e99eb 0x33e60d287fe99ef 0x315a67dc32710f9) (w 0x1f741938bcf19ea 0x33f6124837099eb 0x33fe43e868310fd 0x30ea680c3790781)) (q (w 0x1702681c51913c6 0x1aac0224d058aca 0x12ac11184450dc2 0x4bc2a7854b0836) (w 0x277c26686410c7a 0x1c743a089390d82 0xc9c1e187150e32 0x137c439886b10fa))))) (q (q (q (q (w 0xa5c13f4d0790de 0x21c4342887e9a13 0x1992685c51b0a4a 0x8dc13e4d0d8706) (w 0x3446353835f1a1f 0x219c1bc8283027a 0x6b443481a10ffe 0x33fa689c7bb013a)) (q (w 0x153c2a684ef0a56 0x179c295866499ff 0x21c4341887910fe 0x1ffc4338379035e) (w 0x1eec0d688690342 0x2b322f3cd130f5e 0x345e04e8d158506 0x59a68cc09d19bd))) (q (q (w 0x68400380091a2e 0x13bc43e4d178f76 0x1d9c67f854b0bce 0x345c16b815b1a26) (w 0x21a40d788711a16 0x1ffc0d387dd035a 0x21ba2f3c7bb0342 0x342c6028cff89be)) (q (w 0x6bc438815b10ce 0x69c3ee81ad10d2 0x179c3dd81a10ffe 0x33fe67f87dc9a27) (w 0x1eec0d78871034e 0x199412486f49a2f 0x21f4341887f0716 0x288c28784350f4a)))) (q (q (q (w 0x1d6c3ae871f13d2 0x59c68b854b0ece 0x69c3ee813d1a16 0x1c2f381a10ffe) (w 0x6b44348d1305ae 0x179e3dd81af10e2 0x1e963b382831a21 0x344e1bc854b180a)) (q (w 0x344c36381290a99 0x1ffc4338d0b06f2 0x21cc41c815102b6 0x1b1e2a2813d013a) (w 0x1534689c48310f1 0x15c2e28b3a9a2f 0x2d04332850d02e6 0x1b344f48a230716))) (q (q (w 0x345c3b3875b0eba 0x2cee00d88731072 0x340c3ff815510cd 0x21fc43c828d1676) (w 0x344c4378cf709b6 0x1b1c16b85e7027a 0xa2416989b09677 0x3144331835d050a)) (q (w 0xc9c49e4c5186f6 0x21fc341887d10f2 0x2d2424d849918a2 0x5540cf88670fba) (w 0x1c7c2f3813d10e6 0x1d7451187670d4e 0x337249ecb3b0a96 0x179c04e88790906)))))) (q (q (q (q (q (w 0xb5c437893d0ffe 0x1e6a16bcb3b0d8e 0x13bc193828d1266 0x1a0c3ee887d10f2) (w 0x14643ff887f033e 0xb5e2f382d70a36 0x1b1e2d085a317c9 0x287c5fb8c4f10f5)) (q (w 0x2a3c248845910de 0x175443b84751236 0x19fc41c886b10ea 0x1a2c2a2809f013a) (w 0x1434249850f086a 0x15343ad89e9027a 0x14642f388790906 0xb5c434868710fe))) (q (q (w 0x1bd41b3860085af 0x199421a84930c0a 0x288c287850d0cc6 0x1c5438b887b13d2) (w 0xa3409e83c1179e 0x5a40b3838b1a16 0x1a1443f868910fa 0x1a3443485e710f2)) (q (w 0x2400382d710e2 0x24ce16b887119f2 0x30ea372c1530dc9 0x219c37a893d92be) (w 0xa340ae806b00da 0xe2c68585e710f2 0x1a1443f868d10d2 0x33d24afc2d710e2)))) (q (q (q (w 0x20ec06b80d90356 0x1ffc685838b12be 0x21fc344887d0dca 0x179c43c828d0d0a) (w 0xb5c438868d10d2 0x181c67142d79266 0xe0c66785e78c0a 0x354069836d10ce)) (q (w 0x21f4343887f079a 0x21c450e81a30ffe 0x19fc16b819d0d1a 0x21da372c68b013a) (w 0x38466a869b080a 0x10c211812b0806 0x21ec36381e50822 0x181c30685c719a2))) (q (q (w 0x21d466786650c16 0x1d7c439883910d6 0x1b14596875d1446 0x21e424185510ece) (w 0x21fc0d187ff0a56 0x3c40d487dd0d0e 0x287443e81ad0f76 0x1a2c0ce868d10e2)) (q (w 0xe0c04e867f05ae 0x20ec0288cf310ce 0x68c3ff83cd0dca 0x10e16b868710fe) (w 0x10c070c03904fd 0x19fc16b819d07a6 0x165466d4043813a 0x9fc13282990462))))) (q (q (q (q (w 0xec01c80430502 0x27433f82d7033a 0x2a62095c879013e 0x19fc16b819d0076) (w 0xe2c1e04405813a 0xe468c804310d2 0x4ac3dd81a10ffe 0x10142a787670e3e)) (q (w 0x21bc08887dd09be 0x27433f82d7033a 0x21fc3418d06880b 0x3c40958d19080a) (w 0xe400d804310d2 0xb5c0ce81110fba 0x21c2095c09d0cfe 0x67401d812b15da))) (q (q (w 0x4ae04e867f05ae 0x35406985e70c79 0x674437811f09ca 0xf1438c89390256) (w 0x1f74344887d064e 0x1eec43c828d0356 0x1a1443f838b035e 0x6943ff804310d2)) (q (w 0x101604e867f05ae 0xdc2211c67f15e5 0x14644384551849a 0x1b1e4a385e7880a) (w 0x1eec28d81a10ffd 0x2ce424c8483197e 0x3c45a1887910f6 0x35421a84770806)))) (q (q (q (w 0x21bc26f847501a6 0x4343ee840510e2 0x67409584231076 0x1b9604e867f05ae) (w 0x137c37286c710fd 0x20ec08687dd10de 0x3c423b84030846 0x27433f82d7033a)) (q (w 0x108e20288710256 0x305c3028c9510cd 0x10c43482d70c02 0x1b1c65b887a8d8f) (w 0x1d7443787411446 0x35406985e70eb6 0x6740788ce70a9e 0x21a404e867f05ae))) (q (q (w 0x1014438812b0086 0x33fa363c42308f6 0x14ac4f946e5821a 0x67c3dd87ff051a) (w 0x2f943324933834e 0xefc1e0821b063e 0x1d9c3ae871f1446 0x21cc41c886b0a9a)) (q (w 0x101443889330fba 0x13b4274804310d2 0x21c443c89330fba 0x24ce0218869080a) (w 0xdcc1bd8cf310cd 0x1b9441d85e71266 0x19fc16b819d0d8e 0x4ac0218869013a))))))))) (q (q (q (q (q (q (q (q (w 0x108c23d840510e2 0x180424c887a8bcf 0xc9c266863d0c0a 0x1f7443787411272) (w 0x354069875b0ebe 0x2874673854f021a 0x179c43f868310fa 0x674078842308f6)) (q (w 0x21a404e867f05ae 0x1014438812b0086 0x13bc1938c008087 0x153423d8b708257) (w 0x5140a4869c85af 0xefc16c8662880b 0x2aec61d4423870a 0x288c64c45e786f6))) (q (q (w 0x27dc1b7871706e6 0x143c0a688670492 0x1b1e021881d0ea6 0x30ec4fb824910cd) (w 0xdba363c6c70e3a 0x9244fb46e58492 0x340c3b388670e3e 0x21e4363c6c70a9a)) (q (w 0x2692499c4350a32 0x1a5c43d86910036 0x199410d860704ba 0xdc41b983bf0cc6) (w 0x20e4435886d06de 0x1d74511842310e6 0x24cc12487670e3e 0x51c0a5813d0876)))) (q (q (q (w 0x10d45a0814d10ce 0x10c40e875b13d2 0x21a41ca86e49267 0x5343ff88671266) (w 0x20745a0813d0282 0x1d6c4f484350086 0x251e047827c9267 0xf04141828d0f76)) (q (w 0x1c7c124836f06e6 0x1a1c43488790ece 0x219c499887f172e 0x10d43ad89e9173a) (w 0x2b32499c043103a 0xa0c14687bb011e 0x21fc5a0813d0d8e 0x1a2c341887910d2))) (q (q (w 0x2e74433893310fa 0x10c40e875b13d2 0x52c34d46c7886a 0x14c42004933828e) (w 0x146c60245318a6a 0xdd418f83be8a6b 0x24c621c893092bf 0xdbc4f9c2e306e1)) (q (w 0x54008883a93ef 0x181c2f84a1d90ea 0x145c3a08cac9677 0x21bc3ad84990a2a) (w 0x21ac04787bb0f36 0x31c25b8c5d510e6 0x126428a85170c5e 0x11cc2d8886f17de))))) (q (q (q (q (w 0x144c439886b16e2 0x2dc643d887f0baa 0x2a416a825f071d 0x1c441e183c1129e) (w 0x1cb438f86d90d6a 0x145428b851b0ece 0x1eec3cd8483051a 0x2074434807b011e)) (q (w 0x2dc402186871312 0x175443b89430b22 0x21b428c887f10f2 0x134c439886b10ea) (w 0x109c217841107ee 0x1b1c2a4425f8856 0x21ac1f4886e85ab 0x21dc4a1887b1072))) (q (q (w 0x109c217825f09a6 0x32f443d425f99da 0x27443b881d1286 0x25c403d88790baa) (w 0x13ec29f87dd10de 0x10bc213825f10e2 0x134c43a886d07ee 0x10ae28d8b4884bf)) (q (w 0x17f227dc00b1439 0x1e8a35ac4c10972 0x159466a86b50c96 0xe8433c47119286) (w 0x1ffc4a785cd10ce 0x146428d86d910fe 0x153c64d87670a26 0x21bc43887bb0906)))) (q (q (q (w 0x14fc03d808f103a 0x10e423884731616 0x219a4c4c83910d6 0x21fc4a7867719ca) (w 0x326c3b385190db2 0x1ec04787bb0f36 0x150c40e883910d6 0x2dc6437853f10e2)) (q (w 0x16d41d68ae109f5 0x1ffc58986771892 0x21d428c851b10fe 0x11cc64d84c1097e) (w 0x14fc438886f16e2 0x130425f883910d6 0x1c4443d89890802 0x97c26985d510ee))) (q (q (w 0x1a0443c886d10ea 0x2dc628c83e89313 0x2e5e3cd85190d8d 0x13d44378cbd0fb9) (w 0x2fbe269887510da 0x4f42db83a106dd 0x61c3ff8cab10ce 0x1b646858683129e)) (q (w 0x2e5c3b386c710fe 0x21ec5f788710f36 0x21d42ea88770e22 0x10c40e825f09a6) (w 0x19fc23b807b08e2 0x1eea363c8791312 0x19fc23b86c7011e 0x9fa363c3fb1312)))))) (q (q (q (q (q (w 0x32442004711810e 0x21b44c4867f0d8e 0x2712363c25f10ea 0x156436349898086) (w 0x2e5e2b385c08ab3 0x1ffa5f7c5650d69 0x1f741b983ad1666 0x174c50e84f70cee)) (q (w 0x83c13482370b5e 0x165c2dc85c10456 0x1b1c22b825f0b22 0x262440e886d10ea) (w 0x21a250ec4c107f6 0xa0c14b87670b3e 0x16cc1b9827d0a9e 0x11ec2698b130cee))) (q (q (w 0x1304436887508ae 0x15244f5850c9667 0x21fc5998490982f 0x53450e8c170a32) (w 0x12641fd847b04be 0x33b443b8bef10f6 0x1564438846308ce 0x134c3638989103a)) (q (w 0x174a50ec68110de 0x170424882911666 0x219c1248a4904fa 0x1564438825f143a) (w 0x1a04233846307f6 0x2ac428844638d8e 0x21ec08184678932 0x1f403f8bf910de)))) (q (q (q (w 0x219c4a7892b029a 0x1d6c52486d913d2 0x17543cd88770ece 0x116424488790f76) (w 0x21b42008987087a 0x97c269883910ea 0x12264c4881d0d8e 0x12424c3c99f10cd)) (q (w 0x287633f8479011e 0xb56269851905a9 0x9f43b383731769 0x16c42db854f0cf6) (w 0x1a0c3438cab10d2 0x175443b82d510fe 0x118c50e846510f2 0x21c424483fb0982))) (q (q (w 0x11ec12f84d30ab2 0x21b443a86c708ae 0x126458d892a85ab 0x11e2232c86708c7) (w 0x12e42514489812a 0x1b1e22c85be8ab3 0xb5450ec58f0501 0x175443b824b0b82)) (q (w 0x32e258dc09510f2 0x84c1404b33966e 0x2ed61258b3795c2 0x211a50eca1d0b81) (w 0x10ec58d48478932 0x305e28c85489637 0x1464302867d10fd 0x14342f883730a26))))) (q (q (q (q (w 0x1a9c52b878506be 0x32e424c87490e86 0x1a0429f8871029a 0x157c43d823710ce) (w 0x16e45fc85bf1492 0x2bd440e886f0806 0x1a042378280989f 0x296a628c5b30b1e)) (q (w 0x5252dccb90932 0x192c30c8593040a 0x146452d887b0f46 0x14fc4388c93029a) (w 0xfec20184d310ea 0xb54206883b10de 0x92443386811636 0x173443f8c510b82))) (q (q (w 0x2bd440e8c4f0ba2 0xb542698cef0872 0x2fe4599887a8c97 0x11ec0b2845910e2) (w 0x10e4677886f0c96 0x134c43a886d07f6 0x313a22cc2d50806 0x146423d850b086a)) (q (w 0x6f4434464b982e 0x1f74303863d064e 0x21c427984f510fa 0x1d0c52b84990c96) (w 0x32e43a087970eb6 0x21fc16a840309a6 0x97c22c84011626 0x1ffc677886d10ea)))) (q (q (q (w 0x1264589887f17d6 0x100465c874314ae 0x21b443a825f08b2 0xb54201887b09a6) (w 0x41c02e8ab08c97 0x6140c380b50a42 0x4f441d8a5b0a22 0x9bc43b817d081a)) (q (w 0x21e42e985d504e2 0x20e432e8beb0ffe 0x126426184bf1636 0x1d0c52b87490db2) (w 0x97c22c84011972 0x21ec269886d10ea 0x21bc32582d50806 0x2ac4083892a8c97))) (q (q (w 0x14441af844100c6 0xe84433814d14b6 0x1a9c36c84991072 0x32e43a18a570e92) (w 0x1f72599c37310fe 0x146c43884f51646 0x2ccc3ff814114b6 0x21dc206883b016a)) (q (w 0x21fc33b88790baa 0x32e43a486d90c96 0xb5420184d310de 0x100426084bf1636) (w 0x21b443a825f08b2 0x271440e464b90f6 0x14642a5464b8c96 0x2cce01e828094b7))))))) (q (q (q (q (q (q (w 0x10043258bef19dd 0x1164436887504be 0x192e2f58b2688b3 0x159428086470f45) (w 0x6cc282450197de 0x1ffc3cd86830f76 0xfa428c8d0b10fe 0x1d043ad883910d6)) (q (w 0x1514280887b1972 0x21bc269825f08b2 0x100c43c85d510ee 0x261c3a4450185aa) (w 0x11d42658cfd00f6 0x10e424980db01b2 0x21b45f7840117ee 0x100c12f84d310ea))) (q (q (w 0x155c021881d0cfe 0x20ec43786890d0a 0x21e42ea8877081a 0xb5422c850110e2) (w 0x25743ee40439636 0x2fc43a084f50f2e 0x21ac43a886d1972 0x19fc20184d310e6)) (q (w 0x21bc34688690aae 0xb5443c85d510ee 0x21fc021887b0c0e 0x21c4344887d0d0a) (w 0x274a021c4590a02 0xeb433b425f8c0e 0x1ec07d8a6285ab 0x1406102859288b3)))) (q (q (q (w 0x11da282c37b1975 0x12e45a64557813a 0x144452c84ca8c8f 0x261e15b836a92bb) (w 0x13ea4e9cc9d17f5 0x23c13f44fb90ea 0x2fe42b28bd294c7 0x2d36318865e9637)) (q (w 0xdaa5e9c20504f5 0x61a5f8c36f01ae 0xa8c2f94bfb8282 0x17c454b82f6982f) (w 0x194c32d8605061e 0x16640fd8ab4952f 0xf02627c5910b2e 0xc5c56a4c519576))) (q (q (w 0x31c617183b695ab 0x28041e14c9384d6 0x325606981dc9403 0x180c2fe82e50585) (w 0x32761238c0c9937 0xa02655c20d0615 0x2c2a656c1db03b2 0x2802668c3e107c6)) (q (w 0x120c3e24a01862e 0x19d422e853c99b7 0xa8c2fa4cdd8cee 0x1bd621a86f499c7) (w 0xbca673ca8311f5 0x15ac5524cf58546 0x121c1794cf787be 0x9c40384cf98e2a))))) (q (q (q (q (w 0xdc2cb4cff84d2 0x120c4844d07806a 0x1c007811e9a17 0x322623d8c889a27) (w 0xc2c18281191929 0x1e663cc86609a2f 0x180268cc60111cd 0xdf41ad4d1b81aa)) (q (w 0x18543d1437d853a 0x19d268fc6b51a3b 0x15d43c085cf073e 0x2c6432989bd05c2) (w 0x36c68f86830cae 0x18542ff85fd07ca 0x16ec22985c09a3f 0x348608484cc88a7))) (q (q (w 0x1e8a691c38b1015 0x341c13e4d258d6a 0x17041b7806d03ba 0x2c1c2dd826d04de) (w 0x2c6417087810486 0x17fc06d8657137a 0x3494329857507ca 0x42437f49bd8bfa)) (q (w 0x26f41fb87a28dff 0x1f3c14b88a8937b 0x440058758960f 0xa3c0054d2591ee) (w 0xa3c3c04d278526 0x2c41f4d298526 0x9ea695c88d0022 0x4400581db03b2)))) (q (q (q (w 0x2fc439a4d2d83f2 0x9ec0328bd69a5f 0x546954bd784fa 0x34c60ae836e9a57) (w 0x34b2699cbf117ad 0x34cc1b74d2d802a 0x34b469ac23b1a67 0x1cd269bc825105a)) (q (w 0x54416800b0022 0x14643524d39905a 0x19d426286288d4b 0x1e663cc863a8c53) (w 0x2c00880151085 0x12f44db4d3b9146 0x56c0ce49b78bfe 0x25c0f54d3d821a))) (q (q (w 0x181c5e14d3f8122 0x252431e4bc38932 0xdc4133836c9293 0xfe206803e9a83) (w 0x164a6a1c5650b2d 0xb9c1b54d458aca 0x8b4113827a9a8f 0x173c3148c3c9a93)) (q (w 0x100c2cb4629873e 0x352e1cf82c6987b 0x19ca6a6c4bb0945 0x8fc1404c5b98b6) (w 0x35462e785ba9a9f 0x2b7c1b74d53847e 0xb846a34d558476 0x146428d88169a8f)))))) (q (q (q (q (q (w 0x5740ad884e9aaf 0x120c4a54d599112 0x222428d88009297 0x357604b819c9ab7) (w 0xdba6afc20b0619 0x185433a42418482 0x1d163a28cb69ac3 0x541c882b506d1)) (q (w 0x358e13a828f0526 0x2eba6b2c2490b81 0x355c5444baf8c0a 0x359e1248d489513) (w 0x341c6b4c20f04fd 0x1c4610187109ad7 0x38267cccf90779 0x35b664a80e18066))) (q (q (w 0x2e626b7c30b060a 0x35c632a8657085e 0x13041fb8b990cb5 0xdb26b9cd710c56) (w 0xb941758afd00d6 0x9a4136827a9aeb 0x35e62c6827a9aef 0x250a6bdc3450ca9)) (q (w 0x34e26bec42f084e 0x15942fe8619040a 0x36062d485009aff 0x360e2b286191a72) (w 0x36162b283fb0f45 0x347c1598b891a71 0x1cd421d8d851636 0x15946c185ff01b6)))) (q (q (q (w 0x10e46454b89881a 0x9a41228bf90e6a 0x103441688251712 0x127c39a42458812) (w 0x1704229843b0802 0x15944168825048a 0x164a122c409081a 0x17446bf8d390b52)) (q (w 0x1864200843917f2 0x209412285fd0c2e 0x9162048565105a 0x143426b84e100c1) (w 0x1d044f484cb0a16 0x1fe4292865f0f4e 0x20ac41180d902fa 0x18b41758493104e))) (q (q (w 0x128c06787a30c0a 0x117c2e68837173e 0x10e45fc85c308ba 0x159441683fb087a) (w 0x92c2e04061906a 0x127c39a80cf8876 0x5f43fc44d78aca 0x174c430827104de)) (q (w 0x9fa5c4c8370b86 0x34e410285930462 0x207c5c48a51047e 0x10ec39a89a501ae) (w 0x186c58d843508d6 0x135c2fe861f098e 0x1842008845097a 0x20942068409048a))))) (q (q (q (q (w 0x1862018565105a 0xc2a122c4e50f85 0xfd458d44c78ca2 0x1cd226bc61d0b5e) (w 0x17f42ff80db041e 0x1f0a5c4c6190f87 0x16d469c8b8909ae 0x15942cb822b04d2)) (q (w 0x135e12580611286 0x50c28c89d90ff1 0x20a24ecc5110a16 0x18ec26e831913f2) (w 0x27643a889390c72 0x25cc41382450fae 0x124c66b8307103a 0xba430e8b9f106e))) (q (q (w 0x20d4302861f05ca 0x20b44128b890f86 0x250c2cc85650b2e 0x2fe421a824b00c2) (w 0x8fc69c44d789ae 0x15942cb822b09ae 0x19e226bc0611286 0x10ec39a47c38a26)) (q (w 0x17040308597041e 0x33524ecc56509ae 0x10024fcc3f70c2e 0x173c4fc8b9f0b4e) (w 0x36c15c85fd1a72 0x165c115882d104a 0x114c2dd80611286 0x27664ec856509ae)))) (q (q (q (w 0x27e669c85cf0c59 0x27e40f9861d0ba5 0x17fc25e84010b4e 0x135c2dd845313b2) (w 0x1844a185970456 0x18641688250aca 0x14fc247808f08e9 0xc140438c9489af)) (q (w 0x19f24ecc27f0616 0x32fa4fcc53b075e 0x13943ef4b898932 0x13943ee4c8b912a) (w 0x12646694cbf90fa 0x10b621685ae99ab 0x35fe3ed84e50ed5 0x360e26e84e50fd1))) (q (q (w 0x360c3fa84df11d1 0x233c27787e69b0b 0x17ec06d82c89b0f 0x361c46d45fb85ca) (w 0xb941824d859b0a 0x1fcc26f88e69b13 0xa3c1d483d49b17 0x363e033827a9b1b)) (q (w 0xb226c8c28f1a71 0x364e185830501a6 0x1e26c7cd8f04fd 0x184419407988be) (w 0x32dc65785f69b2b 0x8ac13f4caf8932 0x140c3294d978462 0xfe42bc83ff0aea)))))))) (q (q (q (q (q (q (q (w 0x366e66881d89b33 0xdb41b782471929 0x1ce637887389b3b 0xbb26cfc24915f9) (w 0x198c06f829b0c0a 0x1c1c511817106ba 0x140a06fc3830d92 0x335a6d0c3f507f6)) (q (w 0x15d45cc4cd787ca 0x361e6c18d869733 0x3582228c3e308a1 0x543c04d618d06) (w 0x36363438d8c8f03 0x18a267bc1d719ed 0x29f45cf462983e6 0x1cf61ee873c973f))) (q (q (w 0x3232615c0091855 0xf6c6354c8d8ae2 0x35c65418d7098d7 0x2dda4fcc1f513f1) (w 0x15bc5f24b778a7e 0x16762b6859c97cb 0x47608e80090241 0x2eaa090c1f90f01)) (q (w 0x3c64e47818d16 0x4a60a181289757 0x1600286b10101 0x17fa358c88d1a55) (w 0x30a264ec4bd0c5a 0x240af4d2b8416 0xe2c62b415f800e 0x2ec60038bb09b47)))) (q (q (q (w 0xf526d2c3a507a9 0x36a66968da78656 0x36ae198832b1a59 0x36b600980171085) (w 0x23726d7c1171651 0x36c640488cf184e 0x35c26d9c0330615 0xafc1864db5841a)) (q (w 0x8f40f44db7822e 0x36b415982bf1a76 0x36d66da830a9b5b 0x11d4201843512b9) (w 0x36ee0358bd69b73 0x36f62c984290b5d 0x1e8a6dfcdaf0029 0x17434d4dc1908a))) (q (q (w 0x345c10581d89b87 0x45c08c8cac9b8b 0x26c04a87349b8f 0x372e01d8c949b93) (w 0xc12349c09b0d25 0xe0c63c4dcd992a 0x16ec22985d29b9f 0x374e00a8cac9ba3)) (q (w 0xa4c0fc8d270022 0x543b54d27851e 0x375647d800b0022 0x304a6ebc689113d) (w 0x10ec2124c13822e 0x292a6edc0071bb3 0x2746e28dc71826 0x233a6eeccd11827))))) (q (q (q (q (w 0x37864738ddf996e 0x23726f1c1b111cd 0x5826f2c8d90c0e 0x27c43314de781a2) (w 0x10c402749f197d6 0x10c604780b2809f 0x37a61c983911a59 0x17c26f5c2bd136d)) (q (w 0x540ef4ded8932 0x37be2b9800b0022 0x7626f8c2af0241 0x7e40088df3802a) (w 0x318e1478c629beb 0x37de48686071211 0xf526fcc5251025 0x1b7c3874dfb84e6))) (q (q (w 0x37f6303887c8e1f 0xd146ffc29307a9 0xdbc03681609c03 0x3ec65b4e0397e2) (w 0x381e1248d329c0b 0xf9c1f183f11831 0x2a342c784729833 0x37c41ce836e9c13)) (q (w 0x21c1404e0b86e2 0x383e06883709c1b 0xc1a708c03b0615 0x384e15e8c1f0072) (w 0xe41038df1060d 0x38063458e009c2b 0x1cd270bcc7f0e59 0x139465b4e1980ca)))) (q (q (q (w 0x3876241894c9c37 0x11ca6d9c0351b65 0xabc315440b8816 0x19456f4e1f857a) (w 0x82c1404e2186e2 0x3886710836a9c47 0x3862712c2bb06d5 0x9b42dd4e198066)) (q (w 0x8c46de4e279ba2 0x38ae10683049c53 0xc1c18582091be1 0x14345d786629c5b) (w 0x97e12f854a975f 0x25cc717c29317a5 0x34e41ab883112a6 0x196a718c3930722))) (q (q (w 0x16a4666c655199a 0x9247174e33868a 0x139407f8ab49c6b 0xa8c17a4ab5863a) (w 0x351c6a48dee9c6f 0x35ec19f8dee9c73 0xce46f74d7b8caa 0x372c1824e3b865e)) (q (w 0x165c53a82331c5a 0x2d426e5c2090b26 0x543ed4b919722 0x1fb400587ed0022) (w 0x38f6100830a8fdb 0x8ec5f84e3f866e 0x5400581da9c83 0x391615883049c87)))))) (q (q (q (q (q (w 0x1952723c3530da5 0xe5c1b54e498c2a 0x39361cb86749c97 0x393e0fd823704f5) (w 0x394608480f90fcd 0x4400a800b109d 0x50c0a687f89ca7 0x395e0a088009cab)) (q (w 0x1f7c40f80fb110d 0x1f7407d886e9cb3 0x4400c4e5b9ca2 0x394e4708e529cbb) (w 0x4400a800b0e95 0x546924e5f91de 0x25064a08c5c9a4b 0x3172730c10905ed))) (q (q (w 0x45464a4e63827e 0x90c6a84e65860a 0x37ac3248b509aa3 0x38e4135827a9ccf) (w 0x39ae18b83be9cd3 0x181434f85c70cc1 0x157c2b185ff0ede 0xd7402f82388ac7)) (q (w 0x346c1834e6d86b6 0x325468d4e6f857e 0x117e22f85d29a37 0x332a738c3350609) (w 0x762665c68b0b52 0xe41758d75125e 0xb941748305060e 0x39ce2a188289aeb)))) (q (q (q (w 0x198a671c49919c5 0x288c1ae85f50a0e 0x39b273ac7070f0a 0x177414386611586) (w 0x1be43c94ac386f6 0x1be616982ab0c1e 0x152c617c605185d 0x15d43294e778cc6)) (q (w 0xbec13d4e798af2 0xfcc5cf4e7b86d6 0x27c21f9c3e707ca 0x18024f8c38b0a4a) (w 0x1a1c7264b9f857a 0x345e6c78d169c9b 0x143a57fc1f315fd 0x280c1864c7598ea))) (q (q (w 0x24744b2818501e2 0x257c1aa8715044e 0x4941a782cd06ea 0x3940984e7d8772) (w 0x1a4439686b7083a 0xd7c2a7805b0d3a 0x259436089df030e 0x146c28b8515123a)) (q (w 0x4ac38a87190e3a 0x4c607b80f3077e 0xd5420d821512dd 0x19dc30282e90c86) (w 0x153c28985170a2a 0x1c7449c89df0a96 0x18bc187867f0e32 0x2b9433b46438772))))) (q (q (q (q (w 0x2b96187867f0a26 0x1a5c35782890101 0x3dc02e86910d2a 0x6140c38b9d01e6) (w 0x1d9c3ad86d913d2 0x1ec13f40f78a96 0xd540c382271cff 0x19dc3d082e90db2)) (q (w 0xa0c07b851315ca 0xddc46e86430786 0xc3c33f837306f6 0x22bc09283b90c5e) (w 0x61207bc84911a2 0x4c44904643923a 0x212446780f7077e 0x4946c388af11a2))) (q (q (w 0x18bc187814d1cfa 0x213423f897481ef 0x1ab436f83ed008a 0xde41bb80e50d72) (w 0x108401080bd07ba 0xf0c2b6821f096e 0x4b426684cf077e 0x1c54320863d025e)) (q (w 0x247449c86c11416 0x3dc07d8b230da6 0xc3c6c3814d1cfa 0x2f32010c1250c5e) (w 0x35da022c86f1cb6 0x361467840bd841a 0x3de3f388cf11b6 0x2272098c20304fd)))) (q (q (q (w 0x21423a421f9876 0x1b7e3ba85c88d5b 0x2b96303860d18c9 0x277c395847f0a99) (w 0x198c19087ad03ca 0x319627584e718ae 0x198c332825d15c9 0x39f6293872a99e3)) (q (w 0x34ca1c2c38510b1 0xdec44382491c4e 0x216632e88b106e6 0x9242dd866d1a65) (w 0x13ac30387229d03 0x1c8e320863b09ce 0x235a741c1b51b09 0x9bc6994e858baa))) (q (q (w 0x9242dd8dd11c4e 0x14a4293872c9d0f 0x1a7c192863a9d13 0x198414f85d90b8e) (w 0x1c645118e751272 0xa7e303837b0e2e 0x8346c981ef1b79 0xa7c4da830f1432)) (q (w 0x157c42488d10bd6 0x15843b783b911aa 0x221c34488db1d0a 0x181464f429f91ae) (w 0x17642e3863b1cda 0x1c6449c871512ca 0x93c11b8dd0993f 0x327a73ace6d06b6))))))) (q (q (q (q (q (q (w 0xb343308563064a 0xa6c2ff8c9d0c0a 0x1c5c4b28a231cea 0xdec32e855f0e2a) (w 0x327e1258c948ac7 0x93c18281151ba2 0x1a7c1068cab0fce 0xc3c50c83270642)) (q (w 0x212446889b5182a 0xee446a855f1162 0x3a142b0876f0cba 0x305634488db11ae) (w 0x234414f856311b1 0x15843b786f11092 0x1a2446d88d71d0a 0x22c47438887182a))) (q (q (w 0x198a14fc65d0abe 0x17b62f685638a32 0x164c2de82051095 0x12f432286190802) (w 0xa6c2f688d90bfe 0x22c44698e751862 0x1bc432e88d50abe 0x17b674285610ede)) (q (w 0x1a3a60ac5291cf9 0x1c5c4b28a230bda 0x233c32e83b90e2a 0xa7c61d85ed86f6) (w 0x8dc0f98dd0853f 0xa6c06d835b0586 0x221a73ac5ff0bfa 0x22c4743429f853e)))) (q (q (q (w 0x1974745c55f1cfb 0x454185429f853e 0x26e2747c2111d1b 0x31fc57283210bca) (w 0x235c46d82870516 0x212446885ed0d12 0xa7c74285610ede 0x1c6449c87171446)) (q (w 0x17b673e88868bcb 0x179632e855f0bca 0xefc16c82cf1585 0x212446888d718fe) (w 0xa7c2f2837b0de2 0x17b474285610ede 0x364a14fc65d0abe 0x83c5c742d98bd6))) (q (q (w 0x17b60d987c48bcb 0x36f46c781ed1b95 0x363c4ed4ac3841a 0x2b96655820d01c2) (w 0x2b0c4e5820d1c51 0x2e3e50c83c29587 0x2b9465580d30609 0x8346de82310466)) (q (w 0x3a1446a855f1396 0x112c3954ae58d06 0x153c2a684e709d6 0x7840ff4dcb8bb6) (w 0xa8c67a80291cda 0x7864b284871c6e 0xd6c4ed823716a5 0x17fc2fe829b01b6))))) (q (q (q (q (w 0x78446c897b1c53 0x23542af85e512f7 0xee45728a1910de 0x1bac14f88dd0d06) (w 0x3a142b0876f0de2 0x28641e1871512ca 0x237434183b915ca 0x33d43084e6d853e)) (q (w 0x190431d81fb09ce 0x1a7c10a85a31b7a 0x24e4736837706ea 0xf0c38a8719090e) (w 0x23542af884911a2 0x1a1446788db11ae 0xee45728a1910de 0x1dbc14f88dd0d06))) (q (q (w 0x3a142b087290f1e 0xbd401481fe842b 0xefc38a84871366 0xa2c63f8375053a) (w 0x15843b786eb042a 0x235c742884911a2 0x2b9450c886f11b6 0xa7c46e86830772)) (q (w 0x341c4d04215910e 0x1b44d989db03f6 0xdac1b784870536 0xf0c336871517e2) (w 0x21bc50c85c10b76 0x157c4698ac30492 0x236c1dc8e8511aa 0x85414f88dd0d06)))) (q (q (q (w 0x1ca41418e808e53 0xa7c46e855f1162 0x11f42f44215842a 0x365c6de429f8e46) (w 0x2b0e34587298b26 0x1ec04e894f104d 0x157c74288d51586 0x1434082893295cb)) (q (w 0x3645258519104e 0x7cc6e8824b13b6 0xa6c3018c9d0926 0xbdc17988d901e2) (w 0x7ec106886f19ea 0x1a2c42488af15ca 0x27a4243891d119e 0x23742f285610eda))) (q (q (w 0x85444e868d0d0e 0x39b62af8e8511aa 0x8dc1af81b51629 0x1f9c12783811ba2) (w 0xc6c189831d0d3e 0x39b4572820d10de 0x24744b285610ede 0x23542af884911a2)) (q (w 0x237434588db1d0a 0x2b9610a889d0d0e 0xa7e14f85c50e45 0x176460a8b4d0a91) (w 0x1db414f85a10bbe 0x3a1446888af0ac2 0x236c46b868d119e 0x227434388dd0d16)))))) (q (q (q (q (q (w 0x1e5c3be875b042a 0x17a214fcae50f4e 0x23c3e28dcb0906 0x22bc2c98ac30b32) (w 0x3a1446a855f11a2 0x1a2c46d868d119e 0x152646b877d0eb6 0x305431984810bd1)) (q (w 0xe042e386650cc2 0xc6c189869e8b8b 0x235410685488b8f 0x17142e3886f1d0a) (w 0x22bc2b0876d0ede 0x233c742884911a2 0x235c34388dd0d1a 0x85444e868b11b6))) (q (q (w 0xa7c57287a70efa 0x22743438e8a853f 0xa7e14f8887042a 0x2c6c06d843b13b5) (w 0x379421e85ff0bfa 0x22bc31d87230c0a 0x3a1446a855f11a2 0x1a1c46e868d119e)) (q (w 0x33c22a4c68b11b6 0x86c34f82590a32 0x1e5c3d389b90a92 0x3a1c2f2888715ca) (w 0x17742f085610ede 0x157c458884911a2 0x1a344678e8511aa 0x236c46b868711ba)))) (q (q (q (w 0xa7c10a889d0d16 0xa7e0df87e6842b 0x32540f9824b1ba1 0x194471483051b26) (w 0x8342f284c70c8a 0x221c2ea88d51396 0x259434188b11d0e 0x237442c83c10e2a)) (q (w 0x91c71044c78d06 0xc1401b8c948a93 0x8cc6cb8d8f1956 0x8342cb8dbd0462) (w 0x131c4be85c59396 0x340a263c89d1162 0x146433245c78bb6 0x221c322c5c70c67))) (q (q (w 0xf0438b8a2311ba 0x1df611f884a8e47 0x22c474388590e45 0x1a24467868311ba) (w 0x181473a8de48e47 0x8dc1be49b9910e 0x170c2568be50b76 0x198c31e85a10b46)) (q (w 0x24e44dc863b0cc2 0x1c5c38c89651446 0x216444383bd0e2a 0x22c442488af1d0e) (w 0x197439188db10de 0x21660ab89da86fb 0xdcc0f181e10c21 0x144c225867b0b96))))) (q (q (q (w 0x1dd43c886050966 0x18ec2a686e90dde 0x17542ec85db1b96 0x92444384b38b86) (w 0x234445785c30b76 0x277c38c89390e2a 0x1a1446783c30e3a 0x78446c461191ba)) (q (w 0x1cb471486eb0de2 0x11f4240860509ce 0x22bc2f4863b0c82 0x12f2375c96511a2) (w 0x1bc620088d90536 0x7ec2048cf519f2 0x1bac2cc85930b22 0x235424388b111a6))) (w 0xdd7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948530483311984024567814),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,554664542040134157296831029273),(21,103375185313602399407587400),(31,8523143442064859005063),(33,14564114486),(34,450656117724162254932422156314),(39,1049431082355728518),(48,133606166216734),(60,1067447679351627914),(94,130307631538349),(103,1851531),(111,8458230325794783856397525666996250),(112,11812397191),(119,65289853400927223210492040),(123,74961665642046458440458288),(142,100066162573463),(144,1026919683100868776),(148,874015894275570605475630432285),(149,4464548965583463874585),(152,96768365805703),(154,7084382990303170461847),(175,837756402579759239),(177,102265185861787),(178,1026944424327389378),(192,1544751716363321358),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,8377373067431844923946403497443383),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,1324114368224616454),(265,1035927981128999046),(266,17247789142),(271,11806780967027816751152),(284,163830185680906),(288,846779545893945483),(290,4464634531228745654297),(303,37783396492990289057349692),(335,106112603570200),(340,11289668611578937106450),(341,11289920813158069854226),(342,11289920815357093109778),(353,837769598330101906),(354,1089973376620331187),(355,8929070911221921120426),(356,1089973376486105234),(357,1089973376620322962),(362,9445872510600199184541),(363,12987507738068535484508),(364,6863017558368784269427),(423,1116998273120780440),(424,1116994424628682904),(425,3449203),(446,5213138872046973278276794077085744),(450,123617277192009961460531234),(500,284757040223120366120475312162),(502,14794739153262386675778),(505,138555110088899),(514,123615100291544634567647238),(515,1468229558448218118),(517,936859786657513607),(519,69520909383212929630978182),(529,14020966716625669070901),(530,1035949973643051142),(532,127008761258150),(533,436897547869724698),(534,136355079921832),(536,936845489248239752),(539,181424519471114),(552,1026942225639629000),(553,15168282794),(555,1026942225639678146),(556,5276165169681594048537),(559,138554371309709),(561,4243147501553120960534),(562,460568704982101429442708758550),(563,7017998475369454239003046335037446),(579,3383607),(580,122059348295819),(590,12470512451469814947858),(592,16242082003),(593,14228807826),(594,16242073746),(599,517249969341432039186687935647780430217282),(600,25942769225122153660684405521167855167062856146970),(601,309077639437196224992458215251368204940607378277466167),(606,133605831123122),(611,77681822703352982545285168),(619,15101149329),(633,9187505493132019597506),(634,8412728726838417309849),(637,819754099772031030),(640,127558852821161),(642,37783396492985339442847800),(663,9335079445721964413122),(664,8412728729037172129949),(665,77378373740823565755949180),(666,3579064702804949336093),(669,9335079443521531822237),(676,102816283992203),(680,102816283836555),(683,122059750949023),(684,14564352146),(688,23757373539),(689,1711436585662947388),(691,16242229475),(718,2454431560583041301546289728946210),(719,238048629981232),(722,13282160193960348811304),(726,128108541313192),(727,136355079848104),(734,15168282797),(738,1117019716349083831),(739,37783101318063510128123952),(740,1639371844329504812),(741,1639378441399271468),(745,138554371571884),(747,27112898662),(754,15503999111),(755,4611978784841981575194),(758,86321931141136),(765,134704335896755),(775,13724918087124272185396),(776,349847826400924070812249005251944096653360),(777,13724936103172250435636),(788,9445872512800698884269),(789,1135041812513849524),(790,1135043461982617780),(793,1711436585126076476),(801,227051231723542),(802,940872212958153011645412499504),(803,14564352151),(805,124807925784691),(820,9482743481300378353868),(840,14351864145614343323654),(841,122059750563975),(842,14499438098204019736582),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,3481969),(850,235853633560656),(851,3547451),(852,4612172457770182328380),(854,999913480042717323),(856,837768498281513018),(857,3481873),(858,133605831155925),(861,3318037),(862,3350807),(864,3449113),(865,3514649),(866,3547417),(867,114912724074666),(868,3416349),(869,3514653),(870,3547421),(871,37782916774041236120223758),(875,3514655),(876,3547423),(877,14499591230488700059682),(878,14647165183078376472610),(879,1819515829424324652),(880,14499591248083033849922),(881,26576027750),(882,12617998490),(883,3186983),(885,1391961942601213010378142594730773232186282345211760321713981595508784),(888,564568969750114040561621712947),(889,3186995),(890,11409399883),(892,36272091640008663909163026),(893,2892087),(895,3209985700644520189966),(897,3547447),(898,141304224719091),(899,3416379),(902,13872496542762679066649),(903,11695686131284848214050),(904,96768365830279),(905,80273610948675),(911,3547457),(912,3187043),(913,77682671406664275796172848),(914,3187015),(915,14647165200672710262850),(916,1117019716348854414),(917,14942313105852063088706),(918,15052993570294320398402),(919,3318105),(921,16617053857906804222948496783695994914),(922,711649014735487006),(923,213860112490506),(924,2711851),(926,282280555275775397087943393298),(928,3383639),(930,4243188036700492980246),(931,3514711),(933,1035908187906162790),(934,2842945),(935,2842911),(937,3514715),(940,1089951383434608754),(945,869298643810304058),(946,80273610948720),(948,702641815480746012),(949,1116972981198831736),(953,1783487032405360684),(955,999913479908810891),(956,15838961803),(957,1292566082363998234),(958,98967523491926),(959,1414199006430904349),(960,1121530462130938039),(961,1860050425496748082),(962,3416435),(963,3383667),(970,1288077326143447065),(972,37783396497499936803749944),(973,1585329197751664657),(974,1441187618846343197),(977,134156727894228),(978,13024040860175338709018),(980,4612208489316651565116),(981,414376247775412238),(984,3039553),(988,11326598117525976858630),(993,1153060608666992733),(1005,684627416971264024),(1014,810742502202212376),(1022,1896081970556502072),(1037,1288077325875011613),(1053,819735405792378934),(1055,837749804301860922),(1057,864771402066083904),(1058,133605831188693),(1059,1544797899945754650),(1061,98967590600790),(1063,1008886590141939808),(1066,157785422118938),(1068,6899789433930282745942),(1070,4612172457769645342746),(1072,563009332015751197),(1074,1135006073687965820),(1162,126453434687504),(1163,7708108008393217311207110629400635),(1164,122059348320398),(1165,141300801806478),(1166,3383583),(1167,2629919),(1168,176473696845846),(1169,9150621011629736509529),(1170,11437373169657520209951),(1171,2398346971950243594262),(1172,1117015863091658841),(1173,157234122448918),(1174,10552654605134636974102),(1175,846779546229465235),(1176,14899847313),(1177,14942159955973921529862),(1178,157784281120816),(1179,102816283074587),(1180,3449209),(1181,4464580488581832179760),(1182,37782916774043986845720624),(1183,1008908577555079195),(1184,299616551602710039562318725145),(1185,133606233923782),(1186,126458870505568),(1187,11812552849),(1188,4464634536726975152184),(1189,36574175471427282584936465),(1190,4464634536726706651192),(1191,157234122448910),(1192,1094478076094898346),(1193,126454441320478),(1194,13872496542763753201752),(1195,1035930175721955355),(1196,2892063),(1197,3088695),(1198,3247018815225405685786),(1199,1441187618846318617),(1200,3579064711049407315982),(1201,16643981415),(1202,3383611),(1203,1589803657770450970),(1204,1035907085978312785),(1205,711647912471961630),(1206,11409866891),(1207,2028448957264014187371642338213922),(1208,68916963049800270660255886),(1209,94018847850526),(1210,3579064711049407315990),(1211,15436873824),(1212,15436611648),(1213,309071975516287275792591372833098175545739635140788279),(1214,15435964502),(1215,133605897412694),(1216,1933507),(1217,100615380738099),(1218,9150625517433353994438),(1219,1094478076094881962),(1220,12215115830),(1221,127558852591799),(1222,85769423954013),(1223,1026937277300359313),(1224,1094475876802961555),(1225,226513421869144),(1226,188580270710872),(1227,15436562490),(1228,136354877866097),(1229,16644882552),(1230,1585354488129790032),(1231,238048227090446),(1232,12550717582),(1233,127558852591751),(1234,8965991420966902775942),(1235,101167351931015),(1236,101167351095319),(1237,1288077326143643679),(1238,702623118883528763),(1239,1013431975237787790),(1240,282280554095039643588122443794),(1241,11437526296992653131814),(1242,11806479192865622130736),(1243,9298276039463032791218),(1244,6369300605637596161521614873870396),(1245,1288059732078305294),(1246,9445854496203233575094),(1247,1153060609203740843),(1248,2629947),(1249,4611978784842518511658),(1250,2097311),(1251,86321931223104),(1252,12876277769596593307714),(1253,127558852821175),(1254,1139547611231568050),(1255,2398346971950243561486),(1256,127005875372202),(1257,511805285337479959051515661745160391819330),(1258,4612172460519632535612),(1259,1139513522008596634),(1260,58639691477384140061548682),(1261,80273610948694),(1262,3579082725447916797974),(1263,3514721),(1264,2892097),(1265,176478126571600),(1266,3121473),(1267,37783396492987538466111536),(1268,3383643),(1269,2892123),(1270,2842939),(1271,2580767),(1272,4612208481068501950493),(1273,851283146058317978),(1274,1134987379708313724),(1275,102816485294234),(1276,633901773675279393490155708573),(1277,3579082729848245289008),(1278,4464634531777360658488),(1279,2629943),(1280,2398324453952576495638),(1281,1414228693312036890),(1282,2810167),(1283,1292563883072208918),(1284,140754468774108),(1285,3449175),(1286,2810143),(1287,3247018808625449877526),(1288,3088727),(1289,1292563883072307222),(1290,1292563332980850710),(1291,96768634241163),(1292,1116998272918667321),(1293,127005875388566),(1294,1040442577953046670),(1295,1117015865104736310),(1296,2892119),(1297,3416445),(1298,77380440028378443594170535),(1299,9150593972441799458873),(1300,1116980124534120503),(1301,11812552863),(1302,14315123807345938333762),(1303,12550717579),(1304,140754468774076),(1305,93469629702283),(1306,58639839069356077190848646),(1307,9445872513350522044600),(1308,9445602263284059619501),(1309,133606032556210),(1310,16309330098),(1311,1139516821147631770),(1312,846779546229497995),(1313,12550799526),(1314,999886538786652299),(1315,999901932284985483),(1316,15839346875),(1317,10671571094),(1318,2580791),(1319,1139547611231699122),(1320,133606502359210),(1321,16980361409),(1322,2097377),(1323,3416411),(1324,2842967),(1325,193522435891288),(1326,133606166642866),(1327,1558308699163516954),(1328,126457260597382),(1329,11812520081),(1330,1884355),(1331,127005875323022),(1332,1022417731398590602),(1333,1089997560506671187),(1334,1134992872366907451),(1335,8486340029205837258813),(1336,8929061886975671803965),(1337,102815478431883),(1338,15503745190),(1339,2398328957551734079502),(1340,103366643728523),(1341,1008892084880662555),(1342,16309330130),(1343,102816149520523),(1344,106115154387086),(1345,140754200338616),(1346,842274297670213779),(1347,8265141263449455722638),(1348,138553498763357),(1349,13557538989),(1350,138554371612844),(1351,123159598211216),(1352,1040453573673074823),(1353,209461327659064),(1354,4612208471722317774877),(1355,42540346759578081664725561123516235798),(1356,122059079401553),(1357,102816753819802),(1358,226503757889592),(1359,1445688469694595098),(1360,2398346977999235465242),(1361,2028448957264014187361744988487686),(1362,2028404384168011861222355525255174),(1363,1693481561117065272),(1364,13872496542212319518776),(1365,767589925606682630207989800998),(1366,9298275992726473170974),(1367,9150593954294085918775),(1368,2804242887868810346502),(1369,13651153631026661179442),(1370,4464580488031405129753),(1371,87416945999888),(1372,1116976274834137143),(1373,1445688469694529562),(1374,2398346977999235399706),(1375,5192920838652161274151622415843484),(1376,6863008486290155315225),(1377,9482666909658399424654),(1378,15167873163),(1379,15167774859),(1380,1589837195895308344),(1381,9529810983),(1382,12550799502),(1383,1153060607592669245),(1384,7084261359569871495198),(1385,13651108582383788974135),(1386,2398346975799809351702),(1387,1008893188419813519),(1388,9445872497403912167603),(1389,1153060607593250933),(1390,1153060608667254965),(1391,12684992654),(1392,11409891470),(1393,11585073225236054728730),(1395,1693481561116835896),(1396,9445872510600199282875),(1397,1396207697464320022),(1398,1157548814192132238),(1399,9150449786876590481433),(1400,7084252354570109820987),(1401,122059750490251),(1402,13960298655),(1403,15101313233),(1404,864790646137094288),(1405,7084401006900703273116),(1406,134702725243050),(1407,1116998273120706712),(1408,77380550735878780488450260),(1409,13872496542762007986201),(1410,113643639274792352479641625),(1411,1089968424253653008),(1412,11141234827),(1413,13557612703),(1414,1855551773201891388),(1415,1094477526070509718),(1416,1094477526070542490),(1417,1153060608667230421),(1418,85767678812187),(1419,4612172457769041362992),(1420,1153058410180837545),(1421,1135040712263958730),(1422,11409670193),(1423,157786428899416),(1424,3579082729845963309078),(1425,1288077324264357913),(1426,1094498968359362743),(1427,133056142303399),(1428,828762948898046099),(1429,414371851607990294),(1430,84629271881429188815798289),(1431,134156727935186),(1432,1292566082363932698),(1433,109412816633991),(1434,1441220604597829661),(1435,1035927981263011974),(1436,3579064714900986707990),(1437,13651153631026661310546),(1438,1288061931101593622),(1439,3579060201952221806617),(1440,1558314197057093658),(1441,1157564208764305586),(1442,9482639867718797721756),(1443,122059750596747),(1444,436899747296067610),(1445,4280162592940008030282),(1447,16980394189),(1448,1099011914909311159),(1449,15167996043),(1450,102815746965565),(1451,2066283061724846440470),(1452,1950106469487820825),(1453,3247018815222519611406),(1454,3247018808627060531226),(1455,563013732344275032),(1456,100616656593031),(1457,193528073035868),(1458,37783396492999085485949016),(1459,15101313217),(1460,16711925953),(1461,8301854575722788700294),(1462,4612122915974116999197),(1463,122059347337287),(1464,309519770202231677898507960354),(1465,175933739245628),(1466,12618045881008962330646),(1467,8486529218330721059010),(1468,1585329197751697425),(1469,190771777732688),(1470,1288077325875011610),(1471,2515308503280075497729613917339700),(1472,824256049930616982),(1473,10588976081698453446681),(1474,950360688727310483),(1475,1044962122311065769),(1476,4243165515952637394966),(1477,1121529913046130869),(1478,16711950558),(1479,96723216019022083699253296),(1480,73450582312183786861117594),(1481,16980386014),(1482,1139547611231781084),(1483,133056343654570),(1484,128108541313191),(1485,1121529911972389045),(1486,1558296053571608607),(1487,1099011913835569335),(1488,4464634540575601393744),(1489,4464580488581832212536),(1490,1022439174492741774),(1491,102816283967515),(1492,101167352135815),(1493,1089973926375932043),(1494,11141374091),(1495,940939010906205003629111771162),(1496,102265051635847),(1497,1288077324264382489),(1498,1035927979383939206),(1499,1094475876803010707),(1500,18943527341844850648433164718503567378),(1501,4612208486567201177626),(1502,13872496542763753250872),(1503,2040033),(1504,157786093273114),(1505,4612231017210057285661),(1506,12765673883391505096730),(1507,114860719424487788795879453),(1508,157784281153592),(1509,15168258157),(1510,34758794281953104282992662),(1511,4612231017208580800541),(1512,9445872510600199233693),(1513,127005405561001),(1514,12618009843415447429145),(1515,873795096142897298),(1516,12617969311018800898073),(1517,849304247537269564589394632760),(1518,277331515718236839119298248748),(1519,277331515718236839119298248765),(1520,13651113095330674655303),(1521,7626953570371634206016490371997718),(1522,2535581007851665260734022372622370),(1523,1153058408301527157),(1524,1153060607593365677),(1525,1558314196050108445),(1526,17181712605),(1527,133606166700245),(1528,103366643761299),(1529,1878069771875745884),(1530,1103485275349622938),(1531,76171477315283916290687186),(1532,133606502359242),(1533,157232243384334),(1534,1139544311555596466),(1535,176478126571608),(1536,3579082729848245289016),(1537,1139516821147566234),(1538,29319845722916825340444701),(1539,1135043461982617789),(1540,1585335794821431325),(1541,1089975025887764626),(1542,8929066404872709161106),(1543,1139544311555645621),(1544,103366643654795),(1545,873799495061856394),(1547,13651113095330338922551),(1548,16913031355),(1549,103366643785882),(1550,1292601818035249181),(1551,1094477526137757862),(1552,30225064149931420949954570),(1553,16980582622),(1554,1121502422705299632),(1555,4612172460518827057181),(1556,8929061901822569136274),(1557,8929264565456209174663),(1558,193528609906768),(1559,1153058406153494617),(1560,136904701657289),(1561,9187505488733100589209),(1562,3579064714901121007638),(1563,633901773084911532134884720828),(1564,1441220604597854264),(1565,1441220604597854256),(1566,127008760971335),(1567,9445872510600199233717),(1568,1139547609687875765),(1569,842273746773524627),(1570,9445854495651665469621),(1571,1135041812513849533),(1572,1153060607593128093),(1573,9445854489604351516841),(1574,9445854489054595702953),(1575,571996609764109550677930729494),(1576,2398346977998698528794),(1577,960671696029296940649682370594),(1578,914284056844845136),(1579,4612208486566060326968),(1580,1094478076094898349),(1581,1153060609204125869),(1582,1288059732078313497),(1583,1094478076094898330),(1584,1121529911972421813),(1585,1153027620029792429),(1586,93547158688889452298654913203764119610857323640406033),(1587,128108541313201),(1588,11584893080700599877643),(1589,3689727158897085054986),(1590,921139219441970303187357958226),(1591,7545972555182002948031948809470034),(1592,9298023808193931870364),(1593,134702725243034),(1594,3394534208924291514394),(1595,999913480042930315),(1596,14020088512500852293692),(1597,113650833504979999760326712),(1598,1008927826257715356),(1599,123616834470152191827386402),(1600,1012731670370424791560442249250),(1601,93696068076206599713513494),(1602,1288077325875011598),(1603,282280554205729115229634494482),(1604,122055320805451),(1605,9150422813659485626426),(1606,297140974714950986839901093940),(1607,1121529913046376658),(1608,122059751006406),(1609,9298023808193931911324),(1610,873796744135131270),(1611,1094477525197996179),(1612,14020088508101262188604),(1613,8966135548799832473746),(1614,9298276039463032750258),(1615,873796745477415046),(1616,1585333595798167632),(1617,122055320805447),(1618,127008761110663),(1619,127558852468871),(1620,1044962120431968425),(1621,127005942538390),(1622,873778601589293190),(1623,4243192538101029683222),(1624,9445854489054595588249),(1625,8744783628215627874498),(1626,999913479975583879),(1627,1540294300385599510),(1628,1540294300385599558),(1629,37783396492985339442855992),(1630,4243147501551241863182),(1631,9150404799260976144438),(1632,2072801),(1633,9445872513348709843125),(1634,9445872513348978311349),(1635,2066283061724846432270),(1636,9445872510050443428021),(1637,1121523315305357481),(1638,77380550735878780488188084),(1639,4612208489316382900253),(1640,1597599),(1641,1558296054108479517),(1642,12765664863547531157533),(1643,116009685147786),(1644,114860939934229745460019260),(1645,648580475258585169),(1646,77380587606839032823644316),(1647,11141234737),(1648,8265082702908995371160),(1649,13651113095329600725047),(1650,6973711533054597242934),(1651,140752857792632),(1652,4612122915974117023792),(1653,15839346827),(1654,12214657078),(1655,15436529718),(1657,103366643630219),(1658,11437499272096421175334),(1659,29922832695026112912244742),(1661,9150404751430072582169),(1662,12550815898),(1663,8744666513181148037259),(1664,1441187618846277661),(1665,4612122911576070512688),(1666,133606166577322),(1667,127008760782983),(1668,106114013339790),(1669,1089933788496666641),(1670,14020088505352482938909),(1671,11812323371),(1672,15975673079436241494042),(1673,100065759912075),(1674,12550520881),(1675,7158165463547868659871),(1676,9003020029747459407968),(1677,73753440987893553203069062),(1678,1139547611231699156),(1679,1139547611231699126),(1680,12617969311018801094687),(1681,8264843975289668640829),(1682,8929251051358054056050),(1683,1026926829993599118),(1684,68915929924028158407221394),(1685,8929061901821495361671),(1686,1026919682899542184),(1687,56826413369869945917194270),(1688,846779545692659851),(1689,873801694353686698),(1690,873801694353686701),(1691,56826413414915839809011742),(1692,810742502202261534),(1693,864790096045736000),(1694,8191196629278802469006),(1695,873797844183695503),(1696,102816283992218),(1697,133606166544550),(1698,133606233923750),(1699,102816753819818),(1700,12416532649),(1701,76473487157030168680571050),(1702,14832787602),(1703,11611193486),(1704,139103389049005),(1705,16980394157),(1706,102815948292238),(1707,138548934877277),(1708,8264857502583775559738),(1709,1008908581582118970),(1710,999886538786652295),(1711,100617260548231),(1712,1139547611231781052),(1713,68915893003516762278486159),(1714,15168258235),(1715,12550873257),(1716,127005405331591),(1717,127008761053319),(1718,873796745812959370),(1719,7158165463547868659850),(1720,9445854496202360815783),(1721,5192920855579188991284658006556839),(1722,1103488573884522677),(1723,15906218150),(1724,1049465722005487786),(1725,77380440032890842200416428),(1726,133606166700233),(1727,74959009283906837427200087),(1728,136904701657257),(1729,1008889887535603799),(1730,136354475475033),(1731,123155503849561),(1732,1103483076057931942),(1733,8929233021562488823895),(1734,139101174431917),(1735,11812520075),(1736,7121253957702868254750),(1737,8929061902373466046630),(1738,127004197142558),(1739,15637749902),(1740,1153058409174270104),(1741,752188558744305798),(1742,7158183480143924879494),(1743,16443203765),(1744,123159866613912),(1745,4612208486566060294173),(1746,9445872482560236757168),(1747,9445602263833748349104),(1748,633894216007122724410268942504),(1749,8412584594056745975980),(1750,601696894284350885131875041344),(1751,828762948898119827),(1752,76170591479687581155328059),(1753,101167351849095),(1754,9445854496199273799830),(1755,1094475325906346131),(1756,549708248927772503640134795290),(1757,873795095136190603),(1758,1117019716348870822),(1759,68915560944106289157628051),(1760,134156727894237),(1761,122406506544848528683950086),(1762,7158165463546727645322),(1763,7158160946752423837834),(1764,86871217659934),(1765,1002837821757905142561364516930),(1766,58639691477378641496719494),(1767,114852565094406981989916701),(1768,138553633112234),(1769,564559297457987292908827525254),(1770,1116991675178483832),(1771,1157562006317563968),(1772,1035949969616494726),(1773,126458736525451),(1774,101167351980170),(1775,12618581815962226065430),(1776,12618662940678902448150),(1777,1089977223366983776),(1778,1135040155125456982),(1779,711654513434615946),(1780,8412584596256037666984),(1781,76171477315281164759933111),(1782,1666395641519816791),(1783,124806650757288),(1784,8412557571359201657000),(1785,564559297457987292910505246854),(1786,8412526040113757872262),(1787,1135040155125457008),(1788,1089956880120168541),(1789,9445602263833815376039),(1790,9150404784419448447030),(1791,1153027620096901289),(1792,136902151209129),(1793,7490224873471770607772),(1794,12618090908758831259673),(1795,106665245892784),(1796,623993417178062015559204397198),(1797,68915671624569631903293594),(1798,93469629620359),(1799,842270998262898835),(1800,896317493198766215),(1801,1094477526137757831),(1802,68915671629080378624761991),(1803,18777373889419200718953653516160606242),(1804,5829869268257387700254),(1805,12618117945200002408470),(1806,36574286196927723263688721),(1807,9298262511619103187123),(1809,100616723611783),(1810,846779546565165203),(1811,138553633153194),(1813,127005942538418),(1814,69823878640316744065187990),(1815,127006546411689),(1816,869298644481982494),(1817,633901471628318969210084950185),(1818,127006546550953),(1819,11437499272096421175318),(1820,1022419932166848682),(1821,1121521114201645228),(1822,101167352062102),(1823,100616656593046),(1824,103366643785875),(1825,68915929865476964667949194),(1826,828762948898177171),(1827,3039519),(1828,9445872513350522175672),(1829,1139516821147631786),(1830,1139544861982597307),(1831,11811512359),(1832,83566574952471),(1833,1008905284121591904),(1834,86871888060443),(1835,837755296490446875),(1836,837756402310529047),(1837,100065758928919),(1838,564555065922452710034360025104),(1839,1035926881885814886),(1840,11437373169657520111647),(1841,10551803352778528759833),(1842,58639691477378641631043722),(1843,77682782163752040904728759),(1844,8375673092610463187110),(1845,1441187618913443865),(1847,1099011912090706067),(1848,1121502422369714342),(1849,123160268374046),(1851,7708187236555731431429516433260604),(1852,140754200338648),(1853,6936818046562217623722),(1855,11812519951),(1857,1117015865843490905),(1858,843862),(1859,138553633292475),(1860,123315045737123898500644930),(1862,828762947891437703),(1863,1040432681274515591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d441384351739 0x151c3e2808f0342 0x17a4320847b0906 0x1bc41794ae58cfe) (w 0x16440fd840919ea 0x202457285990b26 0x22c446986eb06f2 0x24e438a89e9090e)) (q (w 0xf0c38d86a30e32 0x1bae2ea88d50bca 0x10ec3368bf113b5 0x221c12485c10b76) (w 0x23545a785e50dd6 0x184434288cf0baa 0x236c50c837d11ba 0x2274263886f0e46))) (q (q (w 0x1c5c511864486fb 0x221c1bd84c79876 0x19160688cfc8c23 0x2540ef82bb1886) (w 0x1982375c9a10136 0x1bc65118939177a 0x1c8e1de87170e32 0x17cc14d8305061e)) (q (w 0x233c34488db1bca 0x85446e837b0c22 0x175446a820d0f0e 0x37ba308c88711b2) (w 0xa6c182832d066e 0x93c1bb825706b6 0x1dd422585ca95cb 0x172e2ed8dcb0a9a)))) (q (q (q (w 0x32aa4b6c24b12d9 0x2d361e1830f1cca 0x2b942e587670e3e 0x234445785db01ee) (w 0x236c37588871162 0x2354106896d119e 0x43c18645cb8baa 0x17cc206829b03be)) (q (w 0x153c2cc86311316 0x83410a85e901ee 0x1c6c35188cf11b6 0x11d2572c71d13be) (w 0x1f140478a670b6e 0x2d3e33f847b0906 0x2d3c07b8ae51699 0x1a0c467896d0b96))) (q (q (w 0x1bac308865d0d0a 0x23542b2820d11b2 0x1e1c4b288b10baa 0x1a2426388ce81ef) (w 0xa8c2f98de511b6 0x237446c821506f6 0x277c616813a898f 0x33f438e822f019a)) (q (w 0x4f41e08e390532 0xdcc13580f11cb6 0x2fc40c481870906 0x23c0ef88270f8a) (w 0x25b403d809b013a 0x9241be89a104f6 0x23c3e245cb913a 0x11ec24184770c23))))) (q (q (q (q (w 0x30440ef4ae58cfe 0xdcc1c58bf11012 0x15343b3871f0782 0x2c9c107851915ca) (w 0x23542b2889d0b96 0x2d36124837d0baa 0xa6c1b583730e45 0x236c50c8de50be6)) (q (w 0x9245a688cf0d12 0x85446e84c7110e 0x21bc3c3891d113a 0x175446a856511b2) (w 0x18c42f444c786fa 0x8dc1b046318a9e 0x13bc08581490502 0x190435e869d011e))) (q (q (w 0x120c2ef872d0f8a 0x1824318847d0902 0x17cc0fd80290186 0x38dc67a84b30bee) (w 0x212446888af0546 0x1e1c4b28487042a 0x236c34288cf0cba 0xe6c425410b8d06)) (q (w 0x26cc14d836b073e 0x9242e581fb040a 0x1a8c4ef810b110e 0x1c6438d871d1272) (w 0x233c46d8a190786 0x236426386850d06 0x24742ea88d50aca 0xdf407b886f090e)))) (q (q (q (w 0x379460b40f7913a 0x224548410b91b2 0xef64f283bc8967 0x834655896d1b99) (w 0x175446a84c79d1e 0x1c5410f45cb9162 0x77a10fc8dd01ee 0x2fc4404840d02b2)) (q (w 0xdcc1c58ae506de 0x235428c83c10a9a 0x1baa304c2490baa 0x233c3448b8f041a) (w 0x22742ea88d50c12 0x3dc3ad871506fa 0x87e10f888711ba 0x286419385cb0fcd))) (q (q (w 0x1c5444e83c3061e 0x87c34188db01ee 0x14640a68c7481ef 0x1a2446785b9086a) (w 0x2e9210fc68311ba 0x209c10f837d8b1e 0x174c1bd8db10342 0x8dc124823f110e)) (q (w 0x23c498827f04fa 0x17742ea85e311aa 0xa343e282830cfe 0x3dc344868311ba) (w 0xae42ff421f913a 0x1e642db86051bca 0x2374347837b09ae 0x92444388db113a)))))) (q (q (q (q (q (w 0x1c544b2897a8b97 0x5341b04609877e 0xa8c318c6fd0e0e 0xae45fe46bd99ea) (w 0x68441386bd11b2 0xdf430483791012 0x1a5c37686e70b96 0x221c42582cd0dba)) (q (w 0x8fc4378a1913b6 0x81411b82490496 0x9f40fd820d041e 0x178446a808f04fe) (w 0x212446885dd0baa 0xa2c14382830cfe 0x227407b828d0f8a 0x2a4c33040f7843e))) (q (q (w 0x7fe37381fe843f 0x29422e5c0290d2e 0x92c13e4609847e 0x364a373cac70d7b) (w 0x20c53f46eb9c8a 0x1c6e10789da8ddb 0x285a391cd8f13b1 0x1c3414f47998106)) (q (w 0x379408587870f2e 0x236c34688cf042a 0xa7e07b86870d16 0x2c540a681a1104d) (w 0x2c6c11b843518ea 0x1464047893104fa 0x1a34467868711ba 0x21bc14f867f01ee)))) (q (q (q (w 0x22c407b868b0b8a 0xe0c0dc8808853f 0x3dc14f868711ba 0xa7c7438886853f) (w 0x25ee07b86871162 0x1e2a4ecc5190a99 0x237410a810b0d4a 0x11ac5e585e88d4b)) (q (w 0x2b0c2c985970b32 0x18145de865e942f 0x29fe179829b0bfe 0x1a1c46e89b90cc5) (w 0x26e607b868b11b6 0x26e41c181b51011 0x7ec53f831d0fce 0x1a8c5118939142e))) (q (q (w 0x1d743af87030d4e 0x14642a687670ec2 0x236c34388dd0d4a 0x22c434585c510de) (w 0x23544bd87c50906 0x3dc34688cf0baa 0x22c4743888706ae 0x389a4bdc0f70d0e)) (q (w 0x25ec1498dbd04e6 0x1a1c34585d511aa 0xdf413e497b81ee 0xdf633f808f1a12) (w 0x92471a8de91a65 0x3dc1be897a9373 0x1bae6d586ea86fb 0x21bc085899f0f19))))) (q (q (q (q (w 0x2740ef88270dd6 0x9fc11f807b0136 0x854469827b1b1e 0x221c343868b11b6) (w 0x267e04a827c8dd7 0x2f942f44a178496 0x153c29384eb0c6e 0x33d418d83130a9a)) (q (w 0x1e2c38186a313be 0x21bc085878d0f12 0x22bc37581fb041a 0x1a1c46e82151092) (w 0x159446c868b11b6 0x234c45889b9110e 0x1f1434688cf0906 0x8564bd80f706fa))) (q (q (w 0x25f410a83d301ed 0x17fc06d85fc842b 0x1d74511865f0c0a 0x276c35285190a9a) (w 0x1b9c46e85dd0bca 0x21bc3e284830506 0x1a3446785c5053e 0x26e4443868b11b6)) (q (w 0x234c45882150506 0x2e8214fc0f70d0e 0x178c2f08db11d06 0x221c34688cf0bba) (w 0x234c45882831372 0x1a2c46d85651bca 0x85407b829f0d0e 0x14ac40440f792fa)))) (q (q (q (w 0xa7e0f98c9c842b 0x9fa189c09513b5 0xdf604d831b8416 0x121218dcdb30635) (w 0x146462b44858512 0x3de07b88d68a4f 0x10fc20c825d17b9 0x15342a586650952)) (q (w 0x1d4c4ef87a70a1a 0xd7c63a870b12ca 0xdec28c814d0bce 0x1a9607b8a548c6f) (w 0x18da375c1b7119d 0x227411b88d1115e 0x25ee0a486908f13 0x1e263c4897f0bfd))) (q (q (w 0x26e62a785e311ad 0xf0450c865709a6 0x1c2c4ef80f71386 0xdec1ad89650e2a) (w 0x13f432b4a7f913a 0xbdc01281889527 0x25941af8405020a 0x1c54744891d090e)) (q (w 0x27f41df8c5709d6 0x234445788db1432 0x22741bd886f1092 0x2b0e2b28d8093fb) (w 0x234445785d50c6d 0x212c56188d5046e 0x1e2430289fd0c32 0x18de11f8237113a))))))) (q (q (q (q (q (q (w 0x14a43b9c6dd0ee5 0x1984331825d0bba 0x1e9c53f83c10c0a 0xc3c18a83110e2a) (w 0xa8c1ad89c312ca 0x2124468863711b2 0x8dc44e837b10de 0x18de35288ce8a53)) (q (w 0x2352294c8270a52 0x3dc34047899d0a 0x14a629488869387 0x37424feca55119d) (w 0x197446b897f053e 0x29fe21c85be853f 0x114c25e8c310801 0x234c14f87890aca))) (q (q (w 0x10143b7429f9162 0xd7408580290ac2 0x25943c389b31c6e 0x197442488af090e) (w 0x42e46c82a306f6 0x107c22585dd17b9 0x31e4330825d095a 0x1e9c4da863d0c76)) (q (w 0x379408587150f2e 0x234445788db1432 0x236444e837b0cba 0x1bbc0f0410b90de) (w 0x40402f869b0dd2 0x38dc1ad835d0052 0xa8c243896505e6 0xdec42488af153a)))) (q (q (q (w 0xa63c4857b11b2 0x259402fc14d06b9 0x153c617866083c3 0x1e9c1e085e30bba) (w 0x235c0f087150eb6 0xc3c4fe837b01ee 0x1e242bd810b0052 0x2364151889d01ee)) (q (w 0x14a414f882710de 0x150c4e14029910e 0xa7e09e8a4a8217 0x101630184bd0945) (w 0xa2229c1fb05f1 0x106439e40298216 0x124c3028bba8a53 0x1594374c6030bfe))) (q (q (w 0x1e244fe814d0a32 0x1bbe443882701ee 0x14644dacb1f1255 0x288c5ee84ae93fb) (w 0x361c27684e908fe 0x24ac4fe89dd0da2 0x6d43e287e71cb6 0x14fc46785190372)) (q (w 0x234445788d50baa 0x12a42944a9d829a 0x14342a5854d087e 0x2d452b875b1682) (w 0x253c4ed86d1123a 0x234403d80950136 0x396a294c519029a 0x1b64563c92b036a))))) (q (q (q (q (w 0x180c249850d0eaa 0x233c28c8565029a 0x17ac54e89c30a7e 0xe0440488271386) (w 0xa444386ef0706 0x288c52b8bae8ddf 0x2d360de880895cb 0x2d3e49581c31cb5)) (q (w 0x61c1af807b1a1d 0x2e8609f8b4c971f 0x2e3a5d2c1b90f89 0x2ac25d7c6d90d4e) (w 0x404082805d087e 0x24ac4a78b410a9a 0x1c2c36b875313be 0x2eee28c814d06ba))) (q (q (w 0x10fc24b841918d5 0x14342a5854d00c6 0x295c3ad83611682 0x2b1c368891d0e0e) (w 0x14645dd83831012 0x21bc151884911a2 0x1b5c5a74bbd829a 0xa8c5a7c35d0e16)) (q (w 0x2ef4467814d10de 0xe0c5a64bcb910e 0x221c5de88cf1796 0x2d3e5d08b4e969b) (w 0x2d364138b4d11b1 0x62a014c0290dde 0x195a377c35f13de 0x38725d0c619067e)))) (q (q (q (w 0x27625dec8cf1b0a 0x42c01449d98906 0xf040f087148053 0x2f2e18b82f483c3) (w 0x2eee43788491775 0x22741bd80290536 0x2b5231bc637110e 0x2b5643787e71cb6)) (q (w 0x209a5f2c1fb1365 0x41434846378c6e 0x18de0858636982b 0x2a8a60bc0d71495) (w 0x12dc05b80230832 0x1534331844900a6 0x5c40c381850a96 0x1b5c4ef87a702e6))) (q (q (w 0xd7438589650d96 0x2de1c1813f0a56 0x15ec241872b0bad 0x277421f841909d2) (w 0x146459589fd153a 0x1f9c46888af029a 0x2e9441381b51cb6 0x20245dd83811386)) (q (w 0x22bc4688849016e 0x27720b8c5eb104e 0x27f60a684498a32 0x221c014829b02e1) (w 0x5c631b8b4d0c6e 0x5c446781bd0c6d 0x233c5a78636953b 0x20241c1882702e2)))))) (q (q (q (q (q (w 0xa414d8887153a 0x351446a40298216 0x8c411288d70baa 0xeb41d7884a82e3) (w 0x53439e850c8c6f 0x104446d84e708fe 0x14ec1a089fb0a9a 0x3b433b82ed0a26)) (q (w 0x22c446988d10c3a 0x6cc3e285eb01ee 0x1c744ef871513d2 0x2a760db88cf0782) (w 0x235c5a6c51316f1 0x2a74425826d0cf2 0x1c744ef81710c6e 0x1f1407b82830782))) (q (q (w 0x2a760db88cf0366 0x2d3e48e8965171d 0x22741e0828d11ad 0x2e960a68b4e971f) (w 0x31225c7cb8f0e2a 0x2e3c3e24bbb81ee 0xa8454f4b8f8366 0xa0c54e83c1028a)) (q (w 0x2a7644e886f171e 0xf0a5c7c1b315f1 0x144c4f1c48313c6 0x358433c88d71432) (w 0x5c45c7884b04da 0x6cc3e280f70506 0x2e3e44e81b7119e 0x235c4f1c28d13c5)))) (q (q (q (w 0x19dc1768513061e 0x237407b861d01da 0x233c0d987c50052 0x173c3044c2d836e) (w 0x182646b85d511aa 0x30be13f846f0b2d 0x235434082050aca 0x212c678c8d70baa)) (q (w 0xdcc5c78c2d0c12 0x227444380f7153a 0x30ca54ec02911ba 0x18145534b8f88ba) (w 0x2a7654e8826954f 0x72a616c0f719e1 0x1abc040809f14aa 0x404082805b0d2a))) (q (q (w 0x259459e818706be 0x22bc1e08715123a 0xde443780f71092 0x209c404813f113a) (w 0x2064438a9d0506 0x27e26989b9119d 0x185434086570aaa 0xefc1e0830f1432)) (q (w 0x3dc5a787150eb6 0xde401488dd113a 0x2a74404813f113a 0x2060408887104e) (w 0x1abe38a891d1255 0x21bc14183170786 0x30b431b49b9904e 0x2d3e01488dd153b))))) (q (q (q (q (w 0x152c15084e90e79 0x1a843ad850d05ea 0x1b4c48e843f14ae 0x24ac59589dd0da2) (w 0x144c29d8411029a 0x1824425861d0cee 0x22c446988d1185a 0x2d3c2f5888701ee)) (q (w 0x396c01488dd119e 0x21bc44e87e7062e 0x396c4dc8a9c8543 0x237444387e7104e) (w 0x182442544e98052 0x13a433b861d185a 0x237407b82a10a6e 0x1f9c4138e5b1372))) (q (q (w 0x221c014889d0102 0xc5c5e48e628543 0x1c5473544e986f2 0x202239ecc5d123a) (w 0x2043f382a109d2 0x209c44e886f110e 0xa8610287888103 0x3dc31b8cc91095)) (q (w 0x15720b8c17109d3 0x146c6694a9d82ca 0xa8c0f0889c969f 0x209c141886f11b2) (w 0x184e255861283c3 0x2374678c0f70ced 0x8642e54cf986e6 0x18ec4d98e370b02)))) (q (q (q (w 0x212446888db1432 0xddc43788d90546 0x212a10cc89d06ea 0x23542c982311892) (w 0x157c07b81fb0b0e 0xd8402d81868b0f 0x4040828cf70292 0x33d417c83150293)) (q (w 0x17cc10c86230b0e 0x1e1c49c8cf90c0a 0x1c6448e848712ca 0x236415188dd0e2a) (w 0x22741ba837710de 0x161c0a482f88b97 0x121c4b287870be6 0x52646c82a3123a))) (q (q (w 0x196c3e284d30f35 0x3dc118829511ae 0x1d6c5dd884b119e 0x33c430286230292) (w 0xf0c1878a19062a 0xa0c46e886f0b96 0x22741ba837706e6 0x5260f08827036e)) (q (w 0x235c13f828d0c21 0x3dc33b86370542 0x161e658884a83c3 0x23542a78c4909a6) (w 0x235c07b85d50bc6 0xf0450c81e10c46 0x2e9438a875b077e 0x227401488dd110e)))))))) (q (q (q (q (q (q (q (w 0x30c461b41e18dd6 0x188446b85d511aa 0x18142f982190abe 0x121c3c3893919e2) (w 0x22c446987150e32 0xa8c01488dd01ee 0xdcc443886f11b2 0x1e5c2b087828433)) (q (w 0x178463f863b0ede 0x234446d8a190786 0x172e2ea889d1092 0x172c61986230b0d) (w 0x235c2ea88d50b9a 0x3dc45888d31776 0x2364151802911ba 0x19e4302888710de))) (q (q (w 0x237407b821919e2 0x7841ba83730052 0x221c0a48887113a 0x86604088270052) (w 0x195a2c3cb731139 0x27e07b8a93013e 0x212c13382690cf1 0x9f407b809f0c46)) (q (w 0xa446e827f0542 0x61c1878a1900f6 0x161c4ef83bf0782 0x1c2c36b89650e2a) (w 0x21bc46c82a306ba 0x22744048379027e 0x209c10c8587910e 0x2eec0b842198102)))) (q (q (q (w 0xd7409f88090292 0xa0c1e0871512ca 0x526413889d11ba 0xc3c50c8615013d) (w 0x277c38a83bf0782 0x4fc1ae870b12ca 0x5240f088090b0e 0x227401488dd110e)) (q (w 0x27e10c829b104e 0x13a20a4c2e315b1 0x1e20b8c609185a 0xb940be867d0366) (w 0x3c06b80cd03e6 0x1e20f0c2cb058a 0x3340be81b304e2 0x17ec64d800f01ae))) (q (q (w 0x78433b86790bf2 0x27c1b983791012 0x237444380f70432 0x236204fc89d0052) (w 0x221c14d82a30102 0x2b54413408190de 0x4fc3bd8e6283c3 0xb160a680448433)) (q (w 0x396c4dc42cb91b2 0x161e44e87e7104e 0xde4404817111b9 0x27c2c3889d03c2) (w 0x5c644380290102 0x5c446c82c5110d 0x21bc04f87e7062e 0x2a8a04fc827113a))))) (q (q (q (q (w 0x1740b8c4a9087e 0x152c2a68101020a 0x24ac4a78b9d0a1a 0x1c2c36b875313be) (w 0x1044467814d06ba 0x2344457853b0a6e 0x209c458884911a6 0x4fc54f41e18a26)) (q (w 0x4140298690858b 0x4fc59e81870202 0x1b5c0b9825b0d2e 0xc441ae870b0d96) (w 0x22bc1e083bf062a 0x2274437884911a2 0x2024162813f0a26 0x14e413886f03c2))) (q (q (w 0x404082805b02e1 0x2e74286854b0a9a 0x277c0c2818706c2 0x1c7448e896513d2) (w 0x2e720b8c14d0e2a 0x16c02e836113da 0x61c08081050d22 0x13c20f0c14d030a)) (q (w 0x1d6c286854b092e 0x784368891d14ae 0x7943978a3711b2 0xc6418a84ff0d2e) (w 0x2344457830f1432 0x49443780f71092 0x96e44e814d0822 0x78434b82890bd9)))) (q (q (q (w 0x78642488d1115e 0x79463f873b0909 0x10fc395872d0dc2 0x14342a5854d0952) (w 0x247452b875b173a 0x96c1e181e10da2 0x1044467814d02e2 0xdd4404853b0a6e)) (q (w 0x22bc029837706f2 0x22c442488d311a2 0x144c413889d10de 0xddc254873280a7) (w 0x10fc28682f10a96 0x1d6c735895f0786 0x5c44ee8a570d42 0x2cac36886d3123a))) (q (q (w 0x1044467814d1256 0x2344457853b0a6e 0x144c458884911a6 0xde410c4171862e) (w 0x1f9c72d81711012 0x221c040809f00a6 0x227401488dd10de 0x185433b4053904e)) (q (w 0x14e08580528103 0x27e38a896515c5 0xc743cd86fb1c6d 0x1f9c72d8d8511b2) (w 0x236c43781b509d2 0x1f1446b828f0526 0x1f9a0b8c8cf052e 0x2ef20f0c31d0386)))))) (q (q (q (q (q (w 0x19dc30281a91452 0x1f141d288db01ee 0x96e17486768433 0x1f1446b8adb1779) (w 0x6d41ea81b9061e 0xa446e80f70756 0xf52162c05311b6 0x96e07b83a504b6)) (q (w 0x1d9c5318cdb0a99 0xbc628d8baf0542 0x2502242c5cf1095 0x12141a187e71b0a) (w 0x21bc33b86790c0a 0x202409f825b11b6 0x221c01488dd058a 0x14c07b83d5061e))) (q (q (w 0x396c6c289b484b7 0x33da274c8cf0a26 0x17a403e837f0b46 0x1a8c0c38ae30be6) (w 0x41436c86a70f0e 0x1d9c3ad87610202 0x4fc28d854d13ba 0x120c41381711012)) (q (w 0x1f1414188cf0432 0xb3446d88d7052e 0xa8c33c85c30c0a 0xe9433b861d11b2) (w 0xa3c149884b01ee 0x2c54022417190de 0x70c0f081bd104e 0x187446c81710a82)))) (q (q (q (w 0xa3c42583a50cee 0x236c43780f70526 0x235c3b38b7882e3 0x221c09f851b175e) (w 0xdcc0df87c503c3 0x23542b285fe8433 0xbd446b859b0536 0x181449c86a10c82)) (q (w 0x1144a086d311b2 0x361472d831d1cc6 0x202409f82190fce 0x5c443782c504b6) (w 0xa446e80531386 0x5c646d88cf110e 0x5c412dc543104d 0x5c64e1853f1386))) (q (q (w 0xfac03a80e302dd 0x1a4435b8b9d1562 0x61c080810500fa 0x1b344f4813f167a) (w 0x1d9c3ad88090db2 0x13a42a68125036a 0x144c4378849115e 0xa4c147884b059a)) (q (w 0x1f1446b88cf0906 0x38e29f825b052e 0x5be0da82191011 0x1a4429e843d1459) (w 0x13ac273818700fa 0x404082894d0db2 0x277430284c50ece 0x121424186750a9a))))) (q (q (q (q (w 0xcf41a187c511ae 0x5bc1ea81bf061e 0x13a40da8809027e 0x3dc42488d1115e) (w 0x5c4071851310de 0xa446e80531386 0x96c46d88cf110e 0x270c0b885531386)) (q (w 0x212c1d28cc481c7 0x41607b8293051e 0x235a0b7c1e1119d 0x212c1b988cf05e2) (w 0x202409f83a50752 0x14c01488dd0756 0x23740718105110e 0x298a0b8c0530052))) (q (q (w 0x209c0b787c50542 0x5c60b8882682df 0x20418783470595 0x3dc413817107aa) (w 0x23740718887020a 0x2da20b8c0530052 0x38c0b881e18a86 0x1c1c571417180a6)) (q (w 0x398c51b86d111b2 0xd143f389c30aaa 0xe941d4884b0386 0x4fc43780f706e6) (w 0x5c40de8809104e 0x14c01488dd01c6 0x11446c4219910e 0xf5404081c3061e)))) (q (q (q (w 0x3dc413813f0432 0x4140b881bd1012 0x221c01488dd01c6 0x14c0b881b100a6) (w 0x19d45c78656820b 0x1d9c36c8ac7038e 0xe94311833f0a9a 0xa3c3e2884b0906)) (q (w 0x22c44698293052e 0x233c46b851301ee 0x5bc4044171904e 0xe941d483ab1096) (w 0x38c082817106e6 0x221c01488dd00a6 0x53424189dc82df 0x209c28981b90f8a))) (q (q (w 0x18544df89468433 0x71c09f804511b2 0x212c72d82191012 0x3804187833f068e) (w 0x233c0b8816f07aa 0x38c46b888701ee 0x2374082882700a6 0x41407b8bed0052)) (q (w 0xa602980e303c2 0x3052022c14512f5 0x1c842b040538202 0x17cc30985f681c7) (w 0x1a7c39087930ac2 0x159468f41018d2e 0x51606d82c2820b 0x209a0b7c61b0ced))))))) (q (q (q (q (q (q (w 0x53457241719cb6 0xa8644382198a32 0x1c5c150829b00bd 0xdec1df871512ca) (w 0x179a02fc887119e 0x209a150c283046e 0x17e46e805f0216 0x852161c9b7060d)) (q (w 0xdec2934215833e 0x17c6f28887119e 0x9fa02fc8db11ba 0xa861068a670542) (w 0x32ac5338115193d 0x25fc2ea86e911aa 0xa41bd88b111ae 0x17ac294814d0a32))) (q (q (w 0x2352162c887119e 0xb1441342a18542 0x236c19387e7061e 0x42e085805f11ba) (w 0x279c3d78283175d 0xdec28c814d18f2 0x236c46c8887119e 0x333c1428c64858b)) (q (w 0x8540d389e70f8a 0x2344457819f1012 0x221c1bd88cf1092 0x23646f282c5104e) (w 0xc9c19287e70216 0x17e46e88db00be 0x42e0a68a030431 0x5342948e850541)))) (q (q (q (w 0x233c01485eb110e 0x8544e28826842b 0x212a10ac8dd01ee 0x16fa10cc32f0672) (w 0x9b42df42a1847e 0x27643e242c584ca 0x25f2165c8cf0522 0xb2c13d82f1841a)) (q (w 0xefc11f871d13be 0x23741bd830f0432 0x235c014805f110e 0xb2e078892a80bf) (w 0x221c2ea88d51956 0xfae48e837f8052 0x23741bd83c10e2a 0x17743194485910e))) (q (q (w 0x17c24283eb0f4e 0x221c46e837b119e 0x2f1c55b405f91ae 0x27a451189df13b2) (w 0x1c5438b871d12ca 0x221c1bd830f077e 0x2374467821511b2 0x2bd421d8ddc842b)) (q (w 0xa44438d0308f6 0x345a1f5c8dd119e 0x8541f5828305e2 0xa4458805f104e) (w 0x363c6b6405f91ae 0x8561068cab060a 0x35ca02fc05f1139 0xd72178cd7105ca))))) (q (q (q (q (w 0x24744b2892b1352 0xfae0a683c10e2a 0x121617482e70ce9 0xa02262cd8f1add) (w 0x1f9c03d832d0efa 0x23541068021129e 0x1c5448e822d0baa 0x221c18782830786)) (q (w 0x96c07b80290d02 0x212a274c0f70d02 0x1f9c11f832d066e 0x2354106802104f6) (w 0x13a401488870baa 0x96c07b868111b6 0x276a010c0f70d02 0x8444e425b821e))) (q (q (w 0x36cc189402191ae 0x1c1c1b0823714ce 0x34c1bf814d0da2 0x32ac71588270536) (w 0x221c2ea88d50a86 0xc4e07b86810052 0x2b7a010c8d70042 0x16fc6b0837f88da)) (q (w 0x299a274c5cf047e 0x16fc274856708da 0x8642e7823f0b76 0x86607b80290d02) (w 0x28dc724842f18cd 0x204217853a89d3 0xc4a278ca371c92 0x17c46b80210432)))) (q (q (q (w 0x17e1198b868043 0xc12010c6a50041 0x364a10cc2e305ce 0x1a416243138402) (w 0x204c30388168a4f 0x155618c83be8a53 0xab22c3c3190ffd 0x1464489459b8f72)) (q (w 0xe641ce84fa8b47 0x1e603c817c8b97 0x24322f0c4990be9 0x1ec4e745ed8f36) (w 0x440ec830c8beb 0x37c40fc80150016 0x182604d82808bf7 0xdb41b88267076d))) (q (q (w 0x184e2ea88108c23 0x124c5cf461b901e 0x2a420e80468c67 0x247c0c34047814e) (w 0x288c33f8e76814f 0x2a648e875b0da2 0x18de1ec83dd09a1 0xa0c03d81fb04fd)) (q (w 0x754062859a8cfb 0x166e04d8d68818b 0x186418806112a5 0x1a960848a1316f9) (w 0x17b21c7c70f071d 0x25457045ed8eb6 0x17462e885be8d9b 0x1562370c5e30a99)))))) (q (q (q (q (q (w 0x31c41b846e981b2 0x3832375c24906de 0x150c41b46fb8492 0x1cbe12185d08e1f) (w 0xdc413d829b08a5 0x1cee26e854a8e67 0x20c40308b651065 0x1df624c8bea8edf)) (q (w 0x242a3c1c1411641 0x15342a5848309ba 0x1ee62d485948f27 0x195425f842f0a05) (w 0x14643a244bf8cae 0x14643a289088f8b 0x25ee148827c9283 0x33ec3ee49a98476))) (q (q (w 0x2bbc3f049b59572 0x3fc3eb49b79572 0x80413f49b99cb6 0x2e0413f49c3852a) (w 0x4472149c58402 0xd0432b49e783f2 0x284e33f8a038c46 0x2c7a514c5cd14fd)) (q (w 0x4ea40dc81b0a36 0x582025c04b0692 0x16fa531c0150022 0x150c12185cf1c06) (w 0xe7c1cd8e5294ff 0x2ade18c890a953f 0x16fa563c731080d 0x100c65c4ad58876)))) (q (q (q (w 0xcdc19685fa95b3 0x2b561268ad495b7 0xc1a53fc39f14fd 0x146c3c14adb95b6) (w 0x29f653e88f68f07 0x306a577c8f71a49 0xc643dd4b21873e 0x7641824b878fa2)) (q (w 0x2e960058011171f 0xff41ff853d1411 0x14643e943fd8cfe 0x14f628c883687ff) (w 0x2ebe408838b1219 0x20425ddc06502c1 0xe645fa4bbd8282 0x279c5318370978f))) (q (q (w 0x2b6e6f88ada94c7 0x30025f6c30f0cb5 0x364a5fac4dd0632 0x15b431c4c018412) (w 0x1e6c4534c158ae2 0x2f7a616c75b1837 0x111e32f8663088e 0x2f7e1f383e10b21)) (q (w 0xfa61bcbc70cad 0x12408a80890422 0x1260ac8858807f 0x90242cc12114c5) (w 0x5472e4241873a 0xb940904a638016 0x319e0a6886698cb 0x196c51b822b1b25))))) (q (q (q (q (w 0x4845d24c718cfe 0x2e3e0ee8b8e974b 0x327e2e783af1ac1 0x333e0ac8157109d) (w 0x370266dce1f0cad 0x19fc33a86770b66 0x33e6087873499e3 0x33ee1a086190cad)) (q (w 0x1902684c519120d 0xdb2687c31909ba 0xe6469c4d17856e 0x161c40a4d25873a) (w 0x13ec18c8dd48b0f 0x2c00a87689ad3 0x543b24d6d8022 0x17da6b7c0110016))) (q (q (w 0x25ba6d5c2a30932 0x25be42b88f1117e 0x16ea6d8ca890cc9 0x16ac2004dcb84de) (w 0x383630c86549b9b 0x200a70ec1fb1879 0xafc0ee4e1f8a36 0x38a613289e69c43)) (q (w 0x279a721c1a91065 0x39761b683710726 0x1012731c13f030d 0x3752732c121002a) (w 0x1012735c3a9074a 0xbac2ff4e6d8242 0x253c41b4e7585c6 0x545d24e77912e)))) (q (q (q (w 0x43c0ec4ba583f2 0x39f618383051752 0x19da3bdc13f0ef5 0x25643cd4e81897e) (w 0x546f78e6c9d07 0x16a47248d929cdb 0x1e0a742c67f0412 0x23cc6b74e8781f6)) (q (w 0x3a261978cc29adf 0x298a745c9e71c95 0x13bc48947c98f92 0x3ec59e4a638fee) (w 0x1fdc26f88dc9d23 0x3a5626f87ee9d27 0x198a74bc193060d 0x198e46e88db1bca))) (q (q (w 0x140a74cc121149d 0x392451b86b50b56 0x3a6e506892a8b57 0x240a74ec033161d) (w 0x241c42988bb16e2 0x25064a0890c96e3 0x2caa74fca8d0b7d 0x53444b4ea1886a)) (q (w 0x244c05b88149d47 0x2254463885f11f2 0x3a9e21684769d4b 0x1702600c1ef1801) (w 0x2c6f94ea9849a 0x35c26f9c01103f2 0xf8c4b84eab8c2a 0x43c594497188f2))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c6b98d929653 0x3ab615987ec9ae7 0x214445b80b71019 0x48435888650ad2) (w 0x55c3ed45698536 0x22de118859290a3 0x20346b64eaf8412 0xf8c21d8b8e9adb)) (q (w 0x1fc426f88d69d63 0x1ed424188109d67 0x1f7c26f88869d6b 0x1f5426f88089d6f) (w 0x3aee2d385029d73 0x117a027c235009d 0x2746e4423584e2 0x117e3418e4884e3))) (q (q (w 0x2020cbc1971c31 0x1a0c51b40818d06 0x1e661488798946f 0x9024dcc2ef1371) (w 0x150c2ab424182b2 0x2a4e3448a928aaf 0x38ca497c0d3125d 0xabc5c84dc983de)) (q (w 0x35ee3458d7a9723 0x13a268dc0091a35 0x15bc5ee44e98d06 0x13c634184f097bb) (w 0x31c22b7c56f0ee5 0xce474247738672 0xbc654182f098e3 0x65a4e9cc1513a5)))) (q (q (q (w 0x1a2c6e4419781a2 0x346e00b8d1a9b93 0x31c23b9c1ef0ee5 0x1a0c7554c7183de) (w 0x46408b81da9c33 0xf461e886809c67 0x279a724c51b0f69 0x4847454e8584d2)) (q (w 0x10ae0a1842a9d17 0x221a755c3e50bf9 0x50c40b4c8b9916 0xe4c1c88dd49d7b) (w 0xe4c1c88aee9d7f 0x18de31b88ae9d83 0x203a761c26f1ba1 0x8045214ec58286))) (q (q (w 0x3b2615d81dc9d8f 0x2dc2765c20d1b79 0x373c4484b718baa 0x2dc4484890d1022) (w 0x2a242a5875d1446 0x1fc407d89409b9f 0x373c0d18b711062 0x22224a0c7891b0a)) (q (w 0x1e225b8c88709ba 0x13743c44dcf9b9e 0x2f0c40547899b9e 0x23ac46788e71112) (w 0x34ca3c4c1b50f12 0x20d25e1c2491832 0x46a60cc8e91d4a 0x3a444084dcf81a6))))) (q (q (q (q (w 0x852766c7f11062 0x376a767c20d14ea 0x3a444174ddb812a 0x235444787ef101e) (w 0x235c76688909da3 0x205474888349d9b 0x3b4e46d87f5112a 0x3b5647584dd11b9)) (q (w 0x241a76bc48307fd 0x3b6e4868ed98baa 0xf52189c1ef0625 0x2d921d3c3a7051e) (w 0x4fc1ae4edd8a32 0x20c2770c3831dbf 0xe946d34ee392a6 0x3b9e2ea888e9dcb))) (q (q (w 0x394a774c29707a9 0x3bae4258dd509ba 0x25a407d814d12e9 0x23543f7882f11c6) (w 0x175472f4eed8baa 0x235c26e88e49cbf 0x2dc444a4eef9216 0x5c0688d9c9de3)) (q (w 0xf4c5e14ef38236 0xdaa1e6c687079a 0x1a0277ac30504e6 0x8ec4f343cd879a) (w 0x3be66f88ef49def 0x250277dc3d30d01 0x1a1c346899b0f12 0x7723c4c681079a)))) (q (q (q (w 0xfcc18d82bf142e 0x1a0477d87890d0e 0x27644ac894e9283 0x282c5ba86389dfb) (w 0x24043ca86d31272 0x18477686050fe2 0x2e3c6ee8e6f1322 0x1a3426e8997142e)) (q (w 0xfcc77d831b079a 0xc1c07886870f12 0x266c34080f71282 0x1e642b48d389283) (w 0x15a615f82b303ba 0x3b4476989551d99 0x1d9c3af86d91272 0x39bc3028a890a96))) (q (q (w 0x6fc3468d850236 0x1c8c1008569060e 0xfcc4a081b9035a 0xf3477d831b0f12) (w 0x1af21e6c6810d0e 0xf344bb45698106 0x8521e6c6810d1a 0xf341068a7507a6)) (q (w 0x15fc3fe43cd8d02 0x3742391c6d307a7 0xf441e6478983b6 0xf463478680879b) (w 0x16fc23a826d1519 0x92c21d809504fa 0x1d942ea874a8f33 0xf342a283d08e97)))))) (q (q (q (q (q (w 0x250628c87a88ffb 0x32b24aac51b0e89 0x22c0e74b7599a2 0x236046819c9d9b) (w 0xdbc1b682bb03b5 0x5740ac87f89da3 0x33e60898cf89da7 0x3bee0ad81550ed1)) (q (w 0x82579c08515e5 0x5444c64eff89ba 0x3c0e2b38b529e03 0x1c54396895f1901) (w 0x6144ba891d0902 0x173405784909903 0x9f423a891900e2 0x92c21d85bf012a))) (q (q (w 0x2be3fe80718a8a 0x2bc6ecc0651bb1 0x92415d8370815f 0x145c28a8c809e0b) (w 0x109421a814d1656 0x3bb44178327011e 0x3c408781170fde 0x23b445d88530a8a)) (q (w 0x264c23b4c818baa 0x2574288840313d2 0xafc5a1868092bb 0x29ae2498a6b1327) (w 0x2576212843512b9 0x1ec48a8e83129d 0x17540a68a6b12ba 0x32045258b43905e)))) (q (q (q (w 0x265c2ea88a50042 0x24e463d4c819e0a 0x31ee3b3875f0e3e 0x153c2f185df1275) (w 0x3bfc640493b98f6 0x1ff41e6874b1e0a 0x29ac5a44c7b815e 0x146c535c8d509ba)) (q (w 0x1ff40ab85d5101e 0x31ec057874b027a 0x203c0a88b429903 0x3bfc09e8a6b0a36) (w 0x23544478c7b0e96 0x1ff40578c810baa 0xc3c49d40af879a 0x2d0e1d08ed094d7))) (q (q (w 0x1d9463dc1171495 0x320605787fd00e2 0x2b84741c2c50531 0x1fc40d38bd71ddb) (w 0x20444c683790256 0x1ac0ae81531122 0x4c007806d00ca 0x2746884f07914e)) (q (w 0x152c1bc82830ece 0x3bfc4488811180a 0x1d940ad81511e02 0x320409e88a71e0e) (w 0x1f32602c0af079a 0x3c143b24c818366 0x264c4844d11815e 0x2dba4c9c4930932))))) (q (q (q (q (w 0x1444265854f086a 0x247452b8a0b0eb6 0x1ec4a786d10da6 0x53446b899312ba) (w 0x2bc4488c051062 0x34443b2895d8ffa 0x3bbc3fe80af00e2 0x3764038c0af0a8a)) (q (w 0x2d244c988d696df 0x257409e8157131a 0x2dbc3b285451dde 0x266c05787fd00e2) (w 0x56c0ae876a80e3 0x7540eb85f6815f 0x1ff60378c7683af 0xdc42e083e303b9))) (q (q (w 0x1b9a4aecf050492 0x2502373c24b1c4e 0x21544a7494186f6 0x2dbe100827a9327) (w 0x2e12602ccf31da1 0x3643014b8581b6 0x260c1ae4c7781ae 0x260e38e870b077e)) (q (w 0x9fc140822d1ded 0x2dd604e8b7499e7 0x2e3c186811306a9 0x7ac0f381d903ba) (w 0x17e02f8c009a23 0x17c22adc55b14a9 0x4f45714c018f62 0x5c64dc81709def)))) (q (q (q (w 0x1e224dcce030b81 0x2a0a3c4c1df03d2 0x3c060fb81f10696 0x3c1e0ad815d0ec9) (w 0x326a784c247166d 0x326e1f383e5002e 0x14324dbc9b710d1 0x24ac3a78f0b829a)) (q (w 0x3c3638f8c3a8e9f 0x3c3e0a1838318e9 0x1f2a788c1b90f79 0x1c1c0854f13851a) (w 0x2e7278ac6d10217 0x281c0c24f1796f6 0x31f61fa8c7c940f 0x2f261bc8bc91679))) (q (q (w 0xf0a4d6c9ad114d 0x8ec0904f19936a 0x3c6e1b7836d056e 0x317c035815703b5) (w 0x55c0ef4f1d92a2 0x1ee610287b89e3f 0x3c7a09ac1ed0269 0x9040084f1f82b2)) (q (w 0x3c8612381da8483 0x34ca791c23104f5 0x3c961df828306e6 0xf0a793c1b50fbd) (w 0x3b340ce4f259e4a 0x3cae11684e89e53 0x254274ccdef1d31 0x3162796cc5f00d6))))))) (q (q (q (q (q (q (w 0xa6c5504f2f873e 0x834655830d061e 0x37c46a383069543 0xcc1404f318bf6) (w 0x3cce15d830103ba 0x612711c0331c45 0x32144194f358db2 0x3aae1f38eaa9e6f)) (q (w 0x5c672d81711039 0x3842787c5251e1d 0x18647324e11807a 0x50c63a4e658f46) (w 0x283650684d098eb 0x334a79cc0350425 0x24ac72b4f3b93da 0x9244dc4f3d830a))) (q (q (w 0x280e3418a029373 0xefc18782830429 0xc8c34f4f3f8782 0xcbc6c486569e83) (w 0x4fc0538d009e87 0x2cc03b81c8814f 0x2ce058829880ef 0x24227a2c28d0f9d)) (q (w 0x8b41894f47851a 0x11cc2db85969e93 0x1c007811a9e97 0x12d405c8aa29e9b) (w 0x4b405c8184896b 0x4343ac40b981e6 0x5742a84aa38222 0x36ee0078dba9e9f)))) (q (q (q (w 0x22a27a8c32d15dd 0x1a1c5744de39bc6 0x3d4e0d7883295d3 0x3d2a4f5c9eb0a1d) (w 0x243a13ac27504e6 0x134c6c584dd1426 0x82c4d04f4b91ce 0x3d5e5768a549eab)) (q (w 0x7727acc7410999 0x383a7adc609012a 0x388c08d4e0f8576 0x9ec29382809ebb) (w 0x149e12383011be2 0xc1c10582bb03b1 0x28445814f5f8616 0x427b0ce1b0c0e))) (q (q (w 0x3d8e1238d5515c2 0x3d963a18a570a15 0x139426f8dd71155 0x18ce30286329baf) (w 0xc1a7b3c20d0b2d 0x38742684f69865a 0x38763508a0b05f2 0x346624984991a31)) (q (w 0x14427b5c2a30d49 0xb9c33b4f6d8932 0x11627b7c6230cae 0x2c6e944598806) (w 0x351c1634dd38022 0x3dce1418a2a9ee3 0x14b27bac2a31121 0xd824e4c4e31392))))) (q (q (q (q (w 0x3fc4344f778536 0x95c1af4f798fc2 0x26d44db425784c2 0x264e0a6899284c3) (w 0x227c444879d1015 0x1fa453d873c936f 0x3a2253dc89f10e2 0x351c32b4e898d06)) (q (w 0x3df634186231ef7 0x3dfe19c82010989 0xf027c0c2491e49 0x8fc4f34f83851a) (w 0x2f662728bd89f0b 0xdaa7c3c29b0d49 0x1ce411c4f898536 0x18c2208239886e))) (q (q (w 0xd74785851104a6 0x1e2c353875306c2 0x94e0a685f70f1a 0x25ea21bc52515c9) (w 0x24dc5914739847e 0x24de38f86d9077e 0x25ee17582e30c01 0x37fa6e5c23f1b95)) (q (w 0xf526ffc67f0662 0x19fc6318dff1df2 0x3e2e0fb83911df3 0x198a62ec14118b9) (w 0x163432a8a19077a 0x227407b8567041a 0x170c21a885c877b 0x14941de85bb0b82)))) (q (q (q (w 0xe6c1b888dd027a 0x374c6a38afd05c6 0x234c458822504ee 0x9ac141824906e6) (w 0x209a1dec3570ec6 0x1c5448e8bfb013a 0xef4140807b0782 0x2274141824906e6)) (q (w 0x34ca1dec3570ec6 0x198e11d8393051e 0x212a42ec33f1c19 0x61a706c3910726) (w 0x3642514f8d923a 0xdb430184bd1f1f 0x2f0a7c8c2b71cea 0x3e4e1378d5104da))) (q (q (w 0x22de10288b717a5 0x9245288f931096 0x3e5601485651f22 0x3ce413d4f9792fa) (w 0x30cc51b4f3984fa 0x2e5e2f58b969f33 0x212a7cdcf9711b1 0x196c3108d4b1b9a)) (q (w 0x92451486571efa 0x17ac46980f71162 0x22c45148c330052 0x1f9c50c830f11a6) (w 0x92444e886f062e 0x6cc14c4dcd8052 0xb1c699880903de 0x170c33283730716)))))) (q (q (q (q (q (w 0x1d74524872f1446 0x134c6198a5b0872 0x1f9c50c88d31162 0x92444e886f062e) (w 0x35e2397c5190052 0xb1c4258dcb04d6 0x32c432b865b15fa 0x235452a88cf0e5e)) (q (w 0x9246e688dd0baa 0xc3c2f5802901ee 0x21bc18b87e71432 0x11b4340472f913a) (w 0x7cc1638adf1516 0x1cbc7cd4d798492 0xbcc1248f888e5f 0x1c547c04dcb890e))) (q (q (w 0x22c41d08dcb1b9b 0x3e2628d850e9efb 0x227439788b11b99 0x2f4c4be4f9d8052) (w 0x212c2f58249077a 0x3e746e5839f0736 0xa44378f7d1012 0x25f63978f9b113a)) (q (w 0x368a6e5c20f0c11 0x1244048525178a 0x235467e813d1b96 0x27a417985d50536) (w 0x9247c08715090e 0x1cbc4be88dd1162 0xa4437889d1f36 0x374471a85668e5f)))) (q (q (q (w 0x198c12483971c1a 0x61c413486f9162 0x29e47048ad492fb 0x1244ed8e03012a) (w 0x3dc340818f1b96 0x9246e886e517e2 0x37442b388b10cc6 0x21bc12488b10cc6)) (q (w 0x29e639780291f2e 0x5740c6871b0501 0x337454784728e37 0x26842c786810aa6) (w 0x22c4699829701ee 0x16c412486e502ee 0x2eec70185c11c9a 0x1b940bb8bf10e36))) (q (q (w 0x63c34045538492 0x154c2b385c11c06 0xb9453c814902ee 0x21bc372836b058e) (w 0x3dc39782491f2e 0x18244ed45538052 0x1d8c3728bf100ca 0xd5c12489a104f6)) (q (w 0x1c6e2a981fb0052 0x23c23787b90531 0x3dc2b386811af2 0x92413d89a10e36) (w 0x1cbe014855303f6 0x1cbc3b1c46d0b81 0x7ec01489a10492 0x3dc3408f970aa6))))) (q (q (q (q (w 0xe841de88088e5f 0x7ec014824904f6 0x1bec14c43bd8aa6 0x1944ed81ef03e6) (w 0x1c6c3728bf1058e 0xa4124827b1342 0x209a437c55303f6 0x1940c389db012e)) (q (w 0x1ec6058cfd027a 0x24742a981fb1342 0x1cbc50c8f810e2a 0xa4458871b113a) (w 0x56c4be4a7990de 0x37942f9497d827a 0x25f467e829b077a 0x1ec46c886f14f2))) (q (q (w 0x236c2a981fb1342 0x3e0438a8787123a 0x1c6c44e872f1432 0x157c4bf80291162) (w 0x3e541de886e8e37 0x1c6c71385d511aa 0x154c0fd824904f6 0x4c2014c8d70052)) (q (w 0x12ec7c741318136 0x12ee5648c08877b 0x34b22a9c24906d5 0x338a38dc39d0732) (w 0x4246908e370c6a 0xd4c50587550e06 0x1cb2397c4990ea2 0x32da437c4d509b6)))) (q (q (q (w 0x25f626f854f1442 0x146c4bfc9eb0a99 0x28860a18f889433 0x7412c82db1549) (w 0xf0c05c812d043a 0x13205cc189025e 0x89c056802f0272 0x196c219859508ee)) (q (w 0x1a2427c85a70812 0x15f42fb402f8a7e 0x1bdc39882a90056 0x5340a589330d2a) (w 0x133408181071a42 0xae65c84170932 0x2fc44a88f030ec9 0x136124820b041a))) (q (q (w 0x1341cd839f1add 0xb9c183404d8402 0x8044798df11ade 0x61c03d8ade815b) (w 0xc3c59a8715123a 0xd947838831060e 0x134486820b027a 0xe744088393114e)) (q (w 0x159c2dd404d815a 0x99c0268b110273 0x13610680ad04de 0x13410588c11809) (w 0x35c5a98764815b 0x8342b3820b015a 0xdac11d804d12a2 0x3892154c04d0476)))))))) (q (q (q (q (q (q (w 0x37c452087650492 0x13410088f30552 0x3c0a026c20b015a 0x91c0268b0f1956) (w 0x35241358d6e815b 0x91c02682e704f6 0x19460240ad815a 0x2b400388c10502)) (q (w 0x2682056c04d048e 0xaec3b2804d0136 0x136026830d015a 0x2b619683371add) (w 0x154205cc0b9077d 0x45c08c87651e0e 0x20c14c42a9809a 0xefa1b2cd8f0502))) (q (q (w 0x1943b244339242 0x13e602682811c46 0xa0c1c88927114d 0x230456f8bd71ba6) (w 0x4f4418837311e6 0x804105876500ca 0x3c4154837109f2 0x20c2154c04d1c1e)) (q (w 0x34a404888a7139e 0x9ec799807b0506 0xaa415783010502 0x3c447988c106e6) (w 0x3cca154c04d1c1e 0x13e6180828100ca 0x2304154836b06de 0x2e0a026c249009a)))) (q (q (q (w 0x12647b242a98932 0xc6444045519972 0x3cdc43d457d912a 0x1cc60a688908def) (w 0xf3633f868b0799 0x23063d9831d0fa1 0x3b82490cc1d18b9 0x37a46d4492793de)) (q (w 0xcac7c54a418cfe 0x8ec1c98e7a94f3 0x2b2633f8c63051e 0x133c56aca051c6d) (w 0x38dc4ff8c389707 0x224c07f897c93ff 0x16b25e2c8890fbe 0x42446c4c05885e))) (q (q (w 0x30760dc87ce9817 0x317648185d51211 0x2682694c09d0ded 0x34ce124827d044a) (w 0x35e633b8afd058d 0x1d6212dc11504b5 0x23c6994da99b96 0x2eee06b8bba9bcb)) (q (w 0x3212698c24d1a61 0x336a706c109141a 0x33342d683f7085e 0x359266dc2af057a) (w 0xaec0ee83e303be 0xf044f285629c4b 0x36cc18089a093cb 0x25f217ece2505fa))))) (q (q (q (q (w 0x32dc44e4e2588f6 0x1b1a799c8a91cf7 0x3a4c475444f889e 0x24e0498a728d8f) (w 0xf02539ceb311c9 0x20a279bc8a7175e 0xc045174f658a7a 0x348c44f42fd85fa)) (q (w 0xa0417d8cda8603 0x91c04a86cd14ce 0xc2c71682f0945f 0xabc15e81210672) (w 0xcec6cc42f185fa 0x37fc0904cdb9506 0xabc33f83971462 0x17544774d239592))) (q (q (w 0xa4c02685731d96 0x3be633f83d51df2 0x2dba7becdef1ba1 0xd8c1578f7d0526) (w 0xd8e6918ac91df2 0x15dc5b7c2490b75 0xd8c19881211bde 0xbc21b1cac9055e)) (q (w 0xd8c317833519ce 0xbc633f8ac91a46 0x28e453c82011749 0xcd47388ce706c7) (w 0x29e6178867f0c5e 0xbc4182867f06c5 0x339e0688f0486c7 0xa5c47989d90f91)))) (q (q (q (w 0x76412383711b76 0x31e43d689df19ce 0xdcc1ca880d0a56 0x22e45d48307060a) (w 0x7dc2b98b5115de 0x23fc0f8867f1472 0x23ec2bc85771c9a 0x1eb477a83d48f5b)) (q (w 0xbc433f836311c2 0x1754479436394f2 0x272c3e4c8ef0f5b 0xdaa45cc5730aea) (w 0x2b2452089e7078e 0xd8c45c83310656 0x9cc09c42f185e2 0x3b9417283051c56))) (q (q (w 0x19fc33a861d090a 0xd8e6c68ba48273 0xd8c18786051291 0x4e41b183331b0a) (w 0x37fc33a86790a26 0x131209cc67f1462 0xd8e14982010662 0x80419889810989)) (q (w 0xf1c5d249818526 0x26041fe83c79a5a 0x4e41d483ab074a 0xc4c75584c48273) (w 0xf1c14982010662 0x15dc1d48671074a 0x7646de874a878f 0x5400881f91bde)))))) (q (q (q (q (q (w 0xac46a40118016 0xd84481882f10a6 0x18dc4cb85d50bd2 0x1a9c3a087870d46) (w 0x1d9c3ad876108f6 0x14ec2a58dbd0816 0x361411b85b50b66 0x4547118db3038e)) (q (w 0xb346ff85c30aee 0x3c477282970506 0xacc14d830b0326 0x144c1788139078e) (w 0x19fc19583050292 0xac4b68b8e8057 0x235a015c32b1c8a 0xac4848eef0e8a))) (q (q (w 0x144c159830b01e2 0x19fc19583050292 0xac53a8a648057 0xf9c1f185c08057) (w 0xbb4337807887fb 0xc1c0e380d10192 0x2e3c1588daf1652 0x18742b380ce80f3)) (q (w 0x71a064c67f0cee 0x19bc17681790266 0x32618381930192 0x83406482b31e05) (w 0x82c13983fd00f2 0x19fc77282970056 0x15dc6ff80110656 0x173c09c82f1078e)))) (q (q (q (w 0x1e5441a40118272 0x152c3b386d90a86 0x1fd417888950057 0x361400888db0a26) (w 0x19fc1d485cf0cf2 0x20d2064cd8d0666 0x3c40c98133830a 0x4e465589988273)) (q (w 0x1f445bc87670db2 0xcac77282971216 0x4433f8dff1baa 0xf1c4c041398192) (w 0x38ac4cc41799cd6 0x19fc09c85130292 0x37fc6ea832b1216 0x4417880c902f2))) (q (q (w 0x20d40d188148193 0x2254064814d0286 0xaa008c01105e2 0x6d43fa88db1b0a) (w 0x244c17888950a32 0x1254635402b8022 0x1d3c3c1841908fe 0x236c07889dd1656)) (q (w 0xccc73e830700a2 0x5fc75281c70536 0x50c28c88c911f2 0x44489802b102a) (w 0x3263e882f1112a 0x32409cc5431069 0x12ac2f786f88193 0x146421587a9018e))))) (q (q (q (q (w 0x6fc60c8d850706 0x205417780c9035a 0x225400889130056 0x2d64425402b85e2) (w 0x13bc0a6854b0ece 0x1312064c7ed1a72 0x804198831307e6 0x150c06441798526)) (q (w 0x23cc4e58e5e8193 0xccc5d283318aea 0x21946f785190192 0x31aa064c1790d62) (w 0x1e0c20c843f0952 0x3c44ee8b2b0e9e 0x14405b829b060e 0x234445788491012))) (q (q (w 0x395419589db104e 0xacc3bf8812816f 0xe0c572447f8536 0x3c40c287f91066) (w 0x1b64353847f060e 0x2d243b3875d0932 0xcac05b84dd0a96 0xacc7b440b79caa)) (q (w 0x126407889110953 0x205c46e8b490f06 0x395405b8ed5106e 0x6d44d38b290352) (w 0x2de19580110056 0x20da255ce910e1d 0x12ac40b81a30f2a 0x23742a587670db2)))) (q (q (w 0x1d2a255c7f714c6 0xd842b3823716a6 0xa6c15882b30416 0x3c4183830b1956) (w 0x1b64195814d1256 0x13162a587670d4e 0x2dc0158d87104e 0x37c4bd88d88bd3)) (w 0xe0c3ae849304be 0x2c54404854b1692 0xac2f481a31b0e 0x2f4c0b70656)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19948530483311984024567814),(5,1026919682631073927),(8,76473708684614780268765281),(10,1026919682631073939),(12,657604719695413264),(16,12886425686),(20,1491030),(21,74961665961860862768513121),(23,1121523315909460169),(31,1040432129505370247),(33,14564114486),(34,117570471193471488694116358),(35,5517469059042582719095983793340422),(36,842259452384034902),(37,75263602025642968384438417),(38,12550856816),(39,128103306305670),(41,117570471175457090184601610),(47,8929264587446643253417),(48,16308748318),(56,9150621010532305518689),(59,37222603098597378193688949778312970376),(60,2821366892520284012029456617315539883392057478),(64,1139547611231649980),(70,999886538786652305),(73,102815478571147),(79,11843327642267988451354),(83,2398342468350616248334),(84,710652846410155876390106005564),(86,833266547921461360),(87,9150427321111833264248),(89,941357887116378280),(91,41210611681263204978592558145067515963),(92,29233222134314316329596799643072931737703702249482),(94,130307631538349),(98,282270278373146871828672757766),(100,41875712456986150665824122899190980705),(103,1851531),(111,8458230325794783856397525666996250),(112,11812397191),(113,26106183779),(119,65289853400927223210492040),(123,2105430),(128,503638508511097501600358499547805483597858),(130,1139547611231740086),(133,126039482375448198067478559),(142,100066162573463),(144,1026919683100868776),(148,874015894275570605475630432285),(149,4464548965583463874585),(152,11812544647),(153,10552654589738923278358),(154,7084382990303170502807),(156,136354408103966),(162,950361788171845811),(164,1153060607593193651),(175,837756402579759239),(177,102265185861787),(178,1026944424327389378),(183,9445872510050443632828),(184,100066162573335),(188,9298276011972557725865),(192,1544751716363321358),(203,85222285762590),(235,203417369329699),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,16711688351),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,1751956332824813574),(265,1035927981128999046),(266,1040438178900009136),(268,103916131229862),(271,4612208495362153349176),(282,16913375373),(284,342314806319341578),(288,8412557569709195894923),(290,4464634531228745654297),(297,4243192534800615751711),(299,1414190210337841178),(301,824242854582894678),(303,37783396492990289057349692),(304,1116998272919207993),(312,9799065630),(314,1040445876420878507),(335,10671538203),(336,15839346861),(340,10588976097091951779865),(341,11289920813158069854226),(342,11289920815357093109778),(353,76171477315281164491440278),(354,13557440685),(355,8929070911221921120426),(356,1089973376486105234),(357,157240296693791),(362,9445872510600199184541),(363,12987507738068535484508),(364,6863017558368784269427),(376,1008928925031030967),(382,102816619585687),(384,8265006121920630620221),(393,1089973376754573481),(397,101167352119431),(408,8449626699892155318440),(423,1116998273120780440),(424,1116994424628682904),(425,3449203),(433,106665581404329),(434,7084324436910139555979),(446,12282364039),(447,122609171144877),(450,123617277192009961460531234),(455,2515266397298923014271456770277404),(467,1153027619828375709),(478,14832787611),(483,9335119960524277104823),(486,17248559287),(488,1135043460573413568),(489,15532703502249109282872),(500,284757040223120366120475312162),(501,55617339503370884820107295),(502,14794739153262386675778),(505,138555110088899),(510,1597610),(511,1134986277444886544),(514,133605830836370),(515,1468229558448218118),(517,936859786657513607),(519,69520909383212929630978182),(529,14020966716625669070901),(530,1035949973643051142),(532,127008761258150),(533,436897547869970461),(534,136355079921832),(536,936845489248239752),(537,2398346976348290105366),(539,126039482614154371480657946),(547,63140865388219903148654454255768895554),(548,4612122911573788540950),(551,14027432106),(552,1026942225639629000),(553,1396207697397170198),(555,1026942225639678146),(556,7342448204467465871385),(559,1139547611231748280),(561,4243147501553120960534),(562,460568704982101429442708758550),(563,7017998475369454239003046335037446),(575,777481659705993766707846332475),(578,1153060608666968245),(579,3383607),(580,122059348295819),(590,12470512451469814947858),(592,16242082003),(593,14228807826),(594,16242073746),(596,1094475326912929942),(597,5111781305784442066794405258035259),(599,517249969341432039186687935647780430217282),(600,25942769225122153660684405521167855167062856146970),(601,1040453573673099399),(602,16617236399593237087901235419493253126),(605,37783396443450692887576605),(606,133605831123122),(607,77380440032886443751178392),(610,477900170198562409825958322207),(611,1040438178900009113),(619,15101149329),(628,9335174031210347692209),(632,626472924476817976968210743453),(633,9187505493132019597506),(634,8412728726838417309849),(636,58639802157850231854817431),(637,819754099772031030),(640,127558852821161),(642,37783396492985339442847800),(659,68915671624574579705569419),(660,9298248970029465772060),(663,9335079445721964413122),(664,8412728729037172129949),(665,77378373740823565755949180),(666,3579064702804949336093),(669,9335079443521531822237),(670,1134993974026280990),(676,102816283992203),(680,4243165516503265656902),(681,12617998514),(682,1441218405574606903),(683,13960265887),(684,14564352146),(685,1843409),(688,23757373539),(689,1711436585662947388),(691,16242229475),(692,11812348043),(695,33853944681719847509622818),(702,9150449853946866901047),(707,9150404801458388541468),(717,15503589511),(718,2454431560583041301546289728946210),(719,238048629981232),(721,1135043453593067613),(722,13282160193960348811304),(725,5192923331459304437516757691080856),(726,128108541313192),(727,136355079848104),(734,15168282797),(738,1117019716349083831),(739,37783101318063510128123952),(740,1639371844329504812),(741,6973711533059362496566),(744,112713499254954),(745,138554371571884),(747,27112898662),(752,1666395641519726642),(754,15503999111),(755,4611978784841981575194),(756,337597330892908175184630110223603524616251),(758,15201252092018999099409),(762,5276061572045281157142),(765,68915671624575129729958038),(772,11409866887),(775,13724918087124272185396),(776,76169411027718040785748122),(777,10469826588),(781,15436316700),(788,9445872512800698884269),(789,1135041812513849524),(790,1135043461982617780),(792,1400651923061030943),(793,1094477526070108243),(795,22951780374),(801,227051231723542),(802,102816283811987),(803,14564352151),(805,124807925784691),(817,106665581437101),(820,9482743481300378353868),(830,3288653839),(840,14351864145614343323654),(841,122059750563975),(842,14499438098204019736582),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(850,3209985700644520189978),(851,3547451),(852,4612172457770182328380),(854,999913480042717323),(855,176475575934998),(856,837768498281513018),(857,3481873),(858,133605831155925),(861,3318037),(862,11812323467),(864,3449113),(865,3514649),(866,3547417),(867,1135030261601239129),(868,3416349),(869,3514653),(870,11409891467),(871,37782916774041236120223758),(875,3514655),(876,3547423),(877,14499591230488700059682),(878,14647165183078376472610),(879,1819515829424324652),(880,1585329197751697457),(881,26576027750),(882,12617998490),(883,16913285259),(884,14564352155),(885,9298023807093950349466),(886,102816149545099),(887,18136064199188363872485390),(888,1042471548207216034318083653688),(889,3186995),(890,11409399883),(891,86447125146319662665621518),(893,102815478456455),(895,3209985700644520189966),(897,3547447),(898,141304224719091),(899,3416379),(902,13872496542762679066649),(904,96768365830279),(905,80273610948675),(909,8412566580757278294173),(911,3547457),(912,3187043),(913,10588976090494949449784),(914,3187015),(915,14647165200672710262850),(916,1117019716348854414),(917,14942313105852063088706),(918,15052993570294320398402),(919,104878779481596708480540703),(920,102262097829915),(921,93698650895144331652816918),(922,711649014735487006),(923,213860112490506),(924,11611021454),(925,1585333595798208599),(926,2398346975798534291481),(928,3383639),(930,4243188036700492980246),(931,3514711),(933,126453636219014),(934,2842945),(935,414376249654501398),(937,3514715),(940,1089951383434608754),(945,124259780608143),(946,80273610948720),(948,702641815480746012),(949,1116972981198831736),(951,47757182105785167189311518),(953,76473745573595479300038825),(955,999913479908810891),(956,15838961803),(957,10588701346725873573917),(958,12765709912188188352541),(959,1414199006430904349),(960,1121530462130938039),(961,436897544447172630),(962,3416435),(963,3383667),(964,1135013768524284038),(969,12987624773931600896017),(972,16913252491),(973,1585329197751664657),(974,1441187618846343197),(977,134156727894228),(978,13024040860175338709018),(980,4612208489316651565116),(981,414376247775412238),(982,1876071),(984,3039553),(988,136904701427881),(993,1153060608666992733),(994,4612203985716755750934),(996,1884389),(1005,684627416971264024),(1014,810742502202212376),(1022,122059750727819),(1037,3579064714899308666909),(1053,819735405792378934),(1055,837749804301860922),(1057,864771402066083904),(1058,133605831188693),(1059,1544797899945754650),(1061,98967590600790),(1063,1008886590141939808),(1064,56523075042764573104979992),(1066,157785422118938),(1068,68915671611059932532818076),(1070,9445854495652739293365),(1072,563009332015751197),(1074,1135006073687965820),(1079,123314123386405015691821122),(1115,127008761004201),(1116,1876151),(1120,9150269686871960772624),(1162,126453434687504),(1163,7708108008393217311207110629400635),(1164,122059348320398),(1165,141300801806478),(1166,3383583),(1167,2629919),(1168,4612055343835482660889),(1169,9150621011629736509529),(1170,11437373169657520209951),(1171,10588994080701652656157),(1172,1117015863091658841),(1173,157234122448918),(1174,10552654605134636974102),(1175,103366643605651),(1176,14899847313),(1177,14942159955973921529862),(1178,157784281120816),(1179,1072112597870639041122626953241),(1180,3449209),(1181,4464621025927824416824),(1182,37782916774043986845720624),(1183,1008908577555079195),(1184,4612208489316382941243),(1185,133606233923782),(1186,126458870505568),(1187,11812552849),(1188,4464634536726975152184),(1189,36574175471427282584936465),(1190,4464634536726706651192),(1191,157234122448910),(1192,1094478076094898346),(1193,126454441320478),(1194,4243188034501402140694),(1195,1035930175721955355),(1196,2892063),(1197,3088695),(1198,8338770595062685450374),(1199,1441187618846318617),(1200,3579064711049407315982),(1201,16643981415),(1202,3383611),(1203,1589803657770450970),(1204,1035907085978312785),(1205,711647912471961630),(1206,1360011),(1207,33853022344527157685223464),(1208,8412715216040072102030),(1209,94018847850526),(1210,3579064711049407315990),(1211,15436873824),(1212,15436611648),(1213,133604757184693),(1214,4243188033951176531990),(1215,436899746759131162),(1216,129755325587625),(1217,129361814882671981649944602),(1218,9150625517433353994438),(1219,1094478076094881962),(1220,12215115830),(1221,127558852591799),(1222,85769423954013),(1223,1026937277300359313),(1224,1094475876802961555),(1225,369335855334285326),(1226,188580270710872),(1227,15436562490),(1228,136354877866097),(1229,16644882552),(1230,1585354488129790032),(1231,11812552843),(1232,12550717582),(1233,127558852591751),(1234,8965991420966902775942),(1235,101167351931015),(1236,102815948218510),(1237,1288077326143643679),(1238,864776897878794299),(1239,1013431975237787790),(1240,282280554095039643588122443794),(1241,11437526296992653131814),(1242,1116992773347090489),(1243,96722330575308749361905720),(1244,1017916882429395100),(1245,1288059732078305294),(1246,9445854496203233575094),(1247,1153060609203740843),(1248,2629947),(1249,100616656527502),(1250,100616656568462),(1251,86321931223104),(1252,168796671290074395025922142542957067337753),(1253,127558852821175),(1254,1139547611231568050),(1255,2398346971950243561486),(1256,127005875372202),(1257,62476231120297846563851675032787419202),(1258,4612172460519632535612),(1259,1139513522008596634),(1260,1585335795895246865),(1262,3579082725447916797974),(1263,3514721),(1264,2892097),(1265,4169401060404111015953),(1266,4612208489314839396400),(1267,1026919682631098536),(1268,3383643),(1269,194069976924186),(1270,2842939),(1271,2580767),(1272,4612208481068501950493),(1273,851283146058317978),(1274,1134987379708313724),(1275,102816485294234),(1276,633901773675279393490155708573),(1277,3579082729848245289008),(1278,4612122911575667630102),(1279,37783174906860530037088278),(1280,2398324453952576495638),(1281,1139547609419391129),(1282,2810167),(1283,2066283055127776673814),(1284,140754468774108),(1285,3449175),(1286,1292580927314640918),(1287,3247018808625449877526),(1288,3088727),(1289,9335174020214291865753),(1290,1292563332980850710),(1291,1441931),(1292,436893149286342682),(1293,127005875388566),(1294,1040442577953046670),(1295,1117015865104736310),(1296,1558298802350678045),(1297,3416445),(1298,77380440028378443594170535),(1299,9150593972441799458873),(1300,16980222122),(1301,11812552863),(1302,14315123807345938333762),(1303,77380550735848540630048907),(1304,140754468774076),(1305,93469629702283),(1306,58639839069356077190848646),(1307,1139547611231617208),(1309,133606032556210),(1310,16309330098),(1311,1139516821147631770),(1313,12550799526),(1314,999886538786652299),(1315,999901932284985483),(1316,15839346875),(1317,10671571094),(1318,2580791),(1319,1139547611231699122),(1320,133606502359210),(1321,16980361409),(1322,2097377),(1323,3416411),(1324,2842967),(1325,193522435891288),(1326,133606166642866),(1327,1558308699163516954),(1328,126457260597382),(1329,9298275989428407902297),(1330,1884355),(1331,127005875323022),(1332,1022417731398590602),(1333,6825840304956363178049),(1334,1134992872366907451),(1335,8486340029205837258813),(1336,8929061886975671803965),(1337,123155503775833),(1338,15503745190),(1339,2398328957551734079502),(1341,554655172754509353296666787871),(1342,15369650290),(1343,1139533313822007452),(1344,106115154387086),(1345,140754200338616),(1346,842274297670213779),(1347,8265141263449455722638),(1348,138553498763357),(1349,13557538989),(1350,138554371612844),(1351,123159598211216),(1352,1040453573673074823),(1353,1121530462734844057),(1354,4612208471722317774877),(1355,42540346759578081664725561123516235798),(1356,122059079401553),(1357,102816753819802),(1358,633894217187867487858660638914),(1359,9335061411529963667552),(1360,69822218266651494795665434),(1361,8928940288138948984946),(1362,2028404384168011861222355525255174),(1363,1693488165703065656),(1364,13872496542212319518776),(1365,767589925606682630207989800998),(1366,9298275992726473170974),(1367,9150593954294085918775),(1368,2804242887868810346502),(1369,13651153631026661179442),(1370,4464580488031405129753),(1371,1116954284601581623),(1372,1116976274834137143),(1373,1445688469694529562),(1374,2398346977999235399706),(1375,5192920838652161274151622415843484),(1376,6863008486290155315225),(1377,136905507004585),(1378,15167873163),(1379,1765467133854670854),(1381,9529810983),(1382,12550799502),(1383,1153060607592669245),(1384,7084261359569871495198),(1385,13651108582383788974135),(1386,12654984380961251581974),(1387,1008893188419813519),(1388,1540340481685913687),(1389,68915671624570731414888598),(1390,1153060608667254965),(1391,12684992654),(1392,11409891470),(1393,11585073225236054728730),(1394,126039482614154373628395546),(1395,1693481561116835896),(1396,1139544860908855483),(1397,1396207697464320022),(1398,1157548814192132238),(1399,1089970077414260850),(1400,7084252354570109820987),(1401,122059750514827),(1402,13960298655),(1403,15101313233),(1404,864790646137094288),(1405,7084401006900703273116),(1406,134702725243050),(1407,1116998273120706712),(1408,77380550735878780488450260),(1409,13872496542762007986201),(1410,113643639274792352479641625),(1411,1089968424253653008),(1412,11141234827),(1413,13557612703),(1414,1855551773201891388),(1415,1094477526070509718),(1416,1094477526070542490),(1417,1153060608667230421),(1419,4612172457769041362992),(1420,1153058410180837545),(1421,1135040712263958730),(1422,11409670193),(1423,157786428899416),(1424,139100771688602),(1425,1288077324264357913),(1426,1094498968359362743),(1427,133056142303399),(1428,828762948898070675),(1429,414371851607990294),(1430,84629271881429188815798289),(1431,134156727935186),(1432,1292566082363932698),(1433,109412816633991),(1434,1441220604597829661),(1435,1035927981263011974),(1436,3579064714900986707990),(1437,13651153631026661310546),(1438,1288061931101593622),(1439,3579060201952221806617),(1440,1558314197057093658),(1441,626456299680560257235109888134),(1442,9482639867718797721756),(1443,122059750596747),(1444,436899747296067610),(1445,4280162592940008030282),(1446,1585388572453380113),(1447,1558298802887548957),(1450,102815746965565),(1451,2066283061724846440470),(1453,3247018815222519611406),(1454,3247018808627060531226),(1455,563013732344275032),(1456,100616656593031),(1457,193528073035868),(1458,37783396492999085485949016),(1459,15101313217),(1460,16711925953),(1461,8301854575722788700294),(1462,4612122915974116999197),(1463,15839543483),(1464,1008908579233275962),(1465,175933739245628),(1466,87420973432966),(1467,8486529218330721059010),(1468,1585329197751697425),(1469,190771777732688),(1470,1288077325875011610),(1471,2515308503280075497729613917339700),(1472,824256049930616982),(1473,284752808613717738307371589654),(1474,116010826260627),(1475,9150404794861318774800),(1476,4243165515952637394966),(1477,1121529913046130869),(1478,16711950558),(1479,7158165463545855164550),(1480,8966135536155247419546),(1481,16980386014),(1482,1139547611231781084),(1483,126457394577523),(1484,128108541313191),(1485,1121529911972389045),(1486,1558296053571608607),(1487,1099011913835569335),(1488,9445854495651665551541),(1489,4464580488581832212536),(1490,8412544060560386654376),(1491,102816283967515),(1492,101167352135815),(1493,1089973926375932043),(1494,11141374091),(1495,1134992875521056829),(1496,102265051635847),(1497,1288077324264382489),(1498,1035927979383939206),(1499,1094475876803010707),(1500,18943527341844850648433164718503567378),(1501,806231205188165775),(1502,85769423413275),(1503,2040033),(1504,157786093273114),(1505,138551083098288),(1506,599230685722895862682398179383),(1507,1103484725190959258),(1508,2398342472748662759446),(1509,11437274089915626496022),(1510,34758794281953104282992662),(1511,4612231017208580800541),(1512,9445872510600199233693),(1513,127005405561001),(1514,12618009843415447429145),(1515,873795096142897298),(1516,12618117929806504124441),(1517,849304247537269564589394632760),(1518,33853944717761840547381292),(1519,15571148995),(1520,13651113095330674655303),(1521,7626953570371634206016490371997718),(1522,11437733493362508881970),(1523,1153058408301527157),(1524,1153060607593365677),(1525,1558314196050108445),(1526,1153058409375531065),(1527,133606166700245),(1528,103366643761299),(1529,1878069771875745884),(1530,36573585126071831024336951),(1531,76171477315283916290687186),(1532,133606502359242),(1533,157232243384334),(1534,1139544311555596466),(1535,176478126571608),(1536,1445719259778662482),(1537,1139516821147566234),(1538,128108541452456),(1539,1135043461982617789),(1540,1585335794821431325),(1541,1089933785677684759),(1542,8929066404872709161106),(1543,1139544311555645621),(1544,103366643654795),(1545,873799495061856394),(1546,206716307021912),(1547,98416962224275),(1548,623996741465626866982448988210),(1549,12987372572352199524369),(1550,1089977223232765968),(1551,1094477526137757862),(1552,30225064149931420949954570),(1553,16980582622),(1554,1121502422705299632),(1555,4612172460518827057181),(1556,8929061901822569136274),(1557,8929264565456209174663),(1558,15200981861197345718289),(1559,1040455773703241894),(1560,136904701657289),(1561,9187505488733100589209),(1562,3579064714901121007638),(1563,633900563716221425554539389082),(1564,1441220604597854264),(1565,1441220604597854256),(1566,127008760971335),(1567,9445872510600199233717),(1568,1139547609687875765),(1569,842273746773524627),(1570,9445854495651665469621),(1571,1135041812513849533),(1572,1153060607593128093),(1573,9445854489604351516841),(1574,9445854489054595702953),(1575,571996609764109550677930729494),(1576,2398346977998698528794),(1577,960671696029296940649682370594),(1578,914284056844845136),(1579,4612208486566060326968),(1580,1094478076094898349),(1581,1153060609204125869),(1582,16242229362),(1583,1094478076094898330),(1584,1121529911972421813),(1585,1153027620029792429),(1586,1103507265045233832),(1587,837769589873172507),(1588,11584893080700599877643),(1589,3689727158897085054986),(1590,921139219441970303187357958226),(1591,7545972555182002948031948809470034),(1592,76473745609628124609700009),(1593,134702725243034),(1594,3394534208924291514397),(1595,133605830647955),(1597,100615985512595),(1598,123160135016604),(1599,123616834470152191827386402),(1600,86321931354128),(1601,93696068076206599713513494),(1602,1288077325875011598),(1603,282280554205729115229634494482),(1604,122055320805451),(1605,1116994972370542650),(1606,297140974714950986839901093940),(1607,1121529913046376658),(1608,122059751006406),(1609,9298023808193931911324),(1610,873796744135131270),(1611,1094477525197996179),(1612,14020088508101262188604),(1613,133603750527158),(1614,9298276039463032750258),(1615,1139547611231264925),(1616,1585333595798167632),(1617,122055320805447),(1618,127008761110663),(1619,127558852468871),(1620,1044962120431968425),(1621,127005942538390),(1622,873778601589293190),(1623,4243192538101029683222),(1624,9445854489054595588249),(1625,8744783628215627874498),(1626,999913479975583879),(1627,1540294300385599510),(1628,1540294300385599558),(1629,37783396492985339442855992),(1630,4243147501551241863182),(1631,9150404799260976144438),(1632,2072801),(1633,9445872513348709843125),(1634,9445872513348978311349),(1635,2066283061724846432270),(1636,9445872510050443428021),(1637,1121523315305357481),(1638,77380550735878780488188084),(1639,8264983604474263158880),(1640,1597599),(1641,1558296054108479517),(1642,12765664863547531157533),(1643,116009685147786),(1644,114860939934229745460019260),(1645,1153058409174270135),(1646,77380587606839032823644316),(1647,11141234737),(1648,8265082702908995371160),(1649,13651113095329600725047),(1650,6973711533054597242934),(1651,102816619356307),(1652,4612122915974117023792),(1653,15839346827),(1654,12214657078),(1655,15436529718),(1656,9335151513211741110443),(1657,8412557572458780344462),(1658,11437499272096421175334),(1659,29922832695026112912244742),(1660,6752197464743073595422),(1661,9445854495651665453209),(1662,12550815898),(1663,8744666513181148037259),(1664,1441187618846277661),(1665,4612122911576070512688),(1666,133606166577322),(1667,127008760782983),(1668,1135033556780458077),(1669,1089933788496666641),(1670,14020088505352482938909),(1671,113643491624268673533354039),(1672,614076899472173896322188918918),(1673,100065759912075),(1674,12550520881),(1675,1094478076094881946),(1676,9003020012149770215507),(1677,1099011909875818634),(1678,1139547611231699156),(1679,1139547611231699126),(1680,12617969311018801094687),(1682,6973711525362110013470),(1683,1026926829993599118),(1684,86447125146311416328413198),(1685,8929061901821495361671),(1686,1026919682899542184),(1687,56826413369869945917194270),(1688,103366643671179),(1689,12550742158),(1690,873801694353686701),(1691,56826413414915839809011742),(1692,810742502202261534),(1693,864790096045736000),(1694,8191196629278802469006),(1695,873797844183695503),(1696,102816283992218),(1697,133606166544550),(1698,133606233923750),(1699,102816753819818),(1700,12416532649),(1701,76473487157030168680571050),(1702,14832787602),(1703,11611193486),(1704,139103389049005),(1705,16980394157),(1706,102815948292238),(1707,138548934877277),(1708,8264857502583775559738),(1709,1008908581582118970),(1710,999886538786652295),(1711,100617260548231),(1712,1139547611231781052),(1713,68915893003516762278486159),(1714,15168258235),(1715,12550873257),(1716,74960116241692341310070841),(1717,127008761053319),(1718,810742502202245148),(1719,98967590600816),(1720,9445854496202360815783),(1721,5192920855579188991261568262398132),(1722,1103488573884522677),(1723,15906218150),(1724,633901773601420353003740119210),(1725,9187577554575019221164),(1726,133606166700233),(1727,74959009283906837427200087),(1728,136904701657257),(1729,1008889887535603799),(1730,136354475475033),(1731,123155503849561),(1732,1103483076057931942),(1733,8929233021562488823895),(1735,11812520075),(1736,7121253957702868254750),(1737,8929061902373466046630),(1738,127004197142558),(1739,15637749902),(1740,1153058409174270104),(1741,752188558744305798),(1742,7158183480143924879494),(1743,16443203765),(1744,123159866613912),(1745,4612208486566060294173),(1746,9445872482560236757168),(1747,9445602263833748349104),(1748,8929264556657632952434),(1749,13651108582384124518455),(1750,601696894284350885131875041344),(1752,114857251031295008038551612),(1753,101167351849095),(1754,9445854496199273799830),(1755,1094475325906346131),(1756,549708248927772503640134795290),(1757,106664440324235),(1758,1117019716348870822),(1759,68915560944106289157628051),(1760,134156727894237),(1761,122406506544848528683950086),(1762,7158165463546727645322),(1763,7158160946752423837834),(1764,9298280542513239957673),(1765,15503540359),(1766,1855589711654428728),(1767,806231204919697542),(1768,138553633112234),(1769,8412589094906856013966),(1770,1116991675178483832),(1771,9482491193949271097369),(1772,1035949970488909958),(1773,15436857483),(1774,101167351980170),(1775,12618581815962226065430),(1776,12618662940678902448150),(1777,1089958528649265216),(1778,12550742161),(1779,711654513434615946),(1780,8412584596256037666984),(1781,76171477315281164759933111),(1782,1666395641519816791),(1783,124806650757288),(1784,8412557571359201657000),(1785,1026919682631073959),(1786,8412526040113757872262),(1787,1135040155125457008),(1788,1089956880120168541),(1789,9445602263833815376039),(1790,9150404784419448447030),(1791,1004408832393666729),(1792,136902151209129),(1793,7490224873471770607772),(1794,12618090908758831259673),(1795,106665245892784),(1796,623993417178062015559204397198),(1797,68915671624569631903293594),(1798,3210102802481504575502),(1799,842273747041968275),(1800,109413756493959),(1801,1094477526137757831),(1802,68915671629080378624761991),(1803,18777373889419200718953653516160606242),(1804,9335174031210347692199),(1805,12618117945200002408470),(1806,1042415336882693115867868577814),(1807,864776896872423488),(1808,8965991418767879520390),(1809,100616723685511),(1810,7711256990099892805654),(1811,138553633153194),(1812,1026919682966642856),(1813,127005942538418),(1814,69823878640316744065187990),(1815,127006546411689),(1816,869298644481982494),(1817,7158160953350030549130),(1818,127006546550953),(1819,11437499272096421175318),(1820,1022419932166848682),(1821,1121521114201645228),(1822,101167352062102),(1823,100616656593046),(1824,103366643785875),(1825,1089977222964330526),(1826,828762948898177171),(1827,3039519),(1828,702640713217318928),(1829,1139516821147631786),(1830,1139544861982597307),(1831,11811512359),(1832,83566574952471),(1833,1008905284121591904),(1834,86871888060443),(1835,837755296490446875),(1836,837756402310529047),(1837,100065758928919),(1838,68915893003518413156712602),(1840,11437373169657520111647),(1841,1288061931101593614),(1842,75264598415575463050444968),(1843,77682782163752040904728759),(1844,8375673092610463187110),(1846,1094500065857601704),(1847,1099011912090706067),(1849,123160268374046),(1850,133605830926517),(1851,10552672619533146488846),(1852,140754200338648),(1853,12618437700773613142038),(1854,7158165463548002771082),(1855,11812519951),(1856,633901773859782876218007158936),(1857,909832689724752016),(1858,1067478468093370536),(1859,3579064714897698037785),(1860,1139547609419407541),(1861,76472970675220451356410024),(1862,828762947891437703),(1863,1040432681274515591),(1865,1134990677303369817),(1866,8486186877131357364311),(1867,1004403884255756447),(1868,76473745663674068514472104),(1869,188570203840534),(1870,8965959893569615552647),(1871,1135022018619867306),(1872,914281305850765334),(1873,1135009369000501275),(1875,9150634521332194541710),(1876,124258371461259),(1877,16376553667),(1878,73448995856158602634133528),(1879,1040455771018895529),(1880,914331891708084358),(1881,83570400698457),(1882,702640713217220636),(1883,837753100084912186),(1884,702645111263797276),(1885,75264229494203688565768344),(1886,1134992876326314011),(1887,9150454359204419666040),(1888,8929093430319905046642),(1889,1135037413393408170),(1890,1035913683047768091),(1891,102816619561129),(1892,7158178974346951868550),(1893,1117019716348993704),(1894,8265006123571978895503),(1895,127005942538416),(1896,58639839069354975732777094),(1897,842258351797813276),(1898,1135030259722166361),(1899,9297807593624872656977),(1900,138553901154417),(1901,16913318012),(1902,4612231017211802427480),(1903,11584825526706189361181),(1904,11585118260681968443421),(1905,15436333086),(1906,9445872482560169648304),(1907,126456320368698),(1908,1153027620096901265),(1909,9150593965844059193433),(1910,7453349394225302732942),(1911,136354475147353),(1912,1117015865373171770),(1913,6936818031716730069126),(1915,11585253399457786454071),(1917,6899798441129537486876),(1918,37783101263999421596704782),(1919,864793391157485657),(1920,9445854487953473454232),(1922,102816619380883),(1923,842260551895662704),(1924,8486344547101800751238),(1925,1558296054108479519),(1926,1950127362490720304),(1927,562990639311306781),(1928,869296993200455696),(1929,8486150854381987700785),(1930,86749393237972749889527839),(1931,3579082725450802749471),(1932,11807033199947460124720),(1933,8966144543904526303386),(1934,73449401725068868234485894),(1935,1022419930287661190),(1936,873801143523885190),(1937,128104514527398),(1938,11806790008317569146936),(1939,869296993200455704),(1940,554664240067104857491466551446),(1941,9335174031210347634857),(1942,1094478076094898315),(1943,1139544308938367149),(1944,68915671624570731549229206),(1945,12618662923086179336214),(1946,238046348001302),(1947,11807051219843796566064),(1948,1035927981665894568),(1949,1418684465659994141),(1950,1288131758478581782),(1951,11806956645352944967740),(1952,1012665177679264893948108488729),(1953,9445854480806043885734),(1954,8928872712701510950961),(1955,1089933786348920849),(1956,1089973376687415465),(1957,626470808155634851416262778967),(1958,86871620378763),(1959,102816283877515),(1960,73146838206245638688153714),(1961,1089994814613504030),(1962,102816619282567),(1963,123709957914766),(1964,1860035030454779926),(1965,7158142938402234974351),(1966,6752274029785969254546),(1967,7158178974896976216202),(1968,37783396492984789082775574),(1969,8412557569708256247947),(1970,1135030262003638302),(1971,127008761233591),(1973,34759827313132582266462234),(1974,1558308698827866138),(1975,9445872513348978540725),(1976,8929070911222122463402),(1977,11409809457),(1978,837732760126152755),(1979,1414228693244788762),(1980,7084369463005371957271),(1981,77380440032882043422941354),(1983,1121502972125511849),(1984,1441258545936343096),(1985,1441214007528095761),(1986,125356406562984),(1987,6604326222345617530906),(1990,227051231723534),(1992,133605830910133),(1993,130307296026797),(1996,626472924476817982466171535513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc337c6070bc1 0xcac0d18e970536 0x1d6c35387870ede 0x13742a584c50ece) (w 0x32405b84ab0bd2 0x2de17880110056 0x3b5c4ba80fb11b9 0x298c41b890d029a)) (q (w 0x6d40d181b90fee 0x4405b85191512 0xacc7158ee6816f 0x221c5ec84991126) (w 0xcac0da87df1122 0x152c3ad87410192 0xac05b88970a32 0x3cf223fc2f10022))) (q (q (w 0xbc4159830701e2 0x126444344ab8656 0x20045f584ab1126 0x1d9c36c80c908fe) (w 0x14642a5875b13d2 0x4401580b7112e 0x88467b447f85e2 0x2d242f880bf01fa)) (q (w 0x32dc5828639071a 0x1d04303825f0932 0x1d7c49c875b0f0e 0x3a5a05fc5190a96) (w 0x14405f88930566 0x371444388010fbe 0x207c0d18dbf0352 0xb340fb817908fe)))) (q (q (q (w 0x221401580c90656 0xbc400880b7112e 0x2de17880b71de2 0xbc401584dd110d) (w 0x79435d80e4817f 0x4b4305860d0936 0x39645818bd9165a 0x6d418787bd0fbe)) (q (w 0x19fc0b483a70372 0x1b1441e888b049e 0x1d7c49c87410ece 0x14642a5875b110e) (w 0x1f7a064c17f112e 0x25471040fd9766 0xf541b98adf15ca 0x224c07e8333134e))) (q (q (w 0x20040a08beb0932 0x2214147867f0192 0x221c3b386d90eba 0x2fc2a5875b13d2) (w 0xac05b88970a32 0x9f205fc2f10022 0x654064c28f047e 0x2dc05f881f01fb)) (q (w 0x361c58f40bf85e2 0xf540308333129e 0x11b42e08a8b0ace 0xa3c33f820d04f2) (w 0x8fc13d417980f6 0xac14781790443 0x17b2015c0c901fa 0x6d448e83ff14c6))))) (q (q (q (q (w 0x14645448e770372 0x3f400882f10056 0x2dc05f80c900f6 0x2de10682208057) (w 0x2fe56f846d1515 0x326015828f184a 0xa3c47280b71289 0x10d478740b78192)) (q (w 0x159c2dd85b9046e 0x33aa064c80b11d6 0x25ec06a8cd71d62 0x38ac5d483070192) (w 0xe941d182e30432 0x2604729832b1112 0x3d72064c0b705e2 0x6d40a68361046e))) (q (q (w 0x1b443838ee11016 0x19d441488eb1256 0xa6c17280f10326 0x8347158cab1c8a) (w 0x394c19580c912ee 0x222405b867f1302 0xe8c6d840c985e2 0x3b941ea88eb06e6)) (q (w 0x2c2207ec32b0cfe 0x2544a28179841a 0xcac4d38b29109e 0x2dc45a83631ca6) (w 0x11740be422191ca 0x3ac06885d3046a 0x3d340e3811b00f2 0x8dc7bb40798326)))) (q (q (q (w 0x3ae10586091752 0x3f41e4822100f1 0x3ac51180c90b86 0x24ac3688707029a) (w 0xcac0c9882901e2 0x2dc45a83631ca6 0x251a03cc2f11112 0x1b44383835f046e)) (q (w 0x202c1b9813f167a 0x1e414b81b907aa 0x222433f81931052 0xd8c729832b05e2) (w 0x1e607880b7116a 0xcac03c8cab12ed 0x2dc45a83631ca6 0x441398dd080f3))) (q (q (w 0xacc6da8da70ace 0xc1c65582e505c6 0x1e405b867f0616 0xac03c40118656) (w 0x6d45f588008057 0x25f43ad87df13d2 0x221c24c848313b2 0x224c44b87bd103e)) (q (w 0x14643a740c99122 0x242446b80eb8932 0x3242ea890d1062 0x2e6c3238c448193) (w 0x1e4178867f0192 0x4414b819301e2 0x4dc74040c98056 0x3f633f8e890c46)))))) (q (q (q (q (q (w 0x241c4b489fd105d 0xac07e80c9111e 0x1e417883c9052e 0x440c980f10656) (w 0x8646b8802a80f3 0xcac03c83d505d6 0x2540bc40798cfe 0x29d472289a703d6)) (q (w 0x3261958079041a 0x3f62d7842d0815 0x169c2818a8f04e9 0x165c2db80fd0f02) (w 0x3d746d9803b1316 0xb9472281ef0236 0x440c980c91c56 0x83453a8215052e))) (q (q (w 0x2e92008c32b00f2 0x2dc33f833519b6 0x6d408d40798022 0xc6c185819b002e) (w 0x26041b183c7076a 0x37fc14982011502 0x44015833500f2 0x2c8a008c2f1016e)) (q (w 0x2a6c4f3402b923a 0x3fc2674079844e 0x2dda064c4df016f 0x376a07ec165196a) (w 0x150c6688dc702f2 0x299c6ec4165813a 0x5dc701419380d6 0x1a1c7258c030292)))) (q (q (q (w 0xf34340419b872e 0xf841f18478842b 0x8864938b3c8433 0x8d678585ef0ac5) (w 0x1c1c52b8a2306ba 0x14644a7814d0da2 0x9d6047847684bf 0x4610a853f0021)) (q (w 0xdc210ac2fd0615 0xc32175c7fd168e 0xaf468d8e6f00f2 0x36462f8b1104ce) (w 0xec58742f1973e 0x38ec347431b807a 0xdc46f383a1073a 0x11e420285b712a2))) (q (q (w 0x1c15e81190066 0x357c18d8e130012 0xc6c576432b857a 0xd474e431b8656) (w 0x24ba18dc0110636 0x2772195ce0f04ce 0x22b4342889f0a36 0x200c0c286d1086e)) (q (w 0x28cc1b843339042 0xf0219ac247057a 0x1ae032806b163a 0x146c2a643638e2a) (w 0x277c41b86851052 0xe3638b871d086e 0xe341e082831b75 0xd8c48e81851da6))))) (q (q (q (q (w 0x3cb41b98013057a 0xccc0ae813d08f6 0xdcc09e815902ba 0xaf4175847b1e5a) (w 0x15e46fa42eb81e2 0x8242c785ff1722 0x19c0378479084a 0xcd41758b1104ce)) (q (w 0x28ea033cf2d057a 0x2c4413380791bde 0x99e1738227057a 0xaf42ff866b1ccd) (w 0xbac2a48dee85d7 0xc34183822705ce 0x19e15e8f2d00ce 0x89c1748adf1bdd))) (q (q (w 0x15cc0ef82f1061a 0x20da199c2bd060e 0x24740c387f9086e 0x1b4219ac7150e2e) (w 0x200c4568187086e 0xcd619a83bf1042 0x4f40ad833300f6 0xdcc133866b073a)) (q (w 0xbc41748def061e 0x89c2b9806703be 0x390415e830d060e 0x77c17882e91bde) (w 0xc1c11380670ae6 0x762178c2bd061a 0xbac1f28c5f18ee 0xc3418382f1164a)))) (q (q (q (w 0x2c92178c067057a 0x24bc0ed81df07ca 0x335c60f433392a2 0x77a175cb2505d6) (w 0xbc419982eb19ce 0x19e008831b00ce 0xc1c186826718bd 0x19c3404267857a)) (q (w 0xbc60f98d4a85d7 0xc1218dcf830f9d 0x4640ce4215842a 0x81c19b830286c7) (w 0xce410a438d822a 0x24bc0ce4207840e 0xcce79683328747 0x1c521d3c5771d09))) (q (q (w 0x45467c43c79eb2 0x102e0ae8efa879b 0x2e8222ec6150bf9 0x122c017447f8d16) (w 0x19e33f8066805f 0x36ea245c32d1651 0x1a0c7b744ab8026 0x158e345885c898b)) (q (w 0x35722f4c6831985 0x3e4c5b745ed8a86 0x7e60fc8dd28c17 0x13e20e9c1d31841) (w 0x1940c944f986ce 0x18360ae8f628327 0x35e231cc53f1ead 0x3407e46478cfe))))))) (q (q (q (q (q (q (w 0x19ae317807081fb 0x18320c9c0070325 0x1a0c2d5460d8122 0x3f629f80fc8b57) (w 0x1332351c1111ab9 0xef430046bb97b6 0x1be61cb836d15d2 0x37ba387c4dd1291)) (q (w 0x3a9a3b0c39f0736 0x268c2cd82310136 0x1e0633f876f881a 0xe3a3cacad11039) (w 0xe3e1688259042e 0x11d2424c2831cfd 0x202a42ec9191966 0xe9466448878286))) (q (q (w 0xe5c5188e8a9233 0x19be3378834924f 0x153c2a685191d25 0x26060a48120928f) (w 0xdec61d810b0e2d 0xdec78a894e9347 0x28ce713827c93b7 0x28e63ef83271129)) (q (w 0x207c41b8d031041 0x534598894e9477 0x298e11f8f389483 0x29e64a78e57030d) (w 0x20d2540c2251701 0x15f44334ac98f2a 0x21e455b88a68afb 0x1306260862c956f)))) (q (q (q (w 0x2b46040826f1729 0x1cf2576c3191871 0xa343db4b0586f6 0x28ec58ac8211062) (w 0x1c4614a87109477 0x804763822d183d 0x2cb6582889e9653 0x29b4400838b112d)) (q (w 0xb5630e82d494db 0x19625a3cf5b0501 0x24f25a8c32f1b12 0x92c5a3493d86f6) (w 0x38ac106810f192a 0xe9c2e04b539956 0x10344bc43a78b72 0x14444f6836096b3))) (q (q (w 0x13425bbc4990546 0x1542502c2f9140a 0x11d423b84350806 0x122c4d38b8e8aa3) (w 0xf46cd4b81865a 0x3bb25c8c9a102b6 0x2a0414c4b95813a 0x440588b95047e)) (q (w 0x4de09b8a4a972b 0x20ba5d0cdf91221 0x36925d4c8770212 0x2ece3418297067e) (w 0x8601080110051 0x26f20bdc17b0761 0x27325edc6191716 0xd92601c0d901ae))))) (q (q (q (q (w 0x97434b43658496 0xefc10d86650846 0xc0e94c218782 0xc9c41a40039362) (w 0x3ab43f94c258fae 0x12c620c84b098bf 0x91263cc9ed15c5 0xcec5494cb38932)) (q (w 0x32d62ea8f129527 0xdaa3a6c74d0a1d 0x20025ddc36f1776 0x14ba661c1411caa) (w 0x332629b880d100e 0x2c625e0cbc10309 0x2b3c6714ce78c2a 0x2b3e3c2870715c6))) (q (q (w 0x203a104c2090429 0x32143ff4cf78baa 0x13943eb4cf997f6 0x444014d1b906a) (w 0x348e18e83270ffe 0x152a6a5c33b1d1d 0xf041df854d0962 0x247436487150eb6)) (q (w 0x126aec3790da2 0x15c05080c30046 0x5cc2868b9d0a9a 0x260c365875313be) (w 0x357479e8bfb01e2 0x295202bc3790286 0x146c02b40a18cfe 0x217c46380a111d2)))) (q (q (q (w 0x225400888ab11f2 0x2df40104057902a 0x4fc02b887d0143 0x334a02bc815112a) (w 0x2e7624c8cb714b2 0x1f52669ce3f15b5 0x9241fe4d239a46 0x13326afcf8107fb)) (q (w 0x320e3a084871906 0x339c73c82e71d31 0x35e63418081146e 0x1e726c4c56518ed) (w 0x14e40b74abb9576 0x21c4352882882df 0x153c2ef86408a73 0x366e20e84b49b1b))) (q (q (w 0x35e26d2c9a519f9 0xe4468b4d7995a2 0x261e1c889869a2f 0x3e6451b84f3097d) (w 0x3a32279c6150d06 0x1cbc7854da78676 0x35f4200472f8932 0x38942394bef97de)) (q (w 0x165c6a185b71152 0x1f8407d8979081a 0x9fc4e18e291702 0x208444f820b0c12) (w 0x226c45185430a7e 0x1f826bec0890022 0x227c078811512fa 0x1bec6144daf8022)))))) (q (q (q (q (q (w 0x123c6d789790422 0x35f4044847708f6 0x2d6400888a91086 0x846008889d1086) (w 0x123c37dca9112f1 0x22746be8089113e 0x185c32c4a918022 0x134c26e88ab0676)) (q (w 0xfc5b085ad0022 0x153c0088dd70fc2 0x59c2f64b598d02 0x4442181190342) (w 0xfc4bc4daf85d6 0x22040a68b230fc2 0x1b646d788210022 0x12344c78b590ece))) (q (q (w 0xbac44d88a308f6 0x1bec00888431afa 0x22746be82111522 0x22600888430112) (w 0x264a108c14d0a21 0x4642f6448d8932 0x4409e814d1042 0x19e4382867a8bdb)) (q (w 0x2d0424c88ad1152 0x27a461646fb8a22 0x1f8444f84df0df6 0x67c0ba81a502ee) (w 0x1efc08c8a4b02ce 0x82c30485b5086a 0x4442188810bda 0xc0c1968e288df7)))) (q (q (q (w 0x1f8414d8115071a 0x1b643538b2306c2 0xe3611b80111146 0xacc0fc8eaf12f1) (w 0x124c24c88a90c06 0x20841c687550a22 0x10d42db85ed0df6 0x26c13f88811146)) (q (w 0x210c1058609047e 0x35144bc438d8022 0x1bee0f782310592 0x1f8437d8b811c51) (w 0xd8438586d71646 0x220444d88a30536 0x182411b809b04fe 0x1bee00888430416))) (q (q (w 0x25e2548c0110531 0x1bec548822d1c56 0x182411f809b04fe 0x1bee00888430416) (w 0x9fc08c8b9515e9 0x44421809b0416 0x2a4437d88209523 0x210c2f6838d0022)) (q (w 0x3d521c6c0111102 0xe3442185ed8136 0x226008889d0112 0x8521c6ca091301) (w 0x37b446846518ca2 0x1bee2b8856b11ea 0x238a468c4dd0995 0x260646a89051942))))) (q (q (q (q (w 0x2a46419897511cd 0x20d25acc3271275 0x236c48787f51c0a 0x1a0c6748864972b) (w 0x1fb43588cdb09be 0x24044800b1ca6 0x1c2f68d4f0042 0x26c105827f0506)) (q (w 0x270c6e281cc985b 0x340088c2d045a 0x82c13f80070012 0x2c43494c2d8136) (w 0x2d4432a867f150e 0xc14172830b04fe 0x82c616832f1c22 0x329460242e58136))) (q (q (w 0x11cc33f85b71e86 0x4414c80b10d26 0x7bc04d827f0c12 0x82c1978e110616) (w 0x30b404d820b1a9e 0xb961058da705ca 0x20c43988b230fe1 0x1abe3578c38950f)) (q (w 0x2c8a5a8c0091a55 0x30b63fb88371d46 0x1efa172cbbf05c9 0xec260dc89f1836) (w 0x99a1d8c67718b6 0x2c9420280d901aa 0x10ec6754b25857a 0x1c04a8f08994b)))) (q (q (q (w 0x35b424587fe99b7 0x3a43fc804b0212 0x3ae40788815034e 0x15445c484d309ba) (w 0x100c20484011012 0x11dc3b48a89086a 0x24c4259873908ea 0x1754407808f15e6)) (q (w 0x202c33f8807101a 0x29b41418d348097 0x3a61df83c306e6 0x12ce2ea820d101d) (w 0xc122a8c811042a 0xc2a579c8110966 0x201c5798c950966 0x2bce00780091022))) (q (q (w 0xa0c10584ab171d 0xd744b287150782 0x201c183830b0536 0x2004345880314da) (w 0x4f457986830aa2 0x3ae4544854a8957 0x277c0c287f90226 0x1ac38a871d123a)) (q (w 0x29b4344880b0ed2 0x1a0c2a8868b1006 0x12ac078813d15e6 0x1ac08c815e80d7) (w 0x2042035c5510956 0x2bcc3b48bad0966 0x19fc6d9836282bf 0x340a035c06b02be)))))))) (q (q (q (q (q (q (q (w 0x202c3da8eb5051a 0x1a0c40b88110d12 0x57e042868b1006 0x1a0c5368b1d07d5) (w 0x200c03587f902be 0x92c2a888010d16 0x57e172876880d7 0x204a035caf300d6)) (q (w 0x259466189a315c6 0x1a244058c3b0e2a 0xdec1ab806b0ffe 0x1a2c4018683102e) (w 0x1774586436382fe 0x1b82255cae312ca 0x12ac409810b0eba 0x1a244058a891986))) (q (q (w 0xd5c03587ff1022 0x200c341881706f6 0xa2255c17f0d16 0x12ac1b145518212) (w 0xd7c09e8aaa86c7 0xefc38a848712ca 0x8dc0d387d5062e 0x22c13f827d03f6)) (q (w 0x19fc141828d0f6a 0xdec03587ff1022 0x1a2c4018683102e 0x202a045c3630ff2) (w 0x277c408868913b2 0x1a0c40b8c3b0e3a 0x33a2255c68b1006 0x12ac3da81a71d72)))) (q (q (q (w 0x1a0c40b86891016 0x1fe4045868b1006 0x2a245ff408b86c6 0x3ca44978373077e) (w 0x2420586831d72 0x1f5418b867f1016 0x1a24401806b0ffe 0x27469e43638d16)) (q (w 0x22c400867f06c6 0x1a2c34481ca86c7 0x23c6aa86ea8957 0x200425586830d16) (w 0x3742255c3630116 0x26a423b89a10b1e 0x11ec75a808f166e 0x1a2440586830cfe))) (q (q (w 0x15444ee492f8492 0x1a24405892f0ffe 0x12ac09e8a8900d6 0x1a2400483630ff2) (w 0x1ae04588010d06 0x1da41b1c2491b95 0x33dc045880100d6 0xd8c407406b9022)) (q (w 0x12ae408808b8baa 0x25b2497c43b00d5 0x203c37384890b1e 0x2044341867f0baa) (w 0x1ed2035c92f00d6 0xa0c14688010dda 0x205c40883c31872 0xc3c34588030d06))))) (q (q (q (q (w 0x1ab475a46ed80d6 0x1c744ef854d08f6 0x1a24405867f0dda 0x89c7668cf28d5b) (w 0x1a244068d6d0692 0x351a376c06b0d16 0x268e035892f8492 0x1a2c1a5822d0261)) (q (w 0x277c16b49a980d6 0xd246b680e90e3a 0x19fc40382e51352 0xc3c401880b0d06) (w 0x1a2c34489a300d6 0x1da45458e4085af 0x2fc24d4c6ad05ae 0x1da44d483b70492))) (q (q (w 0x1a2c34189a305ae 0x277c66c42d78d5a 0xefc38b871d1446 0x205c40886891016) (w 0x200c536806b061e 0x355c34182d70d16 0xb5e34186891016 0x202c5448b7b1681)) (q (w 0x10d434188170d12 0x12c40946ad85ae 0x1a2406b80d90c02 0x1ac32486831022) (w 0x12ae25587688097 0x1ab423d8eb50096 0xb5c344880b00da 0x1c5403d8f8c8097)))) (q (q (q (w 0x201c37580e91aaa 0xc3c34588030d06 0x12e3fc806b0096 0x1ab638a89e91681) (w 0x1a0c40b86891016 0x1bb24d1c2d7086a 0x1a0c40389a301d2 0x1ac187868b1006)) (q (w 0x22c20540e98096 0x204402580e91536 0x34c525404b80d6 0x4f454d86830c22) (w 0x3a6345806b0096 0x6741db82fd0269 0x12ac037806906de 0x184416b867f01d2))) (q (q (w 0x12c09e8a9b0d06 0xeda074c68b00d6 0x2a6c037836f1aaa 0xb5c025813d00d2) (w 0x4d6341868b00d6 0x1a0c30882bb02bd 0x1ac025813d1536 0x3da09ac1350d16)) (q (w 0xc3c38a8487124a 0x2a6c34186110536 0x1a2c035804b027a 0x4d43ff80e90ff2) (w 0x1a2c40188071f02 0x3362025c06b061e 0x1c7451189df0a32 0x1a2440583bf0e2e)))))) (q (q (q (q (q (w 0x1ac18788171022 0x1a0c345880314da 0x7bc57c404b8096 0x25b42c780ce80d7) (w 0x19fc23c85d5101e 0x3a6408843b012a 0x4d62ea8781101d 0x57e1878b850b0d)) (q (w 0x1fe46908a591e15 0x13743ea88010352 0x2a2440582451a2e 0x1a1c34687ff193a) (w 0x12c63b88150022 0x17fc30288090926 0x12c0af42d781b6 0x6ac4d587f882bf))) (q (q (w 0x1f5461c8715123a 0x1ffc1b682451002 0x1a1440b82c3180e 0x3542498c77102a) (w 0x18140258809093e 0x200c0af80db0bfe 0x24ec40842c385ae 0x2054161880b09ba)) (q (w 0x200c0af804b1012 0x1c142fe415f85ae 0x161c35242c382be 0xb5e3ff804b1006) (w 0x9fc11f82051ad9 0x11ac16b8d2704fa 0x261458d87f91caa 0x20342ea880f1496)))) (q (q (q (w 0xafc069829b18ee 0xfec1fb82c11002 0x12c161862d1012 0x57c30182b90bfa) (w 0x83c394415f9022 0x26c309880f0583 0x12c074815f0ed2 0xb0668382c082bf)) (q (w 0xb0e2c982331b79 0x24ea0afc56502bd 0x57c67b42d789ba 0xbf608a876882bf) (w 0x2042205c6050e1d 0x137407b415f82be 0x1bc207bc04b102a 0x2fc438b871906e6))) (q (q (w 0x2aca255c2491f02 0x27fc38a84c90f0e 0x12ac4008c390546 0x200c40387ff0b0e) (w 0x204c40b88110a52 0x1a34342880902be 0x12c40a80f71016 0x2a845258e548bfb)) (q (w 0xc344008a6d01ae 0x1754259880f1886 0x204440185fd021e 0x1a1440484e50faa) (w 0x205407b880b0d1a 0x4d43b440f78096 0x12c074881101ee 0x205c5368cba81ef))))) (q (q (q (q (w 0x204c49d880b0d0a 0x3dc025881502be 0x22c2558768826b 0x202c34288170a52) (w 0x57c07488071276 0x4d407b804b102a 0x3d7a045c8031022 0x3a44038a8505fa)) (q (w 0xbf608a8b50826b 0x1da40878cab0c35 0x348c2c3813505fa 0x12c40a808b061e) (w 0x22e401815f01d2 0x202c4088a8916c9 0x3dc02588150d1a 0x57c4098687102e))) (q (q (w 0x1374404404b8116 0x3a632e8a888117 0x2d94405808b1029 0x22e40a880b01d2) (w 0x22e045804b14a9 0x9f2074cec30b75 0x15946828e2708da 0x17742f189d481ef)) (q (w 0x57e4f08c38826b 0x3674306824713e5 0x12ce4ef8a5a8957 0x238a294c0f91255) (w 0xb8471445fd9d2a 0x18461238a668c1b 0x2eb44d0809703b9 0x1832309ccfd1e0a)))) (q (q (q (w 0x18366e2830d1502 0x1832376c2b30809 0x2b140b3427384e6 0x159a306c5651b12) (w 0x2b346938a33130e 0x3fc01446f18492 0x1c3e04a876a8e0b 0x6f40dd8f451151)) (q (w 0x3a47138bc28ed3 0x170c58b48078492 0x204c5d087790716 0x24441b18f1f03be) (w 0x9241b78bf10ace 0x2a345938472924b 0x19403687791612 0x2fc41b78dcb03be))) (q (q (w 0x23143318e351d82 0x1de640385670492 0x1d624c2cc0b10f5 0x2443ac49a382b6) (w 0x362c2a749a9812e 0x27ce2a18a5293ab 0x3172542c0a5025d 0x34c41248d3d1b52)) (q (w 0x22a40cf8a71013a 0x29c2555c3730352 0x2ace1b981a11a62 0x3292579c0391341) (w 0x22a455982990b9e 0x24413e8ae114a6 0x361c49d4ab38496 0x308c106890f136a))))))) (q (q (q (q (q (q (w 0x29c40d288e718ba 0x2be61408aab1212 0x56c3ac820f18b9 0xdcc1408af90dca) (w 0x13bc49d4ab39566 0x308c487832715f3 0x2c2653881a511ce 0x924372818d1565)) (q (w 0x1fcc48483731612 0x294c4544aab9556 0xd640624aab9556 0xbd402c82dd003a) (w 0x26ec3868185025e 0x13bc46180f9063a 0x445ac88a886b3 0x1c0c49c835910f6))) (q (q (w 0x1d9c3af86d90d8a 0x24ea1acc4ef0a9e 0x43c621830f1dfe 0x1e044b6875916a6) (w 0x44340820d1152 0x240c611890f118a 0x2362559c9090baa 0x24ac4494b0989ba)) (q (w 0x4245be813d0dca 0x22a418c893a961b 0x2acc43d8b0914a6 0x308c48783590fe6) (w 0x2acc3f943599212 0x2c34267887b01f6 0x1e843cb86d90e82 0x236425384dd13a6)))) (q (q (q (w 0x11dc20184090802 0x177c3e7808f1262 0x11ec241848108fa 0x231447b88c306b2) (w 0x308c487865d06e6 0xd6648485d51206 0x20cc1ac8cc111cd 0x66c16344a79556)) (q (w 0x2aae00882491aca 0x1d6464a815b19f9 0x25c5794ab3918a 0x23dc2554ab39566) (w 0x2acc0ae8007118a 0x1ec14189ce8957 0x446998ec71152 0x33f460683730a4e))) (q (q (w 0x3c07888f70dca 0x2c9c2444247848e 0x2b1403680651342 0x91e2558833048e) (w 0x12ae01c80331341 0x12ac3ac8c950c89 0xbda123c8c5048e 0x27bc7314527863a)) (q (w 0x302c59e46459dc2 0xd7c43d870b0dae 0x9f413f8237041a 0x244462e813f0706) (w 0x2ace41988131126 0x247453389851679 0xf042f38715046e 0x2616141813f0706))))) (q (q (q (q (w 0x2cf43688ba101bd 0xf3c1e4887b1816 0x261445480111a4e 0x244447b8ab318ba) (w 0x224c4098833027e 0x2ac02087f281bf 0x176c2ee81c303a6 0x1994473825500aa)) (q (w 0x23d45d08b7902e6 0x1f3c48488131222 0x1acc51186c9011e 0xd7c48e875b0daa) (w 0xe0c09f86d10e0e 0x4443d829d1cc6 0x2444409807b0c8a 0x3d1c3e740419066))) (q (q (w 0x10445483c1011e 0x1ec731891d0e2a 0x204c1c1883301be 0x378a020c9111126) (w 0x1d6c055c3c10a9a 0x176c3aa89e90e3e 0x2e840a188610a1e 0x2741c18475086a)) (q (w 0x244440982830a86 0x15403a823881bf 0x5cc1af850f04aa 0x1d6364870714ae) (w 0x2ae38b875d0155 0x1f3c5d0814300ea 0xa0c06f847b0162 0x37e48888130706)))) (q (q (q (w 0x1f3c14681430bcd 0x4fe0d881af1152 0x1c1c3d38c990155 0x50c1af813512ca) (w 0x8dc09f88e70a56 0x27448480df04fa 0x244444988130706 0x139405b40418082)) (q (w 0x2de1a082ec8157 0x20ca06fc1bd0081 0x4fe03d809d030e 0x8e632e835701bd) (w 0x8c03e80f31549 0x61c0c2895f050a 0x6ec41987f30f9e 0x216c02081a5036e))) (q (q (w 0x86c1ab88f51186 0x259436b8715077e 0x179c1bd835f0e16 0x3ce32e82391152) (w 0x20ca11ccc0b0309 0x1d9c36c82390346 0x1e9c66c42558a9a 0xd7c385896513be)) (q (w 0x9542418c1c853b 0x239c14e83831026 0x1464008887b01e6 0x95648480f311ce) (w 0xdec48485190269 0x239c12a88a90bce 0x38ac43d40f381e6 0x188c07680b684ab)))))) (q (q (q (q (q (w 0xc6418b890f0fe6 0x3b61968b52816f 0x4243f9887b007e 0x95201fc8c501f6) (w 0xf0c14d830f016e 0x2474383871506c2 0x240c01f81850da2 0x150c41988d90baa)) (q (w 0x31441b98a71094e 0x2424079891106ae 0xa64577803f9152 0x27ac5bc40b78506) (w 0x14fc62488e70a26 0x314453884a70cfe 0x22a4141890906ae 0x16fc21a82910f9e))) (q (q (w 0x9b4079891104ca 0x16cc33c40b7816e 0x1024237853b0502 0x175448185010b2a) (w 0xdcc53884a70cfe 0xd5c46288f718a2 0xa0c48480f31222 0x2dc11282311152)) (q (w 0x1fcc11c8e42816f 0x25343b3831d0db2 0x188c4878b090f36 0x21ec34386770c0a) (w 0xa3c57783a50022 0x120c07989110526 0x2dc1dc8b071212 0x150c253835e84ab)))) (q (q (q (w 0x4443d82391066 0x1a9c36c80f31222 0x9542898b790ece 0xee4583890911ce) (w 0x14fc5294239816e 0x3cc48880b70472 0x8e619d8306816f 0x21ec13f820d18b9)) (q (w 0x2dc0c38b7d00f6 0xa7619b8f5084ab 0x3312176cd0b160d 0x1c6c44943c98cfe) (w 0x23dc0a0814d1026 0x14ae0a68892879f 0x14ee132826b06de 0x34d444945e7827a))) (q (q (w 0x7b42f3814d079e 0x159c6b245e7918a 0x92413e8bd308da 0x224c09e86e5079e) (w 0xa7465543cf829a 0x3ec08487f310f6 0xe64372429d81e2 0x5040a688131126)) (q (w 0x11bc2ca4645827a 0x2bbc69982250462 0x179c0a686451126 0x9f2112cc5d079e) (w 0xf5401f43cf8ec6 0x1e6c18785e30f9e 0x21ec7a58a0712ea 0x7ec102820d15de))))) (q (q (q (q (w 0x242462e823f053a 0x24743ad80f31222 0x1b44383835f06e6 0x14fc47388d904aa) (w 0x89412488930cfe 0x2d3433c403f846e 0x30bc04785b30f9e 0xd7c1b9803f04fe)) (q (w 0x247448887070eb6 0x95407989090da2 0x89411b82491126 0x14fc47388d918ba) (w 0x196c487403f8cfe 0x281c26984dd061e 0x24243ad879b0212 0x163448e87cf10f6))) (q (q (w 0x4fc04781fb041a 0xfc13e827b079e 0x239c46c8c5d044a 0x244201fc67f0a7e) (w 0x1d6c3cd89d91e96 0x7cc14e8185123a 0x14fc47388d918ba 0x224a09fc2251212)) (q (w 0x244432b8c3b1b3e 0x134c5848f4b121e 0x4fc58383c3061e 0xa740c2891d0e2a) (w 0x89446c8c5d03e6 0xa0c33f853f11ce 0xf244874255807e 0x125448889d30a26)))) (q (q (q (w 0x152c20985df08fa 0x283c4ba84cd14b6 0x2c1c1e0837304aa 0x282c38a875b027e) (w 0x614369891d1272 0x89446181f3053a 0x236401f828318ba 0x4fe484853f11ce)) (q (w 0x956148829515dd 0x1ec43d823f14cd 0x2a444b08109053a 0x281a2f3c8e702fe) (w 0x7ec2c6810917da 0x16ec533828110f6 0x38a4162826d08da 0x362c4878cb115de))) (q (q (w 0x120c2f384d31612 0x236409f82550f9e 0xfc484853f11ce 0x19fc47b822518ba) (w 0x4fe1708a1a807f 0xfe01f85431065 0x13bc112cc23121d 0x224a12ac03f0fe6)) (q (w 0xc644628f811872 0x120c13a87ce8c8b 0x310a13ac47b007e 0x834335485b841a) (w 0xe5c70348618416 0x2536462877911ef 0x17024c2c07b1a51 0xf024f5cb0b164e))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c2a682ed14e2 0x146c3aa89e90e3e 0xa044f584351442 0x5a41ab8283013a) (w 0x1ab63568c3a85db 0x242448789b51275 0x317412a8a671846 0x27401f86ad1222)) (q (w 0x29c40d188a894e3 0x27414089eb086a 0xbb4409819f0506 0x268a05bc0b7046e) (w 0x17544818a4b1b96 0x91c52382491212 0x1e6c48449a3807e 0xc5c1e1871d13be))) (q (q (w 0x6840d187cf1152 0x2dc14181431026 0x23646c589a31126 0x45c086887b0fe6) (w 0x2dc09e8a4b0a8a 0x204a4f5c9a31126 0x2a8c0cf824b05da 0xfc4f589a9033a)) (q (w 0x268c44980b7027a 0x11ec4ea88d885db 0x2eb44ef87590d26 0x28041e181fb0e3a) (w 0x204c0d188a9062e 0x1fcc0b2814310f6 0x26a40ce80f105da 0x224c05b813d13d6)))) (q (q (q (w 0x151401f82831346 0x4bc052854e816f 0x362c38086c313be 0x280418b88d905ee) (w 0x1514078816510f6 0x27413f81fb0fe6 0x166c3ac40a5816e 0x28ac125815118ba)) (q (w 0x1f3c05288a8833b 0x67452581a10346 0x24e46c640a5816e 0x1c2c384831d13be) (w 0x308c43d835f121e 0x8344848255094e 0x50c0798c5d1222 0x92444980a51026))) (q (q (w 0x28ac11b87f3007e 0x29605b809d04fe 0x292a0cec03f0d01 0x2f5a12ac03f048e) (w 0x231412a815b0492 0xa346284255816e 0x6a448484a71152 0x67c51582370082)) (q (w 0x69c3e782551126 0x4f4052803f016e 0x292c1258aa284ab 0x95405280b71456) (w 0x1ec566852a814b 0x2944198b7d0dee 0x244205bc8d910f6 0x3cc1af825586b2))))) (q (q (q (q (w 0x2b3411b8893029a 0x20cc01f807b04fa 0xbb63688707014a 0x8dc37780f304a9) (w 0x20cc01f827d1816 0x89448840f3814a 0x1f3c3cd89d91612 0xfc0a680f3011e)) (q (w 0x3ce48480a51066 0xdcc047831b1151 0x224c7038acd129a 0x21ec462890901e6) (w 0xbb448e875b0e2a 0xa7446c40b7816e 0x1f3c1468a7701e7 0x1ec11f8909011e))) (q (q (w 0x22a413f827b061e 0x2dc008820d1d9e 0x2de62e80a51066 0x20cc2a285e711b1) (w 0x24242ea8903014a 0xa4414e8a0e844b 0x120c20187cf11b2 0x294419822504ea)) (q (w 0x24242ea8903016e 0xa4414e8f34844b 0x12bc3e788d90f5e 0x11f424084830a8e) (w 0x20cc47a88c30bb6 0x308c48880b7014a 0xfc1128b09121e 0x95648485d51206)))) (q (q (q (w 0x244405284491065 0x894584890f1846 0x2d4a12ac255007e 0x8fc43d8dcb0676) (w 0x23646c5829d0212 0x894584890f04aa 0x231448485d51206 0x89605288330a8a)) (q (w 0x2dc052853b1065 0x240a12ac225027a 0x29441985d501e6 0x22a2079c90904aa) (w 0x2bbc1498d330bea 0x1b941b8837305c6 0xa0c05288330492 0x954112813d016e))) (q (q (w 0x294419852b01e6 0x328c2a740a5844a 0x2474505875b099e 0x8c465440b78da6) (w 0x1c540a6802a81e7 0x69461d87f31066 0x239c0208769036e 0xae4888893014a)) (q (w 0x10605280df11cd 0x2364020802b1151 0x239c01f8b931212 0x2e4c473402b814a) (w 0x3d4a020c03f014a 0x2b7c0fd82991cc2 0x261456689a11a66 0xc6438a891d090e)))))) (q (q (q (q (q (w 0x674344890f0c8a 0x236405288e710f6 0x1043bc88a91222 0x9ac71c40a58056) (w 0x8347348caa81bf 0x92401f8247014a 0xfe0158041100e 0xfc70382831249)) (q (w 0x1043bc88071152 0x2aaa015c8c50056 0x317201fc1b1072e 0x37c1b5402b8056) (w 0x106106827b1c56 0x83444d82bb168d 0x210a052c0110492 0x1040688e23158a))) (q (q (w 0x9240528a1b19fa 0x4474140a58022 0x38ac6a4820d04f6 0x210c53380690106) (w 0x123401540698022 0xb14136843514a2 0x602041c82100f6 0x139406fcf33029a)) (q (w 0xcbc17488ab0c02 0x22743f080831a76 0x45c06a810f1042 0x9ec6a4807b00d2) (w 0x294440820d14ce 0x286c0788e2b0022 0x375c52a889e80d3 0x4444e808389be)))) (q (q (q (w 0x45c52e80de822f 0x35407880a51102 0x1f8444d8e331042 0x1a41258843021e) (w 0x45e03d80111436 0x13944108e9b1e65 0x22ac597889d0fc2 0x8b44f3832f05d2)) (q (w 0x354087811704fe 0x8fc12588431c66 0x834451889b00d2 0x3c400880a51102) (w 0x222034ce2b1436 0x1a603480070012 0x8cc13f84591315 0x34c6c983551502))) (q (q (w 0x29410680110562 0x22208bc12500d2 0x5fc08b8c291e9a 0x4444e80a5041a) (w 0x344208bc62f024a 0x30ac5d68c95182e 0x226c31781171042 0x440528069041a)) (q (w 0x208407d80de822f 0x34ec6a7807b013a 0x8341588d930672 0x29444e80691102) (w 0x37e00881171156 0x7bc0f983650111 0x1a410680df0592 0x22740418011014a))))) (q (q (q (q (w 0x126412940838022 0x157c04e882101bf 0x38a419d82c314ce 0x83445182b11b26) (w 0xac034829b1102 0x45e00880a51e92 0x226c08b80ed0591 0x1f8417e889d00d2)) (q (w 0x29600880a50106 0x9ec17083371f09 0x20c3f080a51d9e 0x44034820d1146) (w 0x35ac1198dac8107 0x8340088ecf04f6 0x34ec1368a50814b 0xacc05282311c52))) (q (q (w 0x444518d450aca 0x1a60418069041a 0x25e2041c4dd141d 0x17543f840a580d2) (w 0xa6c71540ed8fde 0x6061068214822f 0x28b20cecd430055 0xaa112c5150a2e)) (q (w 0x1e6c485410b8216 0x187437c42338fa2 0x1e41138367124e 0x1e634383971462) (w 0x1b4c2c189390c7d 0x20940c18b5d140e 0x1ec0c688bd0c0a 0xd9c13f85970df2)))) (q (q (q (w 0x23241f0830f00f2 0x117400680131afe 0x3fc00b83e707ca 0xf5432e85330fca) (w 0x21b401483970d0e 0x60e09e801111ee 0xdac6a489870241 0xa6c6638270848f)) (q (w 0x60c13f8a3f00f6 0x14cc3f2824700f2 0xf541878a310cba 0x21b400b8687072e) (w 0x209203cc8f70022 0x6a409e829b0d4a 0x8ec1a88f1b06d6 0x44436830f03da))) (q (q (w 0xf9c1f2845d00f2 0x4401483d511ee 0x1e634383971462 0xa3c4938249130d) (w 0x1e634380790526 0x33745478b9108ed 0xfc555818d031e 0x1b940bb8687158a)) (q (w 0x124201fcae9072e 0x163c2398a5518fa 0xff41248b4704ee 0x2fc401f85b10ace) (w 0x1b94124817706d6 0xe5c7268ae90b9a 0x367c343829700f2 0xfe3438293124e))))))) (q (q (q (q (q (q (w 0xf5400882491ee1 0x1a1c1cb8079007e 0xfc11d82f0807f 0x23a201fc01100f2) (w 0x21e203cc7d10f26 0x152a0c1c7f101fe 0x37820c6c79b1c92 0x1d120c7c7e901fe)) (q (w 0x60e4728183131a 0xaa123c57918c9 0x2f7c45e42558c06 0x2b3c289874e84eb) (w 0xb262898ace853b 0x5346d58e470315 0x273401542ed8212 0xd4608284e88637))) (q (q (w 0x2fc414d8453168d 0x232471a8ebf06d6 0x1b4c350801110fa 0x11b452443558492) (w 0x2f4c1cd8d2c86b3 0x10d414189131516 0x12647b683c117d6 0x29745f8802b06e6)) (q (w 0x295c38a88ab11f6 0x2df4368891d06aa 0x286c46d887d0212 0x20d440a8963120a) (w 0x34406b815b02ae 0x1a621b2c13d01b2 0xc4424c80c7070e 0xbe426883c1062a)))) (q (q (q (w 0x1a8450587151156 0x281c369891d06aa 0x7ec201810916fa 0x2054140847910fa) (w 0x254036819311b6 0x2bc3b5883502b2 0x4f442f88f91b96 0x23245eb828306ae)) (q (w 0x3afc1e088aa80db 0xbe414d836b06e6 0x1b4c48e86a10e2a 0x277c5448b62818f) (w 0x1c741cd847711d2 0xf046b4803d0356 0x2bc0aa85430502 0x20d4138828304d6))) (q (q (w 0x4f41b2818517ae 0x98445583731192 0x62441a41939d7e 0xdc21aac07b013a) (w 0x247424382f70326 0x37541e082e30e2a 0xa0456f828303f6 0x3afc455837304fa)) (q (w 0xa0c399419390fa 0x1b4c1b289cf0d42 0x26c1aa876b106a 0x64c03d8095013a) (w 0x3afc455837310fa 0x1dac1b28f048327 0x4ca171c0950136 0x247467e813d015e))))) (q (q (q (q (w 0x82c6f883c10e2a 0x9f41408adf0506 0x3afc455819305c6 0x266a0c9c8fb06e6) (w 0xaec1b442e394ce 0x25404d876b06ca 0xdba1b3c19305c6 0x372c4cd41938326)) (q (w 0x150c063813286d3 0x1b41b48b36818f 0x21f40fd8277018e 0x2f5c141813d06ce) (w 0x1b6464819306ca 0x1b4304870f0501 0x2fc2036c19306ca 0xa0c03d89cf06e6))) (q (q (w 0xd9413d8d631156 0x1b3404d876b11f6 0x31e570809d106a 0x21f4099c10911b5) (w 0x3c44cd8cab0327 0x27441a8d49018e 0x1b5c1aa40c795c2 0xa6c09982f90e02)) (q (w 0x7ec04e883506e2 0x2b8404d876b06ca 0x31c100887d0d9a 0x236c084806c818f) (w 0x21f452588350267 0xd941b882bb192a 0x31c4648009001e 0x267c04d81e886ab)))) (q (q (q (w 0xdbc6ea826b15be 0xd5406388c913ee 0x3c4798819286cb 0x31c47d826b00da) (w 0x64e464835517ae 0x21f2099c0c70265 0x2d1c13b813305c6 0xd945eb819306d6)) (q (w 0x23a2099c8c906aa 0x3fc3fa81ab1432 0x21f421a847b00da 0x205423c847711b6) (w 0x150c140803d0416 0x20d413880af02aa 0x31c1b2813d0266 0xe7c6ea406d86aa))) (q (q (w 0x1b2057c9f706de 0x325c01540c78492 0x34ec11f80f68267 0x1f845ed8cb11a3e) (w 0x19fc26e84df1156 0x200a07bc565113a 0x3dc4bc41939036 0x2274434819309a6)) (q (w 0x11b42df40f7913e 0x14fc05280f68327 0x9b469a40f79042 0x19fc6f787610cea) (w 0xa440fc42e387ce 0x90c1634355852a 0x2c0a1b2c1f31516 0x1d243d08bd90c66)))))) (q (q (q (q (q (w 0xd9e01582bd126e 0xda60a6837b06b9 0xe1e5fb861f165d 0x2f6a224ca510055) (w 0x29341b044538aca 0xace159802a88b3 0xaa15bc2b70055 0x186401542b98572)) (q (w 0x123630e802a88bb 0xaa253c5ff0055 0x159401544e98c02 0x14ce2f5862a8a57) (w 0xaa29dc9a50055 0x185401545658bf2 0x127e24f802a8b07 0x1292250c5eb0941))) (q (q (w 0xaf401544a58bd6 0x166e30b802a857b 0xaa15fc2bf0055 0x17ac2b345b1944a) (w 0x179e2f58b008acf 0xaa2fccb0f0055 0x2fdc01545ff9736 0x180e4a1802a8c03)) (q (w 0xaa30acbb70055 0x12f40154617908a 0x18665fc802a897b 0xaa30ec7a30055) (w 0x1ad4015461f988a 0x18ce2f58c288c57 0xaa31fc9bd0055 0x17ac5d546459636)))) (q (q (q (w 0x1bbe2f58c468d6b 0xaa314c5eb0c51 0x37ac01546f7949e 0x1c3e64e802a8df3) (w 0xaa399c5eb1bed 0x254401547599c26 0x1dae60f802a8ed3 0xaa3bccd610055)) (q (w 0xfcc015479397fa 0x1e8e2f58dc887e7 0xaa3d7cb9f0055 0x3184015445f88be) (w 0x1fce62c802a8f9f 0xaa409cc0f0055 0x28dc01540818102 0x13c6278802a9067))) (q (q (w 0xaa421cb8b0055 0x2b940154405880a 0x416082802a908b 0xaa43dcd050055) (w 0x2b0c01548939322 0x186030802a9137 0xaa163c5eb058d 0x33c401548a39cea)) (q (w 0x22f62f58d729153 0xaa461cb2f0055 0x386401545ab8b56 0xc4e2f58312918b) (w 0xaa02fc5eb00bd 0x3c6c01548d99e3a 0x23d664f802a91cf 0xaa47bcf2f0055))))) (q (q (q (q (w 0x3cac01549039936 0x243e588802a9213 0xaa488ce6d0055 0x399401549259a3a) (w 0x250e755802a926f 0xaa23fc47f0055 0x17ac323494d9f22 0x25462f58bc48c8f)) (q (w 0xaa4b1cd450055 0x25ec01545638ac6 0xbae175802a92f7 0x33324c2cdc10055) (w 0x10dc01549918bd6 0x99e133802a886f 0x3032199c3330055 0x19c01549a38bd6))) (q (q (w 0xcd619a802a80cf 0xbc24d2ca3d0055 0x323c01542f18bd6 0x26f6568802a9353) (w 0xaa4e6cc030055 0xb5401549199232 0x273e673802a85ab 0xaa4eacb290055)) (q (w 0x5bc01549db93b6 0x13ce279802a82df 0xaa4c3c9870055 0x362401546ed8dda) (w 0x28065f7802a93d7 0x1bea306c60d0055 0x17ac5ca46fb8bd6 0x28962f58b509433)))) (q (q (q (w 0xaa17ec5eb05f9 0x36940154a379af2 0x28fe592802a947b 0xaa523cdb70055) (w 0x17ac0c74a4d94ba 0xd461a8802a831f 0xaa527ccfb0055 0x3dc01544a98952)) (q (w 0xd962f5836481ef 0xaa1c3c3870055 0x2e1c3df402b88a6 0x17ae12883c088a7) (w 0x4846f785750b25 0x29464d688908f7f 0x2ed252ecf3b0efd 0x2912048c0070122))) (q (q (w 0x1e942a54a7182a6 0x121c71b47a593f6 0x4a42a64a818e2a 0x22ac40a851b0856) (w 0x225447c885f11d2 0x62e50a818a9523 0x2c8a50ac79b1e21 0x3ba40e342a98552)) (q (w 0x982551c68b067e 0x21fa552c1ab0362 0xb9c1a64aab807e 0xd36295898485cf) (w 0x319c69985cb0dc9 0x61453b813d00f6 0x3c6438a891d02e2 0x69443c881d051a)))))))) (q (q (q (q (q (q (w 0x1eec0de886904c2 0x8c6e14ab38376 0x53449582a71eda 0x201c3b68867129e) (w 0x12642f8855f0ac2 0x21fc6fe80290bc2 0x1e1c52a86850d12 0x21ac41c891d13d2)) (q (w 0x33bc2bd81a5103a 0x30ec2ee8660854f 0x6dc130466186f6 0x37f433088671abe) (w 0x1a34344887f10d2 0x1e9c38a88790d0a 0xa9e29f8681054e 0x30c42cd85311539))) (q (q (w 0x21dc295863f0a7e 0x21b443a80430baa 0x14c643c8689054e 0x14c629881b71565) (w 0x21da31fc4350c89 0x21e42ea88070a56 0x2ace29588068cc3 0x207a33dccc90cf5)) (q (w 0x20044448b711036 0x267a561c2ef0052 0x50c40a423d847a 0xf261d683c8959f) (w 0x1af2568c4dd0041 0x7e235ec1eb1a7e 0x12e42504ae59b2e 0x2ba630382448943)))) (q (q (q (w 0x21c444480ff1c6d 0xfbc2d7827495df 0x2bce0ae86b484eb 0x2c06448842b1021) (w 0xa02583cbe719c5 0x2d3a584c097041e 0x21e45288b0d98f2 0x1aea587c8911022)) (q (w 0x2bba588c7450a26 0x2f5444f4aef8e06 0x2f5258bc3170932 0x168c4744b1b8932) (w 0x38e40ad8dc4963b 0x17141248613175a 0x8343408a750d06 0x27439446138a86))) (q (q (w 0x2c9604e89a08e53 0x34ec6b4893b1add 0x27dc0578a9f1dd6 0xfc341868517e2) (w 0x24ec6ea40af82b6 0xe6c54f8d3b1ade 0x34f41d18d8504c2 0x1a140ad80af04f2)) (q (w 0x762057c03f0d06 0x81410780af04ea 0x15ec3408683164a 0x2be3098af30a86) (w 0x32b46f7815b13ed 0x34cc5798b091c4e 0x2746688249159a 0x38cc42d8f2084eb))))) (q (q (q (q (w 0x8342f68a670126 0x2bc13a809d19a2 0x2be1fe8e068127 0x9d61fb85a70bcd) (w 0x54e0a9815116e9 0xe8e5368af11159 0x245a2f3c52514bd 0x23fa309c71f0f4e)) (q (w 0xdcc1bd83790cf6 0xfe62bb857907f2 0xc3c6b486891505 0x15e60fa81f103ee) (w 0x1a2478084fd1cf1 0x1eb42c988ee89fb 0x2dba33dc5750ae6 0x26922bbc5770ae6))) (q (q (w 0x121c67a82f30536 0x22341fc85550e2a 0x15e433d81fb0aee 0x7d40fb81f11a76) (w 0xfe617784fd11f6 0xfe443a85730661 0xcc60fa81f103ee 0x7dc4d2814514f9)) (q (w 0xb5a1fcc8b9028b 0x22e443a42d78632 0xb5c61188fa89fb 0x7d40fb81f11a76) (w 0x21d4479833111c2 0x13f22bcc8d31172 0x150c69c874f0212 0x15e433f8a090a26)))) (q (q (q (w 0x7c40fb88d30932 0x13f61fc888d03ea 0x203441681531495 0x281452e80f10212) (w 0xa8c28c884b0932 0xf420189cb10ea 0x15cc2c9859103f6 0x223419888e10aea)) (q (w 0x7d40f884fd10ca 0x15dc1fc87c903ee 0x2cf2198c9f302a7 0xdcc1d5880d0ef6) (w 0x4240a28a310546 0x4443a83311a72 0x54c3438927111a 0x7c40fb81f51096))) (q (q (w 0x54c1a38a828663 0x15140a9868b1b32 0x14647758b6487f3 0x7d447988650a8a) (w 0xfe447d81f103ee 0x442bb81450662 0x1a3452a414582a6 0x514470815303e3)) (q (w 0xf341728d1a828b 0x129417541538e6a 0x1334508864083eb 0x20d4612859903ef) (w 0x46c0a982e5194e 0x35424980f11e9a 0x3b8c41380111042 0x354138817882a7)))))) (q (q (q (q (w 0x54e0a983cd1dc6 0x9c641a8c2515f1 0xcc6495814d10a9 0xf1a1e6c6390399) (w 0xc3c26b83c31b0a 0xacc37683050b6e 0xa0c1e689c30016 0x8413f8e231a9e)) (q (w 0x46c17285ed0066 0x335c008849301e2 0x51406a84a50112 0x77c64a84048017) (w 0xf94252800b022a 0x2c42b4400b81aa 0x3542518473151e 0x10ec005853f012a))) (q (q (w 0x10ec00540898016 0x2e00580890912 0x6cc79e8f21121d 0x82044c185027a) (w 0x1b6404441158c22 0x124c20184d10e92 0xfdc5308085022a 0x2161f284a50946)) (q (w 0x8450681b71e79 0x226249853f03ea 0x2a3c3bb846f02f1 0x2984042808907ee) (w 0x54c07884a307ee 0x35401d811b0806 0x129448840858016 0x2260f581e903ce)))) (q (q (q (w 0x2c01d83e5010a 0x244a005c14501aa 0x29b444040859daa 0x14fc54741158746) (w 0x265a0a9c47308f2 0x124c03084ab0662 0x3c40a9819d086a 0x129401c84a30066)) (q (w 0x2c06a81230076 0x1f1c1ff854c82a7 0x11e423d8c5482f3 0x7d6019803b0d26) (w 0x12ac61a83311de1 0x11e421a806101e2 0x1a4c23d80330076 0xa408e81530382))) (q (w 0x28dc249800b0246 0x3542ac8d4d094a 0xec01c819d12ee 0x129408e81530382) (w 0xe8e00580d50246 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282280554095039643588122468392),(2,19948530483311984024567814),(5,116010758946967),(8,1581239),(10,1026919682631073939),(12,657604719695413264),(16,1523798),(20,1491030),(21,1153058409308135538),(23,136904701649097),(31,16980123835),(32,8523418181985845526698),(33,14564114486),(34,117570471193471488694116358),(35,5517469059042582719095983793340422),(36,842259452384034902),(37,17248256028),(38,12550856816),(39,128103306305670),(41,117570471175457090184601610),(43,86447346691911527884062751),(47,8523413677836462268531),(48,10604134430),(51,141299795026034),(52,15503646784),(53,105565264421008),(54,136351992594552),(56,9150621010532305518689),(58,126033911165983069202235409),(59,37222603098597378193688949778312970376),(60,106394622720033416733753431),(64,1139547609687883890),(65,36573585103544484756668438),(66,1135043460572610649),(68,8412665663795357630598),(69,9150287690829002579996),(70,999886538786652305),(72,126456052310155),(73,1040434329803808883),(79,11843327642267988451354),(80,1288131751700586522),(82,12886401088),(83,2398342468350616248334),(84,710652846410155876390106005564),(85,12618117929805699014681),(86,833266547921461360),(87,12617998512),(89,941357887116378280),(91,86748618551282849632935958),(92,29233222134314316329596799643072931737703702249482),(94,130307631538349),(95,14966825133),(98,282270278373146871828672757766),(99,16644530296),(100,12618009843414642122777),(103,1851531),(111,4243192537549394821151),(112,11812397191),(113,26106183779),(116,138553633251498),(117,37783175050991111476862998),(118,15436283928),(119,65289853400927223210492040),(121,127006882013353),(123,8228112634874803667008),(126,8486529218330720583815),(128,503638508511097501600358499547805483597858),(130,1139547610426032242),(133,126035128894307206712221727),(138,1135012671697158205),(139,127005942538291),(142,100066162573463),(144,1026919683100868776),(148,874015894275570605475630432285),(149,4464548965583463874585),(152,11812544647),(153,842266599142613106),(154,4612194978517769224241),(155,119307683184793),(156,136354408103966),(159,1040433231030558870),(162,229),(164,1153060607593193651),(169,116009081168016),(175,1589839392301080632),(177,102265185861787),(178,12282224791),(183,9445872493555621273714),(184,100066162573335),(188,12987642858152588345360),(189,8154325675624409497772),(192,127006143873207),(193,554652149480711590152432713815),(197,16624574865262352122691598),(198,12987210468605815431256),(199,846818692325426692412100239415),(201,129757338747023),(203,85222285762590),(205,76472048338016765945921694),(206,127006881923186),(233,3689583026114675408906),(235,203417369329699),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,16711688351),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(248,1843393),(250,8191034486494319050834),(251,36573843362474465589395478),(252,1026919682631073934),(255,1751956332824813574),(259,1121499123834757255),(260,1040434330609311913),(264,1558290556013469727),(265,1035927981128999046),(266,102816686727334),(268,14899765390),(271,4612208495362153349176),(272,4611951758295274070038),(274,14315123814493904764994),(281,12987624799772003278936),(282,63145347823026137458639224880494960671),(284,1121496924475826326),(286,11812577419),(288,8412557569709195894923),(290,4464634531228745654297),(291,134702188298408),(297,4243192534800615751711),(298,124258908258418),(299,1414190210337841178),(301,824242854582894678),(303,37783175050976268069888014),(304,1116998272919207993),(307,842273745968218226),(312,614066017663742552698639335449),(313,4624869765682710749180969599778954),(314,77380550735872732100632691),(334,567633528451724856594912130132889303203862),(335,10671538203),(336,15839346861),(339,1013409982253522998),(340,4464630027625695494169),(341,11289920813158069854226),(342,11289920815357093109778),(345,100617462112370),(347,102816485367922),(348,99517816004722),(350,102816619585650),(351,100617327632498),(352,136354945843335),(353,1117019716349010086),(354,13557440685),(355,6936818044912748806259),(356,8458398706491661942131598696046618),(357,157240296693791),(362,9445872497403442208882),(363,4464621025927757307959),(364,6863017558368784269427),(369,76473561124172989071786152),(370,16711606407),(371,9150449855604658192552),(373,122058341539954),(374,34760233267604642710413326),(376,9334894774494520754291),(382,837770146273615987),(384,8265006121920630620221),(393,837770698042974323),(397,1139547609016713330),(405,842273747243294867),(408,369335855334285334),(409,6936818045460558168178),(410,41874576530623163428559070331574370318),(422,134155922546802),(423,1116998273120780440),(424,9335173998771533389938),(425,3449203),(426,1026919682966429838),(428,129757338886287),(433,15503679623),(434,909829941281267827),(435,3793263718511453111298992850067481),(436,11585118263981107462175),(446,12282364039),(447,122609171144877),(450,123617277192009961460531234),(451,76171477261239070286585970),(454,9445872497403308114088),(455,2515266397298923009770605854867484),(465,1139532765676683415),(467,124258371403944),(472,633901773675207331497534455964),(478,14832787611),(484,9335174020214560301213),(487,124259780657322),(488,1135043460573413568),(489,15532703502249109282872),(500,284757040223120366120475312162),(501,55617339503370884820107295),(502,14794739153262386675778),(505,138555109695602),(510,1597627),(515,1468229558448218118),(517,9039449585005080797240),(519,69520909383212929630978182),(529,14020966716625669070901),(530,1035949973643051142),(532,127008761258150),(533,436897547869970461),(534,136355079921832),(536,936845489248239752),(537,2398346976348290105366),(539,126037084298727961674358810),(547,63140865388219903148654454255768895554),(548,129757875617906),(551,14027432106),(552,1026942225639629000),(553,9150449851753615007760),(555,1026942225639678146),(556,1400651923061030938),(558,136905640812658),(559,1139547610493157490),(561,4243147501553120960534),(562,460568704982101429442708758550),(563,7017998475369454239003046335037446),(575,1121515067424546930),(578,1153060608666968245),(579,3383607),(581,100617461899411),(582,139104664068210),(590,12470512451469814947858),(591,117112149532786),(592,14564352115),(593,14228807826),(594,14161166451),(595,134155586650226),(596,824258247879999602),(597,12550594695),(599,517249969341432039186687935647780430217282),(600,3166841946426044148030950735741819418986127386),(601,235853633560664),(602,16617236399593237087901235419493253126),(605,37783396443450692887576605),(606,124259109585010),(607,77380440032886443751178392),(608,1135043461982658740),(610,1139547609688113333),(611,1040438178900009113),(619,15101149329),(628,134154512908402),(632,626472923923262529070790058098),(633,626472923923384135057493393522),(634,8412728726838417309849),(636,7158178974346952007831),(637,819754099772031030),(640,127558852821161),(642,37783396492985339442847800),(659,11437526291493953937430),(660,1288061932712222745),(661,15504007282),(663,9335079445721964413122),(664,123707273224246),(665,1135041810500321395),(666,3579064702804949336093),(668,554652149554246349471216975898),(669,7158178972145177116786),(670,1134993974026280990),(676,102816283992203),(680,100059249369111),(681,12617998514),(682,1441218405574606903),(683,13960265887),(684,14564352146),(685,1843409),(688,23757373539),(689,1121523863517569138),(690,134705409581170),(691,15436898419),(695,33853944681719847509622818),(702,9150449853955188408377),(705,139104933027954),(707,9150404801458388541468),(717,136905641074802),(718,2454431560583041301546289728946210),(719,238048629981232),(721,1135043453593067613),(722,13282160193960348811304),(725,626472923849610658564743037042),(726,128108541313192),(727,136355079848104),(728,77380439906763660663775346),(734,15168282797),(738,1117019716349083831),(739,37783101318063510128123952),(740,1639371844329504812),(741,6973711533059362496566),(744,112713499254954),(745,138554371571884),(747,27112898662),(752,1666395641519726642),(754,15503999111),(755,12765709912188188336154),(756,1139547609419415733),(757,1441187618913361963),(758,12550856839),(762,5276061572045281157142),(764,842273746773524594),(765,68915671624575129729958038),(766,8486511163792654278743),(767,1121511768218574962),(768,76171477261239070421041266),(769,127558852591730),(772,11409866887),(773,15168135341),(774,1040433778974220402),(775,13724918087124272185396),(777,8783303498353984353646896386416699),(778,828762947421626482),(779,124259646742642),(780,129757875880050),(781,15436316700),(782,134155586928754),(783,9445854480806043885682),(788,9445872512797007782003),(789,124259378307186),(790,1135043461982617780),(792,1400651923061030943),(793,6863013045421294633075),(795,22951780374),(796,15101116558),(799,1135034113381515339),(801,227051231723542),(802,1135034113382236274),(803,626465065610260106654147494003),(805,124807925784691),(808,9482747978299580276902),(816,1135009922649309238),(817,106665581437101),(820,9482743481300378353868),(821,8486502173637977514081),(823,916150588301731650907580809246),(830,3288653839),(840,14351864145614343323654),(841,122059750563975),(842,14499438098204019736582),(843,14315123789751604543522),(844,2312442300355490579888528234397714),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3449143),(849,999886538786676871),(850,3209985700644520189978),(851,3547451),(852,4612172457770182328380),(854,37782510864609571875717146),(855,4611978784842518355990),(856,837768498281513018),(857,3481873),(858,842273196212314227),(861,42540427859477222344168563296497500182),(862,7158151948899554836614),(864,3449113),(865,3514649),(866,3547417),(867,1135030261601239129),(868,3416349),(869,3514653),(870,11409891467),(871,37782916774041236120223758),(875,3514655),(876,3547423),(877,14499591230488700059682),(878,14647165183078376472610),(879,1819515829424324652),(880,1585329197751697457),(881,26576027750),(882,12617998490),(883,16913285259),(884,14564352155),(885,9298023807093950349466),(886,1017914133247574130),(887,1135041810500395123),(888,9298194966421188337806),(889,3186995),(890,11409399883),(891,1139547610090455154),(892,76171477238698530483658866),(893,24831221861),(895,3209985700644520189966),(897,3547447),(898,100059249319959),(899,3416379),(902,13872496542762679066649),(903,9298276030114096889970),(904,11342585991),(905,80273610948675),(909,8412566580757278294173),(911,3547457),(912,3187043),(913,10588976090494949449784),(914,3187015),(915,14647165200672710262850),(916,1117019716348854431),(917,14942313105852063088706),(918,15052993570294320398402),(919,36574249208858484165500959),(920,102262097829915),(921,1134973634403524720),(922,711649014735487006),(923,213860112490506),(924,11611021454),(925,1585333595798208599),(926,2398346975798534291481),(928,3383639),(930,4243188036700492980246),(931,3514711),(933,126453636219014),(934,176477790879770),(935,414376249654501398),(937,3514715),(940,842274297670066290),(944,1139535512979595432),(945,124259780608143),(946,80273610948720),(948,846779546565165170),(949,842274297670320242),(951,136354945810567),(953,76473745573595479300038825),(955,999913479908810891),(956,1139547610761625714),(958,12765709912188188352541),(959,1414199006430904349),(960,141303889059975),(961,436897544447172630),(962,3416435),(963,3383667),(964,1135013768524284038),(969,1139534962686836850),(970,7084369466306188484638),(972,16913252491),(973,1585329197751664657),(974,1441187618846343197),(977,9298280536463375671411),(978,351604291002770914896758923290),(980,4612208489316651565116),(981,414376247775412238),(983,1098993770350174322),(984,3039553),(988,136904701427881),(991,8523206508404574322854),(993,1153060608666992733),(994,4612203985716755750934),(999,1121511768487010418),(1005,684627416971264024),(1014,810742502202212376),(1017,846779546565189746),(1022,122059750727819),(1027,16913285307),(1033,1139534963089514610),(1037,3579064714899308666909),(1049,1139547609419415666),(1053,819735405792378934),(1055,837749804301860922),(1057,1121520564311597170),(1058,126037084298727963822096410),(1059,1544797899945754650),(1060,11140472847),(1061,98967590600790),(1063,1008886590141939808),(1064,56523075042764573104979992),(1068,68915671611059932532818076),(1069,1040434330541932691),(1070,71637267527380069223252110),(1072,999899733798363233),(1079,123314123386405015691821122),(1085,127007150391410),(1091,1008892084880891931),(1097,828762947018973298),(1101,136904701190258),(1105,124257498996850),(1108,9335151502214275883122),(1115,127008761004201),(1118,5192920855578746071244316050096243),(1120,9150269686871960772624),(1121,134155922456690),(1122,9335174024060434964594),(1128,12618117935304398225478),(1132,58639839069354975934070898),(1139,8412562077157113938034),(1146,1139547606533513330),(1147,1139513522344271986),(1153,107214867447922),(1156,9335174024059965218930),(1159,842273747041992818),(1160,1026919682631073906),(1162,126453434687504),(1164,9445872497404247711858),(1165,141300801806478),(1166,3383583),(1167,2629919),(1168,4612055343835482660889),(1169,9150621011629736509529),(1170,1139547610090733682),(1172,1117015863091658841),(1173,157234122448918),(1174,10552654605134636974102),(1175,12550873269),(1176,14899847313),(1177,14942159955973921529862),(1178,157784281120816),(1179,75264045004238353243373682),(1180,3449209),(1181,4464621025927824416824),(1182,4612172457769041354800),(1183,1008908577555079195),(1184,4612208489316382941243),(1185,16376160370),(1186,126458870505568),(1187,1585405617500856400),(1188,4464634536726975152184),(1189,36574175471427282584936465),(1190,124257364779122),(1191,157234122448910),(1192,554653358258790603610407780407),(1193,126454441320478),(1194,4243188034501402140694),(1195,1035930175721955355),(1196,2892063),(1197,3088695),(1198,8338770595062685450374),(1199,1441187618846318617),(1200,3579064711049407315982),(1201,127558852329586),(1202,3383611),(1203,1589803657770450970),(1204,1035907085978312785),(1205,711647912471961630),(1206,1360011),(1207,33853022344527157685223464),(1208,8412715216040072102030),(1209,94018847850526),(1210,3579064711049407315990),(1211,15436873824),(1212,15436611648),(1213,115461405974642),(1214,4243188033951176531990),(1215,436899746759131162),(1216,12987624847057982636112),(1217,129361814882671981649944602),(1218,134155587002482),(1219,869297544567799922),(1220,12215115830),(1221,127558852591799),(1222,85769423954013),(1223,1026937277300359313),(1224,77380550735873279708790899),(1225,369335855334285326),(1226,188580270710872),(1227,15436562490),(1228,136354877866097),(1229,16644882552),(1230,1585354488129790032),(1231,11812552843),(1232,12550717582),(1233,6899902032168378056819),(1235,101167351931015),(1236,1121520566325100658),(1237,1288077326143643679),(1238,864776897878794299),(1239,1013431975237787790),(1240,282280554095039643588122443794),(1241,11437526296992653131814),(1242,1116992773347090489),(1243,96722330575308749361905720),(1244,1017916882429395100),(1245,1288059732078305294),(1246,1139547609687761010),(1247,1153060609203740843),(1248,2629947),(1249,100616656527502),(1250,100616656568462),(1251,86321931223104),(1252,168796671290074395025922142542957067337753),(1254,1139547605325471858),(1255,9445872513348709720178),(1256,127005875372202),(1257,62476231120297846563851675032787419202),(1258,102816619503730),(1259,1139513522008596634),(1260,1585335795895246865),(1261,37783138157490869429854222),(1262,3579082725447916797974),(1263,3514721),(1264,2892097),(1265,4169401060404111015953),(1266,4612208489314839396400),(1267,1026919682631098536),(1268,3383643),(1269,127003996086386),(1270,2842939),(1271,2580767),(1272,4612208481068501950493),(1273,16980123807),(1274,1134987379708313724),(1275,102816485294234),(1276,633901773675279393490155708573),(1277,3579082729848245289008),(1278,4612122911575667630102),(1279,37783174906860530037088278),(1280,8523422702079556730994),(1281,1139547609419391129),(1283,2066283055127776673814),(1285,3449175),(1286,1292580927314640918),(1287,3247018808625449877526),(1289,9335174020214291865753),(1290,871568125190600042077030645818),(1291,1441931),(1292,103372307873763666437234776),(1293,127005875388566),(1294,1040442577953046670),(1295,1117015865104736310),(1296,1558298802350678045),(1297,3416445),(1298,837770146072289395),(1299,9150593972441799458873),(1300,16980222122),(1301,11812552863),(1302,14315123807345938333762),(1303,77380550735848540630048907),(1305,138553633095822),(1306,58639839069356077190848646),(1307,1139547609688113266),(1308,9150422813657874776121),(1309,623979815102073604081969659934),(1310,7158178958401281769586),(1311,124257364795506),(1312,270248416054075406),(1313,12550799526),(1314,999886538786652299),(1315,824250001945419890),(1316,15839346875),(1317,10671571094),(1318,127007687327858),(1319,9445854480805909438578),(1320,864793393506418749),(1321,16980361409),(1322,2097377),(1323,3416411),(1324,2842967),(1325,193522435891288),(1326,4612100394677042561053),(1327,1558308699163516954),(1328,126457260597382),(1329,1035927981665919144),(1330,1884355),(1331,127005875323022),(1332,1022417731398590602),(1333,6825840304956363178049),(1334,1135009371148263485),(1335,8486340029205837258813),(1336,999886538987978891),(1337,123155503775833),(1338,15503745190),(1339,2398328957551734079502),(1340,1288131758478581774),(1341,554655172754509353296666787871),(1343,1139533313822007452),(1344,11843327641718031310870),(1346,693273021356469244245145993233),(1347,10552375366564174495831),(1348,138553498763357),(1349,13557538989),(1350,138554371612844),(1352,614085966415834515188868595792),(1353,1121530462734835865),(1354,4612208471722317774877),(1355,42540346759578081664725561123516235798),(1356,122059079401553),(1357,102816753819802),(1358,633894217187867487858660638914),(1359,9335061411529963667552),(1360,69822218266651494795665434),(1361,616561846531307784831786778776),(1362,1117016414861123641),(1363,1693488165703065656),(1364,13872496542212319518776),(1365,869297544634531894),(1366,9298275992726473170974),(1367,9150593954294085918775),(1368,2804242887868810346502),(1369,138553968779378),(1370,4464580488031405129753),(1371,1116998272918880313),(1372,1116976274834137143),(1373,19647258443769736394416154),(1374,2398346977999235399706),(1375,5192920838652161274151622415843484),(1376,6863008486290155315225),(1377,67706708798869164888899639),(1378,15167873163),(1379,1765467133854670854),(1380,9150449851754554531870),(1381,9529810983),(1382,12550799502),(1383,1116978477548396571),(1384,102262702350425),(1385,13651108582383788974135),(1386,12654984380961251581974),(1387,1008893188419813519),(1388,1540340481685913687),(1389,68915671624570731414888598),(1390,1153060608667254965),(1391,12684992654),(1392,11409891470),(1393,11585073225236054728730),(1394,1049464069583896718),(1395,1693481561116835896),(1396,37783396492984790827851801),(1397,1396207697464320022),(1398,11806479223652350386231),(1399,8782838011740538888822141059792921),(1402,13960298655),(1403,15101313233),(1405,7084401006900703273116),(1406,134702725243050),(1407,1116998273120706712),(1408,6862891418540984434770),(1409,13872496542762007986201),(1410,37781330205429360616488985),(1411,7505125453914834264737299172909111),(1412,127005002817671),(1413,13557612703),(1414,284755528512299394489578135578),(1415,3894683212607615577452295859355674),(1416,348491183016864002121562084139238506823702),(1417,1153060608667230421),(1418,864777999537807390),(1419,846818693801166213358981406745),(1420,1153058410180837545),(1421,12618090913706633781273),(1422,1135043460572577885),(1423,157786428899416),(1424,139100771688602),(1425,1288077324264357913),(1429,414371851607990294),(1430,4543735157975533664551676160458777),(1432,1292566082363932698),(1433,109412816633991),(1434,1441220604597829661),(1435,1035927981263011974),(1436,3579064714900986707990),(1437,13651153631026661310546),(1438,1288061931101593622),(1439,3579060201952221806617),(1440,1558314197057093658),(1441,626456299680560257235109888134),(1442,9482639867718797721756),(1443,873796745410429074),(1444,436899747296067610),(1445,4280162592940008030282),(1447,1558298802887548957),(1449,8523269561548874653830),(1450,102815746965565),(1451,2066283061724846440470),(1453,3247018815222519611406),(1454,3247018808627060531226),(1455,563013732344275032),(1456,100616656593031),(1459,15101313217),(1460,16711925953),(1461,8301854575722788700294),(1462,4612122915974116999197),(1463,15839543483),(1465,175933739245628),(1466,87420973432966),(1467,34759827380688225944551450),(1468,1585329197751697425),(1470,1288077325875011610),(1471,2515308503280075497729613917339700),(1472,873798945171775626),(1473,284752808613717738307371589654),(1474,116010826260627),(1478,16711950558),(1479,7158165463545855164550),(1480,7342646401888297271434),(1481,16980386014),(1483,126457394577523),(1484,128108541313191),(1486,34760011911194751254372374),(1489,4464580488581832212536),(1490,8412544060560386654376),(1491,102816283967515),(1492,8486322015906839584791),(1495,1134992875521056829),(1496,102265051635847),(1497,1139547607875887249),(1500,18943527341844850648433164718503567378),(1501,6936818038314202529935),(1502,85769423413275),(1503,2040033),(1504,414376247775412246),(1507,1103484725190959258),(1508,2398342472748662759446),(1509,11437274089915626496022),(1510,34758794281953104282992662),(1511,4612231017208580800541),(1512,9445872510600199233693),(1513,127005405561001),(1514,12618009843415447429145),(1515,873795096142897298),(1518,33853944717761840547381292),(1520,13651113095330674655303),(1521,7626953570371634206016490371997718),(1522,11437733493362508881970),(1524,1153060607593365677),(1525,1558314196050108445),(1528,103366643761299),(1529,1878069771875745884),(1530,36573585126071831024336951),(1533,157232243384334),(1536,1445719259778662482),(1538,128108541452456),(1540,1585335794821431325),(1544,103366643654795),(1545,873799495061856394),(1546,206716307021912),(1548,623996741465626866982448988210),(1549,12987516739770835992640),(1552,7870515857365382719099762832277538),(1553,16980582622),(1554,9150296712868308394014),(1555,4612172460518827057181),(1558,86447494099215537916575831),(1559,1040455773703241894),(1560,136904701657289),(1561,9187505488733100589209),(1562,3579064714901121007638),(1563,633900563716221425554539389082),(1564,1441220604597854264),(1565,1441220604597854256),(1566,127008760971335),(1567,9445872510600199233717),(1568,1139547609687875765),(1572,1153060607593128093),(1573,9445854489604351516841),(1574,9445854489054595702953),(1575,571996609764109550677930729494),(1577,960671696029296940649682370594),(1579,4612208486566060326968),(1581,1153060609204125869),(1583,55314960956459177848225816),(1585,1153027620029792429),(1587,837769589873172507),(1588,11584893080700599877643),(1589,3689727158897085054986),(1590,921139219441970303187357958226),(1591,7545972555182002948031948809470034),(1592,76473745609628124609700009),(1593,134702725243034),(1594,3394534208924291514397),(1597,100615985512595),(1599,123616834470152191827386402),(1600,86321931354128),(1601,1022573837773095336522956595222),(1602,1288077325875011598),(1603,282280554205729115229634494482),(1604,122055320805451),(1605,1116994972370542650),(1606,297140974714950986839901093940),(1608,122059751006406),(1609,9298023808193931911324),(1610,873796744135131270),(1616,1585333595798167632),(1618,1933451),(1621,127005942538390),(1623,4243192538101029683222),(1624,9445854489054595588249),(1625,4464634546622243987481),(1626,1035907086716248113),(1627,1540294300385599510),(1628,1540294300385599558),(1630,4243147501551241863182),(1631,9150404799260976144438),(1632,2072801),(1633,837756402578743323),(1635,2066283061724846432270),(1637,1121523315305357481),(1639,8264983604474263158880),(1640,1597599),(1641,8412557571358731739286),(1642,12765664863547531157533),(1645,126456388042891),(1647,11141234737),(1648,8265082702908995371160),(1649,13651113095329600725047),(1650,6973711533054597242934),(1652,4612122915974117023792),(1654,12214657078),(1655,15436529718),(1658,11437499272096421175334),(1660,10552357351061790646286),(1662,12550815898),(1663,8744666513181148037259),(1664,1441187618846277661),(1668,1135033556780458077),(1670,14020088505352482938909),(1671,113643491624268673533354039),(1672,614076899472173896322188918918),(1673,100065759912075),(1674,12550520881),(1676,9003020012149770215507),(1677,9150296712869919252510),(1680,12617969311018801094687),(1681,702645112874147868),(1682,6973711525362110013470),(1686,1026919682899542184),(1687,56826413369869945917194270),(1689,12550742158),(1691,56826413414915839809011742),(1692,810742502202261534),(1693,864790096045736000),(1696,102816283992218),(1699,102816753819818),(1700,12416532649),(1701,1121523313090437255),(1702,14832787602),(1703,11611193486),(1704,139103389049005),(1705,16980394157),(1706,102815948292238),(1707,138548934877277),(1708,8264857502583775559738),(1709,1008908581582118970),(1710,47688082829932397457944366957449158682),(1711,175934410334264),(1714,15168258235),(1715,12550873257),(1719,98967590600816),(1720,9445854496202360815783),(1722,1103488573884522677),(1723,15906218150),(1725,9187577554575019221164),(1728,136904701657257),(1729,1008889887535603799),(1730,136354475475033),(1731,123155503849561),(1735,11812520075),(1736,7121253957702868254750),(1738,127004197142558),(1739,15637749902),(1741,136128400686889749762659555718424179056646),(1743,16443203765),(1744,123159866613912),(1745,4612208486566060294173),(1749,13651108582384124518455),(1756,549708248927772503640134795290),(1758,1117019716348870822),(1759,68915560944106289157628051),(1763,7158160946752423837834),(1765,15503540359),(1766,1855589711654428728),(1767,806231204919697542),(1768,138553633112234),(1773,15436857483),(1774,101167351980170),(1775,12618581815962226065430),(1778,12550742161),(1779,711654513434615946),(1780,8412584596256037666984),(1783,124806650757288),(1785,1026919682631073959),(1789,9445602263833815376039),(1792,136902151209129),(1793,7490224873471770607772),(1795,106665245892784),(1796,623993417178062015559204397198),(1797,68915671624569631903293594),(1798,3210102802481504575502),(1799,842273747041968275),(1802,68915671629080378624761991),(1803,18777373889419200718953653516160606242),(1805,12618117945200002408470),(1806,1042415336882693115867868577814),(1807,864776896872423488),(1809,100616723685511),(1811,138553633153194),(1812,1026919682966642856),(1813,127005942538418),(1814,69823878640316744065187990),(1815,127006546411689),(1816,869298644481982494),(1818,127006546550953),(1819,11437499272096421175318),(1820,1022419932166848682),(1821,1121521114201645228),(1822,101167352062102),(1823,100616656593046),(1824,103366643785875),(1826,828762948898177171),(1831,11811512359),(1832,83566574952471),(1833,1008905284121591904),(1834,86871888060443),(1836,837756402310529047),(1837,100065758928919),(1838,68915893003518413156712602),(1840,11437373169657520111647),(1849,123160268374046),(1853,12618437700773613142038),(1854,7158165463548002771082),(1856,633901773859782876218007158936),(1859,3579064714897698037785),(1865,1134990677303369817),(1869,188570203840534),(1871,1135022018619867306),(1872,914281305850765334),(1873,1135009369000501275),(1876,124258371461259),(1879,1040455771018895529),(1880,914331891708084358),(1881,83570400698457),(1883,837753100084912186),(1884,702645111263797276),(1885,75264229494203688565768344),(1886,1134992876326314011),(1890,1035913683047768091),(1892,7158178974346951868550),(1893,1117019716348993704),(1895,127005942538416),(1896,58639839069354975732777094),(1900,138553901154417),(1901,16913318012),(1902,4612231017211802427480),(1903,11584825526706189361181),(1905,15436333086),(1911,136354475147353),(1912,1117015865373171770),(1913,6936818031716730069126),(1915,11585253399457786454071),(1918,37783101263999421596704782),(1919,864793391157485657),(1923,842260551895662704),(1925,1558296054108479519),(1926,1950127362490720304),(1931,3579082725450802749471),(1932,11807033199947460124720),(1935,1022419930287661190),(1937,128104514527398),(1938,11806790008317569146936),(1939,869296993200455704),(1947,11807051219843796566064),(1948,1035927981665894568),(1950,1288131758478581782),(1951,11806956645352944967740),(1952,1012665177679264893948108488729),(1953,9445854480806043885734),(1958,86871620378763),(1959,102816283877515),(1968,37783396492984789082775574),(1970,1135030262003638302),(1971,127008761233591),(1973,34759827313132582266462234),(1974,1558308698827866138),(1977,11409809457),(1978,837732760126152755),(1980,7084369463005371957271),(1981,77380440032882043422941354),(1983,1121502972125511849),(1984,1441258545936343096),(1987,6604326222345617530906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574920 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24340fac51903e9 0x3c5c255888e878f 0xf1c76c85190baa 0x11e421a869308f6) (w 0xe8c4bb80330076 0xe4249819d00c2 0x54c0e084a50076 0x2c06a8123023a)) (q (w 0x306426e89fa8747 0x6cc54480f7022a 0x293c25e829b0292 0x2c423941498cfe) (w 0xa5c14181490b6e 0x25dc0a281c106aa 0x293c2d785950956 0x384388860906aa))) (q (q (w 0x54c0e083a30cfe 0x353425184a507ee 0xe401d80330ab2 0x3540918029023a) (w 0x219a005c1450016 0x1a143c440338662 0x48e2a18af681c3 0x3545b541498016)) (q (w 0x52400585430d26 0x128c1fb87768293 0xf9452a86891a22 0x464008854301aa) (w 0x2c091800b0292 0x48e0b2800a8233 0xec252819d12ed 0x48c06a811f0072)))) (q (q (q (w 0x265426640398232 0xa408f8d850d26 0x150c06a849301e2 0x46609181190016) (w 0x5260a284b912e1 0x1d0426681f51d25 0x46451b89470eb6 0x11dc0a484a508f6)) (q (w 0x47c6a680990076 0x124c07880390052 0x48c005854301aa 0xf9421d80888073) (w 0x2c01c811101aa 0x92c0ed4039828a 0xfdc530887b0113 0xf9401d84a50946))) (q (q (w 0x11e204cc03901aa 0x150c01c80990322 0x514200400b8016 0x2660a2852e8073) (w 0x1802088c14509e9 0x51400a4119828a 0x47e0a28456802b 0x482091c1451865)) (q (w 0x5142284121828a 0x54e0a28d2c8293 0x36fa0c8c1451c15 0x51470a41f5828a) (w 0xe8e0a28de886ab 0x13c21e3c1451c59 0x5142fd43cd828a 0xfe60a28ada87cb))))) (q (q (q (q (w 0x279a1ffc14510b1 0x5145d24401828a 0x11460a28e5c880b 0x90222bc14511cd) (w 0x5140fc4241828a 0x12260a2891083f3 0x1c6a251c145126d 0x51471444a5828a)) (q (w 0x13d60a2898e89e3 0x3f227ec1451be5 0x51442e40fd828a 0x15a60a28cd28a5f) (w 0x2802279c14509e5 0x51454e4573828a 0x9ce0a282728aeb 0xe1a2bbc1450de1))) (q (q (w 0x5145724387828a 0x149e07f8526828b 0xc6a2bcc1091791 0x366c09745918926) (w 0x2d4a2ccc445025a 0x20843ca8c2505fa 0x17ee187862f104a 0x18064108b150781)) (q (w 0x1f5c413817112f9 0x35ec2c68b468c23 0x261c5f8836b0ace 0xfc4b988071b3e) (w 0x318c7188e011a72 0x1a2c40f8825068e 0x6e45518d368cf7 0xa5e7188e01052e)))) (q (q (q (w 0x201c37283631e3d 0x71c01f883112a6 0x207c33d82971c62 0x144c6208f64852f) (w 0xcbc1aa82148cf7 0x42431b468783e6 0xf7c59d468b915e 0xf7c569469387ba)) (q (w 0xf6c10846f187ba 0xa7c411421187ba 0xf741ed82110a22 0xf741ec88d0853f) (w 0x1c6e61188068e23 0x1dde45f85d51175 0x354445b84fd1b79 0x2acc12481051026))) (q (q (w 0x3254526477b8a56 0x17940678a4b0016 0x296434547ad8a56 0x2934069829f853e) (w 0x1c4c4f587ad1046 0x1ddc29585e5019e 0x2c14f47c987ae 0xf5c3d688230f92)) (q (w 0x1794067871313d6 0x1e2c37887770a56 0x22bc423868a853f 0x4f41ed815b1046) (w 0x1dec2fb829b19fa 0xf7c3c582ef0eee 0x1bc614f888307ba 0x1b344d087611c11)))))) (q (q (q (q (q (w 0x152465280cf0876 0xdac3788713012a 0x1dec6e585f70536 0x1e2c14f88830492) (w 0x1ddc17783dd07be 0x292c09e8510853f 0x18dc41180f10d9b 0x1d1c1ee83db0d16)) (q (w 0x201214fc29f0ea6 0x14444118143034a 0x8461ee83db0422 0x1be2345c5d5117d) (w 0x27a430946f19c72 0x3c7c1db47618eaa 0x171629585c48f93 0x21ac1eb85d51176))) (q (q (w 0x201631788bf053e 0xe9c244846b1a9d 0x226c1068f671086 0x175445d880d8a56) (w 0x231c45f829f10d6 0x1e6c45f4805900a 0x137c26587410eb6 0x6840cf87c10fc6)) (q (w 0x22cc45783dd07b2 0x363c67087fc8f83 0x8345338dc70226 0xf5c2a1809d1436) (w 0xa7c43580110f82 0x32aa089c68b1176 0x137c46387e30676 0x18dc265871101e2)))) (q (q (q (w 0x21ac1ee83d9115e 0x59436643d7853e 0xa6c2fb878b0ea6 0xf741ef83db0226) (w 0x44e402829f10d6 0x3b421ecc3791dbd 0x1d1c1eb43db9822 0xf7c14d85f70f16)) (q (w 0x1ddc459880507ba 0xf0c424818887bb 0xf5a1efc71f0db2 0x3c418783df0e92) (w 0x208c1ee8a1b1c56 0x22cc00888990226 0x1ddc14f886b041a 0x44a1ebca550227))) (q (q (w 0x1a4c3c587530422 0x1c4c42d8883100a 0x1e0431b896d01e2 0x17543a388bb041a) (w 0x231c46586930f16 0xf5c3448685117e 0x44c402829f10d6 0x23ac01f889e8227)) (q (w 0x1a1c10384008423 0x16ec13c8476840f 0xfd41fb861d0cd2 0x19fc34485af085a) (w 0x14ac0ce86030456 0x28ca14fc53f0d02 0x14ac14f887b08d6 0x10e401c43d79982))))) (q (q (q (q (w 0x186414f83e10812 0x10040a2850087bb 0x157407082b9047e 0x14fc235840d08c2) (w 0xf7431584bd0c2e 0xf84295861900de 0x1912037c3d7053e 0x1bc2da8cc107f6)) (q (w 0x9e4297414587ae 0x16d414f83e10a7e 0xa7e0a283d700de 0xf760f785a90c59) (w 0x164c1ee84a31b79 0x9a40a2829f0c3a 0x14ac1eb8cc100de 0x16a419c899080df))) (q (q (w 0x5d60ba8768828b 0x2242134c935030d 0x13e45aa429f809a 0x1c54182830b0782) (w 0x61c134891d061e 0x268413d807b0506 0x83453a80690492 0xf76312803887af)) (q (w 0x934121835503b5 0xd562a588ea849b 0x84e4d08d330425 0x34cc6aa89f703f1) (w 0x8fc0a943f58492 0x226c295802b079e 0x10260f68a6282a7 0x10c2216cb310309)))) (q (q (q (w 0x13d4207812308aa 0x10c627f84f7011e 0x7bc33f81b5157d 0x32d4486445583da) (w 0x29b44bb89fb0f52 0x25d2230c0f71512 0x25dc51d80430212 0x1184073817d027a)) (q (w 0x116c08f84550766 0x10c421c840f08f6 0x13fc30281d90246 0x80c010890309a6) (w 0x195422f82290402 0x9fc699824b0cb6 0x7bc33f8ae11b2e 0x226c2a1834903da))) (q (q (w 0x2bc3e48a3c81cf 0x7b40f783fd1aca 0x47e4ed8eda815f 0x5f60308979132e) (w 0x25da0ecc96b1475 0x2be44d80af02fa 0x134c302866706a9 0x35c42e18a230eb6)) (q (w 0x2924368891d0b62 0xed45448cf91486 0x3b8c01481b506e6 0x7bc057801107aa) (w 0x1ec44d834903da 0x39c23680950136 0x265a057c67f0a86 0x19d41b98ee31482))))))) (q (q (q (q (q (q (w 0x290c49282370b66 0x160c46284f704f6 0x39c03d80af139e 0x226c2a183490cfe) (w 0x265c6748eda815f 0xdaa073c97712f2 0x2542b28a3d0f92 0x34cc12488070136)) (q (w 0x195426980e707fa 0xa4c11889090cb6 0x19fc44d80af0506 0x14fc1a481ed03de) (w 0x3c41858170815f 0x19cc2d9827a82fb 0x4144628351097e 0x4433f85830b56))) (q (q (w 0x5342164203868a 0x9ec11b89970693 0x8dc0c98ae086a3 0x36842e989970692) (w 0x3b8c0b883510b62 0x7bc33f83b50346 0xdcc149834503da 0x14fc101889b1c02)) (q (w 0x2b5a0c9c011015e 0x64c6998395032a 0x64e29f80af1c02 0x35220cac62b1249) (w 0x273c0ca8b130b66 0x231413d42038cfe 0x65458985b30406 0x14fc6d085731212)))) (q (q (q (w 0x273c2c18943015e 0x5ec33942038cfe 0x35246b385b30cea 0x80c281842f08be) (w 0x19fc4e78583032a 0x14fc05781ed03de 0x26ac030417b8326 0xa44cb80430a86)) (q (w 0x15cc6b38203923a 0x14fc6d0864f1286 0x385c4864351815e 0x4bc096841d05b6) (w 0xefc1e185170a2a 0x22b42a5854f01fe 0x218c47e88eb0fee 0x359c44443558226))) (q (q (w 0xd5452d889f1872 0x5ec014853f015e 0x21fa1aac30f0326 0xd5443883b394b6) (w 0xd4438a86bf0eb6 0xd4629f84d302f6 0x15cc10183591a65 0x197c28185c307de)) (q (w 0xd566d086050b36 0x8c41158a430405 0x288c1aa86550b52 0x146452d875b0eba) (w 0x14fc1a884d30cfe 0x109c3dc4203815e 0x16a432a859b0a06 0x19fc101897706ab))))) (q (q (q (q (w 0x80e057853f06a2 0x14fc1a8867f06a9 0x5ec1018edb015e 0xafc08d8e3c8407) (w 0x80c17280af0672 0xd44100830486a3 0x80e2a182030672 0x196c1188a651efd)) (q (w 0x19fc1018339189a 0x175444d890686a3 0x2b043ef4355921a 0x1d9c38f8ce90786) (w 0x226c452435994b6 0x288c32f85dd06b2 0x146452d875d0baa 0x175444d88e286b3))) (q (q (w 0xd661aa8359076b 0xfbe1bd813513c9 0x146475b84df0fc2 0xd541ac83b50052) (w 0x229c4a0889086b3 0xd541ac8a7311ca 0xd5633f8b190c0a 0x1fc42ea8ab30fdd)) (q (w 0x16c4791865a86b3 0x7b433f8d670492 0x5ec101835106aa 0x2be057853f0326) (w 0x12ca0bdc2d71289 0x1c7448688e51dde 0x25e418c8d5f02f6 0x14545bf417b8052)))) (q (q (q (w 0x1c3a0c9c1130a2e 0x11b469942038a56 0x25346b2860b0912 0xd5655384a686a3) (w 0x106426a860f088d 0x288c3ad854d14b6 0x44c28c86d1123a 0xf361e6890c876b)) (q (w 0x121433a83af1add 0x10bc0a485d0875f 0x117c41989bf09e6 0x5263418583137a) (w 0xe1e1c3848d1185 0x54c11f826d0891 0xe7424441538cfe 0x1eba207c8d90732))) (q (q (w 0x2112213c6050016 0x1fcc6a08373027a 0x1754759442f857a 0x111e2fe88d48863) (w 0x852218c5450862 0x8ae19c8c4b0456 0xfd2224ce4505b1 0x32145be807b027a)) (q (w 0xe7412182c688ab 0x20c45d786ce8487 0x11342b7445b921a 0x215c22d81730846) (w 0x1b4451186c9175e 0x20444868b350436 0x61c48e87151e6e 0x116c12e83b91062)))))) (q (q (q (q (q (w 0x61c48e87151e6e 0x1b7a12ec8310772 0x110c02e82630d36 0x5cc33280c30046) (w 0x288c0c28beb0a1e 0x1c5c48e89e90d92 0x30e08985250e2a 0x1ec0618d151e6d)) (q (w 0x24345d7852504ba 0x204441883b910ae 0x9760868a4a8187 0x2042131c9590e75) (w 0x256c31e4423836a 0x2cf44f783d88887 0x286c11c807087b3 0x9d633f827488b7))) (q (q (w 0x2392230ca810f39 0x277c4c144858356 0x263477f84a78a96 0x4452888a71122) (w 0x43411c84851216 0x2478380d7027a 0x121206bc25d02a2 0x43612e8151131a)) (q (w 0x2c3a242c49914b9 0x8dc7b944b38932 0x10d463a86ad097f 0x4a42a6847b15ea) (w 0x2734486809d0f4a 0x29445fa890b0966 0x4f44788857114e 0x20440048f071122)))) (q (q (q (w 0x23940a888d710f2 0x97406b810d0356 0x27ac3d640d78352 0x1c5a094c017021b) (w 0x50c3ce890d086e 0xa7c15f868514a2 0x229c4088681009a 0x29440a18aba84bb)) (q (w 0x2cdc10982371122 0x229c485832704ba 0x6940d88b8d1022 0x150c06b87f10012) (w 0x2af2259c129013a 0x22444538a51062e 0x288421a84248997 0x24a42a5875b13d2))) (q (q (w 0x22440a184cb16d2 0x21e459b8213046e 0x239404e85430fe2 0x36427444cb9022) (w 0xafc63d80710c92 0x150c00486810c2a 0x23944c684ca89e7 0x10942db82548997)) (q (w 0x54452580d501a6 0x23942798b370996 0x4a42a1809d0966 0xf0a094c0d70012) (w 0xc5c38f86c5150a 0x32dc4be88a70e92 0x31ec07888790346 0x54406b87f11496))))) (q (q (q (q (w 0x4a446b8eb30f9a 0x91212ac1a101ae 0x1a24342890b0e66 0x9540d288e4848b) (w 0x3c40ad808c84ab 0x26342a187451602 0x35c0d788e514e6 0x95409488d70932)) (q (w 0x60c00881ce811b 0x60e06b88d714e6 0x229a259c31708c1 0x6c643c84b30362) (w 0x21e424c82450d01 0x9540c1854118f6 0x1fc409488d7011a 0x3fc0d8424581ae))) (q (q (w 0x12fc1af41b185de 0x12ce38f86a70782 0x179c25fcb931219 0x229c52884b30eaa) (w 0x22440d888790022 0x1504122813d1e0e 0x954408808d0306 0x35c3f8800911ae)) (q (w 0x247c642408d8252 0x3ec46b40d78aaa 0x1fc404688310253 0x22443988b048307) (w 0xdec09484328363 0x4a625f808d1062 0xd3c02688910e62 0x234418830f177e)))) (q (q (q (w 0x6f445381b70fe2 0x242c1938128848b 0x20c439888910fe2 0xdec1e64129811a) (w 0x2e34094425586e6 0xbac0de88a7036e 0x240ab8a3c8253 0x15d21a7c00f002e)) (q (w 0x19dc302863d09a6 0x1a140b789391216 0x1b4c1b982550a6e 0x6c4294873d121a) (w 0xc5c1a788910e62 0x229c122812910f2 0x5c0db81bd0fe2 0x2242094c08d1062))) (q (q (w 0x241b9837b11b2 0x5be00888a7002e 0x2a1a094c53f0251 0x1cc44c186d7036e) (w 0x22441bd808d1062 0x6c646b8011114e 0xc7c38a85eb03a5 0x1fc448e80630646)) (q (w 0x6141a484330662 0x12640d880f1021e 0xdec09488f111ae 0x224404688310e62) (w 0x6c60268011114e 0x5c00481571685 0x13644e44245801e 0xcc45058441099a)))))))) (q (q (q (q (q (q (q (w 0x2a1c07d86d30e9e 0x224441888f10932 0x23446b81130fe2 0x91409481690a8a) (w 0x6c60db81b1121a 0x2f3212ac78519c5 0x20c218fc8910e62 0x37321a7c08d08aa)) (q (w 0x5c1a783cd923a 0x6f44538317063e 0x4a40d888791ca2 0x6dc3f8808d1062) (w 0x16142eb412991ae 0xfc6af88a68363 0x31b42f888910c6a 0x11e403d81b105da))) (q (q (w 0x105429f872b0f22 0x147c29184350806 0x3db465b84d1121a 0x23c424c85e714be) (w 0x1b443c28a571022 0x247438a86d31416 0x20c40948bbd030a 0x6c646b8113011a)) (q (w 0x20c40d8810911ad 0x2a4c48541b1811a 0x3ec30287330fe2 0x235c24c8bc113e2) (w 0x2ef4408890d0a4a 0x21e400888a71062 0x330404681290362 0xbb608484328363)))) (q (q (q (w 0xd3e05585890a4d 0x49419381830865 0x242c0468831177a 0x4a43428baf0d12) (w 0x49652a868d114e 0x229c43c8ab705d9 0x224c187825c8307 0x4943f888d70306)) (q (w 0x1a2434288a7175e 0x6c452a867f0d1a 0x2344188129177a 0x1454169859c824b) (w 0x1cec31e86410a2e 0xa7c46b8eef06ba 0x259448588571202 0x277c38c89390e2a))) (q (q (w 0xc1c18783bf0e3a 0x44c4728011114e 0xc1c056824f1436 0x4a60878125057e) (w 0x231437b858d08bd 0x43c15f823884bb 0x24340b78bae8473 0x102a0b7c011114e)) (q (w 0xc3c33c83af0a26 0x235c22d867f0b9e 0x43c09288e5057e 0xdcc004816f1216) (w 0x2b419b82390252 0x13452840ad9126 0x4411c8129015a 0x235c5398e86809b))))) (q (q (q (q (w 0x20c440887f111ca 0x2b60268125011a 0x2cfc32084170325 0x23c448583271606) (w 0x296c2a586d31272 0x235c591891d0eb6 0x38ec12e83088253 0xc6c4de86f701aa)) (q (w 0x914448895f0252 0x152c52d8513121a 0x2c8c48e87150eb6 0x1fc405688d714e6) (w 0x4415f88a7009a 0x494472808d1062 0x348414d8590809b 0xdcc269889106ba))) (q (q (w 0x160c0408a3717a2 0x263428c890d0d06 0x282c36887070a26 0x1d3c34c40818da6) (w 0xc6c16882170926 0x93c14d83bf0786 0x35bc73086a5114e 0x20cc501830f068e)) (q (w 0x23c442b8683139e 0x1c5436986a10212 0xed2056cb7d123a 0x1dd43c885c903c6) (w 0x2d0421f84af0e56 0x136c26a80ad121a 0x152c4ee84d314e6 0x295c511875b0102)))) (q (q (q (w 0x23c45be86d1123a 0x18bc46b810911ca 0x49405a80ad8226 0x234418804d10f2) (w 0x296c169819281ab 0x24e43ad863d0a96 0x1a94369891d0826 0x4245be8b5d12ea)) (q (w 0x3bbc40d84228253 0x21e409288e501aa 0x23441888d7009a 0x23c455b812882df) (w 0x4a20f1c90b10f2 0x78c0b787f1063a 0x235c06a890b1dde 0x2394046883111e2))) (q (q (w 0x3560268879024a 0x296c169841b0325 0x1d6c31e86410a96 0x2d5c369891d1272) (w 0x1a720b7c18512ea 0x44c39342178226 0x97608983ec848b 0x28b2168c1130e55)) (q (w 0x44c39642ed8226 0xd1e08986908613 0x12ba1d7c1130d29 0x44c64643b58226) (w 0x102e089893287db 0x274a1f4c11307d1 0x44c5ee44178226 0x14e08980528847)))))) (q (q (q (q (q (w 0x312022c1130089 0x44c25a40c58226 0x2e608980b888b7 0x1222fc11310dd) (w 0x44c25840058226 0x12c60898d5c895f 0x1662112c1130449 0x5d448741138226)) (q (w 0x20c45de80c282eb 0x12ce04a87648187 0x29225ac3570041 0x12401044bf8022) (w 0x132e0bf8cc28093 0x28ba279c4fd0f7d 0x14fc2ba44f58cfe 0x13e6177870489ef))) (q (q (w 0xfd2121c1f30485 0x63c467451f9722 0x14a63418e80831f 0x15060848a0d16f9) (w 0x21e44388b790f75 0xa941a382ec8abb 0x1562152c2f51552 0x187c2ff832f170a)) (q (w 0x14fc3638cb68ab3 0x257461686d31416 0xc1c2b380f101a2 0xac424581f51c56) (w 0x23742028009001e 0x2545338566801f 0xcd20fac24b019e 0xdcc09e8adf00f6)))) (q (q (q (w 0xdac67e81750de2 0xaf4008817f0492 0x27d219ac30f112e 0x17e4133815b0416) (w 0xcd441b8f4f14d2 0xcd644b82bd0df2 0xaf43ac8333060d 0x3ec3c188168667)) (q (w 0xce43fb8e93081e 0xd5c46683350676 0x295447585ed11ba 0x2a2c1db406780ce) (w 0x383c758840f12f6 0xccc10082490016 0x19c3b58759060e 0x19e15e8011119a))) (q (q (w 0x19c41b854305d5 0x50424c8bc080cf 0x2f8a19ac8171512 0x9d41ee456f8632) (w 0x19fc09183410cae 0x86c1288c8684eb 0xc3415981f88437 0x9466a789c5144a)) (q (w 0x9fc185822d03f1 0x26c4d0825087bb 0x26c31c42518416 0x1fc201dc2510076) (w 0xd1c41880f5033e 0x29441ba869700a6 0xee442b88f11122 0x27e04f83c081eb))))) (q (q (q (q (w 0x94618b80f9063d 0xa8c18fc6a50041 0x74a2b9c7311122 0x1b5c050457580b6) (w 0x1cc44488ae30e16 0x164603e80528143 0x614029807d1901 0x1f32029c857030e)) (q (w 0x402d8055008e 0x1aac3f881d30366 0xd8442b88f10db6 0x1b4436a87070d66) (w 0xc541dd869700a6 0x1cc4151885711e2 0xddc1ba82510fe2 0x224405083b914a2))) (q (q (w 0xe0412b86648003 0x7428b845a808f 0x4b42a5854f083a 0x1c0436189df025e) (w 0x331c17a8b5700b2 0x52c089405381f2 0x26ec2a5854f003a 0x1b5c4ef812f030a)) (q (w 0x2d2200ec0f90d86 0xab40a585170bde 0x1ae4379834704ba 0x2ec25b80e50d6e) (w 0x4bc0968421003e 0xa94062405585a6 0x52c01285170836 0x6144dd854b0a9e)))) (q (q (q (w 0x1afc362891d0ece 0x190417b82d300aa 0x743cf87010e1a 0x15627780f900a6) (w 0x1afc48e892b053d 0x20c40a6829e80b3 0x145c28a896e8177 0xf0c2a58259043a)) (q (w 0x247416d87150eb6 0x25d40c28433083a 0x164097812d0176 0x4445384ef1062) (w 0x2ee14d884480b3 0x76a062c90303b5 0xf842cb40f98432 0x42431882f88227))) (q (q (w 0x7ec07c85430e6a 0x76c0ef82370226 0x20fc41d80c50546 0x31413c8a74818b) (w 0x31601082ef03b6 0x3e61af89ed14bd 0x77c0628f6710d9 0x2f02062c1db07c2)) (q (w 0x3c417c41138a26 0x1d2c12480c483a7 0x76e7ba8878818b 0x87628986791ec9) (w 0x946132826b06dd 0xd8209fc13f1955 0x155212cc9b31596 0xd82152cae31382))))))) (q (q (q (q (q (q (w 0x1c0438589b31c9e 0x8dc22c8cf4855b 0xc3c0fd82f285a7 0xdcc11b83d504f6) (w 0x1c043858ae306c2 0xe7c57d42db8546 0x26fc4fc867513a2 0x8346bb80110cfe)) (q (w 0x1602e800485e7 0x51463883390411 0x8ac3b9405d8cfe 0x53444041458cfe) (w 0xba417084e88413 0x205c045881085d3 0xe0604787388117 0xeee0ef81dd0e1d))) (q (q (w 0x9fc140822d09e1 0xeee0f583ba87ab 0x27f436885db17e5 0x2e0a1f0c1091356) (w 0x11ec2a384770806 0x8942c081fe8837 0x190420e801f0446 0x1e5c09785270e76)) (q (w 0x1d0436287030eb6 0x3fc0558b390e92 0x1c0c17a401f863a 0x5ac0b68ae28157) (w 0x1bf43618707025a 0xbe20b5ce370e02 0x3ec19a416d8546 0x7fe41b87f711ba)))) (q (q (q (w 0x88e078813f02e1 0x22c41978d750cad 0xcd633f80290042 0x1fa424183810f65) (w 0x10d42af83a68843 0x1f9c24c850b0be2 0x15343ad878713d2 0x188c28984598fd2)) (q (w 0x36142c1842103da 0x31243ea445b8c0a 0x1fa433f84590a36 0x160c21081ed0c46) (w 0x3a4c22d86051b0a 0x1f5a22dca730fd2 0x1e3436c89ab0a86 0x1b9225bc7e719c6))) (q (q (w 0x5c45e084ef827a 0x12dc75b85430fae 0x1f743f487e70932 0x2f040a08eb88a4f) (w 0x149c3eb81710742 0x1fa425b8eb70a86 0x134c6c281450fba 0x184225bc7e70932)) (q (w 0x1e3436c89ab0a86 0x924163452799c6 0x1f542938eb70742 0x1fa425b851b0a8e) (w 0x36140a287dd0fce 0x188c22d87ed09a6 0x3a4c6c286050b06 0x1b841e141458fd2))))) (q (q (q (q (w 0x27a438f875b14e6 0x1fa43eb8f0b0eaa 0x19fc0a28657061e 0x116e3f084d31b0a) (w 0x53400881711781 0x1fb225bc7d708b6 0x169c6a3834b05e6 0xfc2ea84470492)) (q (w 0x150c25b8eb714e6 0x194c3f48e930fca 0x36140a28b190cae 0x1f9c24c84d30cfe) (w 0x131462d87ec85e7 0xbca293c67f1632 0x3a4c0a285270a26 0xbce2698d850fd2))) (q (q (w 0xb8c54d83bd0f9d 0x35dc33a43bd930a 0x10cc18d837305f6 0x116c0a684930992) (w 0x144c18787e70fae 0x38ec58c83bd0fbe 0x3a4c29382f3130a 0x19fc0a286570fd2)) (q (w 0x443f084d31b0a 0xa6c18d42fb8a86 0x12dc0a6849316ae 0x144c18787d702e2) (w 0x2c6429383bd0fbe 0x514179867f0cae 0x134c6c287e91d26 0x5162a182fb0fba)))) (q (q (q (w 0x1d3c3a980f11305 0xbce0a68f0b06f6 0x1eca17dc4f51d91 0xa0c051847b00ee) (w 0x1c7c3ad83c3128e 0x143403d875513d2 0x1fb46a0813d0f56 0x2c64027830f065e)) (q (w 0x1fa433f86530cae 0xbec00887e10fae 0x3502027c7e505ca 0x1de3f6824110a2) (w 0x312c19c8b990429 0x14cc1fb807700ba 0x18144f887d51aea 0xbcc75b82fb009e))) (q (q (w 0x19fc00882e50fc2 0x19743f28d8509a6 0x12640a287e90a32 0x13e2a187d70fce) (w 0x2a6c3f686630695 0x134c33f86571632 0x29ca03bc7e51b0a 0x181422c87ed0842)) (q (w 0x3adc09e8077178e 0x2f040a087d50e9e 0x1fa428c87e70932 0x1f5c0278171028a) (w 0x37940e640778a86 0x14640b8874f1d6e 0x1f5c3f38499028a 0x1dc02787e90a86)))))) (q (q (q (q (q (w 0x28c1ca8e008147 0x3adc0a087d500ee 0x14646c2874f1782 0x1f9c24c81450fd2) (w 0x150c02781710fae 0x19fc54d8c36809f 0x28e0a9848880ef 0x134c33f861f0862)) (q (w 0x361402780af0fd2 0x11c2ed8422839b 0x10fc3838a23076a 0x26ac59589fd0da2) (w 0x1fac3eb8171029a 0x14643f384db09aa 0x361c0e685430fba 0x11e02781450fd2))) (q (q (w 0x1fa402383591d6d 0x11e02781450cba 0x84590804914fd 0x20cc2c183bc809f) (w 0x187c42589bd028b 0x19fc01480210456 0xefc0938184839b 0xe2c21b87170da2)) (q (w 0x209c172840f1d72 0x4f4008889d1162 0x8ac30f884b1a82 0x8401482bd0cfe) (w 0x134c6c281cd1d26 0x2cd2093c04709be 0x3ae4187842f0e2e 0x49c0cc8155060e)))) (q (q (q (w 0x3504008889d0a32 0x19fc115861f1096 0x3a4c0108029057a 0x361402384df039a) (w 0x51451b412789a6 0xa4172804e828b 0x11b42b383a6809f 0x5846f38adf10b6)) (q (w 0xa411d854906d6 0x844258d410a86 0x13c17d8d410092 0xcd4115884b05ca) (w 0x137c01480211162 0x11c6c284d30cfe 0x7362ea8a728333 0x19fc7a1820d088e))) (q (q (w 0x14b2120cd8509a6 0x1d5c1918c390f3a 0xc24122895f0d3e 0x1d3c48e84410e2a) (w 0x91607d83311256 0xddc38a85eb0691 0x227c4958245123a 0x20a407d88df109a)) (q (w 0xc3c3c28b06848b 0x19fc49585390da2 0xa8c414814d119e 0x134c122801110e2) (w 0x126426c84e31b0a 0x11c2a1882901f6 0x32aa179c199119e 0x17542238a351de6))))) (q (q (q (q (w 0x8ac45a8a9f11ca 0xc6e33f84d31b0a 0x4f46678a891781 0x394c18d82fb1a82) (w 0x19fc115824105ca 0x126445a8d8509a6 0x11c2a1882901f6 0x6641798889119e)) (q (w 0x90649785e88457 0xbb439281cd080d 0x2f042a0801b0a42 0x202c03b813d199e) (w 0x134c12088eb1242 0x136427188df1b0a 0x150c41480fb0932 0xbcc44488cf008e))) (q (q (w 0x1de0cc822b10e2 0xdcc1ce839314f5 0x150c414823b058e 0x9061e68454839b) (w 0x20a418b88cf116a 0x8ac43880470a86 0xc6e0cc82f31112 0xfc3d18567100d)) (q (w 0x734729831b113e 0xbcc4448d8500ee 0x346203bc22b0332 0x1174122865705c2) (w 0x666467867f08fe 0x20cc47a830f136d 0x30e45dc83688457 0x257c24d822b11d6)))) (q (q (q (w 0xbbc008889f048a 0x664244824f11be 0x1c543688707015e 0x233c07d892b123a) (w 0x23aa122c8291112 0x1c540a6822b165a 0x233c07d892b123a 0x54c204422b9112)) (q (w 0x914438822b051e 0x22240cc84891052 0x49c46784e309b2 0x2bc26980470a86) (w 0x195a023c0771b0a 0x11c33f845d125e 0x11e03b84d31b0a 0x36142ea8153088d))) (q (q (w 0x11c2448a7300ee 0x11e6c28077015e 0x19fc54d8c730cad 0x15042c2825280ef) (w 0x9246cf8f7a824f 0x14fc02341998cfe 0x8ae168876c808f 0x2274193893b11ad)) (q (w 0x91646d88cf0022 0x2f4414d86050bc1 0x144c58e881513ae 0x1d144aa892d027a) (w 0x3ec36c8b230f0a 0x286441a87490e86 0x91433f88e90a86 0x126458842e1808e))))))))) (q (q (q (q (q (q (q (q (w 0x1b1405c42f38cfe 0xbca18dc71f0db2 0xcd60348323864e 0x4419a832312f1) (w 0xc9c7b0890c8647 0xcd602383271276 0x440238323014a 0x20841388830814b)) (q (w 0xb8405280fb0022 0x2962a18047048a 0x13340a5831b0e91 0x126407d82a9064e) (w 0x237c2a18829113e 0x4417080a5109a 0x14a052c047048a 0x275c01f829b04c2))) (q (q (w 0x2df4495813d112a 0x1d1436c8815163a 0x20d407f87491036 0x217c43e85431432) (w 0x294014804711f2 0xcd4179802880a7 0x5c40148047136a 0x14645558866848b)) (q (w 0x20741548745029a 0x5c4014831d04c2 0xcc41e805484e3 0x7dc284814d0ada) (w 0x12643a289550552 0x7de56a8cb68067 0xce019881d103e 0x21a4450895500a9)))) (q (q (q (w 0x152170c8211082 0x3d8443f886311fa 0x2ab4659431b92aa 0xb8401f831b103a) (w 0x914138803306ae 0x294014804702e2 0x842019c54300a6 0x1c5435f86d90172)) (q (w 0x52c64187491112 0xc740c78ae9029a 0x12641548cb302e2 0x150c41488e910e2) (w 0x11c019884d11be 0x2bba019c0a50052 0x377c7b087490422 0x2961d088d880a7))) (q (q (w 0x4b20afc15f14b5 0xd7407283771e82 0x97418482ab0d72 0x125424d84450de6) (w 0x13344af854b044a 0x282c38a875b0826 0x2cfc4ba87070d82 0x53436886d3123a)) (q (w 0x23e41778895125a 0x1e0c00888ab10be 0x1ea2072c83501f6 0x168c1338373084e) (w 0x29478f88d91226 0x20540728a3f0bda 0x236c41a80fb0f06 0x162072c5431192))))) (q (q (q (q (w 0x24ec010883101f6 0xcc07284bf064e 0x124c3d74059808e 0x5044a48b490c0a) (w 0x1464095418f8a36 0x29446c88dd06e6 0x209c193818f1012 0x28fc1f38011113a)) (q (w 0x63e19383668257 0x4ae2f6812b00c2 0x4ac07b824902e9 0xcc072801100b2) (w 0x180a02cc543008e 0x1b4c201893915ce 0x3ec0a6892b141e 0x233c095ce7301cb))) (q (q (w 0x4444f88e9064e 0x24ac3918a0e82eb 0x150c41480fb029a 0x5d4122c8cf11c6) (w 0xc9c01980471112 0x164008889f11d2 0x5d40c78e7282eb 0x227c47488cf0066)) (q (w 0x313a02cc01100b2 0x67448241758a56 0x281c20181fb0b12 0x3fc09c814d16ba) (w 0xcc023887d112a 0x63e02c89b50052 0x207c02ac16900a9 0x219c41e888b1586)))) (q (q (q (w 0x20c439881e282d3 0xcc1dc8029033b 0x26d4023818f1276 0x8ca0c7c54300b2) (w 0x247440a875b0372 0x3fc09c892b0f06 0xa443e88ab112a 0x177c2bf85a48273)) (q (w 0x145c16884170ee2 0x13342a58a5b092a 0x24e4505875b0826 0x1b4c48e8b3f12ea) (w 0x219c40e892b029a 0x8ce18e832910e6 0x1b4c59f83d310ed 0x2074495814d01ca))) (q (q (w 0x3052138c23310ce 0x534369816f1272 0x162455a42ab9256 0x3654417801f0afe) (w 0x8cc0b482ab1056 0x5c400fc02904e2 0x10740c94169808e 0x296c60a8b0305be)) (q (w 0x1e5c096812f0a96 0x1d243a086c50eb6 0x32607f80c91672 0x11c09c854302d1) (w 0x4b60c780590066 0x20d400e871d1f01 0x232447c885f10fa 0x24ec43c401d936a)))))) (q (q (q (q (q (w 0x247422a8060825f 0xa41fe8f810e2a 0xcc023801d025e 0x7602c89b5025a) (w 0x72097c52b06a1 0x78c030401d8a86 0x80c754853a8273 0x5d44a6840d08d2)) (q (w 0x2aac43441698a56 0x1d9c36c8454831f 0x150c489883514b6 0xa443e88ab007e) (w 0x2c8c1ca84ee8327 0x1d9c3c186d90ffe 0x150c52d8171103a 0xa40238869031e))) (q (q (w 0x63e00e812d00b2 0x228407b80551041 0x71a02ac31d1082 0x26c0478a3d1e3e) (w 0xd4402a803f0aee 0x150c1ab83fd19b6 0xc74064840302ea 0x11c0c9818f01fe)) (q (w 0x4b402c80290066 0x4ac122401d803a 0x21c418e80291112 0xa4120882880ab) (w 0x25da095c871116a 0x4ac44f803f02d2 0x23a443888b50a86 0xc7407f8055008e)))) (q (q (q (w 0x11c00e88e910e2 0x14fc02c80290066 0xe842f683da803b 0x614495813d0fbe) (w 0x32dc4da87490db2 0x1f9c3fa87e505e6 0x7402387830faa 0x105c2ef87f08067)) (q (w 0x13342a584950a2e 0x24e4505875b0826 0x1b4c48e8a0f12ea 0x15632e892b029a) (w 0x110a02cc5ed0149 0xa6c45482f50c0a 0x5bc09e89d706de 0xe8402c87dd04c2))) (q (q (w 0x1fac01980550fbe 0x1f843f387f50fca 0x7402387830faa 0xc3c19989b48067) (w 0xd1c6108f8106e6 0x52c0a380270fbe 0x6140c4892b099e 0x1c7c36c87411446)) (q (w 0x1d143b3875b0eba 0xcc3fb851914b6 0x1f943ec87eb008e 0x9e00e87e10fce) (w 0x144c62483130719 0x5342158b490faa 0x1264023867f0fbe 0x2e5a019c01d0fce))))) (q (q (q (q (w 0xaec1e38eb1049a 0xc1c01986290bda 0x1f9433f830f02fa 0x5c400e87d701e2) (w 0x16649d87f08067 0x1f843fa80470066 0xde42534033803a 0x80462f40a58a36)) (q (w 0x1f643f58697049e 0x14410587da8257 0xc1c15f812b068e 0xc3c192832102fa) (w 0x5c407887f50fb2 0x1f9c3eb81070206 0xcc02c8051803a 0x743f087f5008e))) (q (q (w 0xfa45f08cb88067 0x1d0428c84990c0e 0x16652d875b0f0e 0x99c51f85ed1e3d) (w 0x57c5b687df0faa 0xcc3fb805900a2 0x1fa401380f102e2 0x1fd43f387d9008e)) (q (w 0x14fc00e87d70fc2 0x282c2b784cc804f 0xce36989390d42 0x1b42013c543004d) (w 0x53402a872f0592 0x150c3eb81711356 0x1fd43f380470cfe 0x14fc3f480110fba)))) (q (q (q (w 0x74013803f0fbe 0x4f41fa87de80a3 0x6240c2892b00f6 0x5c452d87670db2) (w 0x14fc2a187e90fae 0x9c00880510fee 0x202200ec01d008e 0xc1c024830f16da)) (q (w 0xb9446782fb1a82 0xa400e80470a7e 0x9e46e88b10042 0x34c08d82651c45) (w 0x1266558ecf1c56 0x14a2028c67f0ab1 0x15600e8583073e 0x188c29483ad0391))) (q (q (w 0x4ae00e817f080a 0x13f400a811b0c65 0x5a63e28896825b 0x5be09f8dcf1c55) (w 0x7419782e502fe 0x1e24075800e82eb 0x5a40ba81f514ca 0x4b4197812b008e)) (q (w 0x3ec0bf801d05ca 0xce4189400f8042 0x377c74d88888257 0x8407d8047001e) (w 0x3e29f801d0256 0x354a096c17f0091 0x3a0bac12d0ace 0x19fc0ba88bd025a))))))) (q (q (q (q (q (q (w 0x3e00781f3003a 0x8341ef8749196d 0x4b6034830f008e 0x265a0bac02101f6) (w 0x11c007817508c6 0x13a2007c02101f6 0x165424982bf0c9a 0x2542378b5b03d2)) (q (w 0x83453a83d500f6 0xb940bf80470092 0x1442448021003a 0x3b6a0bac01d015e) (w 0x296c2a58513137a 0x24ac4ac801d008e 0x12244cb897701f6 0x5d400e80af00a2))) (q (q (w 0x3c29f802101f6 0x2c8c0a580b8801f 0x1c7c36c86c5062e 0x219c440883d1116) (w 0x3ec65b84630e92 0x84007802b0173 0x5d633f801d008e 0x10a0becaeb07bd)) (q (w 0x13a432b829b1796 0x282c266849305d2 0x1174023867f0d42 0x24ac4cb418f803a) (w 0x63c369802101f6 0x2e407d817512f2 0x5d60238021001e 0x740c7c0af0145)))) (q (q (q (w 0x102414180e68327 0x240c0c98149008e 0x2bc0ba834b0912 0x11c010800f0172) (w 0x5ba007c53f003a 0x7405cc2e5065e 0x5408d83e481cf 0xb94073805d0293)) (q (w 0xcac08d40e7803a 0x74027802682df 0x5fc0968048804f 0x39c0b7802701f6) (w 0x740bf82e500d2 0x46c068895c804f 0xcbc15783071e9a 0x13e2b3801d05ca))) (q (q (w 0x34610a82010809 0x13c06883390291 0x1d12027c01d05ca 0x5fc02740d19a12) (w 0x159c305404f804e 0x9e0078027009e 0x1c5473d8b171abd 0x1154369891d1416)) (q (w 0x7402381990086 0x9c72d8029001e 0x130c15a80dc809f 0x1ad406284a10a06) (w 0x37600e89f700ee 0x37bc1ff83a1100d 0x1ee42378ae081cf 0x39e12482c701ce))))) (q (q (q (q (w 0x9c007801d009e 0x34cc0fc40fb82fe 0x13c08dcd6508da 0x13e07d8567001e) (w 0x7fc03d80a90311 0xdcc1ce8adf1512 0x7411d82f1058e 0xd2c0f98e5b02fe)) (q (w 0x13c0f981ed039a 0x9e29f8027001e 0xb9450d816f0911 0x7405782bd00a2) (w 0x12e475d8654809f 0x2c8c09e80771536 0x124c26687490db2 0x11c33f845d0f9e))) (q (q (w 0x2a672d8029003a 0x28a07dc13513f5 0x2bc007804f0152 0x13e0bf801d004e) (w 0xdcc03380fb0185 0x23dc4bc89771512 0xf9c244840f0fe6 0x11c51f805105ca)) (q (w 0x662033c01d015e 0xadc3e78cfd0dd2 0xdac18b8f868153 0x9ac4bc8661027a) (w 0x8ec02a8f3904a2 0xa405484890696 0x2bc007817f00ce 0x14fc027801d004e)))) (q (q (q (w 0x19ec71b881e801f 0x2f543a287490e06 0x2e440e8171062e 0x9e41384991052) (w 0x2f41ea846d0541 0x17469c820d0092 0xbda024c543003a 0xf0c71b82f5071e)) (q (w 0x146438f8703077e 0x2f543a289550e92 0x12440e8171062e 0x14fc4148499004e) (w 0x209c41588191042 0x3c00e80470a86 0x1260d08a88804f 0x9c027c5431dc5))) (q (q (w 0x3c2a18061001e 0x9e232881c801f 0xeac19f86230a51 0x742318f3d0d62) (w 0x32dc3a486d9007e 0x1560088029008e 0x34e43088bb312d5 0x440b880551052)) (q (w 0x157c6184055803a 0x181431085f10a06 0x332c1a285a90caa 0x32dc3a1878500aa) (w 0x74023867f0932 0x15600881710052 0xcfc31183a50a51 0x28544484067803a)))))) (q (q (q (q (q (w 0x1b642318f3d1112 0x32dc3a0875b0e92 0x872054c0110052 0x2a441487450b9e) (w 0x11c33f80550752 0xfc00881710052 0x10c03b886680ab 0x2a60b4888880ef)) (q (w 0x169c2cb840d01b9 0xbe432a855f03f6 0xdb414d8247195e 0x19fc19f80770722) (w 0x1d24381811d003a 0xa40b88047196e 0x13cc22840778022 0x2c8c09e80a900ee))) (q (q (w 0x7402a87a308c6 0x11c65b87490db2 0x3c008802902e2 0x20a429e874480ef) (w 0x2a409e8d548173 0x118c591807700f6 0x1d2436c80b9197a 0x5c40148047196e)) (q (w 0x15600780550022 0x7403bc67f0055 0x72061c0550173 0x2bc061848902a6) (w 0x1562a1801d00aa 0x2242061c0d111c5 0x2394418890d01d6 0x5c406185d5100e)))) (q (q (q (w 0x159c0088029008e 0x154007854300ce 0x265c2318ee280cf 0x159c01480470236) (w 0x1022061c01102e2 0x4406180d1851e 0x15400780670a86 0x11fc602856280cf)) (q (w 0x3ce2061c01d015e 0x376008823f051e 0x7405780c30912 0x14fc0338055001e) (w 0x15600880d0801f 0x146c3fb83c90fa9 0x741f485130a32 0x3c3f3857b0fb2))) (q (q (w 0x118c3ef4067808e 0x1fb402e817101ce 0x146c3fb87d51892 0x19c1f485130a32) (w 0x1f6400e80470cfe 0x150c3eb87e70fd2 0x3c076857b001e 0x1fb202ec0b9008f)) (q (w 0x11c057805d02a6 0x3c076800f003a 0xcc22a400f8a7e 0xce0d987fe803b) (w 0x2b72023c91f1abd 0x15a202ec67f0b9a 0x19e007802104b6 0x3bc444a8a6b05b1))))) (q (q (q (q (w 0xf5c7648ba68173 0xa7c05c83630492 0x29d403481f51702 0x225a05cc00f041a) (w 0x219c02c810905e6 0x2254440883d0afa 0x72061c0291de2 0x282c73d401d8212)) (q (w 0x42422a801d0da6 0x3394323887e803b 0x20e41f480590a26 0x92403684dd003a) (w 0x2e4014857b0186 0x2e65058cb6803b 0xa82068c07b07a9 0xf546f7846d017a))) (q (q (w 0x2d4c5c083370586 0x83453a800f03ea 0x17e02f8eca817b 0x3c076c2fd0179) (w 0x8945e040fb86ae 0x42424c814d11f2 0x12d450f84dd09b6 0x26ac70e86d2823b)) (q (w 0x287c08482a30932 0x157c129412d896a 0x287c09682a30932 0x1f41a3412d896a) (w 0x1044241822512c2 0x189c0d980390f76 0x19fc1d6805d0cee 0x21b441c8873001e)))) (q (q (q (w 0x16cc5e941498a26 0x100c30280f30ce6 0x282c1a98cb90be2 0x3db2079c55f0cfe) (w 0x1d440c3879b000a 0x32e2002c6d30ebe 0x1450580f3187a 0x31240a484fb040a)) (q (w 0x41c3ff851310fe 0x10ac1f480590206 0x319c43c8499004e 0x15ec33f887d1072) (w 0x1625a83570a86 0x14013c10908c5 0x7407d84b5025a 0x22241b180bc800b))) (q (q (w 0x741ab80ec803b 0x11c22a401d801e 0x22240968462808f 0x233c4388109008e) (w 0x1444f801d144e 0x352c53a8b52800b 0x76007833b041a 0x1c8463585611695)) (q (w 0x10f45e082ed0296 0x225c13a86050a32 0x19fc1a08a130cae 0x222c442857b001e) (w 0x7ec2c68a96817b 0xb12076c55f0cfe 0x8fc13d828108da 0x354c71383ce81f7)))))))) (q (q (q (q (q (w 0x8fc07d80ed025b 0x126408480bd0d62 0xa426d84d510ce 0x3c33f84d31962) (w 0xb1c05f80e6817b 0x2f412480e78332 0x31ba05ec54309a6 0x89412e87210f1e)) (q (w 0x30d43a184810f0a 0x348428b85150a32 0x224424c83e90212 0x3b6445883d10ce) (w 0x6641f48ce5058d 0x92401480431072 0x115405c86d28293 0x2f407681490212))) (q (q (w 0x74014862f0af6 0xb1c1bf8364817b 0x348426980e681db 0x92422a86d31416) (w 0x2f444488710932 0x1400e80290a86 0x181428c83ee817b 0xd04509865710fe)) (q (w 0x1f0a073c00f0cfe 0x11b43028b4b15be 0x16342df8653086a 0x19fc6a985cf0abe) (w 0x1d520a4c0fb047e 0xdec78581351e1a 0x13ec0a4887f0a32 0x21a443c849901ce)))) (q (q (q (w 0x19fc658801d0052 0x157c70e40e7801e 0x12644d582530da6 0x39a0a9c2a30212) (w 0xa40a9801d0086 0x54c43840e7803a 0x7401480bd01ce 0x30446974005800a)) (q (w 0x207c4b983630742 0x24ec418401d8a86 0x741ab85fb017b 0xfa47b2851b0ff2) (w 0x137441088190af6 0x150c0028829104e 0x762a18005106a 0x34e2073c33b0301))) (q (q (w 0x19fc658819901da 0x150c40f80e712e6 0x28a47b240e7801e 0x39c269812307d2) (w 0x20942bd800f12e6 0x150c41388291032 0xcec6a58b5281cf 0x18141f740ed801e)) (q (w 0x284c32b8f65106e 0x20a4007867f0682 0x5241c081d882d3 0x19fc65881691a72) (w 0x209c24c88291042 0xd5c2a1800f1062 0x526002801d01ce 0xdcc079870906b5))))) (q (q (q (w 0x8dc69c821d0b72 0x2fa4514805d0b9a 0xfa421c85131eca 0xa8c0a484d30246) (w 0x19fc07380ed103a 0x2064412857b001e 0x1441384991052 0xa2002c01d0a86)) (q (w 0x3142e0401d80ce 0x5b200bc01707c6 0x3400b405d8212 0x150c061881e801b) (w 0x21fc1518126802f 0x19e0a68499120e 0x1d544f4861310d1 0x14640758f0b0212))) (q (w 0x1264002867f00ce 0x3c19b831280cf 0x31611f812c8187 0x30c1d3846d03f1) (w 0x340078b810236 0xc3819e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,56219293867656106039762975),(1,282280554095039643588122468392),(2,1040454674191745139),(5,1728663),(6,15168200842),(7,1826968),(8,1581239),(10,98967590600851),(11,5030592246247912946511548051628090),(12,657604719695413264),(14,122607090352214),(15,37222156860821854986384179319722418198),(16,1523798),(19,4243147501553121157151),(20,1491030),(21,1153058409308135538),(23,136904701649097),(25,819739254552182812),(28,116561924391106),(29,15100993671),(31,16980123835),(32,8523418181985845526698),(33,14564114486),(34,14351832620417824284678),(35,6899474132472839987231),(36,1135030262071173213),(37,17248256028),(38,824239553564770330),(39,15436865566),(40,1121518915044155506),(41,304923243152521287367646658186758685138966),(42,15436619949),(43,86447346691911527884062751),(44,37783396492990288788906018),(46,93695994163116321102151711),(47,9150625516331157872755),(48,10604134430),(51,2810232853475219164710500913032424592163430431),(52,15503646784),(53,105565264421008),(54,136351992594552),(55,15503990898),(56,9150621010532305518689),(58,126033911165983069202235409),(59,1121523315775021170),(60,106394622720033416733753431),(64,47691104951059348665462786344465195034),(65,36573585103544484756668438),(66,1135043460572610649),(68,106664104706182),(69,1135043456009134108),(70,10671513712),(72,126456052310155),(73,1040434329803808883),(76,1139534415615557826),(79,34759015660898587941142554),(80,6862706770953778946079),(81,9187519002828906758258),(82,453131392675749432012080128026),(83,2398342468350616248334),(84,623989486508436835544393531414),(85,1950089428668399638),(86,616561843616379878336241025042),(87,136904164319346),(89,941357887116378280),(91,86748618551282849632935958),(92,1896078670947868694),(93,126035128894304457933086746),(94,47757034423741236841480222),(95,14966825133),(97,1017936123614560371),(98,15168430253),(99,16644530296),(100,2454453841690507332463679020392473),(103,1851531),(104,101716906524687),(106,80821755969562),(107,36573216069578322816000014),(110,126456790622376),(111,4243192537549394821151),(112,9482639870465294811270),(113,26106183779),(114,4685536234390675807777851927945241),(116,138553633251498),(117,37783175050991111476862998),(119,65289853400927223210492040),(122,30906822692825546287289583558893584390),(123,8228112634874803667008),(124,34760011906676308220133402),(125,14966694054),(126,1035951623581581447),(128,503638508511097501600358499547805483597858),(130,1139547610426032242),(133,126035128894307206712221727),(134,1040438177221992562),(136,1013429226861772953),(137,995340599706206230),(138,1135012671697158205),(139,127005942538291),(140,9298276032865023705202),(141,1017936123883061420),(142,7870189012182894704337236959649823),(143,623991297240754033434424500238),(144,98968060395688),(146,15100698736),(148,20106885878558996423318922441177423898),(149,1121498574078943347),(151,127008559816818),(152,11812544647),(153,842266599142613106),(154,4612194978517769224241),(155,119307683184793),(156,41209962542634224256854719952883212314),(159,127005875413142),(162,76473745573595479367024754),(169,8522913723843676135455),(175,4612122915974117023800),(177,102265185861787),(178,12282224791),(181,2332707387865794179039422354497558),(184,100066162573335),(188,12987642858152588345360),(189,5111781307901206129431201721557047),(190,130877657247374073879846934),(193,614076294640009412371676389402),(197,16624574865262352122691598),(198,12987210468605815431256),(199,1121523315775012978),(200,6899906535768945041562),(202,1139547610090774642),(203,85222285762590),(205,76472048338016765945921694),(206,41209962552544999749377943859760922711),(216,123704924070000),(233,1396198901304148006),(235,203417369329699),(236,76169411023202344248287262),(237,837769593967476787),(238,873796743799586950),(239,124804368777350),(240,16711688351),(241,41209962542620925998984423794842787866),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(248,1843393),(250,12282060915),(251,34759864332723168586686486),(252,98967590600846),(259,9187320822454533054599),(260,864793387331739675),(264,1008909129190473792),(265,1035930730847387782),(266,102816686727334),(267,1841990940500246534),(268,14899765390),(269,282280554205729115229970063378),(271,4612208495362153349176),(272,4611951758295274070038),(273,1040431030329344023),(274,1747451637511462984),(277,1598832848935682120),(282,63145347823026137458639224880494960671),(284,1121496922798055538),(286,11812577419),(289,842273197487530099),(296,102816216883354),(297,4243192534800615751711),(298,15385107038258298576951),(299,1414190210337841178),(300,6369444181292312450041462837887002),(303,37783175050976268069888014),(304,1116998272919207993),(305,1292599620019126359),(308,2398328957551734112270),(313,480376050129892520996306567306),(331,9187487461137363451934),(334,567633528451724856594912130132889303203862),(338,36574249087246450819522586),(339,1013409982253522998),(340,4464630027625695494169),(341,2454453841690507206355192805318678),(342,1059729870828753391250112397338),(345,100617462112370),(347,102816485367922),(348,99517816004722),(351,100617327632498),(352,136354945843335),(353,1117019716349010086),(354,13557440685),(355,6936818044912748806259),(357,157240296693791),(361,423410252229882007121058643994),(362,9445872497403442208882),(363,4464621025927757307959),(364,6863017558368784269427),(365,1059754052001976760793014132762),(369,76473561124172989071786152),(370,16711606407),(371,9150449855604658192552),(372,115461137539186),(373,122058341539954),(374,1747451636638908488),(376,9334894774494520754291),(384,8265006121920630620221),(388,1837523629186318408),(399,6862441027239011409946),(408,369335855334285334),(419,1751918947952836614),(420,270248416054075414),(422,134155922546802),(423,103374595103368679958962201),(424,124259780747378),(425,3449203),(426,113647624244424871515144248),(436,11585118263981107462175),(446,12282364039),(448,1417361),(450,123617277192009961460531234),(451,1117019715275235442),(465,869298644482130088),(471,1769933346462318598),(472,633901773675207331497534455964),(473,12987642835059690111030),(477,76171477094560799264915570),(488,1135043460573413568),(490,101716906524814),(492,2398342469450127876118),(494,6752319073479763869838),(496,2535588436701306498059755279802399),(500,34760380886611372817440802),(501,55617339503370884820107295),(502,36272091640008665385730100),(505,138555109695602),(506,12550619278),(508,6899906536868456636566),(510,1597627),(511,6899893026069574566044),(512,98967590625448),(516,126456052449453),(517,1823976542863319046),(523,7626493056676983223126425174900808),(525,302194337955435830710519560834957418356758),(529,4132561611054912176172),(530,1035949973643051142),(532,127008761258150),(533,436897547869970461),(534,2213875024314985824278),(537,2398346976348290105366),(548,6863017558367844589683),(551,14027432106),(553,9150449851753615007760),(555,846779545558401138),(558,136905640812658),(559,15052993577442018517068),(560,34759015656393339046174742),(561,4243147501553120960534),(563,7017998475369454239003046335037446),(578,37783175028473113340166173),(579,3383607),(580,98967590600818),(581,100617461899411),(582,139104664068210),(590,12470512451469814947858),(591,117112149532786),(593,9187496478782919082098),(594,851283145722757277),(596,824258247879999602),(597,12550594695),(599,386577386038335467288713041540026365878298),(600,5821299173575732107058574642094106),(601,80273946493040),(605,37783396443450692887576605),(606,124259109585010),(607,1499200),(608,1135043461982658740),(610,1139547609688113333),(611,1040438178900009113),(613,102265050619931),(619,15101149329),(628,134154512908402),(632,98967926169768),(635,9445746396616225095874),(636,3691192343),(638,98967590600871),(640,127558852821161),(642,37783396492985339442847800),(655,896319140855398538),(661,15504007282),(663,8744756606617393840270),(664,123707273224246),(665,1135041810500321395),(666,3579064702804949336093),(668,554652149554246349471216975898),(669,7158178972145177116786),(670,1134993974026280990),(672,3210102802481504575514),(680,100059249369111),(681,12617998514),(682,1441218405574606903),(683,13960265887),(685,1843409),(686,12987516734273277886518),(688,23757373539),(689,1121523863517569138),(690,134705409581170),(691,15436898419),(697,6862706770953510510623),(698,3689583026114675408911),(699,1135033562888102030),(700,26296534919090934823247901),(702,9150449853955188408377),(705,139104933027954),(707,9150404801458388541468),(712,117570065252510226595323919),(719,238048629981232),(721,1135043453593067613),(726,128108541313192),(734,15168282797),(738,1117019714201510002),(739,37783101318063510128123952),(741,6973711533059362496566),(745,138554371571884),(754,15503999111),(755,12765709912188188336154),(756,1139547609419415733),(758,12550856839),(762,5276061572045281157142),(768,11806780985173650931742),(772,11409866887),(774,1040433778974220402),(776,55011954648203291456569374),(781,15436316700),(796,15101116558),(799,1135034113381515339),(801,227051231723542),(805,124807925784691),(808,9482747978299580276902),(816,1135009922649309238),(817,106665581437101),(821,8486502173637977514081),(823,916150588301731650907580809246),(830,3288653839),(843,14315123789751604543522),(847,15089887040847405711394),(848,3449143),(849,999886538786676871),(850,3209985700644520189978),(852,4612172457770182328380),(854,37782510864609571875717146),(855,4611978784842518355990),(861,42540427859477222344168563296497500182),(862,7158151948899554836614),(868,3416349),(869,3514653),(875,3514655),(876,3547423),(878,14647165183078376472610),(881,26576027750),(882,12617998490),(883,16913285259),(885,9298023807093950349466),(886,1017914133247574130),(887,1135041810500395123),(890,11409399883),(893,24831221861),(895,3209985700644520189966),(897,3547447),(899,3416379),(909,136904366080187),(911,3547457),(912,3187043),(916,1117019716348854431),(920,102262097829915),(922,711649014735487006),(923,213860112490506),(924,11611021454),(925,1585333595798208599),(928,3383639),(930,4243188036700492980246),(931,3514711),(933,126453636219014),(934,176477790879770),(935,414376249654501398),(937,3514715),(944,859207767703960641999693422651),(945,124259780608143),(948,846779546565165170),(951,136354945810567),(956,1139547610761625714),(957,127006143856754),(958,12765709912188188352541),(959,1414199006430904349),(961,436897544447172630),(963,3383667),(964,1135013768524284038),(969,1139534962686836850),(970,7084369466306188484638),(972,16913252491),(973,1585329197751664657),(978,351604291002770914896758923290),(981,414376247775412238),(982,1040438177222049906),(984,3039553),(988,136904701427881),(1027,16913285307),(1030,136904701304946),(1037,3579064714899308666909),(1053,819735405792378934),(1058,126037084298727963822096410),(1063,1008886590141939808),(1069,1040434330541932691),(1072,999899733798363233),(1091,1008892084880891931),(1101,136904701190258),(1105,124257498996850),(1120,9150269686871960772624),(1146,1139547606533513330),(1153,107214867447922),(1162,126453434687504),(1164,9445872497404247711858),(1165,141300801806478),(1166,3383583),(1169,9150621011629736509529),(1172,1117015863091658841),(1173,157234122448918),(1176,14899847313),(1180,3449209),(1181,4464621025927824416824),(1182,4612172457769041354800),(1183,1008908577555079195),(1189,36574175471427282584936465),(1191,157234122448910),(1192,554653358258790603610407780407),(1195,1035930175721955355),(1198,8338770595062685450374),(1200,3579064711049407315982),(1201,127558852329586),(1202,3383611),(1203,1589803657770450970),(1204,1035907085978312785),(1205,711647912471961630),(1206,1360011),(1210,3579064711049407315990),(1211,15436873824),(1212,15436611648),(1214,4243188033951176531990),(1215,436899746759131162),(1216,12987624847057982636112),(1217,129361814882671981649944602),(1219,869297544567799922),(1220,12215115830),(1221,127558852591799),(1225,369335855334285326),(1227,15436562490),(1228,136354877866097),(1229,16644882552),(1230,1585354488129790032),(1231,11812552843),(1232,12550717582),(1233,6899902032168378056819),(1235,101167351931015),(1236,1121520566325100658),(1237,1288077326143643679),(1238,864776897878794299),(1239,1013431975237787790),(1240,282280554095039643588122443794),(1241,11437526296992653131814),(1242,1116992773347090489),(1244,1017916882429395100),(1249,100616656527502),(1251,86321931223104),(1258,102816619503730),(1260,1585335795895246865),(1261,37783138157490869429854222),(1262,3579082725447916797974),(1263,3514721),(1264,2892097),(1265,4169401060404111015953),(1268,3383643),(1271,2580767),(1273,16980123807),(1274,1134987379708313724),(1275,102816485294234),(1278,4612122911575667630102),(1279,37783174906860530037088278),(1283,2066283055127776673814),(1285,3449175),(1287,3247018808625449877526),(1289,9335174020214291865753),(1291,1441931),(1294,1040442577953046670),(1295,1117015865104736310),(1296,1558298802350678045),(1297,3416445),(1298,837770146072289395),(1299,9150593972441799458873),(1300,16980222122),(1301,11812552863),(1308,9150422813657874776121),(1310,7158178958401281769586),(1313,12550799526),(1314,999886538786652299),(1315,824250001945419890),(1316,15839346875),(1317,10671571094),(1319,9445854480805909438578),(1321,16980361409),(1322,2097377),(1323,3416411),(1325,193522435891288),(1326,4612100394677042561053),(1327,1558308699163516954),(1330,1884355),(1331,127005875323022),(1334,1135009371148263485),(1335,8486340029205837258813),(1336,999886538987978891),(1337,123155503775833),(1338,15503745190),(1339,2398328957551734079502),(1340,1288131758478581774),(1348,138553498763357),(1350,138554371612844),(1352,614085966415834515188868595792),(1354,4612208471722317774877),(1356,122059079401553),(1359,9335061411529963667552),(1360,69822218266651494795665434),(1362,1117016414861123641),(1366,9298275992726473170974),(1367,9150593954294085918775),(1368,2804242887868810346502),(1371,1116998272918880313),(1372,1116976274834137143),(1377,67706708798869164888899639),(1378,15167873163),(1379,1765467133854670854),(1380,9150449851754554531870),(1382,12550799502),(1383,1116978477548396571),(1384,102262702350425),(1388,1540340481685913687),(1391,12684992654),(1392,11409891470),(1393,11585073225236054728730),(1398,11806479223652350386231),(1402,13960298655),(1405,7084401006900703273116),(1406,134702725243050),(1407,1116998273120706712),(1408,6862891418540984434770),(1412,127005002817671),(1413,13557612703),(1414,284755528512299394489578135578),(1418,864777999537807390),(1421,12618090913706633781273),(1422,1135043460572577885),(1423,157786428899416),(1429,414371851607990294),(1433,109412816633991),(1435,1035927981263011974),(1440,1558314197057093658),(1442,9482639867718797721756),(1443,873796745410429074),(1444,436899747296067610),(1447,1558298802887548957),(1449,8523269561548874653830),(1451,2066283061724846440470),(1454,3247018808627060531226),(1455,563013732344275032),(1456,100616656593031),(1459,15101313217),(1460,16711925953),(1463,15839543483),(1465,175933739245628),(1466,87420973432966),(1467,34759827380688225944551450),(1468,1585329197751697425),(1470,1288077325875011610),(1479,7158165463545855164550),(1481,16980386014),(1486,34760011911194751254372374),(1489,4464580488581832212536),(1492,8486322015906839584791),(1496,102265051635847),(1501,6936818038314202529935),(1503,2040033),(1504,414376247775412246),(1511,4612231017208580800541),(1513,127005405561001),(1515,873795096142897298),(1522,11437733493362508881970),(1528,103366643761299),(1533,157232243384334),(1536,1445719259778662482),(1540,1585335794821431325),(1545,873799495061856394),(1549,12987516739770835992640),(1552,7870515857365382719099762832277538),(1553,16980582622),(1554,9150296712868308394014),(1555,4612172460518827057181),(1559,1040455773703241894),(1560,136904701657289),(1564,1441220604597854264),(1565,1441220604597854256),(1567,9445872510600199233717),(1577,960671696029296940649682370594),(1579,4612208486566060326968),(1587,837769589873172507),(1588,11584893080700599877643),(1589,3689727158897085054986),(1599,123616834470152191827386402),(1602,1288077325875011598),(1604,122055320805451),(1605,1116994972370542650),(1608,122059751006406),(1609,9298023808193931911324),(1616,1585333595798167632),(1618,1933451),(1621,127005942538390),(1624,9445854489054595588249),(1626,1035907086716248113),(1628,1540294300385599558),(1631,9150404799260976144438),(1632,2072801),(1640,1597599),(1642,12765664863547531157533),(1645,126456388042891),(1647,11141234737),(1649,13651113095329600725047),(1654,12214657078),(1655,15436529718),(1662,12550815898),(1663,8744666513181148037259),(1664,1441187618846277661),(1670,14020088505352482938909),(1671,113643491624268673533354039),(1673,100065759912075),(1677,9150296712869919252510),(1680,12617969311018801094687),(1681,702645112874147868),(1682,6973711525362110013470),(1689,12550742158),(1693,864790096045736000),(1700,12416532649),(1703,11611193486),(1705,16980394157),(1706,102815948292238),(1707,138548934877277),(1708,8264857502583775559738),(1709,1008908581582118970),(1720,9445854496202360815783),(1728,136904701657257),(1729,1008889887535603799),(1730,136354475475033),(1736,7121253957702868254750),(1738,127004197142558),(1743,16443203765),(1744,123159866613912),(1745,4612208486566060294173),(1749,13651108582384124518455),(1756,549708248927772503640134795290),(1758,1117019716348870822),(1765,15503540359),(1768,138553633112234),(1773,15436857483),(1774,101167351980170),(1779,711654513434615946),(1783,124806650757288),(1789,9445602263833815376039),(1793,7490224873471770607772),(1795,106665245892784),(1798,3210102802481504575502),(1805,12618117945200002408470),(1807,864776896872423488),(1811,138553633153194),(1813,127005942538418),(1815,127006546411689),(1816,869298644481982494),(1818,127006546550953),(1819,11437499272096421175318),(1820,1022419932166848682),(1823,100616656593046),(1824,103366643785875),(1832,83566574952471),(1834,86871888060443),(1836,837756402310529047),(1840,11437373169657520111647),(1854,7158165463548002771082),(1865,1134990677303369817),(1871,1135022018619867306),(1872,914281305850765334),(1873,1135009369000501275),(1879,1040455771018895529),(1880,914331891708084358),(1883,837753100084912186),(1884,702645111263797276),(1886,1134992876326314011),(1890,1035913683047768091),(1892,7158178974346951868550),(1893,1117019716348993704),(1895,127005942538416),(1900,138553901154417),(1901,16913318012),(1902,4612231017211802427480),(1905,15436333086),(1911,136354475147353),(1912,1117015865373171770),(1915,11585253399457786454071),(1918,37783101263999421596704782),(1925,1558296054108479519),(1932,11807033199947460124720),(1935,1022419930287661190),(1938,11806790008317569146936),(1939,869296993200455704),(1948,1035927981665894568),(1950,1288131758478581782),(1951,11806956645352944967740),(1970,1135030262003638302),(1973,34759827313132582266462234),(1974,1558308698827866138),(1980,7084369463005371957271),(1984,1441258545936343096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574920 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e26e89991ddd 0x208441a8ac90179 0x2ea40848cec817b 0x5c07380bd08c6) (w 0x30c067801d0a86 0x5e0028567018a 0x26ac084829d0da1 0x19fc0a6806719de)) (q (w 0x31400e84990186 0x3b8c0028567019e 0x3b8a033c0050a86 0x19c2698043004e) (w 0x33c00e8543132e 0x142b380c50186 0x5e0028977002e 0xe6c61f81771371))) (q (q (w 0x46c40389f715fa 0x150c06280170492 0x1600285670cfe 0x5e43f89ab112d) (w 0x1ffa00ec3af158d 0x12033c5310efa 0x356c5e040058a7e 0x6fc3ad855c8187)) (q (w 0x3c28d8b4f13d2 0x4443880290932 0x6d43ff40ed800a 0x3c43380ed01e7) (w 0x30a076c0050022 0x4240a981b50996 0xa424c800f01da 0x11ca061c0050022)))) (q (q (q (w 0x2eec7018a1d1d3e 0x38d40da83ff0722 0xfc1fe82490cc6 0x5fc0618005001e) (w 0x3b60da800e8187 0x1400781c30185 0x7ec3b182808187 0x1a841b0805d046e)) (q (w 0xa8c36886d30e0e 0x132c4cb8cef16fa 0x159c00280110052 0x3c00281b50186) (w 0x159c01f88068237 0x30e00280c30236 0x134c26e8a131069 0x146c52e842b106e))) (q (q (w 0x207c3fc84990546 0x440148829103a 0x3c00281b50186 0x46e00780050352) (w 0x20d416d8cb11b21 0x2d3c26984dd0ea6 0x1fe424c8e550856 0x20a440e81b5103e)) (q (w 0x44014867f0a86 0x46c00780c3000a 0x46c061804e8237 0x20d426e8058809f) (w 0x20a440c8297106e 0xd5c06180110052 0x13e002804f007e 0x13c00281a9001d))))) (q (q (q (q (w 0x1600780050386 0x83419682b30609 0x293a027c005001e 0x200444a881b09a6) (w 0x19fc44488671586 0x1660108005001e 0x1e94258807b14f1 0x1ffc50f83790a36)) (q (w 0x30e26588731072 0x161c40a84dd0555 0x23e4257411b8212 0xc641e089dd03aa) (w 0xde428d881b07b2 0x1b2438a811b0af2 0x4245be86d1123a 0x132c01080050186))) (q (q (w 0x289c2bc880a8187 0x30e01080c310e2 0x19fc02780590056 0x2fea015c00501ee) (w 0x3c436c8cab01a2 0x3bc439d87830ece 0x22241068021112a 0x146ad8801101a)) (q (w 0x24ec18784c681a3 0x84408881509ba 0x83453a800501ee 0x23e4635411b801e) (w 0x3bbc031847d0247 0x277426e84d509b6 0x3c43c1842d1656 0x46c1bc851b1542)))) (q (q (q (w 0x34426580f70042 0x190a08dc0050056 0x3cfc550871501e2 0x34408d880b06f2) (w 0x132c1068a750056 0x2d1a068c00501ee 0x38ac76784f1057e 0x29d4068833b015e)) (q (w 0xac002800f041a 0x219c561889481a3 0x3dc093c0c30237 0xac0c780d1000a) (w 0x1c545b9402b800a 0x92c48e8115133e 0x13a40ef8185091a 0x1bb44d380f10016))) (q (q (w 0xcb424584a90566 0x3462658005001e 0x125426e80630245 0x2cac2168419087e) (w 0x146c4ee8bc10f06 0x1b5c26e805680c7 0x18c0788983014a 0x132c30d83790042)) (q (w 0x33fa02bc99712ee 0x39f465280950876 0x31407d8d710aca 0xcec002867f14ca) (w 0x15c0578489001e 0x195202bc00501a2 0x293c22e84ff0b5a 0x16406180a58682)))))) (q (q (q (q (q (w 0x15c007867f03de 0x1407b81630056 0xac02b812680b3 0x30e00280f702c6) (w 0x16fc0848a891d41 0x13c41368cef0ef2 0x12244cb840915f6 0x15c02c80c3015e)) (q (w 0x1407b80210056 0xf54655402b82c6 0x1407d848880af 0x2d4a027c20d009e) (w 0x29d4027833716c2 0x225a027c00f041a 0x1664448ef116be 0xfac507837b0109))) (q (q (w 0x20c45540c3829a 0x84061889f0412 0x100c54684728107 0x181424680590106) (w 0x267c27485c30506 0x329404a843b0496 0x269c0ef80f10016 0x122c25482b30dda)) (q (w 0x3c00281f3065a 0x2d1c12581e680b3 0x2d84100810f060a 0x20e00783371c7e) (w 0x1d2c75882c50479 0x3c08782ff0187 0x30a068c0fb0416 0x82c0028307057e)))) (q (q (q (w 0x2602061c0d101f6 0x277c02685d512d2 0xf0c652871d0e96 0x14141829104da) (w 0xc3c07d820b12ee 0x32d413440d18186 0x1d2c03d808f009a 0x14068823d04fa)) (q (w 0xc3c07d820b047e 0x20c244814d0186 0x13c02c899714ca 0x1660278979000a) (w 0x2bc02880c30911 0x3c02780590676 0x1c0c0be404f800a 0x3bc416b819c80a3))) (q (q (w 0x22244338881112a 0x166002804f0042 0x1e92041c37b0215 0x2c744ed837b00f6) (w 0x30e0a680051226 0x1d7436c8083002d 0x5e01080050ece 0x3c2c15c87930b45)) (q (w 0x179424981eb14ae 0x14ac1c380cf0da2 0x1450f84dd1356 0x346246834c8107) (w 0x3de002867f05aa 0x30c00b82d70765 0x240c010808303c6 0x26aa00bc14d000a))))) (q (q (q (q (w 0x22ac28c808384c6 0x3dc00b88ad10d2 0x3dc47540178042 0x21c451381090d5e) (w 0x5e0108017113e 0x8142808231185d 0x1429580c50912 0x13c02c80170187)) (q (w 0x141c39d40178056 0x1443a487671a42 0x15f477881090252 0x219c440888b112a) (w 0x14601080051112 0x25e42ea82d71209 0x1407381e319de 0x1440a680170042))) (q (q (w 0x5e00b8977009e 0x2bc051800500ed 0x1664cb8051800a 0x29203bc051002d) (w 0x14057800f0cfe 0x29600288f48147 0x31643486ad10fd 0x2cac04085191db1)) (q (w 0x10d406281091356 0x142048283058a 0x12240528977029a 0x2bc02c80770146) (w 0x84015804f002e 0x140304017800a 0x34448c4017802e 0x36f2015c0050cfe)))) (q (q (q (w 0x14ac4518dd11bf6 0x7cc0f780050cfe 0x5c015800f067a 0x206c677402b8186) (w 0xac01080e70c36 0xac4bb80170022 0x18400b800f036a 0x13e028802b800a)) (q (w 0x293c2b184ff0b59 0x19fc02780dd0912 0x5c002802b015e 0x4bc00bc543001e) (w 0xb8c0ca402b800a 0x1405781450b06 0x5841fc8cda809f 0x33f427480d90016))) (q (q (w 0x7bc0f982b71b3e 0x1da2005c005001e 0x14611d8005017e 0x9441358e4102c1) (w 0x8ec0288cdb1e72 0x16600580050912 0x13a203bc00513a9 0x29241db80d90ce2)) (q (w 0x2eec0f38a3d0a76 0x924699809b08da 0x7b4005800507ce 0xd4402c807719b6) (w 0x150c0158017000a 0x16602c80168103 0x1415b83990aa5 0x140bd86608147))))))) (q (q (q (q (q (q (w 0x19fc2b28675002e 0x2041ce836b000a 0xac028823b00da 0x3ce41368351002e) (w 0x28c244823b00a2 0x1400b802b0102 0x1843528660814b 0x15945a38d71061e)) (q (w 0x4f4014867f07ce 0xdac14d8e4108ae 0x294027823b073a 0x204051848900a2) (w 0xd4400b802b000a 0x28f2027c005002e 0xf9c699809b1e3e 0x13c03b8cdb06a2))) (q (q (w 0x1400b802b0102 0x13e0078081033e 0x8a427484c10275 0x290c6f380d90196) (w 0x4c40f3853b19fa 0x2bc1a1829307e6 0xac66d80590016 0x3b401f8011000a)) (q (w 0x6a40078017009e 0x114a002c00f009e 0x2e1e083bf051a 0x361f380130019) (w 0x15a002c53f0009 0xa92007c20d027e 0xdec571401386f2 0x5e455887d1226)))) (q (q (q (w 0x1a02015c0f11541 0xc3c08b403f800a 0x1b4438386af06d2 0x5341bd802b1256) (w 0x1460848020809f 0x11c202bc59f0f19 0x10d423d8a0b15b2 0x253c4c989610da6)) (q (w 0x1660028499029a 0x137415183190a71 0x36e423b4077943e 0x13c4894081800a) (w 0x26ac01040a39156 0x21f400b870b0dae 0x131c51c4017829a 0x2224778893b061e))) (q (q (w 0x29644a8891110a 0x2be767806b05b1 0x17c04785b714cd 0x2d4c51c40bf89ae) (w 0x82061c885061e 0x1e1c2f880c58932 0x181c06183c30e2a 0x157c3de8897051a)) (q (w 0xec02f80bf1982 0x29644a8891014a 0x1ec48e82cb001d 0x5341e182690e2a) (w 0x337c04787d08187 0x112418780c3051a 0x17c3b7896d03be 0x346002890b041a))))) (q (q (q (q (w 0x8dc1ba802b0691 0xa14144827b0dba 0x112418780c30506 0x1b8c0fa876f03be) (w 0x5342bd820d00be 0x1f3400288f110ae 0x37605b892a8057 0x3c07880211dde)) (q (w 0xac00288e5011e 0x3de568893a81db 0x3ee061828d0f8e 0x83407d830f015d) (w 0x7ac0878d82815f 0x92c0fc84630ede 0x299c4e1802101e2 0x2bc0478739001e))) (q (q (w 0x344076820d14ea 0xaa057c005014a 0x2d4c3fb402b817e 0xa34061830f064e) (w 0xec66080a30fa6 0x13c10680bf14ea 0xae05780a50056 0xac43c8ab70ae5)) (q (w 0x15f449d8888809f 0x24aa051cef1112a 0x1e3436c894f0b22 0x29615186970202) (w 0xdd40528315063d 0x15ec146809f06ee 0x472052c2a3029a 0x1264013825301c6)))) (q (q (q (w 0x21f415188e90042 0x13c051857b015f 0x27a423340d18056 0x1fc03e81030a2e) (w 0x16423183e90eb6 0x120c0108a1f1942 0xc6451384531072 0x166051814d0af6)) (q (w 0x1eec3e382d70041 0x4243cd887081c7 0x277c495802100ee 0xf0c38a871d123a) (w 0x5fc02c80e3051a 0xca02cc0a3029a 0x8450f84990856 0x38e18c89b5144e))) (q (q (w 0x1dc013893b10e1 0x34402c80e30042 0x5fc02780a3029a 0x23e405240598056) (w 0x1de43e889510be 0x7041308e5116ad 0xa8c32e80770fa2 0x225443e8017029a)) (q (w 0xb4270801c802f 0x34840a5814709a2 0x12645be81091cc2 0x247424387410042) (w 0x15ec14683c30e2a 0x6ec265401d907a 0x100c01084990a82 0x1ef4247808f08ee)))))) (q (q (q (q (q (w 0x5c433857d003a 0x140158059009e 0x148c0818ab0803b 0x27a403a892b1eda) (w 0x1f438a8717123a 0xde40538d0100fe 0xa9c14687ff0042 0x5c18c84531072)) (q (w 0x148c5584017829a 0x40c4f480751eda 0x1fc03e87150e2e 0xde405383c30866) (w 0xa9c3dd87ff051a 0x847b5814d1072 0x32fa00bc14d002e 0x126404085410382))) (q (q (w 0x23c4d780210806 0x740a68017091e 0x1402c802b009e 0x1b4431a8254802f) (w 0x8401389ab0d4a 0x82425f88690546 0x5e00b88ab1102 0x5c1068a750b89)) (q (w 0xae0518890803b 0xb600b806f003a 0x2adc0288eef0555 0x7448588e510f2) (w 0x13e016801700de 0x1e6c1bb869f08bd 0x1e43e8800b0a2e 0x166474885f11f2)))) (q (q (q (w 0xde403bc1b30b0d 0x18c03b4079936a 0x26d4010805900f2 0x23a40a683150622) (w 0x24743ad871500de 0x7443e80511256 0x16600b804f005a 0x12f43e889310071)) (q (w 0x7ec14d828d0852 0x1645038b570786 0x144495891d0e2a 0x74481852b10fa) (w 0x13c016814d002e 0x23c2294059800a 0x24ac4ba80b70906 0x2a031c005029a))) (q (q (w 0x1f438f834718a6 0x120c3cd89610ece 0x2e41c88730f76 0xa1c65089b112cd) (w 0x14d401940778bc6 0x41c005807900ee 0x2d40108a1f00c6 0xc8419288731076)) (q (w 0x1bc18c89b5144e 0x13c016814d003a 0x14ac06785e500b2 0x287c49d400b802e) (w 0x24e41aa403390e2 0x7ec369829b12c6 0x14450389ab0d4a 0x840a6852b0066))))) (q (q (q (q (w 0xb402780590016 0x2e00e801700de 0xaaa016c09b0965 0x227c01084dd00c6) (w 0x220400b806f00a2 0x7443488a71156 0x141e8400b8016 0x8342248b8e802f)) (q (w 0x1b5c14182ac803b 0x15d2019c94f04d2 0x25944d9836103fa 0x2c4cb404f890e) (w 0x118c0788a2480b3 0x14335802109ba 0x53418c803280c7 0x9f203bc2a30067))) (q (q (w 0xf0c141867d05a6 0x1dc03d804f0e2a 0xddc1ba88f11202 0xa8c0a68319054a) (w 0x121c4b28258809f 0x153428b830880ef 0x1d6c1e185e318fe 0xcc03d80770e2a)) (q (w 0x23b442984e709d6 0xdd402785d51276 0x33bc1518319054a 0x266c4bb814d00c6) (w 0x1a5a019c00b00b2 0x8d41b44045808a 0x1c5c4b289e91446 0x4ea027c37b0e2a)))) (q (q (q (w 0x330476d40638222 0xfaa03cc0330016 0x70465a407d86f6 0x6c42ea87ef00fa) (w 0x33bc01d87990e96 0x19741878319064e 0x95a03ec0051336 0x176420f8423029a)) (q (w 0x112c4b289390c76 0x87c25687150e32 0x1f42828c3918ae 0x266c303899706f6) (w 0x25e4005803300f2 0x218418540338016 0x21841ea4079800a 0xc3203cc00500f2))) (q (q (w 0x1443080790566 0x1ce44e1848880f3 0xa1c145800280fb 0x1c541b48c3b059e) (w 0x10b4368891d0e0e 0x5341bd86af1256 0x30ec060821a8007 0x1c541b4835f1872)) (q (w 0xdec368891d0e0e 0x137406e4081829a 0x26c03c802101e2 0x2e4c00289770cd6) (w 0x17545374079800a 0xb5c09c40a3935a 0x5fc4bb802101ce 0x2c67780331336)))))))) (q (q (q (q (q (q (q (w 0x1e46608059029a 0x2c01980591336 0x13f203cc00b1db6 0x19741e840a585d2) (w 0x1902053c00500f2 0x1cfc2d0849d0992 0xd1c10b851105da 0x148428e805b1562)) (q (w 0x2594422893906be 0x30e438a87170e32 0x253c3a9830f0046 0x3c40408983060e) (w 0x175447688530006 0x38405a80d5057e 0xbbc52a803b0f32 0x534532837b0cba))) (q (q (w 0x1443574003800a 0x29c0018cef0632 0x164019800b1336 0x3224595400380f2) (w 0x8e002851913fa 0xe001800b12f1 0xce28786f50cc9 0x16618a828b0785)) (q (w 0x7e202dc0051845 0x132a03cc7391386 0x3cc0b84081837a 0x287c24c84630856) (w 0x29e2a2817f0022 0x29c01384dd015d 0x15ec2a280110042 0x294c76e8896814f)))) (q (q (q (w 0x29c44a8ef11122 0x18fa053c0050a8a 0x27a408c8b4107f6 0x296c5a4875b0926) (w 0x319c529887f0a32 0x142a28011143e 0x3cf45448b1e815f 0x230432040b58a8a)) (q (w 0x35424185df0fa2 0x1b4c05b8939011e 0x6d40a68b7d12ea 0x240c3c48109016a) (w 0x294c29585e5019e 0x29c01080af0022 0xb741f640b5800a 0x1b441f0847d0216))) (q (q (w 0x2144d5851913fa 0x137426a84db1dde 0x2bc0848a53016a 0x1405385450042) (w 0x46c00f8f26810b 0x22544338ef100a2 0x5fc00880a7010a 0x7c4438401f8a8a)) (q (w 0x12b411540858022 0x10542b585610882 0x150412983310e9e 0x4240a68499004e) (w 0x2142bd80210546 0x2041544085803e 0x222401081c30fbe 0x20600f8085112a))))) (q (q (q (q (w 0x392042c06f10e1 0x23a46c287e9063a 0x8841c180ba814f 0x29c0da880b1512) (w 0x24fc47589ab0da2 0x214010810914a6 0x14008801f0102 0x2222042c08100de)) (q (w 0x20400f808500de 0x297200fc00516d2 0x2ccc59b40818a4a 0x31aa042c00508f2) (w 0x1c1c2b5844118d2 0x136c12983310e9e 0x9c24c86d109aa 0xa8c010810916fa))) (q (q (w 0x5344bb801119de 0x15fc4b440a7803e 0x104c0478939082e 0x1b4c28b85150a32) (w 0x20c5ae8975016e 0x84073810916fa 0x33bc0538b691336 0x7c008814d12ee)) (q (w 0x145294083800a 0x20c00f8996814f 0x1fc200fc00516ce 0x2242041c5d5069e) (w 0x2be3de889713b2 0x1edc41889d9106d 0x6e44b58610816b 0x2de4148011036a)))) (q (q (q (w 0x2dc3fc80c514b9 0xa8c05388370a7a 0x2de00f881f1052 0x1ef424189510041) (w 0x3ae42428e928177 0x1fec1f440c19aae 0x6343ad89e919aa 0x2ec15180210182)) (q (w 0x31aa05dcd570baa 0x3434226807309da 0x1e9c0b98a211812 0x2594365875313be) (w 0x50c3bf84970e16 0x2044486838314ba 0x23c40ed87f10f9a 0x29c6ab80bb1122))) (q (q (w 0x68c0d681a90022 0x3fc0294073816e 0x846c288e9155e 0x1fa400883b903c2) (w 0x14e05b80730352 0x252a039c00516d1 0x1f5440788151a46 0x176425d40b78f6a)) (q (w 0x248c3f78c27063a 0x2de2ea80b7120e 0x160438184f905ed 0xc7460484bb0ece) (w 0x204448689291202 0x2da05dc99b0fe2 0x265c05d85d512d2 0x4343c440b79336)))))) (q (q (q (q (q (w 0x240c29586e70582 0x6a40d681a3016e 0x14c00f801100c2 0x2de0028b69014e) (w 0x68c4bb860d0f59 0x7c05b8829116a 0x2c6c3fb405380a6 0x2ee0028476816f)) (q (w 0x11d2060c00508f1 0x1464840c5800a 0x376002893081a3 0x2a62070c0050849) (w 0x1433540e3800a 0x1c6002807081cb 0x2912073c0050f31 0x146ed40ed800a))) (q (q (w 0x3ee00282ea81e7 0x1a8a080c0050431 0x142974103800a 0x436002876e820f) (w 0x1c6a087c00514e1 0x144d74117800a 0x16002841a8233 0x14aa08dcaad19c5)) (q (w 0x207208ec55f1b56 0x14c008801f1312 0xc771401f83e2 0x7c4bc4053803e) (w 0x49e04180288247 0x1c5408184870e82 0xbbc15283bf027a 0x24a42a741298632)))) (q (q (q (w 0x9fc01e819f01c6 0x1c543ad83c30506 0x53c0fe80f481c7 0x121c03b89b31c6e) (w 0x4a4051837701c6 0x1754046874b0036 0x25dc1518319003e 0xb5c014401b813a)) (q (w 0x24400d890100ef 0x14c177899712ee 0x1da00dc99b0246 0x67c041407785de) (w 0x1e5c05187030e82 0x7c6878ba30f42 0x2ec408140838632 0x15fc06487f1033e))) (q (q (w 0x1d2c0148eef0106 0x25dc03b808d1202 0x48c18c89970036 0x266c02982ef0122) (w 0x1d203bccc10037 0x1f2c4078ec50a4a 0x6ac0d78127120e 0x1c5438b84870e82)) (q (w 0x25e40d28a6d0aaa 0x1dc177801f132e 0x6e4cd801b00a6 0x6a03ac9570d49) (w 0x3b1404f407780b6 0x15c42b585f28107 0x940e880448193 0x96642805d16fa))))) (q (q (q (q (w 0xa8c17780750051 0xdec05040459dc6 0x1dc02285d5121a 0x3b8c00f8979132e) (w 0x146409a809e808b 0x25e41bd85d512ae 0x1140008ed9003e 0x7c4bb89791dc6)) (q (w 0x24f2022c99700ee 0xdec28c81350b8e 0x292a02ec5d5120e 0x1c5407889651dee) (w 0x1d61bd8c3913fe 0x2860cf81670205 0x1d2c03a83170fe2 0x25e402e890d011a))) (q (q (w 0x265c022809112ee 0x11603b82ef003e 0x1c1c2ea8369120d 0x6145ab86d10002) (w 0x15440a682a300ee 0x265c09182ef1dc6 0x175465a80828003 0x2434040881080eb)) (q (w 0x45424c81af00ea 0x1dc00f8029034a 0x41778123008a 0xa2000c9970546) (w 0x53408586d116fa 0x25dc0308edb06f6 0xbbc03b89970246 0x2efc00d40018002)))) (q (q (q (w 0xc5c0af40018002 0x1d2c0508a730fe2 0x25e476d805d011a 0x7c0488977132e) (w 0x2efc00082ef00ee 0x3ac44f40018036 0x26ac4f783688037 0x10d42e186a8808b)) (q (w 0x6a03ac5c10b76 0x2a200dc8210212 0xa43ef8eb701fe 0x2aa03bc88905de) (w 0x1fdc3a4831701fe 0x3af45864083816e 0x20c0cf8115102e 0x7c45688eb0932))) (q (q (w 0x137c3a240838546 0x200c0cf87e11ef2 0x308421f87368143 0x142c2a680c903ae) (w 0x277c1a987150f4e 0x1c244b2814f0ea6 0x8dc1ad80f90e16 0x1464050837b00ea)) (q (w 0x225a054c4990102 0xac44040838106 0x137405e402b803e 0x25f2055c8351052) (w 0x9843f08f79000a 0x13741f48e1f033e 0xbbc42088ab113e 0x344c0874005813a))))))) (q (q (q (q (q (q (w 0x292c07881f6816f 0x361405b8b7502a2 0xbbc014819f04c2 0x178c04f40b7821a) (w 0x20545678a9106f2 0x126400f8ad11dde 0x205205ec2ef0052 0x2f4580842b05ae)) (q (w 0x2f617780290932 0x23a440588870025 0x2ac00280b7017a 0x2c015857b0052) (w 0x1600f82ef0002 0x6dc68d81710d75 0x20d401486850a6e 0x46c3d88aec8057))) (q (q (w 0xa424c802b106e 0x1fe2015c83505de 0x20840158e550026 0x2c41a8795103e) (w 0xbbc002801f0002 0xa3438c8f188057 0x6bc07f87bd0172 0xa40d58c8b0fbe)) (q (w 0x224400f888105de 0x2e72055c0050056 0x3de440184e502d6 0x6ac0d28aa50fc2) (w 0x2de17780291156 0x292c3ea813d0025 0x386a009c0f101fe 0x118438087d50e8e)))) (q (q (q (w 0x4e0d580131c6e 0x6ac23080ff0fe9 0x4e0d28013102a 0x2dc00981ab1571) (w 0x1400f802b0156 0x344a002c2ef0052 0x2b1414c80ed034e 0x1e4c06d81dd0d7a)) (q (w 0x1ca410284fd070e 0x365429582c11aa6 0x4481801f0016 0x1a3a005c00505de) (w 0x4002803f00de 0x16c002c01f0016 0xc241c283c08017 0x136c26a847d0bc6))) (q (q (w 0x146402c83e90a9a 0x27a438f875b0027 0x146424c850b0eaa 0x22044488889112e) (w 0x15ec00f883d1116 0x22b2015c00b0002 0x3a8c5bb401b8036 0x20640094059906e)) (q (w 0xa1c01240139062 0x20a2012cb7d0e62 0x30ec18a80250026 0xd4c38a86fb1872) (w 0x259436b89df0d42 0xdec1ad870b0e12 0x15ec00f801b00b2 0xac151800b0002))))) (q (q (q (q (w 0x227a009c2ef0052 0x1240bc40258152 0x17742f1828d0cca 0x277c38a87a71876) (w 0xdec1ad870b12ca 0x4c041808d004a 0x8dc2008789059a 0x7c6e88d810bca)) (q (w 0x4006800b000a 0xbbc014802b0546 0x9606f88368027 0x474418813500ad) (w 0xbbc01480450a32 0x20a2024c37b0546 0x6c0128049008a 0x157c15182ef0052))) (q (q (w 0x2c42c780ba8093 0x28ac1408ae10532 0x4c2db8049013a 0xac000800b003e) (w 0x32941778029086a 0x1ec20180c08027 0x1b643a08c8509a2 0x11f42a687670eb6)) (q (w 0x4245e0814b18d6 0x69c48d849080af 0x207c01f809d15ea 0xfa426d84d500ae) (w 0x222c41e857b00ee 0x225c44485191122 0x401484990016 0xbbc014802b05de)))) (q (q (q (w 0x1244058827e80b3 0x27457a891b0b1e 0x164024803f1616 0x400f80130b72) (w 0x102a009c00b0ba6 0x1444ee818900fe 0xe240cf81e5103e 0x1b643ef83c1022a)) (q (w 0xc4418b83150e3e 0x120c4f1828d0ece 0x225c3de8519015e 0x222c44088911112) (w 0x20a2028c01f107a 0x383202cc01f03b2 0x34403d84030932 0x1242dc8a8d020e))) (q (q (w 0x4177801f0052 0xfc4028843907f6 0x2c00980dd00b2 0x45454480f880ef) (w 0x368409b819f027a 0x1ac11685330cb2 0x162c2c7827f0532 0x7c22785b9046e)) (q (w 0x41c57a8b0b01ba 0x10e41fd83f1013a 0xbbc02880770052 0x4c06e800b000a) (w 0x20405040138002 0x1464014801b0932 0x220444f88ad0546 0x6e00582ef003e)))))) (q (q (q (q (q (w 0x136c26a843500ad 0xa424c83e90056 0x14641488a2b103e 0x2244444889700a2) (w 0x15ec177883d1116 0x4c11f800b0002 0x2f0426d82248057 0x53401381090e42)) (q (w 0x9441b84990ac2 0x112012c2a311fa 0x9e17780290546 0x9c7b2849900e9) (w 0x8fc2bd802506f6 0x12417780290026 0x4005802b0036 0x9c4144025803e))) (q (q (w 0x6c005802511d6 0x74c52540258056 0x27c38a813d090e 0xdec14181fb1876) (w 0x2740418a2b0502 0xac1518029004a 0x2c177823f0036 0x2e0028bbf0026)) (q (w 0xe2009c49f1351 0x1e2400984a30b7a 0x30c444d85e5019e 0x240c009c1050a56) (w 0x400582ef000a 0x7c0018aac8003 0x20dc1bd8600800b 0x6e03889768017)))) (q (q (q (w 0x14c4c48165144a 0x467740258002 0x353c03583dc804f 0x5445ba820b06fa) (w 0x292c04e801f0342 0x7c00180608057 0x9cc3044025804a 0x1c004820b06fa)) (q (w 0x26087802a800f 0x26240b280070035 0x1e000800d004a 0x309200dc0011311) (w 0x20a407b830f098e 0x20c441a88251042 0x7c0018001103a 0x5940074025800e))) (q (q (w 0x9404e801b001f 0xac42004007800e 0x3c413e8307047e 0x30e40118283061e) (w 0x97c027807b1876 0x3b6c3a5837b0a32 0x7c771899712f2 0x16c073812b05ca)) (q (w 0x8e4bb8027000e 0x1e40e740258036 0x39c6ee833b065e 0x940b2805b0012) (w 0x1c00f8023013a 0x1740a6804c8047 0x3b8c4cb812312ee 0x8c02d80e70f12))))) (q (q (q (q (w 0x404013800705ca 0x25dc08f8122804b 0x16c02c807b132e 0x9404780070046) (w 0x213c77e8018804b 0x23c03d802d13ea 0x6c0124019812a 0xcbc03e81ce8057)) (q (w 0x59411c8ddd0012 0x27400f80e70f12 0xac172805b19a2 0x260038023004a) (w 0xd0426282230225 0x9602d80068047 0x30ea011c0230bd1 0xdec28c8135009e))) (q (q (w 0x21c440e802510fe 0x7c434886710f2 0xcbc00e402b8002 0x299c13f824b09e2) (w 0xb61068a750256 0x1ef41468e5914ed 0x30a01cc891103e 0x5411f827b0506)) (q (w 0x164034820d0032 0xc3c19d832f0072 0x1ec0478095003a 0x4ac03482e5005a) (w 0x24015820d14ea 0x6c00cc025000e 0x6c172802c8037 0x1c0048019013a)))) (q (q (q (w 0x6443680128033 0x203400080070012 0x1e00380090032 0x1d52004c053177e) (w 0x6c47b68cb50b3e 0x3cc0708b75086a 0x265c4bc80a30042 0x2740d2803b003e)) (q (w 0x292c09e8007035e 0x4e004802702ca 0x36457f82270149 0x3cc1dd8ddd148e) (w 0x6ac0098cc1177e 0x2466881651496 0x1c00f80270076 0xec431084f68013))) (q (q (w 0x219c72a80990046 0xc021802f0d12 0x1bc24c801f103a 0x1c00480210a62) (w 0x1d82009c00110da 0x4c43f80670a4a 0xc03786890086 0x219c00f8869103a)) (q (w 0x2401085310ffe 0x44c48001000e 0x2c24c8c008003 0x1440f80bf0abe) (w 0x7c00185c500be 0x1c0108cc100d2 0x24000820d14ea 0x3a001c007177e))))))))) (q (q (q (q (q (q (q (w 0x40048003013a 0x2001c3570003 0xe6c0004005856e 0x261cc8000800f) (w 0x2005c2490001 0x564000400f82ba 0x660aa80008027 0x200dc15b0001)) (q (w 0x55c000401d872a 0x861b58000803f 0x2011c36f0001 0xdc400040258742) (w 0xae11d8000804f 0x2016c3970001 0xe7c000402f8576 0x10e1ce80008073))) (q (q (w 0x2022ca490001 0x2fc400040498266 0xe0018d58809b 0x2027c9a10001) (w 0x64400040519aaa 0x15e701800080a7 0x202cc7690001 0x38c4000405d8746)) (q (w 0x186720800080bf 0x2033ce390001 0x3494000406f953e 0x1d64ae800080e3) (w 0x203bcf1f0001 0xffc00040799e4a 0x1fe163800080fb 0x2040c9b90001)))) (q (q (q (w 0x33f400040838dca 0x2562528000811b 0x204cc5cb0001 0x381c000409f96de) (w 0x28e69980008143 0x2052cf810001 0x3ec00040a98cc6 0x2be56680008157)) (q (w 0x2058c2150001 0x66c00040b79346 0x2ee17880008173 0x205ecbbb0001) (w 0x261c00040bf8a3e 0x32651e80008187 0x2068ccdb0001 0x15dc00040d9900e))) (q (q (w 0x376375800081b7 0x206fc6510001 0x12ac00040e18bda 0x39e42d800081c7) (w 0x2063c0c70001 0x27dc00040418082 0x1b6036800081d7 0x2049c0930001)) (q (w 0x1dec00040ed822e 0x3ce764800081e3 0x207ac2110001 0x84c00040f7840e) (w 0x3ee1fa800081f3 0x207fc2430001 0x2b840fc4001808e 0x2c2028c051008f))))) (q (q (q (q (w 0x2082080c3390402 0x1b641e0886916fa 0x19b401f41038e3e 0x3642b38083013e) (w 0x159c06c41058ace 0x77404d8050820f 0x14602480eb004e 0x41608280d10016)) (q (w 0xb601680b900fd 0x25e418c80010051 0xb4000cee319de 0x159c03680d90b82) (w 0x2de448a402d8016 0x17c0c3891d0eb6 0x1dc05080d51aae 0x1ec04d82930f12))) (q (q (w 0x1540238dd11bde 0x15609e80c3014e 0xb402a800100d9 0x25dc08280d10016) (w 0x41c016c05b0003 0x379c071807680ab 0x120c48a80c480bf 0x126c5a080ad086a)) (q (w 0x27745e08a5708f6 0xa45be81090da2 0x3b8c6778edb0a32 0xb40058051027a) (w 0x6000805501a2 0x62409e807b01f5 0x44bb402d830a 0x2d1c2438be48003)))) (q (q (q (w 0x8402687150536 0x1b2028c31900f2 0x15600580e101ca 0x7aa03bc00112ee) (w 0x3b203cc013003e 0xcbc05840a18ace 0x40401582790802 0x1de0508076815b)) (q (w 0x22601580f70111 0xe600a803900c1 0x600080770155 0x28c4f980b30aad) (w 0x274713826d017e 0x2c048809f1456 0x3ea030c0010ace 0x1de04880c9012e))) (q (q (w 0x25e204bc3190149 0x2a2428740a393e6 0x2c04284350146 0x1c7c04b89e9013a) (w 0x26244ce87670eb6 0x18403b8019027a 0x155c23d800b00da 0x4048809d017e)) (q (w 0x1bc02880f48123 0x1d341e240518cba 0x2a2406d8301113e 0x244557805111d6) (w 0x1b40428ae1086a 0x6409e8989013a 0x1dc00d8bd70506 0x146005800100c2)))))) (q (q (q (q (q (w 0x38402a800301f5 0xe0288001013a 0x146000809d01f5 0x11ec02d8a8912fd) (w 0x2fc0428557086a 0x4f4001809d0016 0x4028800f0032 0x9ac5eb401992ee)) (q (w 0xcbc05080590912 0x3c00d8c130112 0xc00c810100a2 0x330406c40018002) (w 0x2001c0010ace 0x285c06440199982 0xd607d827b006a 0x2d1a028c0030016))) (q (q (w 0x12407d805104ee 0xe001800b004e 0x9e677809712f1 0x146117822904f5) (w 0xb9c21c811101dd 0x5c401880fd03f2 0x21402780db15be 0x61c03d80f915c2)) (q (w 0x2c09e8001005a 0xc00c80d900be 0x149430d402d81a2 0x3b6c0138033003a) (w 0x288c38a83730016 0xb4368891d14ae 0x2c0368003027a 0xf431c40278032)))) (q (q (q (w 0x843c48b470136 0x2c0008027009a 0x2efc77180d10032 0x156c2ab40198002) (w 0x4068809d017e 0x352418140198032 0x1c6f3807d0402 0x3640058021004a)) (q (w 0x3cc03a802104de 0x2ac2b3809f019e 0x2c00c80010076 0x2540218298804f) (w 0x3c01d8b74805b 0x6400080030036 0x2427e4001804e 0x2a400a40038086))) (q (q (w 0x471780eb016e 0x18c0e240198016 0xa5451481cb004f 0xe45e98d4900a2) (w 0x20c00c8001004a 0x2dc06980cd01d6 0x62a018c08d0016 0x2f3a019c1090282)) (q (w 0x21a443f87bb051a 0x2ab42928da28073 0xcc4108ac9106e 0x22c13d81fb0072) (w 0x5600a802d04d6 0x1bfc06b89c704c1 0x15543d8866e805b 0x14c40168821106e))))) (q (q (q (q (w 0x49400a81ed01ba 0x23c01480170a8a 0x3ec03d80c70536 0x2dc075808306e6) (w 0x64005808d0062 0x8c1358034802b 0x2d1a00bc0150016 0x12400b8121040a)) (q (w 0x2c00a808d000a 0xf2c02e40058002 0x17d469d40159c5e 0x2408482830502) (w 0x10c04a800300e2 0x1fe2001c3730132 0x2b2441b8aad152a 0x9403f40099042))) (q (q (w 0x7c00981eb0f12 0x5e04781ca8027 0x29c0098007008e 0x46e580050176) (w 0x192c06040198016 0x13405e8057168e 0x6200fc0810042 0x79c6f380cb004e)) (q (w 0x1940478d4900a2 0x28a4003804700fa 0x4c00f80a70176 0x2c00280011b96) (w 0xfc00a868e800f 0x9ac0358b448033 0x86140827b011e 0x2bc56f81190531)))) (q (q (q (w 0x295c2f388ac804b 0x61c01c86d101ae 0x192c012807b011e 0x240c18021040a) (w 0xa400c803f002a 0xdcc00380e90116 0x372c0368013003e 0x2c002813d0002)) (q (w 0x3b3a002c00101e2 0x83476582c31d5e 0x1040178b46800f 0x14003820d0016) (w 0x7400140058002 0x1d6c1e08c1a8007 0x32e43a487410e3e 0xfec377865909a6))) (q (q (w 0x11ac14180450ba6 0x1ee42d48bd30806 0x23c1b9800300ce 0x3ec04180ff0d12) (w 0x16c0768073007e 0x2c00080050052 0x12640a087aa8007 0xf044f080b4800f)) (q (w 0x1c58a88211052 0x23c1b98a890052 0x20c344804b00f6 0x16c039803f01f6) (w 0x72a001c003000a 0x1fc34483b70702 0x16c039803f0026 0x1e001800b000a))))))) (q (q (q (w 0x1a240398017015d 0x1d5452f4009807e 0x2a2403982830206 0x2402d803f0d12) (w 0x1400f83730052 0x1c03c813d0016 0x9ac03f40038006 0x1ee4039829900d6)) (q (w 0xa0413d8087006e 0x140058003041e 0xe00080f10002 0x23404180531925) (w 0x16c080827b0022 0x2c419783d5015a 0xc0008005041a 0xdc06f898a800f))) (q (q (w 0x65c0738735007e 0x1c09e806504d2 0xa0c03d830f00d2 0xcbc1ea80ad04f6) (w 0xc10680050162 0x2b7c01140038002 0x2c240f44005813a 0x6c00780010056)) (q (w 0x24c01580050006 0x3c4001c0010006 0xc05540018002 0xd0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h80 h87 h95 h103 h107 h117 h120 h123 h125
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3945,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z948 87),(R u98 (R Z1745 u66 66) 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4050,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2028,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z524,(R Z4154 u120 120),Z524,Z524⟩,Z1381,(R Z2270 u107 107),Z3578⟩,⟨(R (R Z745 u16 16) u31 31),Z1509,(R u55 Z2601 55),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3966,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z985 18),(R u34 Z1815 34),Z3003⟩,⟨⟨Z357,Z4071,Z357,Z357⟩,Z1247,(R (R Z2111 u107 107) u109 109),Z3333⟩,⟨(R Z563 u107 107),Z1407,(R u45 Z2337 45),Z3620⟩,⟨(R u80 Z805 80),Z1536,Z2664,Z3864⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,Z1057,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4096 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R u98 Z2157 98),Z3434⟩,⟨(R u45 Z622 45),Z1436,(R u127 Z2418 127),Z3716⟩,⟨(R u80 Z821 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R u103 Z1985 103),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,(R u82 Z1316 82),Z2231,Z3493⟩,⟨(R Z666 u109 109),(R (R Z1473 u31 31) u61 61),(R Z2511 u53 53),Z3761⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1689 65) 98),(R u55 Z2866 55),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3950 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u103 Z1778 103),Z2968⟩,⟨⟨(R u103 Z333 103),Z4056,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1199,(R u103 Z2041 103),(R u127 Z3296 127)⟩,⟨⟨Z531,(R Z4162 u120 120),Z531,Z531⟩,(R Z1391 u123 123),(R u45 Z2285 45),Z3593⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1515,(R u55 Z2613 55),Z3839⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R u98 Z1828 98),Z3015⟩,⟨⟨(R Z377 u16 16),Z4076,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1256,(R u34 Z2119 34),Z3341⟩,⟨Z581,Z1414,Z2343,Z3637⟩,⟨(R u80 Z809 80),Z1541,Z2682,Z3874⟩⟩,⟨⟨⟨Z172,(R Z3995 u107 107),Z172,Z172⟩,(R u117 (R u87 Z1064 87) 117),(R u34 Z1918 34),Z3110⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1286,Z2174,Z3452⟩,⟨Z632,Z1440,(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨(R u80 Z826 80),(R u80 Z1646 80),(R Z2776 u53 53),Z3911⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R u103 Z1995 103),Z3214⟩,⟨⟨Z489,Z4139,Z489,Z489⟩,(R u82 Z1329 82),Z2236,Z3505⟩,⟨Z671,(R Z1494 u95 95),Z2541,Z3765⟩,⟨(R u82 Z902 82),(R u34 Z1719 34),(R Z2885 u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3957 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z1799,Z2990⟩,⟨⟨(R u87 Z340 87),(R Z4061 u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1211 87),(R Z2063 u120 120),Z3317⟩,⟨⟨Z543,Z4166,Z543,Z543⟩,Z1395,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3604⟩,⟨(R u80 Z755 80),Z1527,(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3977 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),Z3085⟩,⟨⟨(R u80 Z399 80),(R Z4082 u107 107),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1264,(R u34 Z2132 34),Z3385⟩,⟨(R Z591 u16 16),Z1425,Z2368,Z3644⟩,⟨(R u80 Z813 80),Z1547,(R u117 Z2732 117),Z3881⟩⟩,⟨⟨⟨Z194,Z4002,Z194,Z194⟩,(R u18 Z1077 18),(R u98 Z1936 98),Z3115⟩,⟨⟨(R u65 Z443 65),(R Z4116 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨Z645,Z1444,(R (R Z2461 u16 16) u64 64),Z3737⟩,⟨(R u18 (R u1 Z833 1) 18),(R u80 Z1651 80),(R u117 Z2789 117),Z3916⟩⟩,⟨⟨⟨Z244,Z4041,Z244,Z244⟩,(R u82 Z1121 82),(R (R u103 Z2005 103) u119 119),Z3221⟩,⟨⟨Z512,(R Z4145 u120 120),Z512,Z512⟩,(R Z1362 u31 31),Z2247,Z3525⟩,⟨(R Z694 u16 16),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u82 Z909 82),(R u98 Z1731 98),(R (R Z2933 u59 59) u61 61),(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3961,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z974 18),(R u34 Z1810 34),Z2995⟩,⟨⟨(R u103 Z344 103),Z4065,(R u103 Z344 103),(R u103 Z344 103)⟩,(R Z1234 u120 120),(R u45 Z2076 45),Z3324⟩,⟨Z555,Z1401,(R u45 Z2332 45),Z3616⟩,⟨Z763,Z1532,Z2647,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1046 u23 23) u53 53),(R u117 (R u103 Z1881 103) 117),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1271,(R u98 Z2145 98),Z3417⟩,⟨(R u80 Z608 80),Z1429,Z2374,Z3670⟩,⟨(R u80 Z817 80),Z1606,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4010 u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R Z3121 u123 123)⟩,⟨⟨(R u65 Z450 65),(R Z4121 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),Z2227,Z3467⟩,⟨Z652,Z1453,(R u80 Z2479 80),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),(R u55 Z2860 55),Z3920⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4046 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u87 Z1167 87),(R (R u103 Z2010 103) u119 119),(R Z3227 u125 125)⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),Z2266,Z3561⟩,⟨(R u80 Z710 80),Z1503,(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),Z2947,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3946,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u87 Z949 87),Z1746,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u87 Z329 87),Z4051,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1182,Z2031,(R u127 Z3291 127)⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,(R Z1388 u95 95),(R Z2271 u107 107),Z3579⟩,⟨(R (R Z746 u16 16) u47 47),Z1510,Z2604,Z3833⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3967,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z986 18),Z1824,Z3004⟩,⟨⟨Z363,Z4072,Z363,Z363⟩,Z1248,(R (R Z2112 u107 107) u109 109),Z3335⟩,⟨(R Z564 u107 107),Z1411,(R u45 Z2338 45),Z3632⟩,⟨(R u80 Z806 80),Z1538,Z2665,Z3866⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,(R u117 Z1058 117),(R u34 Z1911 34),(R Z3097 u64 64)⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R u98 Z2158 98),Z3437⟩,⟨(R u45 Z628 45),Z1437,(R u127 (R u103 Z2428 103) 127),Z3718⟩,⟨(R u80 Z822 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2753,Z3905⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),(R u103 Z1986 103),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4135,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1319 82),Z2232,Z3495⟩,⟨(R Z667 u109 109),Z1478,(R Z2513 u53 53),Z3762⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1692 65) 98),(R u55 Z2869 55),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z960 87),(R u103 Z1779 103),Z2977⟩,⟨⟨(R u87 Z334 87),Z4057,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1200,(R u103 Z2042 103),(R u127 Z3297 127)⟩,⟨⟨Z534,(R Z4163 u120 120),Z534,Z534⟩,(R (R Z1392 u95 95) u123 123),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3595⟩,⟨(R (R Z750 u31 31) u47 47),Z1516,Z2623,Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3973,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u98 Z1836 98),Z3016⟩,⟨⟨(R Z378 u16 16),Z4077,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1259,(R u34 Z2125 34),Z3352⟩,⟨(R Z587 u16 16),Z1421,Z2345,Z3639⟩,⟨(R u80 Z810 80),Z1542,Z2693,Z3875⟩⟩,⟨⟨⟨Z184,(R Z3996 u107 107),Z184,Z184⟩,(R u117 (R u87 Z1065 87) 117),(R u34 Z1922 34),Z3111⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1287,(R (R Z2191 u47 47) u59 59),Z3456⟩,⟨(R u45 Z633 45),Z1441,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3730⟩,⟨(R u80 Z827 80),Z1647,(R Z2778 u53 53),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),(R u103 Z1997 103),Z3216⟩,⟨⟨Z491,Z4140,Z491,Z491⟩,(R u82 Z1332 82),Z2240,Z3506⟩,⟨Z678,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R u82 Z903 82),(R u34 Z1723 34),Z2912,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3958,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,(R u34 Z1800 34),Z2991⟩,⟨⟨(R u103 Z341 103),Z4062,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u87 Z1213 87),Z2064,Z3318⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,Z1398,Z2329,Z3613⟩,⟨(R u80 Z757 80),Z1528,(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z1850,Z3086⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,Z1265,(R u34 Z2134 34),Z3395⟩,⟨(R u80 Z592 80),Z1426,Z2369,Z3651⟩,⟨(R u80 Z814 80),Z1548,(R u117 Z2733 117),Z3895⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4005,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R Z3118 u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z4117 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2223,Z3463⟩,⟨Z646,Z1445,(R u80 Z2465 80),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),(R u80 Z1652 80),(R Z2805 u120 120),Z3917⟩⟩,⟨⟨⟨Z249,Z4042,Z249,Z249⟩,(R u87 Z1156 87),(R (R u103 Z2007 103) u119 119),(R Z3224 u125 125)⟩,⟨⟨Z513,(R Z4146 u120 120),Z513,Z513⟩,(R (R Z1363 u31 31) u59 59),Z2261,Z3553⟩,⟨(R Z695 u16 16),Z1500,(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R u82 Z910 82),(R u98 Z1732 98),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z3962,Z88,Z88⟩,(R u18 Z981 18),(R u34 Z1811 34),Z2997⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4066,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,Z1235,(R u45 Z2077 45),Z3325⟩,⟨(R Z560 u107 107),Z1403,(R u45 Z2333 45),Z3617⟩,⟨Z768,Z1533,Z2652,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z1051 87),(R u117 (R u103 Z1894 103) 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4091,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,(R u98 Z2148 98),Z3418⟩,⟨Z615,Z1430,Z2375,Z3690⟩,⟨(R u80 Z818 80),Z1617,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),(R u98 Z1944 98),(R Z3122 u123 123)⟩,⟨⟨(R u65 Z452 65),(R Z4122 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),Z2228,Z3488⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),(R u80 Z2481 80),Z3758⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),(R u55 Z2862 55),Z3921⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2011,(R Z3228 u125 125)⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,Z1369,Z2267,Z3572⟩,⟨(R u80 Z713 80),Z1504,Z2594,Z3824⟩,⟨Z917,(R u98 Z1739 98),Z2948,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3947,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u87 Z950 87),Z1756,Z2965⟩,⟨⟨(R u103 Z330 103),Z4052,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1196,(R Z2034 u39 39),(R u127 Z3293 127)⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),(R Z2274 u107 107),Z3589⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1513,(R u55 Z2606 55),Z3835⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3968,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),(R u98 Z1826 98),Z3007⟩,⟨⟨Z372,Z4073,Z372,Z372⟩,Z1251,(R (R Z2116 u107 107) u109 109),Z3337⟩,⟨Z565,Z1412,(R u45 Z2339 45),Z3633⟩,⟨(R u80 Z807 80),Z1539,Z2670,Z3868⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3991,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u117 Z1059 117),(R u34 Z1916 34),Z3108⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1283,(R u98 Z2160 98),Z3439⟩,⟨Z630,Z1438,Z2435,Z3719⟩,⟨(R u80 Z824 80),(R (R Z1632 u16 16) u64 64),Z2767,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),(R u103 Z1988 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4137 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),Z2233,Z3496⟩,⟨(R Z668 u109 109),Z1479,(R u117 Z2525 117),Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1694 65) 98),Z2872,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 Z961 87),(R u103 Z1791 103),Z2978⟩,⟨⟨(R u103 Z335 103),Z4058,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1202,(R u103 Z2044 103),(R u127 Z3300 127)⟩,⟨⟨Z539,(R Z4164 u120 120),Z539,Z539⟩,(R (R Z1393 u95 95) u123 123),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3596⟩,⟨(R u80 Z752 80),Z1520,Z2624,Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u98 Z1837 98),Z3017⟩,⟨⟨(R u80 Z384 80),Z4078,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1260,(R u34 Z2128 34),Z3355⟩,⟨(R Z588 u16 16),Z1423,Z2355,Z3641⟩,⟨(R u80 Z811 80),Z1545,(R Z2696 u120 120),Z3878⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3999,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u117 Z1069 117),(R u34 Z1924 34),Z3112⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨(R u45 Z634 45),Z1442,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3733⟩,⟨(R u80 Z828 80),(R u80 Z1648 80),(R u117 Z2787 117),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4037,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R u103 Z1999 103),Z3218⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,Z1337,Z2241,Z3521⟩,⟨Z690,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z2921,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u34 Z1801 34),Z2992⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4063,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,(R u87 Z1214 87),(R u45 Z2065 45),Z3319⟩,⟨Z546,Z1399,(R u45 Z2330 45),Z3614⟩,⟨(R u80 Z759 80),Z1529,(R (R Z2645 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1852,Z3087⟩,⟨⟨Z406,Z4086,Z406,Z406⟩,Z1267,(R u34 Z2135 34),Z3399⟩,⟨(R u80 Z597 80),Z1427,Z2370,Z3654⟩,⟨(R u80 Z815 80),Z1551,(R u117 Z2736 117),Z3896⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4006,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u98 Z1938 98),(R Z3119 u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4118 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),Z2224,Z3464⟩,⟨Z647,Z1446,(R u80 Z2468 80),Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1654 u95 95),(R u63 (R u55 Z2811 55) 63),Z3918⟩⟩,⟨⟨⟨Z262,Z4043,Z262,Z262⟩,(R u87 Z1158 87),(R (R u103 Z2008 103) u119 119),(R Z3225 u125 125)⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,(R (R Z1364 u31 31) u59 59),Z2262,Z3559⟩,⟨(R u80 Z700 80),Z1501,(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨(R u82 Z912 82),(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z982 18),(R u34 Z1812 34),Z2998⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R Z4068 u107 107),(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,Z1236,Z2088,Z3327⟩,⟨(R Z561 u107 107),Z1404,(R u45 Z2335 45),Z3618⟩,⟨(R Z776 u95 95),Z1534,Z2655,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1052 87),Z1905,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4092,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1274,(R u98 Z2151 98),Z3430⟩,⟨Z618,Z1432,(R Z2377 u109 109),Z3697⟩,⟨(R u80 Z819 80),(R (R Z1628 u31 31) u64 64),(R (R u117 Z2749 117) u119 119),Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R u98 Z1948 98),Z3177⟩,⟨⟨Z455,(R Z4123 u107 107),Z455,Z455⟩,(R u18 Z1306 18),Z2229,Z3489⟩,⟨Z658,(R (R Z1470 u31 31) u61 61),Z2482,Z3759⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),(R u55 Z2863 55),Z3923⟩⟩,⟨⟨⟨Z302,Z4048,Z302,Z302⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2025,Z3229⟩,⟨⟨Z521,Z4151,Z521,Z521⟩,Z1370,Z2268,Z3574⟩,⟨Z722,Z1507,Z2597,Z3826⟩,⟨Z926,(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3948,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R Z1769 u39 39),Z2966⟩,⟨⟨(R u87 Z332 87),(R Z4054 u107 107),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1197,(R u103 Z2039 103),(R u127 Z3294 127)⟩,⟨⟨Z530,Z4157,Z530,Z530⟩,(R (R Z1390 u95 95) u123 123),(R u45 Z2283 45),Z3591⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1514,(R u55 Z2607 55),Z3837⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3970 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u98 Z1827 98),Z3010⟩,⟨⟨(R Z374 u16 16),(R Z4075 u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1254,Z2117,Z3339⟩,⟨Z575,Z1413,Z2341,Z3635⟩,⟨(R u80 Z808 80),Z1540,Z2681,Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3992,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u87 Z1063 87),(R u34 Z1917 34),Z3109⟩,⟨⟨(R u1 Z426 1),Z4099,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,(R u98 Z2163 98),Z3451⟩,⟨(R u45 Z631 45),Z1439,Z2446,Z3722⟩,⟨(R u80 Z825 80),Z1643,Z2768,Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R u103 Z1993 103),(R Z3203 u64 64)⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,(R u82 Z1325 82),Z2235,Z3498⟩,⟨(R Z669 u109 109),Z1490,Z2538,Z3764⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1695 65) 98),Z2875,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z962 87),(R Z1796 u107 107),Z2989⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4059,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,(R u87 Z1210 87),(R u103 Z2046 103),(R Z3316 u120 120)⟩,⟨⟨Z541,Z4165,Z541,Z541⟩,Z1394,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3602⟩,⟨(R u80 Z754 80),Z1525,Z2636,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3975,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u98 Z1839 98),Z3071⟩,⟨⟨Z395,(R Z4081 u107 107),Z395,Z395⟩,Z1262,(R u34 Z2131 34),Z3384⟩,⟨(R Z590 u16 16),Z1424,Z2367,Z3642⟩,⟨(R u80 Z812 80),Z1546,(R Z2699 u120 120),Z3879⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4000,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u98 Z1932 98),Z3113⟩,⟨⟨(R u65 Z441 65),(R Z4115 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨(R u45 Z638 45),Z1443,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3735⟩,⟨(R u80 Z829 80),(R u80 Z1649 80),(R u117 Z2788 117),Z3915⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4039 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R u103 Z2002 103),Z3220⟩,⟨⟨Z501,Z4142,Z501,Z501⟩,Z1341,Z2242,Z3524⟩,⟨(R Z693 u16 16),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 Z907 82),(R u98 Z1730 98),Z2922,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z971 18),(R u34 Z1802 34),Z2994⟩,⟨⟨(R u87 Z343 87),Z4064,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u87 Z1216 87),(R u45 Z2070 45),Z3321⟩,⟨Z550,Z1400,(R u45 Z2331 45),Z3615⟩,⟨Z761,Z1530,(R (R Z2646 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R (R Z1875 u39 39) u53 53),Z3091⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1268,(R u34 Z2137 34),Z3412⟩,⟨(R u80 Z598 80),Z1428,Z2371,Z3661⟩,⟨(R u80 Z816 80),Z1552,(R u117 Z2745 117),Z3897⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4009 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R Z3120 u123 123)⟩,⟨⟨(R u65 Z449 65),(R (R Z4120 u107 107) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1302 18),Z2226,Z3465⟩,⟨Z650,Z1447,Z2478,Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),Z1659,(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3919⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u87 Z1161 87),(R (R u103 Z2009 103) u119 119),(R Z3226 u125 125)⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R (R Z1366 u31 31) u59 59),Z2265,Z3560⟩,⟨(R u80 Z701 80),Z1502,(R u98 (R u82 Z2586 82) 98),Z3821⟩,⟨(R u82 Z914 82),(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3965,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),(R u34 Z1813 34),Z3001⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,Z1242,Z2100,Z3328⟩,⟨(R Z562 u107 107),Z1406,(R u45 Z2336 45),Z3619⟩,⟨(R u80 Z804 80),Z1535,Z2656,Z3863⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,(R u117 (R u87 Z1053 87) 117),(R u34 Z1906 34),(R Z3095 u59 59)⟩,⟨⟨(R u1 Z417 1),(R Z4095 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,(R u98 Z2154 98),Z3432⟩,⟨Z621,Z1433,(R u127 (R u103 Z2416 103) 127),Z3706⟩,⟨(R u80 Z820 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1093 18),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u18 Z1308 18),Z2230,Z3491⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),Z2488,Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),(R u55 Z2865 55),Z3924⟩⟩,⟨⟨⟨Z305,Z4049,Z305,Z305⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2026,(R u127 Z3251 127)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,Z1375,Z2269,Z3575⟩,⟨Z724,Z1508,(R u55 Z2600 55),Z3829⟩,⟨(R Z940 u23 23),(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
