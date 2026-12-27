import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772698647) (lf 120960977617098) (lf 9664692240)) (node (lf 1253401) (lf 68723839311925) (lf 15504007335) (lf 102266258800686)) (node (lf 1876149) (lf 14027399367) (lf 132507057660081) (lf 15436636262)) (node (lf 4058562945234340462606) (lf 133605361361107) (lf 4722929499901061333084) (lf 4058562945234340462606))) (node (node (lf 84122371432583) (lf 35737953558569) (lf 121510733389981) (lf 133051108442136)) (node (lf 120409073885339) (lf 4362592303) (lf 9150666052579048063144) (lf 105565330604086)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1099011914909499570) (lf 128657222615126)) (node (lf 62126769446957) (lf 16443416725) (lf 8658067569) (lf 62126769446957))) (node (node (lf 1187983) (lf 106115288703129) (lf 123709823844560) (lf 126454307012636)) (node (lf 10335993998) (lf 12953518256) (lf 129758144315562) (lf 13087752250)) (node (lf 32438747504683) (lf 114362766901390) (lf 1990839) (lf 128657893703776)) (node (lf 106114751733905) (lf 14430036119) (lf 3326245) (lf 106114751733905))) (node (node (lf 936845489248239752) (lf 4501284809600976371738) (lf 1876195) (lf 14362632278)) (node (lf 352291) (lf 1876169) (lf 7584211047) (lf 15369502784)) (node (lf 7315365933) (lf 14027399313) (lf 16711884985) (lf 136354877866086)) (node (lf 1089971177462849698) (lf 136904298930377) (lf 85771570872336) (lf 1089971177462849698)))) (node (node (node (lf 1105927) (lf 279253966913847318) (lf 1810525) (lf 100065759117336)) (node (lf 119309428007049) (lf 106115557187765) (lf 1908841) (lf 117659421818926)) (node (lf 56628540153895) (lf 14564335817) (lf 132506990543024) (lf 16107724912)) (node (lf 96218744414351) (lf 1089990970819895490) (lf 1056891) (lf 96218744414351))) (node (node (lf 900812294652502150) (lf 66524279136297) (lf 995415378645057692) (lf 10940022812)) (node (lf 3394471143134332141580) (lf 1581121) (lf 1925227) (lf 119858981978166)) (node (lf 3825606697) (lf 15906480331) (lf 66528306159669) (lf 14362312790)) (node (lf 106114751783085) (lf 423386749323591750) (lf 8658034785) (lf 106114751783085))) (node (node (lf 11745222791) (lf 136902151184553) (lf 1859683) (lf 136349911810076)) (node (lf 10335993998) (lf 680003) (lf 68727060930667) (lf 12483076154)) (node (lf 58827831894059) (lf 1712209) (lf 1117025763931635894) (lf 15033401440)) (node (lf 8855234388183685070992) (lf 53332287348761) (lf 3227973) (lf 8855234388183685070992))) (node (node (lf 116560313385109) (lf 103366643826858) (lf 1892455) (lf 1876003)) (node (lf 1400995) (lf 1026937276964864194) (lf 7449927727) (lf 133053792796736)) (node (lf 12685025453) (lf 132506252353741) (lf 8389615707) (lf 136355146301546)) (node (lf 4094074931) (lf 9150593986187843240136) (lf 102264245534736) (lf 4094074931)))) (node (node (node (lf 13355786375) (lf 12416639155) (lf 68725987057749) (lf 13087473688)) (node (lf 972878684850667656) (lf 103916399599773) (lf 66528037642313) (lf 15369355310)) (node (lf 100617059377319) (lf 14564270217) (lf 67627817787443) (lf 16644595832)) (node (lf 96218677297294) (lf 14832804051) (lf 1007727) (lf 96218677297294))) (node (node (lf 95118293082253) (lf 66524816023577) (lf 6376087639) (lf 105563585773596)) (node (lf 121508719730843) (lf 4722659250934311747616) (lf 4501501009324950503466) (lf 126456051843126)) (node (lf 15637749927) (lf 14027432077) (lf 1103514964915290292) (lf 126458467762266)) (node (lf 97318524493969) (lf 423386199232135190) (lf 8657838145) (lf 97318524493969))) (node (node (lf 97316511015049) (lf 9150449853405433594008) (lf 133606435250403) (lf 12214255651)) (node (lf 35736342732817) (lf 1728707) (lf 68727060930605) (lf 131953878499386)) (node (lf 129205167038635) (lf 62128917192777) (lf 576527280542384216) (lf 16241279077)) (node (lf 63225610018867) (lf 66526963769369) (lf 3162467) (lf 63225610018867))) (node (node (lf 10268893319) (lf 1548349) (lf 495453140528185382) (lf 16107462768)) (node (lf 1384611) (lf 13490512007) (lf 62129856716849) (lf 14362894422)) (node (lf 15906349229) (lf 123709085524113) (lf 8255332411) (lf 16107143280)) (node (lf 12685058227) (lf 4501428942933745877066) (lf 119856431841296) (lf 12685058227)))) (node (node (node (lf 11208417415) (lf 1515577) (lf 123709890978005) (lf 15369175064)) (node (lf 50031738724379) (lf 851282596235411612) (lf 132506789404841) (lf 133052584837166)) (node (lf 100617059360903) (lf 15772262603) (lf 549502383035138098) (lf 123159664394326)) (node (lf 26941189333009) (lf 16443449557) (lf 909375) (lf 26941189333009))) (node (node (lf 9731956871) (lf 106115288719513) (lf 4722803383716721393696) (lf 119857237147676)) (node (lf 990895282651873428) (lf 106115490054320) (lf 130307900137643) (lf 136351656640566)) (node (lf 12416524425) (lf 14027415695) (lf 2040023) (lf 136354072559706)) (node (lf 132503030849681) (lf 14564384919) (lf 3350935) (lf 132503030849681))) (node (node (lf 792713258540826760) (lf 33539064487979) (lf 827491) (lf 1597475)) (node (lf 53328528744465) (lf 1679555) (lf 132507057873069) (lf 13087801408)) (node (lf 1053944578930204834) (lf 16174948557) (lf 16712114409) (lf 1876092)) (node (lf 92487031319405306755432466) (lf 123709622509721) (lf 3342701) (lf 92487031319405306755432466))) (node (node (lf 12282159239) (lf 68723839311931) (lf 15638257863) (lf 16644333688)) (node (lf 1482921) (lf 8486466154191170060422) (lf 4722875450107926020144) (lf 15033983072)) (node (lf 61026049810471) (lf 1728595) (lf 68727732084797) (lf 61026049810471)) (node (lf 16443187381) (lf 121510733439179) (lf 128652524994576) (lf 16443187381))))) (node (node (node (node (lf 1335431) (lf 30239992635415) (lf 120960977617050) (lf 85772107743256)) (node (lf 119307280507017) (lf 68723839311917) (lf 127008828350631) (lf 105564793733166)) (node (lf 1026919682631073954) (lf 14564270279) (lf 132506789224625) (lf 15704342595)) (node (lf 97318524510375) (lf 133605361377491) (lf 4722929499901061333052) (lf 97318524510375))) (node (node (lf 92919001325703) (lf 35737953558553) (lf 123709890928797) (lf 136349643374616)) (node (lf 14698373275) (lf 4228341815) (lf 8855486620552901755048) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 2007157) (lf 131955757547606)) (node (lf 62125695672337) (lf 1761367) (lf 8658067553) (lf 62125695672337))) (node (node (lf 11745239183) (lf 136902151184565) (lf 15101296856) (lf 128653330300956)) (node (lf 1261718) (lf 1597507) (lf 1062978719843958954) (lf 117660227125306)) (node (lf 58827026571307) (lf 13960298638) (lf 1892567) (lf 131956428636256)) (node (lf 132504104607913) (lf 972895731106496662) (lf 3277107) (lf 132504104607913))) (node (node (lf 3422740499) (lf 103916399648923) (lf 1908965) (lf 14630469667)) (node (lf 417827) (lf 1745101) (lf 7584210991) (lf 126456722931776)) (node (lf 11879686315) (lf 16175079633) (lf 1121530463204868280) (lf 15436054630)) (node (lf 1089973376486105250) (lf 123709622395033) (lf 10939924496) (lf 1089973376486105250)))) (node (node (node (lf 9597689991) (lf 279253416822489110) (lf 68725987057755) (lf 102264782405656)) (node (lf 828746454143238280) (lf 106115557187757) (lf 66528037642343) (lf 119858445107246)) (node (lf 30239724199943) (lf 15638077641) (lf 132506722107568) (lf 16241279043)) (node (lf 96768768688294) (lf 1089990970954113218) (lf 1056879) (lf 96768768688294))) (node (node (lf 900812294652559497) (lf 66524279136281) (lf 1008927826794610844) (lf 95667980976156)) (node (lf 86322065875085) (lf 35738356260921) (lf 59930565173323) (lf 123157516910646)) (node (lf 7046897705) (lf 13758980237) (lf 68727597867093) (lf 123159932829786)) (node (lf 97318524526737) (lf 3468384250458863616022) (lf 8658034753) (lf 97318524526737))) (node (node (lf 1433743) (lf 136902151184537) (lf 63229100089443) (lf 10469998620)) (node (lf 18143888220177) (lf 811075) (lf 68726792478797) (lf 15369453626)) (node (lf 58827026554891) (lf 62128917192781) (lf 2039929) (lf 15436914790)) (node (lf 8855301943827363070096) (lf 66526426882073) (lf 3293509) (lf 8855301943827363070096))) (node (node (lf 116560313417877) (lf 103366643826842) (lf 61029808136231) (lf 1876131)) (node (lf 1466531) (lf 1630279) (lf 1974385) (lf 136352327729216)) (node (lf 11879686285) (lf 123709085556881) (lf 8389615675) (lf 15704490090)) (node (lf 7852171315) (lf 9150562459341049888920) (lf 105562780467216) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 12416639143) (lf 68725987057741) (lf 117657945423896)) (node (lf 972878684850651272) (lf 106115557138589) (lf 66528037642281) (lf 126455514972206)) (node (lf 96218610196615) (lf 15638012041) (lf 549502933931933778) (lf 1015875)) (node (lf 1450033) (lf 16443416787) (lf 1007711) (lf 1450033))) (node (node (lf 112161729937549) (lf 106115288719541) (lf 1843297) (lf 10469531676)) (node (lf 121508719730837) (lf 4722659250934311682080) (lf 4501501008774590709802) (lf 128655075131446)) (node (lf 12416589993) (lf 15906611405) (lf 1117027413064843444) (lf 128657491050586)) (node (lf 132503030849705) (lf 14564384979) (lf 3162371) (lf 132503030849705))) (node (node (lf 114908697059465) (lf 9150418326558640242840) (lf 8634112179769926238370) (lf 12215148598)) (node (lf 53328528777233) (lf 1859779) (lf 110016382146554406048989228) (lf 133053390143546)) (node (lf 129205167055019) (lf 62127843385361) (lf 576527280542384184) (lf 16242221170)) (node (lf 32439284424723) (lf 123709622509781) (lf 3309923) (lf 32439284424723))) (node (node (lf 12282175639) (lf 35738222026805) (lf 495452590436827174) (lf 16241279011)) (node (lf 1417379) (lf 15503909063) (lf 62129722695761) (lf 14630469699)) (node (lf 1433647) (lf 132505178546321) (lf 8255266907) (lf 136355683172466)) (node (lf 16443154611) (lf 4501428942933745877018) (lf 123154966773776) (lf 16443154611)))) (node (node (node (lf 13355901063) (lf 35737953558581) (lf 123709890977997) (lf 126454038577176)) (node (lf 50031738707987) (lf 864795044384964764) (lf 136905372803273) (lf 136351119769646)) (node (lf 127005875364007) (lf 129207314784459) (lf 16443662563) (lf 14362124374)) (node (lf 35737416622097) (lf 14564368533) (lf 778303) (lf 35737416622097))) (node (node (lf 96216999387271) (lf 136902151184567) (lf 4722803383716721328160) (lf 123155772080156)) (node (lf 990895282651873420) (lf 106115490054320) (lf 129207851638955) (lf 12214829110)) (node (lf 15637881001) (lf 14027382927) (lf 2039991) (lf 14630748250)) (node (lf 106114751766673) (lf 14430134471) (lf 3178789) (lf 106114751766673))) (node (node (lf 936828446616682632) (lf 4501284810151336230954) (lf 860261) (lf 1335363)) (node (lf 53330676293657) (lf 1745091) (lf 1067481769849749676) (lf 117660629778496)) (node (lf 1053944579064422562) (lf 14027432081) (lf 16712114361) (lf 128658296356966)) (node (lf 102816619602099) (lf 136904298930389) (lf 3252619) (lf 102816619602099))) (node (node (lf 14429642887) (lf 68723570860085) (lf 15638257831) (lf 1015843)) (node (lf 1876137) (lf 5436416071) (lf 4722875450107657584688) (lf 1876035)) (node (lf 4058562945784431853606) (lf 63228026216531) (lf 68727731888189) (lf 4058562945784431853606)) (node (lf 12685058197) (lf 121510733439131) (lf 131951059927056) (lf 12685058197))))) (node (node (node (node (lf 1597575) (lf 279253966913945638) (lf 120960977551514) (lf 10939990040)) (node (lf 101715094446217) (lf 68723839311901) (lf 15503777959) (lf 11677491246)) (node (lf 1368103) (lf 15638012103) (lf 132506990739664) (lf 15705071722)) (node (lf 97318524510351) (lf 981902380739748034) (lf 4722929499901061201980) (lf 97318524510351))) (node (node (lf 110512261177481) (lf 66524816023607) (lf 123709890863261) (lf 10201563160)) (node (lf 119859250954395) (lf 4228341807) (lf 9150634525732254580904) (lf 13087719478)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 68727597867123) (lf 133055269191766)) (node (lf 62126769446953) (lf 52232641470487) (lf 8658067521) (lf 62126769446953))) (node (node (lf 11745222791) (lf 136901614280857) (lf 15101296848) (lf 131951865233436)) (node (lf 1261710) (lf 581699) (lf 129207784521898) (lf 119859250413626)) (node (lf 58827831877675) (lf 13960265870) (lf 1892535) (lf 133055940280416)) (node (lf 132503030800529) (lf 1777753) (lf 3326269) (lf 132503030800529))) (node (node (lf 99516339658901) (lf 103916399583387) (lf 1941733) (lf 14631067738)) (node (lf 811043) (lf 1876173) (lf 7449960551) (lf 128655746220096)) (node (lf 12684992683) (lf 15101206673) (lf 8389615731) (lf 131957099724906)) (node (lf 1482805) (lf 136904298930329) (lf 95667175669776) (lf 1482805)))) (node (node (node (lf 10134560903) (lf 101717107957927) (lf 53332555816989) (lf 105563317338136)) (node (lf 972861642219094152) (lf 106115557187741) (lf 66527500755017) (lf 123156980039726)) (node (lf 56628540203047) (lf 14027399305) (lf 1085497268139327664) (lf 16241942642)) (node (lf 96768768688270) (lf 1744981) (lf 1056863) (lf 96768768688270))) (node (node (lf 15944059559947) (lf 66524816023605) (lf 6510338139) (lf 100066027552796)) (node (lf 103914386186389) (lf 35738222010417) (lf 4501501009324950700106) (lf 12214640694)) (node (lf 11879653543) (lf 14832771277) (lf 68727597867061) (lf 14630559834)) (node (lf 132503030849709) (lf 423386749323591702) (lf 8657969249) (lf 132503030849709))) (node (node (lf 1187857) (lf 7084382990303170461848) (lf 106993846205060452603936802) (lf 11677319203)) (node (lf 35736342732825) (lf 1630403) (lf 68726792478765) (lf 126456320278586)) (node (lf 102816082665643) (lf 53331750395921) (lf 66528306077753) (lf 15705350250)) (node (lf 1466419) (lf 66526963769429) (lf 3342661) (lf 1466419))) (node (node (lf 1237015) (lf 103366643761306) (lf 495453140528414790) (lf 15436374118)) (node (lf 1859747) (lf 56630687883271) (lf 62129856946257) (lf 12885917760)) (node (lf 15906250925) (lf 132505178579089) (lf 8255332459) (lf 133057014022256)) (node (lf 4094107701) (lf 9150593986187843141784) (lf 13087408144) (lf 4094107701)))) (node (node (node (lf 11208351879) (lf 12416639127) (lf 68725987057693) (lf 119856968712216)) (node (lf 1269787) (lf 106115557073053) (lf 136905372803303) (lf 128654538260526)) (node (lf 127005338443943) (lf 1663051) (lf 549502933931933746) (lf 1597564)) (node (lf 35737416622125) (lf 14295916693) (lf 1007679) (lf 35737416622125))) (node (node (lf 112161730035853) (lf 101717107974297) (lf 53332555800657) (lf 13087506460)) (node (lf 846763051944411276) (lf 4722659250934043246624) (lf 130307900334283) (lf 131953610063926)) (node (lf 11879653513) (lf 14832738445) (lf 2040051) (lf 131956025983066)) (node (lf 106114751783057) (lf 119311441748119) (lf 3285391) (lf 106114751783057))) (node (node (lf 114910844559503) (lf 9150449853405433495704) (lf 8929260084949279064226) (lf 12483584058)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 136351925076026)) (node (lf 837765199746654370) (lf 62128917192721) (lf 576527280542253112) (lf 16643981413)) (node (lf 63225878470707) (lf 123709622509769) (lf 3244397) (lf 63225878470707))) (node (node (lf 14429659287) (lf 35738222026797) (lf 15638257891) (lf 16241680498)) (node (lf 1482915) (lf 14430036103) (lf 4722875450107926216784) (lf 14631329882)) (node (lf 61026184060971) (lf 132506252353681) (lf 8255266875) (lf 16241361010)) (node (lf 12685090997) (lf 4501428942933745811482) (lf 15369109520) (lf 12685090997)))) (node (node (node (lf 13356032135) (lf 31339772813337) (lf 123709890977949) (lf 128653061865496)) (node (lf 12550643867) (lf 4362592315) (lf 136905372803241) (lf 11677958190)) (node (lf 127005338427527) (lf 15772377291) (lf 16309313747) (lf 15369683030)) (node (lf 62126769446959) (lf 16443482325) (lf 576527829895462974) (lf 62126769446959))) (node (node (lf 9731956871) (lf 101717107875993) (lf 4722803383716452892704) (lf 10469810204)) (node (lf 990895282651824268) (lf 12953551032) (lf 129758144512202) (lf 105565599039546)) (node (lf 15637749897) (lf 13624729743) (lf 1990887) (lf 15369764960)) (node (lf 132504104607917) (lf 118211661586583) (lf 3260709) (lf 132504104607917))) (node (node (lf 936845489248256140) (lf 4501284810151336230938) (lf 893029) (lf 1597603)) (node (lf 53330676293649) (lf 1679561) (lf 1080994217999302828) (lf 119859653066816)) (node (lf 4094042157) (lf 15101206729) (lf 16712016089) (lf 131956831289446)) (node (lf 133603213615283) (lf 123709622493337) (lf 3187075) (lf 133603213615283))) (node (node (lf 14429905047) (lf 68723570860077) (lf 128108608413863) (lf 1335420)) (node (lf 1482925) (lf 5973352521) (lf 132507057856721) (lf 1876163)) (node (lf 4058562945784431853582) (lf 50033618214931) (lf 68727329366109) (lf 4058562945784431853582)) (node (lf 16443220149) (lf 121510733373595) (lf 133050571571216) (lf 16443220149))))) (node (node (node (node (lf 13020446854) (lf 279253966913945622) (lf 120410617757850) (lf 95667712540696)) (node (lf 119309428007061) (lf 95507501207548606221221916) (lf 1044962122311188646) (lf 13087653934)) (node (lf 30239724216359) (lf 13490512009) (lf 132506990739632) (lf 16107044931)) (node (lf 97318524477583) (lf 1089988771796639938) (lf 4722929499900524331068) (lf 97318524477583))) (node (node (lf 900812294115631238) (lf 31339772715033) (lf 1008927827197329612) (lf 10469269532)) (node (lf 1286173) (lf 4228309039) (lf 9150666052578913616040) (lf 117659958689846)) (node (lf 1384489) (lf 14832738507) (lf 66528306159701) (lf 136353804124246)) (node (lf 62126769446929) (lf 52232641372183) (lf 8658034801) (lf 62126769446929))) (node (node (lf 1171591) (lf 106115288604825) (lf 15101264080) (lf 133051376877596)) (node (lf 1228942) (lf 614467) (lf 1941613) (lf 123157785346106)) (node (lf 32438747488267) (lf 13557612686) (lf 1761463) (lf 136354475212896)) (node (lf 132504104607889) (lf 66526963769431) (lf 3350935) (lf 132504104607889))) (node (node (lf 117108525703317) (lf 102816351084699) (lf 2007269) (lf 15033720928)) (node (lf 1368227) (lf 1876181) (lf 7449960495) (lf 131954281152576)) (node (lf 15906218155) (lf 16174948497) (lf 8389615723) (lf 133056611369066)) (node (lf 3825639475) (lf 136903761928345) (lf 100065222246416) (lf 3825639475)))) (node (node (node (lf 11208302727) (lf 101717107957911) (lf 68725718605853) (lf 10201096216)) (node (lf 972878684850667668) (lf 103916399665309) (lf 66527500754985) (lf 11677769774)) (node (lf 56628540137479) (lf 15638143177) (lf 1990771) (lf 16643981379)) (node (lf 96768768655502) (lf 14564368595) (lf 1056831) (lf 96768768655502))) (node (node (lf 24740957921293) (lf 66524816023593) (lf 6510338135) (lf 102265050841116)) (node (lf 103914386186381) (lf 4722659250934311747632) (lf 4501501009324950700074) (lf 15369420854)) (node (lf 12416524455) (lf 15906513101) (lf 134706483601589) (lf 15369715802)) (node (lf 106114751783081) (lf 423386749323493398) (lf 8657969217) (lf 106114751783081))) (node (node (lf 97316511015053) (lf 9150449853405433594024) (lf 106994141370980030466244642) (lf 11678277678)) (node (lf 53328528777241) (lf 1663171) (lf 68727060930637) (lf 128655343566906)) (node (lf 129204361732267) (lf 62127843418129) (lf 66527500640313) (lf 16108003440)) (node (lf 32439284441139) (lf 66526963769417) (lf 3318163) (lf 32439284441139))) (node (node (lf 47832447000599) (lf 102816283967642) (lf 495453140528414758) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 62129856946225) (lf 14362001475)) (node (lf 12684992653) (lf 132506252353737) (lf 8255332443) (lf 136355548954736)) (node (lf 12416622771) (lf 1794139) (lf 117657408552976) (lf 12416622771)))) (node (node (node (lf 13355835527) (lf 828762948696850582) (lf 68725718556701) (lf 123155503644696)) (node (lf 32437539397651) (lf 864795044787683500) (lf 132506789404873) (lf 131953073193006)) (node (lf 100616656707719) (lf 14698520779) (lf 549502933931802674) (lf 119861129461846)) (node (lf 35737416622121) (lf 14832836821) (lf 909407) (lf 35737416622121))) (node (node (lf 1171471) (lf 106115288719529) (lf 4722803383716721393744) (lf 117658213859356)) (node (lf 990878240020267148) (lf 106115557171377) (lf 130307900334251) (lf 133053121708086)) (node (lf 15637815465) (lf 14027415751) (lf 2040039) (lf 133055537627226)) (node (lf 132504104607919) (lf 14564384967) (lf 3293443) (lf 132504104607919))) (node (node (lf 114910844559497) (lf 1531963) (lf 8929278099347788546210) (lf 12886237248)) (node (lf 35736342700049) (lf 1646787) (lf 132507057873101) (lf 12483264570)) (node (lf 1053937981860438178) (lf 15101206733) (lf 576527279736946744) (lf 16644874360)) (node (lf 63225610002451) (lf 136904298930391) (lf 3309933) (lf 63225610002451))) (node (node (lf 100615582834823) (lf 35738222026781) (lf 128108608643271) (lf 16643981347)) (node (lf 1417385) (lf 15503777927) (lf 4722875450107926216752) (lf 15033172035)) (node (lf 61026184060967) (lf 8855446076609772716176) (lf 8255135803) (lf 16644014200)) (node (lf 12416622741) (lf 4501428942383386017818) (lf 126453501706256) (lf 12416622741)))) (node (node (node (lf 7305658333200028598407) (lf 66524279136309) (lf 121510733455517) (lf 131951596797976)) (node (lf 14698127515) (lf 4362592311) (lf 132506789159081) (lf 102266795671606)) (node (lf 127005875298439) (lf 1053962173263995074) (lf 16309313715) (lf 126458199326806)) (node (lf 62125695688721) (lf 14832803989) (lf 8658067577) (lf 62125695688721))) (node (node (lf 11745239183) (lf 136901614297241) (lf 123709890961617) (lf 15369207836)) (node (lf 10403111055) (lf 12953551024) (lf 129758144512170) (lf 12482797626)) (node (lf 1400875) (lf 13960298694) (lf 1990871) (lf 126458870415456)) (node (lf 132503030833297) (lf 14430134423) (lf 3309861) (lf 132503030833297))) (node (node (lf 936845489248256136) (lf 4501284810151336165402) (lf 958565) (lf 14362001443)) (node (lf 1335331) (lf 1745097) (lf 7584211051) (lf 123158187999296)) (node (lf 7315267629) (lf 16174948553) (lf 16712016057) (lf 133056342933606)) (node (lf 837769598330101922) (lf 136903762026649) (lf 83572547584016) (lf 837769598330101922))) (node (node (lf 963870386017198214) (lf 68723570860061) (lf 15504007367) (lf 100067235512366)) (node (lf 1876141) (lf 7047094345) (lf 132507057856689) (lf 15435874371)) (node (lf 4058562945784431820814) (lf 120410953392339) (lf 68727329366077) (lf 4058562945784431820814)) (node (lf 1499191) (lf 120410684874907) (lf 136349106503696) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de60cf81a70d05 0x1de42f2819d0bd5 0x1dee18482e88ef3 0x1df61a383010685) (w 0x1a4a3bfc77909f5 0x1a5a3c0c75d09c6 0x1e063c084e109d2 0x11ca3c1c19b0569)) (q (w 0xf4430d4785821a 0x1d0c1e8861e8f0f 0xd6c1a147898ede 0x1d843c3873e8f17) (w 0x1e360d382b48f0f 0x19fa3c7c48b0aa1 0x17da3c8c2a1053e 0x16723c9c75d06aa))) (q (q (w 0xc74200479589c2 0xb3c16984bc8f2f 0x1e6e192877a8f33 0x37421e479d868a) (w 0xd6c1b082e88f3f 0x1e860a9819086b7 0xad23d1c10d02f5 0x1c406347a5833a)) (q (w 0x1ea624485508f4f 0x1eae1aa80d90879 0x1b123d6c2a50d05 0x1a7a3d7c5730aea) (w 0x1d723d8c29d053e 0x1c5a3d9c4df09ca 0x1caa3dac42d085e 0x1ed63da87190862)))) (q (q (q (w 0x1dfa3cec79d068d 0x5240be477f8916 0xa8414e868082fb 0x17bc17985f68f6f) (w 0x1eee07580068f73 0xaba3dec3650689 0x7e429947bf84f2 0xa940ce817a8f83)) (q (w 0x1f1624585568f87 0x7bc0ef47c78b3e 0x1f2e13c82b08f93 0x1e6a3e6c3630a09) (w 0x100c2218445071e 0x90408147cf880a 0x1f4e1f184468fa3 0x111a3eac1b70581))) (q (q (w 0x1d406347d786c6 0x1f6e03a80c28fb3 0x1d435347dd8d12 0x3123efc0c300e6) (w 0x198400347e18096 0x1d404647e38de2 0x12c33f47e587b2 0x1a9432980068fcf)) (q (w 0x1fae14e82b28fd3 0x111a3f6c1c30581 0x15a436b47ef86de 0x16943a447f18d8a) (w 0x1b0432a80068fe7 0x1bd433280068feb 0x1fe63ed87b48fef 0x1fee39d84310e51))))) (q (q (q (q (w 0x1ff633e8715000d 0x1ffe36c8657000d 0x200633386f9000d 0x1732401c1690531) (w 0x20162e082d50b72 0xcfa403c35d05d1 0x106c403480985e6 0x202e0b682be900f)) (q (w 0x62a3e8c2470fa1 0x12c345480d8236 0x200421787e2901f 0x204e06180751023) (w 0x82240ac04b0d19 0x10bc36d48178432 0x12c34448198dbe 0xba240dc815085e))) (q (q (w 0x10c4354481d86ae 0x10c4397481f8d4e 0x19ac00348218e3a 0x1002411c2e90cd7) (w 0x1cea412c2cf05a2 0x82a413c749085a 0x1cc045482983aa 0x6a415f482b8472)) (q (w 0x1a9c1128726905b 0xf1c35c482f8db6 0x1d1a418c6ab0d4e 0x20ce35586df044a) (w 0x40a41ac04b0191 0x19843448289035e 0x20de0b486c30e3a 0x19f434e81a90205)))) (q (q (q (w 0xa2c3e848398eb2 0x20ee34f86af0ca6 0x1a0241ec04b0319 0x1a7c3e882a70352) (w 0x161241fc6550d96 0x16d42e148418aca 0x1a720ecc5bd03b2 0x40a2dac839035e)) (q (w 0x40a2dec71d0cc2 0x16d22e1c7590cfa 0x170241cc6bb054e 0x9a22dcc0ef0b72) (w 0x10bc36145c182c6 0x28c3fb48438d8e 0x211e0a9818a908b 0x12c424c2a70d05))) (q (q (w 0xa7c3f3484b8d42 0x1fa2426c84b0542 0x21463ff884f853e 0x12fa429c1b70575) (w 0x167c375485588a2 0xdec1f948578b4a 0x216e1b1877090b3 0x21762d1859f0e8d)) (q (w 0xd5c1a183270889 0x6f415f485f8096 0xe7c059806a90c3 0xb3417c40b383f6) (w 0xb3c19382e890c7 0x1cca432c445067e 0x1ebe3d786cf0aee 0x219e38084e10e11)))))) (q (q (q (q (q (w 0x110a434c35710c9 0x1aa435c0930166 0x30c1cd81fb015a 0xaf4039882b10d6) (w 0x46c0c8482b8472 0x9e413b864a90d7 0x21be2b2859c90db 0x9de32382770da5)) (q (w 0x21c631582850d39 0x21ce3278687000d 0x1292091c0e70245 0x21d628485070616) (w 0x21de27284e10ec9 0x21e614481db04d1 0x21ee184830f0a15 0x21f63b284e70d2d))) (q (q (w 0x21f427184df0d29 0x1a241e3869a90fb 0x1a34273874090ff 0x1d24207872a9103) (w 0xcbc26e48838c76 0xb8c1bb488588ca 0x6c400488785be 0x22260638447068a)) (q (w 0x9441298133057d 0x15522adc1f90ab6 0x163427c488b8a4a 0x822446c4c90b2e) (w 0x84c355888f80de 0x22340c9818f020a 0x10bc02582190b36 0x31c0388006911b)))) (q (q (q (w 0x1be41e586171123 0x10bc02586670e8e 0x225617b83449127 0x225e33386f91121) (w 0x226610c87c70e7d 0x226417783ed1111 0x185c4468349068a 0x1d1c1d18893112e)) (q (w 0x562444c42f0096 0x640c78191035a 0x224410a80a300fe 0xac2446c0c7018a) (w 0x22343a14893850a 0xe8c3da804b1112 0x1d043a486670df2 0x52412f4889885e))) (q (q (w 0x18ec44bc27f111b 0x254051809f0d8e 0x94244cc59b0b26 0x94a128c25501f2) (w 0x31212ac0f701fa 0x1d241d187b51132 0x10bc444868d0e82 0x166c2c687829113)) (q (w 0x22761e585549137 0x2224408c0471021 0x78413448898746 0x22860ea825c913f) (w 0x164c28a48a384fe 0x1d0439f844b114b 0x229e3a387490a4a 0xd141a38325063d))))) (q (q (q (q (w 0x22ae26484ae9153 0x4fc0ab81b70e86 0x165c2c982b704d2 0x1d0a456c7410cce) (w 0x22be26384c90a0e 0x7d4129813b0b06 0x95445682bf04e2 0x1cfc22585930b1a)) (q (w 0x1d1c3a485250e82 0x229c0ea86c7039a 0x1aac29f87450a86 0x22b644487190a8e) (w 0x1f4414585c1057d 0x7340ea86c7115a 0x150c39e8667114e 0x14fc3a285470d56))) (q (q (w 0x22aa2e0c8890e32 0x18ea3e8c5970b26 0x16341578285013a 0x22b60c9826b0b36) (w 0x7d445687bf0d8d 0x64c099824f03de 0x1b7c10c859b0b1a 0x21d2456c7190a8e)) (q (w 0x1d0c26388af0276 0x165c2c987d1095e 0x27414d47d18e7a 0x9bc0fa824f01ee) (w 0x4fc3e848af84d2 0x7340ea86c7115e 0x112c2e088ad114e 0x14fc355873f0e8a)))) (q (q (q (w 0x1d243a085470a86 0x30a2e0c8890e32 0xcbc26d47d18146 0x3ec09d850b0a0e) (w 0x22b624584f4914f 0x12c0c748af8992 0xb3416883c29163 0x105414288409167)) (q (w 0x1aa40868730916b 0x226e06e889a916f 0x22d245cc3790a25 0xf442aa48b58b1a) (w 0x22f626485809177 0x164c45fc1d50a29 0x230e17a83469183 0x2094203809f0855))) (q (q (w 0xb3c16882d905b6 0x28c4608654918b 0x94c292844b1026 0x194c336866f0cea) (w 0x231400380f101ea 0x11c2e0842d0fee 0x231e29f85430a8e 0x1f8a464c1f50531)) (q (w 0x231e0238889118e 0x324465c07b000d 0x233e1a48344919b 0xd64468c46509b5) (w 0x1d7a469c50b0a0e 0x1c9246ac5430a7e 0x235e46a871f0a7a 0x22be2cb858d115d))))))) (q (q (q (q (q (q (w 0x1a2246cc27f04bd 0x1c8431b8843112e 0x56403d80190322 0x28c04f8255000e) (w 0x31c0628215012a 0x2224463859b0b26 0x151c1294215918a 0x3c407a866111b7)) (q (w 0x237e46580c691bb 0x23860f781f504d5 0x85644488dd0429 0x224406380750cc1) (w 0x231c44488c5042a 0x1f6445d8614842b 0x1ed429f87370a4a 0x8642c688c7042a))) (q (q (w 0x237a10ac5c1085a 0x1ff22e0c67d0e2a 0x1ca42e0867d808e 0x1a10ac889042a) (w 0x1c9c46f85c1808e 0x222410a86790e22 0x210c4518636842b 0x164c04a80a3013e)) (q (w 0x161a444c7b50b36 0x222406248a384fe 0x14ec39287290d4e 0x222610a85390a6a) (w 0x414086818f0d19 0x23762cd8209118f 0x1a34363810d1051 0xadc0b181a9113e)))) (q (q (q (w 0x185c081806f11ba 0x1cf4355873f0e8a 0x924444842f0cce 0x8642cd824b0486) (w 0x85429a85370a76 0x238e05180c49113 0x16343df88e58d8e 0x8640c988e78b36)) (q (w 0xe9c23948e9885e 0x112c47488c711ba 0x1d04355873f0e8a 0x8642cb842f0e92) (w 0x1ed429a85370a76 0x85429c88891032 0x36c4488612874f 0x78413548dd8cc2))) (q (q (w 0x9e436180a311c2 0x2374158866104e2 0x20641d387190e52 0x8642cd858d1112) (w 0x1ed446285350a76 0x6021d3c2150a72 0x165c145889f027e 0x5240c048898b36)) (q (w 0x40c4448843113f 0x226c40c82430492 0x1a9c08680410bde 0x1c6438e86610e42) (w 0x8642cd85970e3e 0xdc29a85370a76 0x227a40dc5391036 0x55a444c59b0b2e))))) (q (q (q (q (w 0x2376135826f02ca 0x10bc474c0471001 0x85610a83a71036 0xe8c3da80a311b9) (w 0x17742d943a78cce 0x16ce07780010b76 0x17a20a1c1430296 0xe42f8414b8082)) (q (w 0x52c13780a3108a 0xb0436e414b885a 0x4fc0e6826f0146 0x1b0432a85c09037) (w 0x52c44d881b11d7 0x6040bf813f0326 0x8542cd85971112 0x23a421681cd006e))) (q (q (w 0x1c1433785c08297 0x142a0a5c14b1037 0x52c10248898672 0x193c003414b8b36) (w 0x203c462804b008e 0x52c40ac815085a 0x52c08688148297 0x145c1d282068297)) (q (w 0x1b1a1d2c59b0b26 0xe940e681d5074e 0x1c643a385250096 0x14f42a185370e8a) (w 0xe9e0a587490e7e 0x205633086f10b81 0x1c042e0489b885e 0x23be2a188ed8cda)))) (q (q (q (w 0x52e0a583a71136 0x1c7c29285370e4d 0x17021d3c8d70e52 0x23c62a386a50ca6) (w 0x52e21788150296 0x23a2479c10508e5 0x2304475414b8296 0xe6c03548eb8146)) (q (w 0x22c048828911eb 0xc4401348f7857a 0x1bd433285c091f3 0x23a421688eb11f7) (w 0x1704409860491d7 0x30a409c7f7118a 0x23ac40988fd8026 0x52c11588e9085a))) (q (q (w 0x23bc40a414b8896 0x52e474842f0296 0x204e3b085430e4d 0x204c29b85390e3d) (w 0x19e438885c09027 0x52c408853911d7 0x1da411286e48297 0x23ac292867c91df)) (q (w 0x23ae24e88d28cfb 0x19f447485391135 0x1c920a5c81b0296 0x1c9a33ec5350a72) (w 0x19f633e87730a7e 0x206e33a870d0b81 0x10bc0a588150a7e 0x1504392414b91d2)))))) (q (q (q (q (q (w 0x1ada47fc6a71137 0x23fe47f85470a7e 0x2052480c27f1081 0x23a4217814b11e2) (w 0x23a603c80068297 0x164c2c683a70b09 0x27c06248f18e52 0xa2c0b182ba9207)) (q (w 0x22ea482c15b02ae 0x52c06248bb8456 0x4344148724920f 0x7f40f886890a42) (w 0xffc0ac82990322 0xaf4160834702d2 0x166c036801b0032 0x240c3f180a30cc2))) (q (q (w 0x166c2c9888c9213 0x114c48480c6911b 0x105438e88f108d2 0x18dc394827f0cc2) (w 0x14942c248f19206 0x1a9c29d87271213 0x210c13f88f111fe 0x18dc20a89070146)) (q (w 0x164c2c687190e52 0x1ed448188c5042a 0x13242c348f18296 0x242e00d8344920f) (w 0xb040c8816902b1 0x28c0638019057a 0x199c3da8801018a 0x52c4788215085e)))) (q (q (q (w 0x149411583a4921b 0x14dc3a2874703aa 0x149428b490f8a7a 0x243e217890e9223) (w 0x32210ac2150581 0x244e3da80791132 0x52448787a30e7d 0x244c35588e30d8e)) (q (w 0x165c40082150326 0x185c3a087490b36 0x2314448890d0d1a 0x10bc333814b0f6a) (w 0x88c104421591e2 0x32403688918b36 0x2002478c7b50146 0x23c430b890d80e2))) (q (q (w 0x23c63da80a30192 0x634487c13f04bd 0x32404a88990d1a 0x1ed42cd8593121a) (w 0x231c47886c704f2 0x223a478c8190d56 0x23c430b89138446 0x1c6440c859b118e)) (q (w 0x58c0ac48c78d56 0x245600c80c691e3 0x226434649179002 0x199c47889170322) (w 0x1ed406282570e82 0x185c11188e69133 0x1b1c05180c9121a 0x52c46381931132))))) (q (q (q (q (w 0x1d2410a88190f6a 0x239244cc6ab0e82 0x20cc29283a503aa 0x14f429b87450e8e) (w 0x52c35588990e7e 0x1c643a482150f6a 0x20cc47480c69067 0x1ed4462814b0cce)) (q (w 0x1c9c29288b49067 0x10bc0ff853b11fe 0x644478818e9133 0x644468689116b) (w 0x1c4218279018e 0x198439080950146 0x85440c842f0e52 0x1ed4462814b1066))) (q (q (w 0x166c2c687ca842b 0x20ce0e682068f97 0x312446c1930569 0x64210ac14b042a) (w 0x22d4463c0e701d2 0x88c1128622916b 0x1dd422584b291cb 0x2302473c76b0ec6)) (q (w 0x19d432a844b0a4a 0x19e433786530cda 0xaea329c7fd000e 0x3dc07c81c30532) (w 0x3ac13786528cab 0x324466807b01d2 0x150c29c85470296 0x230646282150a7e)))) (q (q (q (w 0x28c329800311bd 0x14e42a3814b1182 0x231410a853f0a86 0x1b540a4869a8ca7) (w 0x19fc11286829183 0x2436051840291bf 0x1f6448bc8bb0c29 0x151c354858d1233)) (q (w 0x1cdc29c87390a4a 0x229248dc53f085a 0xbd4454491d8a4a 0x1ec40048a9800e) (w 0x1be433388a8923f 0x52c32988271236 0x9c42c2414b842a 0x194e0868208842b))) (q (q (w 0xba2333c22b0aa9 0xcfc26e88a986be 0x10141dd837f0666 0x754130437f880e) (w 0x6021ddc59b0b26 0x10242c0491b821a 0x231407485c09243 0x233607488c5119a)) (q (w 0x233437a85c10189 0xe1a466c0e9085a 0x248e20384050722 0x23343da86f1063a) (w 0x10bc0a583bb012a 0x248a466c50f027e 0x1bc4361831d0146 0x2496217814b0f6a)))))))) (q (q (q (q (q (q (q (w 0x1c18e80471185 0x2334492814b118a 0x2462493c0e90a1e 0x14942c68845008e) (w 0x246629c842d0e72 0x149448c87f9122d 0x249c41387390d8a 0x163446689250a72)) (q (w 0x1aa23fcc50f085a 0x230a413c7b50a8e 0x55400388c38096 0x12f40b3837f0146) (w 0x1abc466c455063a 0x245e07485470a86 0x63c40c81b71109 0x12c08c88990686))) (q (q (w 0x27c0aa87e30c6e 0x59c49282570e52 0x1a9c2a28455097a 0x245c18e871d01d2) (w 0x209c217850f118a 0x248c0a5842d0ff2 0x209c4628917063a 0x10b40a5850f0ff2)) (q (w 0xd7c40883428ff3 0x59c19984dd05d2 0x10141c0851d097a 0x52c18e88c5080e) (w 0x210c46c8636904f 0x209c04a80a3013e 0x164c38e87290e4a 0x10bc3fc813f0b36)))) (q (q (q (w 0x14fc3a988cc9133 0x3a40a588c51132 0x10bc3fc88d708d2 0x1ed429f87369133) (w 0x10b43fc8899119b 0xc7422a84c48ff3 0x18da44cc7530cea 0x27c20488431146)) (q (w 0x131c20384010146 0xc7426284c10a3a 0x231444c853f0e52 0x163446b8469119a) (w 0x10bc216814b0b26 0x22fc35348438ff2 0x11542348545074e 0x249418e84c50892))) (q (q (w 0x52c2c9871d0cc2 0x210c28787f9085e 0x118422a4661918a 0xc74262489981da) (w 0x19842a18899117f 0x143c3fc814b118a 0x11c06346619086 0x232c421c7f70ff3)) (q (w 0x199621686f50cca 0x1ed2466c4150b01 0x31a330c6610cca 0x11c3da8661123e) (w 0x160a332c6611002 0xc741a347b5898e 0x52c05f801b11b3 0x1fe433086651002))))) (q (q (q (q (w 0xdfa48bc6611002 0xc7426284bd02ce 0xdfe2a1853f1132 0x1be439e8665122e) (w 0xe9248cc6610296 0x248e0ea83a58a4a 0xe1a408c9191021 0x1be406483bf104e)) (q (w 0xe4440886610e7a 0x199448b8407080a 0x131428e8386904f 0x10141c88827077e) (w 0x198437c814b080e 0x245c40880c90cca 0x52e0a58665063a 0x63a330c2250569))) (q (q (w 0x54c0c64665803a 0x209e0ea82049023 0x158a48bc35509f5 0x14e435349198626) (w 0x89438849258a76 0x75428c49278db2 0x14dc29a84549253 0x15042a284549257)) (q (w 0x3a42e080c6925b 0x24be086817e8b83 0x822498c1d5040d 0x5a40c6493380da) (w 0x4b40c6493582ca 0x4b400c8124926f 0x21ca49cc18d0322 0x16249dc007118e)))) (q (q (q (w 0xd7c1a2493d8382 0x204c225867c927f 0x250e138825e9283 0x141245cc8b90805) (w 0x7341024945892e 0x2526051826e928f 0x101a4a5c4c70a09 0x1a4a6c2cf05a2)) (q (w 0x1064403494f8e22 0x25462218447100f 0x21ca4a9c3630881 0x31c4aac0470096) (w 0x256602387a692af 0x237613780e911b9 0x1e324adc31100c1 0x17ea3c6c59b0b1a))) (q (q (w 0x155a4aec6970336 0x6744ae495f8796 0x1de44ae496182e6 0x258e2c687c492bb) (w 0xd1a4b2c14902f5 0x25a63ff8967808e 0x165c341877912c9 0x8ac37549658b36)) (q (w 0x1b6448a800692d7 0x11c3ff496d8cae 0x3224b6c96d12df 0x13e24b8c0470032) (w 0x106c17449738992 0x25de20d840092eb 0x154a4bcc27f0c61 0xe5c174497b8916)))))) (q (q (q (q (q (w 0x25fe025834292fb 0x72a1ddc3bb0dd1 0x4dc252498181fa 0xba24c1c5050a12) (w 0x14224c2c3d307aa 0xf84174498786c6 0x262e18182e89313 0x21a24c6c5250a25)) (q (w 0xcf437082dd05c6 0x2614223498f818e 0x10c436d898f1323 0xce437086d90dba) (w 0x26141e1498f818e 0x263c1fe80c29327 0x52c0638339088a 0x26562638580931f))) (q (q (w 0x25d24cbc98f12d1 0x14942a949998832 0xd0c00b87fe9337 0x31a4c7c997131e) (w 0xcee4c789970676 0x13da4c7c10d08dd 0x163427d49978916 0x64c27d499d8b2e)) (q (w 0x195c36c88ca933f 0x14f41dd49a18676 0x1a0c08681490dc6 0x1b944b688b512ca) (w 0x195c47486a1063a 0xcec05f80950db2 0x10c436e80a30d7a 0x1b6c1b186e706ca)))) (q (q (q (w 0x2fc1a289a11032 0x1b6432b80070036 0xce406243bb8676 0x25bc1dd80c48caf) (w 0x1ffc00d89688777 0x13d219dc33b0776 0xd7440e43bb8992 0x101c05f83469033)) (q (w 0x1041a0481d859a 0x5c4405434186ca 0x12c1a3480b910a 0x23a61b1833e910b) (w 0x150c352810d0e01 0xd1c01b817f0a8e 0x21cc4748709033e 0x1bc41a085ed110a))) (q (q (w 0x1416686f50862 0x1f8a1a0c59b0b2e 0x1a4b2c7f70862 0xd02302c6110c0a) (w 0x7d415f4341859e 0x3f40e489698582 0x7c415e496d81f2 0x16ca4b7c7c903be)) (q (w 0x263a0e7c1cf03a6 0x7f429941d38916 0x74e2cb81d28a67 0x94a078c0f1000d) (w 0x263e15f82bd0266 0x110a4d0c36f05d1 0xfac4d1c447065a 0x13ea4d2c2dd05c6))))) (q (q (q (q (w 0x67c0bf49a78916 0x201407749a98bde 0x165c2c689a6900b 0xb040b482bc9357) (w 0x11141848442935b 0x26b409b81c8935f 0x1b0c21886c49363 0xb4440e83409367)) (q (w 0x10c43984341859e 0x10c4345481d8e3e 0x10c430a49b58d12 0x103c2c349b78c26) (w 0x26e62c9858d0992 0x26ee39184310e69 0xba2229c46108a5 0x1bb2012c0fb004a))) (q (q (w 0x10f24dec5a30b62 0x14d434d49bf86aa 0x270e18e833e9383 0x7ac28881d901dd) (w 0x7ae204843883b3 0x1112241c4831131 0x168c2ce451186d6 0x150c22a49c5885a)) (q (w 0x15dc42c44558a7e 0x224e2d28892938f 0x136a4e4c5ab0561 0x16bc2ce44db8666) (w 0x101c25d826e9397 0x70c28349cd8146 0x137c26484ac939f 0xc1c01449d18ace)))) (q (q (q (w 0xf7417440118022 0x1224285430787c6 0x8c415a85570326 0x26261ed898893a7) (w 0x136a4d0c3691341 0x2756285850502da 0x7ce0f981fd04d1 0x18402e800b0051)) (q (w 0x27660e8880493af 0x276e2b4840b07e9 0x167249bc9370321 0x1041a249dd8f02) (w 0x278603783ae93bf 0x278e1ef806f0c0d 0x10e24f2c59f0d39 0x102c21c49e787a2))) (q (q (w 0x27ae0e082c093d3 0x1602091c12d0245 0x105421c49ed8816 0x27c6205869c93df) (w 0xb524f9c28d0579 0x15ac2ce45cd8b9a 0x27de22484c493eb 0x11b24fcc78f0d2d)) (q (w 0x1a5c3c089fb8916 0x148c26389ec93fb 0x27da4ffc69d0ad2 0x27f434949f782ce) (w 0x28062b4859c93fb 0x110a501c22b0aad 0x1a4a502c399073a 0x110c34649f993f2))))))) (q (q (q (q (q (q (w 0x9fc04c825c940f 0x282e1a484f49413 0x28361a18017067d 0x2834507c349086d) (w 0x284e10c85529423 0xf41a382eb08d9 0x1a5c2458a0d06ee 0x27fe4ff868a88db)) (q (w 0x281a50ac3cb0ccd 0x1e5c1ce839913fe 0xd2450649ff873a 0x1a5c3c0848b09ea) (w 0x30a503c693098e 0x102c5084a1780e2 0x14d44da887f0d3a 0x1a2c34688730a7e))) (q (q (w 0x174c22789fc9423 0x172c1a285cf05d6 0xd2c2f282d5007a 0x1a141a4835106aa) (w 0x1a5c254868f0c9a 0x131c34b8781115a 0x864160434b8d26 0x286609d82c0889f)) (q (w 0x181a50dc1c30a16 0x286c34180db12b2 0x40c21b84390692 0x26d4348864f03ba) (w 0x287629f853510fe 0xaf434182790b0d 0x1a040ef87c903e2 0x136434e8569143a)))) (q (q (q (w 0x12d429089f10696 0x143c327868d1422 0x1a6c2a0838d098e 0x1a2c43989ff0a6a) (w 0x14d4503869a8697 0xd8c5064a0790e6 0xd2c4398a071423 0x287620783f4940f)) (q (w 0x9b404a809d0c56 0x1a442b484dd02e2 0x137250fc69d0d16 0x193c50f81df01fa) (w 0x280c3034a1f8d22 0x288600d80c69407 0x287c1b18955068a 0x14fc4da854105c6))) (q (q (w 0xc5425a84b90a42 0x21cc4ff834b140e 0x11b44fb84dc8697 0x11b634986910f02) (w 0x147c262826702a9 0x9fc134868093ef 0x27343404a0784e2 0x12dc50385870ad6)) (q (w 0x11b426c89f70a42 0x107c20c869d0c56 0x193c20384010812 0x14d434d82e3098e) (w 0x11b61a5887313fe 0x11b24e6c3c50885 0xd2e29e834b063a 0xd2e1a589e51381))))) (q (q (q (q (w 0xbe2236c0410bc9 0x14fc17cc33f141a 0xd2c174832f0652 0xd2e29e86910d0e) (w 0x1a024e0c42d07e1 0x148c3c749f78146 0x281e18a83f093ff 0xbe22e4c5c905a9)) (q (w 0x287e3438329065e 0xc542b4840b1381 0x13740b384c50d3a 0x282c22049c18d22) (w 0xe4434589c10d1a 0x287c1748381071e 0x1a4434b87810916 0x14741bc84c70d0e))) (q (q (w 0x14fc29e86930696 0x270629a869b13ca 0x181c50b809507e5 0x193c00383ad00de) (w 0x15a4344867f0d0e 0x1a32505c87f0816 0x1a2c4da8a0b12a6 0xba41c0838f0722)) (q (w 0x14d44e084d70d3a 0xd2c1bc85410a7e 0x232a1a5c6870d22 0x27da4e0c6870c9e) (w 0xc6417c49f78546 0x285e17488191417 0xb524bbc31b12ed 0x283c17c42d58b96)))) (q (q (q (w 0x1542507c3190b97 0x11b250fc48b0b4e 0xe40034a2381ba 0x3742f288cb018e) (w 0x10da465c6870c9e 0x2641fa4a258b52 0x15a44ee4a278aee 0x28a61b1898293bb)) (q (w 0x21ca515c2a30d01 0x1041bb4a2d8026 0x28c617c8347145f 0x1eda519c0d30871) (w 0x10643464a358146 0x1a244da842f0f2e 0x28964f88a24946f 0x273c28381bd0205))) (q (q (w 0x181c4ac80069473 0x28ee343864f0796 0x193c00389591405 0xe5c2234a038d0e) (w 0x280c33f4a3d888a 0x28ec29a869b0a82 0x1a5c245853f0d12 0x280e34985350d36)) (q (w 0x280a51dc4190f2d 0x14d41a586911452 0x28a64aa80c49407 0x28fe25f852104ce) (w 0x12ec137809513b5 0x27f41758a31062a 0x1a0451f84490a3e 0x150433f86870546)))))) (q (q (q (q (q (w 0x14fc29a869b05c6 0x2774501868d0696 0xa34135451f8d3a 0x28924fec09d13bb) (w 0x280c346887f0692 0x14d44c1853f0d36 0x147e28f86910696 0x1e5c18e84090b95)) (q (w 0x280c346887f0d0e 0x147c345853f0a6a 0x172e29f8a168a3f 0x280e34886870a3e) (w 0x27c634389f1141d 0xc6c200832d05f1 0x21fc34389f10d16 0x147c1748a030d1a))) (q (q (w 0x14d429f86870d22 0x52c51b8a168a3f 0x285a4f8c6870d22 0x147c3438691140a) (w 0x237a501c53f13e2 0x15442aa84891472 0x260c19282e90a5e 0x1a3443f89ff0d2e)) (q (w 0x148c28d84bd1406 0x1a1c348864f0a3e 0x1a6c2a086930696 0x279429f89f10a6a) (w 0x141228dc5350d36 0x14f428d451f892a 0x8ec51a86828a37 0xad2327c9f70cfe)))) (q (q (q (w 0xd943bf49ff8446 0xb4c44c477f8692 0x120e16684829133 0x78a229c0ed08a5) (w 0x39c09041e381d6 0xe1616883848243 0x115a298c4670a61 0x3ac0f0445781da)) (q (w 0xe26168838883c3 0x5620aac0e902a9 0x3a40ab415981d2 0xe1e168838682af) (w 0x4921c5c2d10715 0x3ac0ef412581ce 0x1f0623387c083bf 0xc7a0adc0e902b5))) (q (q (w 0xb3c3cd431f859e 0x128623184a08f37 0x129a251c4630945 0x119426e44a788c6) (w 0x129623184a489bb 0x25723e4c0eb0f91 0x3b4495495d8552 0x23c607488f09257)) (q (w 0x14ca496c0ed1259 0x3b422a4533873a 0x27de15389f688ab 0x134a26ac45d09a9) (w 0x39422644d388ba 0x113611c883a81cb 0x276a41dc5a91175 0x16b43d548bb885a))))) (q (q (q (q (w 0x1efe14e87be8f57 0x241241fc239107d 0x231c49c490581d2 0x19e633c894e918f) (w 0x26fa075c0eb12dd 0x16ac3c749398b5a 0xdfe4a6837e929f 0x271244bc56b112d)) (q (w 0x108c221496f8ad2 0x76622f81d8938b 0x50a22fc2a30415 0x10bc1d740e181c2) (w 0x276e2b483f08287 0x27a2501c5b10871 0x10b41f949e9885a 0x21a616e8868940b))) (q (q (w 0x2782507c5a510dd 0x16dc00049e18792 0x16de2dd80ee8003 0x1742077c5bf01dd) (w 0x176c2e445bb8bba 0x62e780008b7f 0x171216ac5cf05a9 0x39c00345c58b8e)) (q (w 0x3d607a800681cf 0x1a076c0ed000d 0x3a400340df81be 0x3ce079800681d3) (w 0x1a2e3c65b000d 0x19d400345c98cda 0x174633880068b9f 0x1a2edc629000d)))) (q (q (q (w 0x178c00345dd8cde 0xe0018102800f 0x392081c65d0205 0x19aa072c4590596) (w 0xb4c22944598dfa 0x115e23084568bc7 0x24b2314c2d31255 0x119c299465b85a6)) (q (w 0x115616984548a67 0x37a076c2d301d9 0xb0c2e340df8cb2 0x40e37e81028587) (w 0x173a2e3c7010b91 0x1c242e845c98e1a 0x174631a85da8b9f 0x1a2edc7050bb9))) (q (q (w 0x16943df40078bda 0x196615288968bbb 0x1f0a071c0e303b1 0x168c4f441d989c6) (w 0x19ae17288688cbb 0x110a336c431138d 0xba4337c391071e 0x19c628d86910d0e)) (q (w 0x1a1c33882e30b95 0x1a722e5c53d0d22 0x139424584f50992 0x1a5a2e5c5cb0d2a) (w 0x172e1a485cb06c6 0x3dc338c4a50a15 0x260c33ac8d102da 0x1a0c11d867e8f7f))))))))) (q (q (q (q (q (q (q (q (w 0xc3dd47c38546 0x225e272859c90d3 0x201217ec2fd1009 0x1fa246c48d091e) (w 0x9e43f5492b8026 0x24b603783ac8fd7 0x2e24e3c31705f1 0x1a4a512c28d013a)) (q (w 0x28f429a869b0b96 0x2794343869105d2 0xbe22e5c5350d36 0x1a1c2e5832d064e) (w 0xd5c22249e58a7e 0x3122e5c5cb13ca 0x21f42ce49e5812a 0x28d618f833e9463))) (q (q (w 0x1414285816d11a1 0x28e611882b0946f 0xafa51fc2830b71 0x10942884a41852a) (w 0x291614282b29487 0x21ca523c88d0a11 0x9040de8a498006 0x1a4415e82bf048e)) (q (w 0x29362b38a309497 0x11122e5c53d0b95 0x21c42c24a4f86c6 0x9c415f48718d06) (w 0xce44f283f494a3 0x294e34584bd062a 0x27c44c9807b01d1 0x12f425f833714a6)))) (q (q (q (w 0x1a5444c83911016 0xd243c084f50992 0x1a6420c868b0ade 0x1a7434b84090b96) (w 0x1dfc343869105d2 0x1a4c3c086970916 0xba23bfc69b06c6 0x1dfc3438691147a)) (q (w 0x264e0f082688eff 0xd940e480fd02c6 0xaf415f86810266 0x1024420827104fe) (w 0x14943bf85450c56 0xba4211869b0d3a 0x172c34c86870d22 0x15bc211840910e2))) (q (q (w 0x1a6c29284190d16 0xba434e85cb0d32 0xba451e86870d22 0x181a438c6870d22) (w 0xaf45258219113a 0x856292856f042a 0x237c06887911125 0x151434482150d06)) (q (w 0x10241ba85e50a86 0x85634e868b0c56 0x28f24f8c2190579 0x1a6c3bf8871042a) (w 0x1a4417484190846 0x8562e586990d0e 0x2540618a2d0189 0x1a241bd856f07e6))))) (q (q (q (q (w 0x102434c868b0a72 0x1a1c34882e90832 0x26d23bfc2150b96 0xba420c877f0a72) (w 0x85610a86870d22 0x1a4412182491491 0x21c61b18a3c8eff 0x1602516c193089d)) (q (w 0xfc61f885130956 0x12ae34087b70f85 0x13d23e1c09907e5 0x1e44394a53898e) (w 0x295e26384bc94ab 0x9e452cc09d0d01 0x29760b384dc94b7 0x298625e8a5f898a))) (q (q (w 0x27e210ac2150885 0x540734a638a4a 0x299e2b7859c94cb 0x199c33f854513f1) (w 0xf1434d869d0a4a 0xba410a83dd0c0e 0x172c34c86870d22 0x29a6207869c8ccf)) (q (w 0x1a72535c2310f89 0x21c41744a6d8a4a 0x199e33386870d22 0x58426982d50bad) (w 0x21c6531869c8baf 0x31a537c31d0809 0x149450f4a718072 0x29d601b834694e7)))) (q (q (q (w 0x1e3253bca0d10e5 0x13242c14a798462 0x29f609b8a1894f7 0xfda480c40f1201) (w 0x133c4024a7f812a 0x267c160480589a2 0x7224cfc2190a9a 0x2a0616082bd02d2)) (q (w 0x267e2a8899f0aad 0x2a0e0de828b057d 0xba433383db0429 0x1a7210ac6870d22) (w 0xc7453046678aca 0x2a1626c850694c3 0xaf24dcc2851371 0x4d40e44a878472))) (q (q (w 0x8e415e82c102d2 0x1a445244a899056 0x17662dc85d89493 0x154a545c5250b01) (w 0x2a3624984fb0252 0x232e4658a4b0d05 0x1604420816109a5 0xafa0b0c5bf0baa)) (q (w 0x90452444d3838e 0x142418585068b7f 0x2a3e22884bc8bab 0x1a1c17483810a35) (w 0xc6c25e4a918d22 0x14f4349431b89ae 0x2a56465843a9527 0x1a6254bc5251179)))))) (q (q (q (q (q (w 0x7c40f04a998a7a 0x25da54dc26f04da 0x11124bbc2e3070e 0x131c2864a9d9342) (w 0x12f40a884dc953f 0x2cc0494aa1898a 0x5441364aa3857a 0xf4c2214aa58516)) (q (w 0x125c51b4aa7953a 0x107c1744aa985ba 0x71c160441f8842 0x1794303824b0843) (w 0x35406980cf0d06 0x13141998a5c9557 0x135c25e4a5d897a 0xf9c1ef82e8955b))) (q (q (w 0x2ac612582c0955f 0x1dee1cb832d0ef5 0x1002559c4d70a09 0x7f42984ab5870e) (w 0x1a0c06e843a956f 0xb7c17182149573 0x2af61a4850a9577 0x2aa2559c9a11565)) (q (w 0xcb41744abf8612 0x16041a4894a9583 0x252e2058569086e 0x312561c28b0575) (w 0xb8c55a4ac58082 0xba2563ca6114ba 0xf7c2828ac989ae 0xd54303869707ce)))) (q (q (q (w 0x2b2e348868701b2 0x179402089c1018d 0x27c56249c181b2 0x36431585e5159b) (w 0xdec1d44acf819e 0x10452d80c48753 0xaf431585e50d06 0x10dc1388aab1596)) (q (w 0x141426385870872 0x278c1d64a5b878a 0x296c184835905d2 0x21bc27287810d2a) (w 0xf14348868706f6 0x278e34486930aca 0xf9c1ef89c705d1 0x2b3c21b86070692))) (q (q (w 0xf1434886870872 0xcfc18182f887bf 0x296e1c7879687cf 0x19fc4f183df0d15) (w 0x14ec29c855d0ac2 0x1a64346869d0a6e 0x278e18b8ab487bf 0x21ca565c16702a9)) (q (w 0xe4c3cb4acf807a 0xf244964393873a 0xd54069843a925b 0x2b1e18e8ac695a3) (w 0x29da569c78114cd 0x1a241bd856f140e 0x4d40134a078a72 0x256412580930582))))) (q (q (q (q (w 0x364315860700ce 0x2ae42f2843b1556 0xd641af85e505d2 0x281c1a48ad306ce) (w 0x281e34885370d0e 0x218a53bc31d14ed 0x288c1b0834712b2 0x181c55886830ef2)) (q (w 0x10dc21d81930792 0xd2429c868909f2 0x131c29b87810d2e 0x1a44314831d097a) (w 0x288e20f840486c3 0xe4c2b1877f1571 0xd7c27e85e505d2 0xd24197836106ce))) (q (q (w 0x12f4262816714ee 0x1a443148687063a 0x1a641ef8a070d16 0x225c34943618d1a) (w 0xd8434c86950ada 0x1ea44a543618a6e 0xe5c52d43938a4a 0x1ea62b28a8a87bf)) (q (w 0x21024a5c3191559 0xe4c34e4a078a4a 0x10dc1a48a770d16 0x1a7252dc54310e2) (w 0x296c34d4995932a 0x296e346869906c2 0x154c0f682291009 0x1a7429285850b02)))) (q (q (q (w 0x19fc32686850d1e 0x122c1e683cf0a8e 0x2a2e2a186930d2e 0x29dc25e834914a5) (w 0x2a2c2b7868b063a 0x115434b87810916 0x294e2a186930d22 0x58413883231529)) (q (w 0x1a1434785850b02 0x1a6c34e852509d6 0x181c1e683cf0952 0x1a6c52d8a5307a2) (w 0x199c346869906c2 0x242434e41618d32 0x270430388cb04e2 0x21c62a188710872))) (q (q (w 0x426247810908dd 0x145426684cb13b1 0x1a742b685250b02 0x21c41e783cd0212) (w 0x1a4c225856d09ca 0x19342a3867f0a86 0x58434a868f0d0a 0x1a641b0869b0d1a)) (q (w 0x10dc27685808213 0x167434e81618a4a 0x21fc34c869b0d2e 0x123e34683610212) (w 0xd2424489950a09 0x123c53684370aa2 0x42443f86990d36 0x1a64333868d06c2))))))) (q (q (q (q (q (q (w 0xd8611d82bc8213 0xd0a247c32712f9 0x10dc1a4835508da 0x11b63458697063a) (w 0x1e2a265ca4d0d29 0xca428244cd8632 0x193644b869489db 0x22a2333c319067d)) (q (w 0xb74505468f86b2 0x1a2c18a89da8f17 0x225e18f880890e3 0x77a33ac3290ce9) (w 0x7f415e48a983e2 0x25f62768a369197 0xbe433ac6751305 0x270624c89ce932b))) (q (q (w 0x64c10c82c111bd 0x237e26484f70aae 0x237c34a8a0108d9 0x1a4c34b87810916) (w 0x12f4548887088db 0xd2c1bc851d1296 0xd244ca434b8a36 0x1a44343834b086e)) (q (w 0x21fc34d869d08da 0x150429e853f0a6a 0xd1417888728697 0x11b41a5835f12aa) (w 0x14d443f869b0d3a 0x4242a0853d0a7e 0x25541a241098d1a 0x11b60dd85be8697)))) (q (q (q (w 0x154228dc2f7068d 0x4b4090451d8a4a 0x1a5629d867e8b7f 0x240a438c2f10689) (w 0x18ac205868b12aa 0x42434e88df882a 0xdec1d641098d1a 0x11b62368606932b)) (q (w 0x277a4ecc3a90d11 0x20642224a0b8606 0x1a1c34881091576 0x111c181834a949b) (w 0x20645268425042a 0x1a1c34881091576 0x1a6c4c18a62949b 0x2aec40c83d705e6))) (q (q (w 0xf1434386910212 0x19ac19982eb13b2 0x11141e2842905ba 0x42455d8819088e) (w 0x1a7434586870d22 0x150c4fc49d9949a 0xc6c32649f98d36 0x20244fc86931132)) (q (w 0x261434d83170a4a 0x42455d881907ae 0x159428786870d22 0xc74518431b878a) (w 0x106c10a8303067e 0x1a440848abb1032 0x1a744ec85650d0e 0x42455d8819088a))))) (q (q (q (q (w 0x28da326c6870d22 0x85418783031386 0x1a1c3488abb1032 0x278e20d89e293f3) (w 0x2aec18d864d13f2 0x2764287869d0212 0x42455d8819088e 0x111218dc6870d22)) (q (w 0x1a4455d88190852 0x172c16e8a4d0d0e 0x1936084831b0d32 0x27e419f831d0995) (w 0x1a4455d88190606 0x172c16e869d0d0e 0x1934084831b0d32 0x1a4455d8819088e))) (q (q (w 0x28d2084c1090d0e 0x168c34e431b8606 0x193614486808997 0x276617483330a09) (w 0x4224fcc06d040d 0x147c1f344cb8996 0x111419383331463 0x1a44343898907ae)) (q (w 0x1a5c1b1859f0d36 0x132c34681090b42 0x168434b8363088e 0x132c34681090d3a) (w 0x132e1ab89888213 0x1a5634082a30d29 0x10545194a4d8512 0x179434a828d0c56)))) (q (q (q (w 0x34c3154a338382 0x5a45198a4894a7 0xf1434e858f0582 0x1612519c109149a) (w 0x28cc15e4a4d882a 0x1eac2f24a338d1a 0xa2c30382bf0376 0x28cc255877f0496)) (q (w 0xf1434686970212 0x296e03980c69467 0x10544204a638cfe 0x1e3c3494a6d8c56) (w 0x1a04151867f0a8a 0x1494536858f051a 0x29b613881090b1e 0x29240e089170bc9))) (q (q (w 0x122c15186810512 0x14f42a086930cfe 0x16642c78a6d0d32 0xb040b481930212) (w 0x1a6c34682bd078a 0x29b6224846e922f 0x2f248bc9170d2d 0x10dc3038409010e)) (q (w 0x5ac2f283550f56 0x222a043ca490376 0x27f434047ab8b1e 0x8cc0f7867f0546) (w 0x4cc1e2858f010e 0x155a043c109057e 0x8641e281090b1e 0x33c23685e494ef)))))) (q (q (q (q (q (w 0x18ac20a843901a6 0x163c15f8133010e 0x19fa043c3c50212 0x1a0452482a3046e) (w 0x11b60fa828d052a 0x31a545c58f140d 0x122c5494a918082 0x1054545869914ee)) (q (w 0x21c138846d0c56 0x28cc34d89170212 0x21e346869d0d2e 0x245e1878137094d) (w 0x181a195c32b0065 0xa8c3264a3394c6 0x14ec09b867f1492 0xaf416081690ac6))) (q (q (w 0x1040678a328c9b 0xa4c340862b0546 0x17940e08a490512 0x163c21c843706aa) (w 0x42415e82c102d2 0x10ec1468a529467 0x7042f283550d2a 0x163c32681fd1492)) (q (w 0x42415e82c102d2 0x4d40288a808c9b 0x1d434ac091018e 0x1a6c43f83d10c0e) (w 0xb0446f8a330c9a 0x21c346869d0d2e 0xa8c52c862a8c9b 0x8cc303867f019e)))) (q (q (q (w 0x6ec0628a490482 0x10dc1aa85e50082 0x163c15f81330872 0xa2c3bf4a338212) (w 0x5bc02e44ab8956 0x181c12380411492 0x34c06783490bca 0x11b43158439086e)) (q (w 0x163c51982b703ea 0x5ac05d446d8212 0x11b2327c77f0c9e 0x10ea236c69711be) (w 0x181c2f2835501b2 0x163c3bf824b0376 0xe54035477f8212 0x5c00583c3011a))) (q (q (w 0x1f74063809d10e6 0x19fc151868100ea 0xf1c30382410472 0xe5634d887f07a2) (w 0x1054345864f0c55 0xafc3bf84090816 0x42423683950956 0x1a3434e864d0d2e)) (q (w 0x102c35d4087810e 0x7ae0f58404872b 0x280a236c40b1405 0x138c3f344ab882a) (w 0x193e11886b88c9b 0x18b23bfc0750c11 0x54c13747dd81a6 0x237e1e8865c90ff))))) (q (q (q (q (w 0x1ae441883d10efd 0x6d40c7477f8866 0x124424988049407 0x25ce26f89729467) (w 0x294e1e4842f0879 0x1a7a52cc1a70565 0x159c4834a638ad6 0x8b414082b094ef)) (q (w 0x6540cb85b69527 0x109421182e8832b 0x2a560518406832f 0x16fa555c64d0689) (w 0x142c0c3c015030e 0x115c26f84870d6a 0x1f9a2dfc6a50d66 0x12d424386b109d2))) (q (q (w 0xcfc2858505030e 0x2ab432686b4955b 0x1ad455f86b0955b 0x2ab435984df09ca) (w 0xc3c18183090f3a 0x2ab635786a505be 0x1394358853d0b7d 0x1aea2dfc3450d66)) (q (w 0x162c1e285510a4a 0x16fc24a86b90912 0x137c35a84e50d62 0x1ac429e86b70d66) (w 0x28122dfc6b309ca 0xc3f44ab9881a 0x2b562ae850495a7 0x10e406c80410bcd)))) (q (q (q (w 0x1aac304840b068a 0x2b5426b8989155e 0xf1435786a50d76 0x2b562df85970b16) (w 0x14942c8858b13d9 0x27b422286aa93db 0x135c17486bb072e 0x2ab435786a5098e)) (q (w 0x14724f6c6b70b7e 0x122435b858b078a 0x2b5435c89ed0a0a 0x270c35449ed8d76) (w 0x1fa22dfc5bf13da 0x13a433f83450092 0x16fe2df853d0d62 0xf7c1cac3950d51))) (q (q (w 0x16fc55586b493db 0x2aae0dc818c8b7f 0x162c0db879f0d41 0x12923cfc3490b2e) (w 0x141c2ae847b0262 0x1e7c0c7818d0972 0x1aac1e2804b110a 0x16fc1b385e706c6)) (q (w 0xe4c35c479f955a 0x165c2c585370d76 0x13a4358853d0d6e 0x1aac1e2879f0cfe) (w 0xba41ef86a906c6 0x1abc55685bf06b2 0x27b421b43938d4a 0xd242cb858b078a)))))))) (q (q (q (q (q (q (q (w 0x1ad4326879d0b7e 0x1e7e35286af0726 0x1a9c062837b14fd 0x1adc3cf86ab130a) (w 0xf7c18a853d0d52 0x1ac43ce834705c6 0xe4c35a84e10c9a 0x165c2c886af0d4a)) (q (w 0x1936281818e8727 0xfb23cfc7a70fd1 0x1f9c2a1879f0a6e 0xd8c27286b109ce) (w 0x2ab42df84df0d6a 0x19321c9c3930d66 0xe3c1c243ed88f6 0x24dc092819088f7))) (q (q (w 0x193624281908b7f 0xea23cfc3a90d51 0x165c1c982eb078a 0x18a44c149378d4e) (w 0x1ad44a5835909ae 0x27b635786b109c2 0x1e7a53fc47f0979 0x11141f4479f956a)) (q (w 0xb8c53f83330a6e 0x2ab44f682f30632 0x1e7c35b43e98726 0xfa43bd832f151e) (w 0xc644f682f30d4e 0xf1435786a505c6 0xe4c1758aad0b2e 0xf7c49b86a887d3)))) (q (q (q (w 0x1abc55683e905d2 0xe4c1db86b70d4a 0x1e7e1db839287d3 0x1e7c3f38a2110c5) (w 0xfa429e86b109d2 0x1fa21f4c393155a 0x1acc27286b105ee 0x25d21c9c39307d2)) (q (w 0x2acc4c443e9872e 0x6e40c7479f87b6 0x25d604e80c4926f 0x27b61cb838f0805) (w 0x30a53fc04b0689 0x28c3f04aad80da 0x2b5e44586ba95ab 0x114e22985210a91))) (q (q (w 0xd1c56cc325063d 0x6440a98adb94fe 0x9a256ec0190036 0x103c35d4adf83ba) (w 0x2b8e02580c695c3 0x1112569c6af15a5 0x91c1604ae586ca 0xaf2574c1c115cf)) (q (w 0x2bb61498aeb8482 0x262a520c1bb1481 0x262e1a18345064e 0x20c629b85431061) (w 0x1ae2577c2930579 0x2bc61e883c9124a 0x2bce14a829315a5 0xc1417c85390949))))) (q (q (q (q (w 0x12140924af588f2 0x4f418989d6890b 0xf0403f431380c2 0x4c409243c18036) (w 0x2a3c2288a5e95ef 0x2be608a818a94bf 0x2bee145828915a5 0x2dc05c816f0065)) (q (w 0x2e629e86b6816f 0x2b4a57ec0990cb1 0xcfa57fc241048e 0x67c4b94b0186be) (w 0x2c1600987ba9607 0x2b02583c2230c2d 0x2b0620384050722 0x2b641a243018602))) (q (q (w 0x2c26292883a95b3 0x2c2e07480e70321 0x2c3616682cf1109 0x2c3e2cd858d13fd) (w 0x66c39a83670be1 0x1ec0634b11833a 0x2c5606b878c9627 0x2b2e2628acb0979)) (q (w 0xd0a58bc82f0569 0x17a2180c3470602 0x12242374b19833e 0x2c6e0c987ea88df) (w 0x1f8a58ec14904b5 0xf2c50f4b1f80f2 0x2c8e1c883869643 0x24fa592c10d0e7d)))) (q (q (q (w 0xd7c43142f185e2 0x2c3e06b8b0e927f 0x2c9e22384231031 0x52c1f28b298886) (w 0x2cb603887f69657 0x23c0338819088d 0x2cbe59686f50296 0xc1c40c84250889)) (q (w 0x1bd40a58b2f07ba 0x18e40688a44965f 0x2c3c30a873b165e 0x10c4410859b0b1a) (w 0x10459680c6948b 0x26dc0378890961f 0x10c452285f1161e 0xd1409e80109123))) (q (q (w 0x104587850b00be 0x67458885f11376 0x10c444881930336 0xd1400d89648023) (w 0xdc0bf413d818e 0x291602388949123 0x262a587c19b0565 0xd945728447147a)) (q (w 0x2cb60a58b118082 0x1bd459687830be1 0x1ce4112858d1042 0x44086881d0a6e) (w 0x1852008c59b0862 0x34406b8639165e 0x1bd459685f10022 0x1372008c4311042)))))) (q (q (q (q (q (w 0x55425f8acb0632 0x23ee21888fa9663 0x74c39b853d1039 0x2cc411584491246) (w 0xd1c265831f0e72 0xd5c1e084431376 0x31409e80b106c6 0x26cc39d88fb018e)) (q (w 0x52c597828d136e 0x5a40b986f51042 0x4436e82bd0582 0x259209ec431103e) (w 0x28c44d248fb92b2 0x28f421483270666 0x7241b18447088a 0x2cb40a5829901f2))) (q (q (w 0x2592518c1691042 0x312597c8210006 0x1fdc0528b31808e 0x1bd40b98a309667) (w 0x14f444587369463 0x8ac59ac963103a 0xf9a59bc4310b1a 0x132c4c48445064e)) (q (w 0xf1459b87390a6e 0x10c441086f50296 0x1ce41e58b369673 0x110c40c839d0ac6) (w 0x70c4dd8b39088e 0xa24597873b026e 0x4f447d89b71462 0x1b7415e82c102d2)))) (q (q (q (w 0x1bd40a5881f0022 0x2592008c4311042 0x4409ec84300f2 0x10c409e40118862) (w 0xd8c58189ba827b 0x163422288438692 0x1bd459685f10296 0x2a5c39b48fb9042)) (q (w 0x16344b1881d0a7a 0xc9c57a4a318b26 0xc3c09d82e910ca 0x1ce451889bb13aa) (w 0xf142b0877b072e 0x208437a82190296 0x1ccc39d88fb0812 0x23ec421844691f7))) (q (q (w 0x52c2c687330e76 0x208437a8b2d0be2 0x154c51984f89087 0x1cdc1d2852503a2) (w 0x16344d5881d0a7a 0x1bcc331872d0b2e 0x24cc06343a58862 0x297440e8339021a)) (q (w 0xe9439c86290a6e 0x20644dd838d033e 0x52c2cd834906c6 0x208437a8b2d0be2) (w 0x2cd2331c4310e76 0x222a396c4310b1a 0x24bc40e48fb8b1a 0x166c47d87370a7a))))) (q (q (q (q (w 0x20761e284310b2e 0x26ae284887b1591 0x1cb44dd881d0326 0x15844c58739006e) (w 0x198c2238a3d078a 0x208437a82190296 0xe92331c4310e76 0x1ce44dd838d033e)) (q (w 0x15841a483631032 0x1cec3318443088a 0x17c440f82190296 0x10c441086f5165a) (w 0x44218813d1086 0x110c26584448023 0x218a1d2c14b027b 0x7c40f14305860a))) (q (q (w 0x1cb618188628cc7 0x110c1cd89430179 0x26cc59980330846 0x2b6c09f8153029e) (w 0x1fdc00c801b0322 0x31404a85930b36 0x4440789b5018e 0x1bd440c835706ca)) (q (w 0x20760a588210862 0x20741a2801b0fed 0x44218880f018e 0xb401785b28023) (w 0xbe24d8504805b 0x16ce25f83290989 0x203e3c888490d41 0x30a40ecb250d55)))) (q (q (q (w 0x136425f4843813a 0x250e2d787709093 0x26ce34f853b0da9 0x28c62fe81b50dd1) (w 0x2b263a980030b91 0x2bd60d781a90005 0x2c0e36580030fe9 0x2c963f482a30fe9)) (q (w 0x2cb60388045018d 0x28aa597c239164a 0xa9433f4a2b854e 0x113611c8a2b089a) (w 0x1132480c5251201 0x113615f828b165e 0xc07480e70315 0x2cb422c4b2f8206))) (q (q (w 0x2b4c1538a49165e 0x91c1208239089a 0x634532818a889b 0xa2c1538a4894cb) (w 0x6a433f4b3395f6 0x8e415182a515fe 0x3a43dd8268966b 0x9040d48103165a)) (q (w 0x2cd441f82b7048e 0xf8c0464b37889a 0x31c2e5806b0016 0x78404380711576) (w 0x9b404e887304d2 0x58c525859b0b1e 0x269c3584a4b9492 0x2ce64ac87e8934f))))))) (q (q (q (q (q (q (w 0x20fc59b8a4b054e 0x8e422682b7166a 0x2992226c2470482 0xdec28b483f829a) (w 0xfec1c883888a2f 0xa142078a768713 0x292e108826887f7 0x53459ac0030ffd)) (q (w 0x1b8459a4b378dc2 0x2cee02287fe966b 0x21340c84b3d831e 0xa8c35e880f166e) (w 0x2cf4407484d8d42 0x3d259bc44d0266 0x2cdc42686d90f4e 0x11407a47a7889a))) (q (q (w 0x203c36c87a7167b 0x1e9e2268b37109a 0x22d2426c0730185 0x1af415286831676) (w 0x1b741bd8512966f 0x30c2ca8b370146 0x1b6c37485250896 0x1cc25485470a82)) (q (w 0x1b8c3d3823f0dd6 0x2cb409247a7889a 0x1e9c097844d101e 0x1b6a3d3c7a70426) (w 0x8341274b37878e 0x1ffa106c12f03de 0x4743ff411f823e 0x1af208fc11f101e)))) (q (q (q (w 0x15143d347ad8f5a 0x1ffa3d3c44d1096 0x1e9c063884b80e2 0x5c413447a7889a) (w 0x54432d8211097e 0x2cfe2078a8a8423 0x1e9c37286e10421 0x203c11e8235166a)) (q (w 0x113434182a50d7a 0xa8c11a86a0847b 0x4cc5a0c6bd166a 0x6440c78153029e) (w 0x122c5364b43889a 0x5b437384bf168b 0x166411a8b35035a 0x4bc08287a70dca))) (q (q (w 0x60c226811f0dc6 0x9a435e411f847a 0x1a8412782a303ea 0x4bc11e8183023e) (w 0x47e226820d0dd6 0x11340a9814f1681 0x1b7450e8630841b 0x1304051809d062a)) (q (w 0x2cd4151816d0d7a 0x47c11f82450d42 0x30c04a859b0b2a 0x2d0c097820d031a) (w 0x8f422687a70dca 0x1134425823d0096 0x8360fa8268823f 0x47e226811f0dd9))))) (q (q (q (q (w 0x8d60c8814f1169 0x8f603980710fd1 0x1fa2106c1ef0419 0x47c14f8791165a) (w 0x102c206864a847f 0x113652d823e849f 0x11c43947918096 0x11343c8811f0542)) (q (w 0x18ac0678606823f 0x1e462ca8ab8889b 0xfca3d3c68b0c56 0x1eb21f9c59b0b2a) (w 0x268428547ad8f6e 0x1af415186a08f6f 0x11459247b18f62 0x2c0c1518ad29097))) (q (q (w 0x31c03d8b24943b 0x269a55cc54714b7 0x2ae24d3c5990b1e 0x151c15182a50fce) (w 0x2d0620a8a069573 0x62c022812f0249 0x222c36b4b43831a 0x8642c7853f0da6)) (q (w 0x182c29c86d507a2 0x1b4a5a3c11f1572 0x8642aa85250a7e 0x163c29c8ab90daa) (w 0x1b325a4cab90dae 0x64c27d848b0a86 0x16642c781f5057e 0x4bc425818e9697)))) (q (q (q (w 0x2d2c425c253035e 0x1b5408f84470692 0x1ec434f8a2b0a72 0x212a5a5cab90a8e) (w 0x1a7c515811f0a72 0x212e2a387b11572 0xafc0db8b4b0da1 0x1a7c515884b03ea)) (q (w 0x151c3d88b49078a 0x212e55c8b470d8e 0x109422283310179 0x11401f80069457) (w 0x47c29c82509573 0x1b9414f86b284a3 0x9462a38250968f 0x2d2612182490005))) (q (q (w 0x213e022884f1675 0x213c063807b10a1 0x1ec58680e890a3 0x2d0a5a5c04b018e) (w 0x14e42a18253035e 0x151c08f8b4b041a 0x151c4284b4b9096 0x102c50248519696)) (q (w 0x2d2e051826c940b 0x2d3634582a70d51 0x2d3e43982a70fd1 0x2d4634682a70d55) (w 0x93c31c84150e75 0x180429285fc849f 0x2d562c7855496a7 0x2d3a5abc3d10f55)))))) (q (q (q (q (w 0x4cc46d4b598a8e 0x47c10688db857e 0x2d6e425853904a2 0x1e9c15387910c59) (w 0xecc1c4844316a2 0x2d3429f809506f2 0x1eac47f43898a8e 0xece10c86b90d76)) (q (w 0x1a7434d8b090d31 0x47c1d982a70c0e 0x26142528ab28767 0xecc5a883d307aa) (w 0x4041c483c3078a 0x236c2a3853f0a86 0xafc09983a3023e 0x4cc0b181c902ae))) (q (q (w 0x9444288b5b057e 0x5c01c80050a72 0x30c04e80a3018e 0x23fa00bc84b00f6) (w 0x18b435c86bb167e 0x1a6c59f869884a3 0x944153862b0d3a 0x9c42a3853f169a)) (q (w 0x30c051809d002e 0x14e442883a300f6 0x268c21440179096 0x5c5ac42518886) (w 0x113421c401790a2 0x1a6415386b68713 0xece1bc837b0a42 0x1e4635a82a70d2d)))) (w 0x1e9e35382a70d11 0xece1d984bb068d 0x3d5cb4d0f4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(1,1026919682631073927),(3,9664774160),(8,119861129502807),(11,14429921343),(18,7822338328240803946633),(22,16616688715103144019930474951534026758),(23,1121528814205796553),(67,8855446067811665559598),(89,14832607381),(91,8117486213078185050256),(92,127005807755318),(111,1097763),(112,2170465435547780508135207559380998),(113,37178785752499914044407826),(114,194620672491619),(115,13020487814),(116,13020520582),(117,106115355820211),(118,1859718),(119,14905419600110310195234),(120,13020504198),(121,13020536966),(122,13020602502),(129,107214464712872),(132,95663820357678),(143,12416393279),(144,819750800968704134),(145,1035925232752582790),(146,1035927981128999046),(158,1121521666642116802),(161,436897548205604886),(165,1835103),(170,102266259734699),(171,128654538801323),(172,128655344107691),(173,128655344124075),(176,174245343525708220499559552772610842132568),(190,33249407921889691860066318),(195,100067437764751),(202,117269494144196338226946082),(203,8412728729037172129949),(231,16616688732438838669006218255830958086),(233,36574175471427834958241839),(236,4169256927072885227558),(239,102266796671155),(240,133053122248883),(241,133053390684339),(245,542278793643060787966607294496),(249,134702725243050),(262,102816753819818),(264,8670996638175283568813),(266,8301953677456122576942),(282,837765749569536142),(286,10268893238),(287,101717040635967),(295,119857237205085),(296,1013429777423040668),(298,1116994424628682904),(315,8929061886975671803965),(353,1097795),(362,14942313105852063088706),(376,132504641192071),(380,8486466158589417947330),(382,16617155289764583561958767352223170594),(384,8412701696993644462222),(386,1049465171377447046),(387,8412728726838417309849),(393,8597119583838369095820),(397,8634058130525808853193),(399,128657491853515),(405,111611974123661),(413,12885680192),(416,123708145590367),(421,13960265774),(429,1026937277300359313),(432,136902151209143),(447,1058471271456235674),(450,119861130461395),(451,133055269994707),(452,3529525554271551641152215610753070),(453,133055538446547),(457,119309226336310),(458,981884780835217462),(466,1121521666306359391),(467,117655596744790),(468,4243174525351855054918),(473,2721010812547726440406794227955117730080383039),(477,38690238422653799192395856),(480,109413622022295),(495,129207314882773),(499,8486479672687237611714),(500,68917073748282960992862402),(502,8892380109248801398926),(504,21270183535851543102898591488895836242),(505,414381199000592410),(509,38690238422652148850892829),(527,8412710713539151020189),(528,132504104665233),(550,6420169582762187407393),(551,12953452601),(553,5030641767175432444328564204421298),(554,15302680791),(555,133056612294850),(556,1876102),(559,265742617940377622),(566,37782510954695860020584480),(567,1049399193229869094),(573,119861331804371),(577,133056142303399),(578,896316392680513670),(582,20106703344301110340738612848971055138),(583,8412710712439840768194),(592,1117024664621465768),(593,1080992019110232232),(594,1117020816129196200),(595,1117024664621220008),(597,37782510954694209209368605),(613,9187505493132019638466),(614,129206374768782),(617,132504104698001),(618,13429788193594314162220),(621,1067481769849888940),(622,131957301805228),(630,1085495067505434827),(648,123709823754385),(651,4501528034769931788338),(653,127007150162055),(654,4722929499351238377560),(655,1121528814205984976),(664,134706416484532),(665,136355885326525),(685,1103485275215413400),(729,129207784546474),(730,869293696008290350),(731,14315123789751604543522),(732,15089887040847405711394),(733,3187043),(734,963869287847886934),(735,8486322025257252274310),(736,13020520598),(737,98967590600828),(738,3350845),(739,15436136550),(740,16241442930),(741,1094498417932353582),(742,15052993570294320398402),(743,16107225200),(744,10470080540),(746,132506990485680),(747,2271899778577775247328590166507581),(748,13466573562360965169186),(749,15704572010),(750,562985691509096496),(753,15705358563),(770,10201645080),(788,16711975139),(806,1040440927074992270),(807,9150404751430072582169),(809,3800308533151081553942),(810,8892199940523017183388),(811,14027415706),(812,4612167936026263920666),(813,15302680759),(814,563003285842886688),(816,38690090632502035633012768),(817,133053592060083),(818,896313094615187591),(819,129206576586950),(821,123709286883526),(822,4243165518152532975642),(823,15101239507),(824,74962293182692813763379368),(826,614091105900292577526392905928),(828,16644096120),(830,8053997654),(839,1085492868750647490),(842,594276507972513694028794110102),(918,1035947225669755014),(956,864786795631353905),(957,1026942225639678146),(958,13557637262),(959,9150404798711757217846),(960,131956831797359),(961,38688024583651682209234961),(962,4058747620858488348719),(963,9150621011629736509529),(964,9150666047626010296409),(965,8671005660219488968898),(966,4169392038360845123601),(967,4722911482203815600216),(968,1080963977804906559),(969,8855473062466563088465),(970,4722915984153504366654),(971,129207382008018),(972,15839617219),(973,1026940026280878283),(974,8412692695292216623246),(975,616566986015765833424005963970),(976,1058448728514674830),(977,33249260347934903160397866),(978,38689795484596856347287584),(979,963870387493060671),(980,4722929499351238410332),(981,2721010815871445516496420445121218151302455359),(982,105565599940671),(983,128657491705979),(984,105565600006207),(985,131956831281259),(986,8744333220418295857212),(987,72846340947976033335263408),(988,896295497529737232),(989,13020586118),(990,123708346867854),(991,614091105900292577526392914120),(992,136355885252793),(993,36875705900513246224801821),(994,4722911480553876947000),(995,4612231016111619637304),(996,102266998014131),(997,4612113896130075885600),(998,132506990739681),(999,8412728728488691384474),(1000,14698373270),(1001,123709018415257),(1002,132504104665263),(1003,16175079640),(1004,14429659278),(1005,14429667481),(1006,6715317457702084681745),(1007,84672663699510),(1008,1433754),(1009,14362394710),(1010,1013428123927216264),(1011,100065155137582),(1012,12214911030),(1013,4722929468561154244640),(1014,132504104665257),(1015,132506252411081),(1016,119859250683962),(1017,123153960140865),(1018,12483346490),(1019,14630830170),(1020,1228935),(1021,119861129740383),(1022,1097852),(1023,12885999680),(1024,15033483360),(1025,851282596235452572),(1026,20771479616325677961960456857401491490),(1027,8412728729038447321282),(1028,127008023118026),(1029,131957301846209),(1030,1040432131049119914),(1031,105565331505215),(1032,1058448728581857422),(1033,8053899350),(1034,14362468438),(1035,833200019615301654),(1036,1026944424327389378),(1037,16241516658),(1038,8486511180284925698087),(1039,981902378725531702),(1040,125908712865887),(1041,954875284611940486),(1042,14765744323),(1043,4243030392569445408806),(1044,4243030392569378160662),(1045,1013416031312617608),(1046,106115489980589),(1047,9150548936445525671993),(1048,1040454671439437878),(1049,806178421918326806),(1050,11745312918),(1051,64684652643872754857623598),(1052,7121262966551994138687),(1053,544999333096251417),(1054,11812593834),(1055,873801143859667117),(1056,4722929496602459209788),(1057,12550643862),(1058,102814740168794),(1059,1058448728581857446),(1060,1085496717980573866),(1062,12282183833),(1063,864791195758485567),(1064,118209916559423),(1065,1085473625686343855),(1066,1094504467595583658),(1067,136352327803005),(1068,36876480672772091640733722),(1069,123709084893296),(1070,136354475286653),(1071,15101173935),(1072,132504104698029),(1073,1035945575462789254),(1074,8412728724089906725062),(1075,131956831969391),(1076,8412589094907325808808),(1077,1040432130981970062),(1078,85766269542459),(1079,4722929496052367867966),(1080,114362699333767),(1081,11678040110),(1082,74962293209726508034556072),(1083,131957099716711),(1084,869297544702107818),(1085,132505715417264),(1086,131957100232815),(1087,1058448728716075162),(1088,1053965469784858720),(1089,1008926173768187997),(1090,13557612719),(1091,1080987070167130256),(1092,1085495067169652879),(1093,4722929499351238246456),(1094,6530723898583773806624),(1095,3210012722792375828505),(1096,5276264235128024588326),(1097,4611978786491785805853),(1098,127007552815239),(1099,8634116677871190278348),(1100,16242229475),(1101,117660026028118),(1102,4722911482202070384665),(1103,33249407921889691792883726),(1104,36876480528639309231087642),(1105,38690238463185095320100893),(1106,522480785271021618),(1107,8892384587557446713513),(1108,103916332564659),(1109,37783433377478385054007338),(1110,38690090848701209583083600),(1111,37783396483988588099002448),(1112,11812593830),(1113,118761685803158),(1114,1053944579131490446),(1115,8486484158686758821927),(1116,66499000446330310002368610),(1117,563003285842771994),(1118,38690238463189494776291420),(1119,129207784661162),(1120,9150422825756194070571),(1121,118211057410183),(1122,15034179779),(1123,8486322025257252348046),(1124,851282596570955932),(1125,134703127920821),(1126,38690238463189494440665117),(1127,13288718417),(1128,130307833036972),(1129,1085496168627437740),(1130,14429339750),(1131,7651246166),(1132,129207314727054),(1134,1053945129088696474),(1135,4612231007314720849945),(1136,102816753819802),(1137,14698373262),(1138,1116976274834137143),(1139,599233709660632296195675996202),(1140,132506252296390),(1141,9187564044872226013353),(1142,15436210278),(1143,9150639008432972570679),(1144,128655344148651),(1145,752161617823416390),(1146,119309092487317),(1147,58337570707437528663900296),(1148,977373487780929670),(1149,4612231017210594394168),(1150,10335936647),(1151,7651115062),(1152,38690238458685343916318749),(1153,14698127502),(1154,1053948428026233003),(1155,38690238463187845106073660),(1156,38690238463192243689455676),(1157,114359343890567),(1158,120960977617083),(1159,6309335946452093329434),(1160,4612235524110098776114),(1161,3210026236889792823321),(1162,11208343687),(1163,1117024664621359281),(1164,9187577545777181294729),(1165,33249260347934903093248014),(1166,4612231017210795778098),(1167,123159731953760),(1168,8154037410059590205548),(1169,309521584070567438007828676663),(1170,16710811702),(1171,1116999922856960055),(1172,4501523521823851372599),(1173,963870386017198223),(1174,3579091736498885025817),(1175,33249260347934903160397838),(1176,4243030392569445408790),(1177,680077632351952934),(1178,103915594293390),(1179,1085463728604979342),(1180,4169401061505165950993),(1181,106662158450734),(1182,7121204400513036157064),(1183,8892366589104070647942),(1184,65977879126102),(1185,131950053392449),(1186,1085497268072218825),(1187,806178421918326822),(1188,120409074057386),(1189,132506923581645),(1190,14698438810),(1191,4464634545523806371905),(1192,1026944424797208770),(1193,132506252443864),(1194,1171502),(1195,1228846),(1196,1253511),(1197,8006823787225169404044),(1198,1080959577744744497),(1199,4722911475605000618009),(1200,1080943079768596527),(1201,4464621029226829250616),(1202,119861129822303),(1203,13557612679),(1204,12953493680),(1205,9150449786876590481433),(1206,1080970025589129360),(1207,563010433071145022),(1208,11208441991),(1209,4722929494952654798896),(1210,12550643854),(1211,8929282601297611768013),(1212,7084252354570109820987),(1213,4722911482203815600184),(1214,1085496168627699915),(1215,13960298671),(1216,8855301946026721869968),(1217,74962293209726508034818248),(1218,8412728726839155589314),(1219,132506990682288),(1220,9187505493132019597506),(1221,68916926156312123912241294),(1222,4612235524110098907218),(1223,9150454358654328406168),(1224,8412728725739174199490),(1225,8929070911221921120426),(1226,4243174525351855054870),(1227,38690090848701209583083568),(1228,8412728729038447247554),(1229,4722929499351238377528),(1230,508963938873507888),(1231,477883545255005487320376475728),(1232,8892357587952331268290),(1233,15101264077),(1234,1117016417008984216),(1235,569507428660688408661344043056),(1236,4340792216068984735397028978540558),(1237,596758131740148347258279575728),(1238,12953518253),(1239,15101296841),(1240,72544146228911994165379216),(1241,102262634922038),(1242,981902378188660782),(1243,981902376712265752),(1244,37783101309055213106634781),(1245,1080983771698561119),(1246,12885958753),(1247,38689795628729638756548625),(1248,1085497268072095913),(1249,129207314809030),(1250,123709555384477),(1251,69521315265630145554743490),(1252,4464404833902378024992),(1253,4501514521222471753790),(1254,15101296729),(1255,1085497268139204777),(1256,563012083009732682),(1257,4888575736226486026452122395213849),(1258,8892384613399460028624),(1259,62871522110316104501043340),(1260,596757225045801650684908077250),(1261,4612109407376003186762),(1262,869297544366366874),(1263,13960265873),(1264,3579091736498079719449),(1265,8929237562002467619021),(1266,1163291),(1267,38690090776634818377809945),(1268,4722929486155488100384),(1269,106115221495953),(1270,120411087610010),(1271,38690238350587407785787421),(1272,12953550905),(1273,106115422945437),(1274,4722929493302514794555),(1275,986383986308145207),(1276,680077632351952946),(1277,4464621033075656900678),(1278,106115422896285),(1279,38688024583651132520529945),(1280,4722929493302515032126),(1281,869290946491195534),(1282,4612235510914348630042),(1283,4722929499351238279228),(1284,37783433278372801751171101),(1285,119310971904145),(1286,13960298631),(1287,4612203992863983804478),(1288,132506252296327),(1289,833236307928842344),(1290,4722911482202070376473),(1291,581901340111485295569820778690),(1292,128106058088617),(1293,132505111371945),(1294,6863008549519725232191),(1295,544999334170386520),(1296,13355827335),(1297,68916852301775236653883546),(1298,990898033444233364),(1299,3468402267055859392541),(1300,1261614),(1301,1013422628717961364),(1302,12952477745),(1303,8855446076609772716175),(1304,8929021365024385925136),(1305,20771641885508748347590385332159676450),(1306,1053962173532438726),(1307,1085496168627699916),(1308,38690090632502035968426009),(1309,1058469622188777682),(1310,15101239504),(1311,1012672734756945604285477224482),(1312,106114483200145),(1313,123708816728209),(1314,15503851655),(1315,596758433233332586776451547168),(1316,810743601982406702),(1317,846779546699489450),(1318,38690238463189493702164509),(1319,16175079644),(1320,12953452605),(1321,4722803379867624931353),(1322,100616992120878),(1323,129207784521837),(1324,38689795484596856615600145),(1325,968376186681016383),(1326,1080993118353596618),(1327,8966198612941531087050),(1328,1080993118353580236),(1329,837769594638655542),(1330,106664440488106),(1331,4722884457306241327166),(1332,783677468560441373),(1333,38690090848697359949897753),(1334,1022377595532795942),(1335,129207382007962),(1336,10067517575),(1337,4612231017211802476632),(1338,13557612559),(1339,4722929494952654897212),(1340,36574175435380891769315345),(1341,38690238463189494776291388),(1342,15637946537),(1343,13960265903),(1344,8855306451275415355536),(1345,132504104689837),(1346,1085496718383251629),(1347,106115490046105),(1348,72543851081006264855240848),(1349,4612231017210392862780),(1350,38690090862213657866666025),(1351,1094504467595583690),(1352,1228945),(1353,38690238458657854179418144),(1354,120410617757883),(1355,316950433490470860305430569052),(1356,127005270884398),(1357,1089973926376063130),(1358,8892357587952868163778),(1359,1085495067505197165),(1360,8855495625551522644155),(1361,8154433764214355206280),(1362,1058452027854921882),(1363,8892357587952868188354),(1364,1085496168560591049),(1365,1085463728873414798),(1366,1261591),(1367,9187505488733100589209),(1368,136902151110809),(1369,596758131887771846590951170242),(1370,8929215044004330766538),(1371,134706416484541),(1372,11745222672),(1373,1013427025824710702),(1374,132506721845329),(1375,1085496168560664777),(1376,68916852333301533960061082),(1377,869297544769175725),(1378,1261713),(1379,8929305124793776562390),(1380,1089970077414260850),(1381,1058470170803519662),(1382,14698127505),(1383,95667243573294),(1384,38689795628729639024959505),(1385,819754099772031030),(1386,14698373295),(1387,55010847703947279830810678),(1388,1053962173196845198),(1389,1053962172861112462),(1390,8043622685485084819591),(1391,1094478076094881962),(1392,819706265579470877),(1393,1433750),(1394,15101296785),(1395,106114684625049),(1396,106114214731921),(1397,106115490029721),(1398,106115020071065),(1399,106115221594269),(1400,819708464468508697),(1401,7121294492848293650486),(1402,8412584591307564245127),(1403,1049465169229701254),(1404,1040428282691272873),(1405,7121294495598012334134),(1406,4612167953619255418909),(1407,7121276478450052571190),(1408,132504708784326),(1409,837768498281513018),(1410,106664641618063),(1411,8264825944946160115767),(1413,106664373108870),(1414,1597615),(1415,38688024583653881232490513),(1416,125359426650257),(1417,14429569159),(1418,4169392038360845066257),(1419,41210408780411559450621062945066844192),(1420,6862837375892594237487),(1421,6530723931569323991072),(1422,36876185380734129878220847),(1423,117660026331222),(1424,4464634545523806363673),(1425,133055739773139),(1426,102266796294207),(1427,8412728729038245871773),(1428,1026944424595701917),(1429,9187505476085562417247),(1430,11745304711),(1431,8412526042313250930856),(1432,1261703),(1433,477901983809035615006845370431),(1434,864790096045736000),(1435,7896071221203106996288),(1436,12215066678),(1437,105564861489216),(1438,106664776032399),(1440,38690238458685344318980125),(1441,8486335539904828006570),(1442,8375366807148838051878),(1443,1053947878135644223),(1444,9187505475537685807239),(1445,120409141239978),(1446,981884786002575423),(1447,100067236167743),(1448,1008906383766847551),(1449,1089950282781990928),(1450,544999332492337208),(1451,37783396492990287110930457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac3d58a6907e5 0xecc1f947ab969a 0x1eac153862d15c2 0x27404a87a702ae) (w 0x6c0518b4d017e 0xdec1f943b380fe 0x23841d982688f57 0x47c07e81ef03f2)) (q (w 0x103c1f941f9802e 0x1a7404a809d0c56 0x314582826a8767 0x172c1f082509097) (w 0x292454180871576 0x163c15f813304a6 0xfbc407811f0b36 0x4cc0b18a4891b7))) (q (q (w 0x236c0f08269057e 0x7e4407884b013a 0x28c42548db8d0e 0x236e34388db169a) (w 0x2b86134853503c1 0x94c5698b0582c6 0x236c15382bf0266 0x1fe408f880f03f2)) (q (w 0xb405441f98fd2 0x1a8c06583f306fa 0xb600486ad0ca2 0x16402f83310069) (w 0x14b401685e70072 0x103c35c83cb0aaa 0x1aec5a481270272 0x9c415b828b15f6)))) (q (q (q (w 0x28c31686a903f2 0x163c04a87e9013a 0x5c3d38219101e 0xb6357811f0c12) (w 0x2a6061892b0189 0xb608f8017005a 0x166c2c783c90711 0x5c3d3811f0c0e)) (q (w 0x7e601682a7013a 0xdf616e8429135d 0x2aec4fb809d0b96 0xe2601682a70b1e) (w 0x1e9c1c487ab0d31 0x2d341538095002e 0x7e45a8802d13ee 0x2745a6862b14d2))) (q (q (w 0xb601682a713ee 0xb408f80170151 0x203c1448b32805b 0xe265988b4e83f3) (w 0xecc2e5837b0d31 0x2d34407859b010e 0xdf21d9c3890146 0x163c04383b31576)) (q (w 0x28c04e880f0b36 0x269c35c437d8712 0xdec35b85350a7a 0x103c3c8819307e6) (w 0x1e9c1be82a70c5a 0x2d3c04a87f900f6 0x20e404e81f90386 0x203c144802d0582))))) (q (q (q (q (w 0x233c1c480a3169a 0x2d3c3fc801b017e 0x23d404541f98712 0x8e03880230122) (w 0x203c01681f90579 0x7e614482bc805b 0xdf606380a315b9 0xe260168045018a)) (q (w 0x40c58543b38fd2 0xaf40d781a90512 0xfce01687ff0582 0x1eec137423f847e) (w 0xaf414481030d5b 0xb040d481af030a 0x8fc025802c8f23 0xe241d9829f0c0a))) (q (q (w 0xece42780c4847f 0x30c03f88510f21 0x8fc040802d008a 0xece01683b3018a) (w 0x1fa23c8c01b15b5 0x31a1bec02d06fa 0xb405184a90f22 0x2d1c48a87a08f23)) (q (w 0xdf414f87ff0f22 0xdf61d9802d109e 0xa243c8c20d0579 0x203e0a984c48f57) (w 0x2fc03f885107e5 0xaa411f8081005a 0x8fe1d9838906fa 0xb611f8ae30059)))) (q (q (q (w 0x8fe16e82df0851 0x26ba127c24f1105 0x1584221423f847e 0xe2612482c086fb) (w 0x63a1d9c4091399 0xdc417443f3823a 0x640c7483986d6 0x53c424484f8026)) (q (w 0x7b419082fc90a3 0x160427a815d0252 0x4a62d084f70b06 0x2aa217ec4e309f5) (w 0x13d616f82d71342 0x1f0a441c4950a0d 0x14623e1c37b0aee 0x16c44ff48cf86f6))) (q (q (w 0xdce1b982e891b7 0x11b247ac5a10775 0x1672236c4330296 0x67c27b491589c6) (w 0x269e18e83429257 0x27361b280430685 0x21743a485a90eed 0x26f43f986de90bb)) (q (w 0x236e06d88da8fe7 0x182a4dec11f011d 0x1a224fbc6d50796 0x14ec2a3869b0796) (w 0x2b8c534c67f0c0e 0x184a554c2a50546 0x2b8a56ec6090a8e 0x2cce2a38b09963e)))))) (q (q (q (q (q (w 0x2ccc353804b14b5 0x1ae41e586089667 0x2aa403c8678967f 0x29a45998b3f0796) (w 0x2d1e1518257054a 0x2aa45a6c0790c09 0x95c5998b3f168e 0x2aa615282a314d2)) (q (w 0x2bcc05283fd14b9 0x2d240d781b7057a 0x6411a88b5031e 0x226406380c51616) (w 0x1a9435785350a6e 0x1aac22187e70a76 0x14ec350860915e2 0x95c1e28a691552))) (q (q (w 0x29a615182a5053a 0x21d2554c30b094d 0x7a578c0ff02e2 0x7e02280790232) (w 0x2cce1e383cb0c2d 0x2ccc31183c90e8d 0x1c641e88612968f 0x2d4611b82c0969f)) (q (w 0x1c9a420c4091081 0x1f8a5a3cb47169e 0xf2430e4b598a8e 0xf243a24b5b8e82) (w 0x46c43a4b5d8c42 0x3dc0b281710316 0x7ec09a8a4896bf 0x24415e82c102d2)))) (q (q (q (w 0x1eb433f8073137a 0x1baa5b0c11f078a 0x1b7c29d8547166e 0x24640134b378f62) (w 0x7f44de80930efe 0xf143558ad303f6 0xb7c035477f823e 0x30c0fd8027015a)) (q (w 0x1dfc03989bd0122 0x6bc0d481b5165a 0x2d8459b82bd0582 0xa9414e8257078a) (w 0x1ae534811f0546 0x6d4056c30d004d 0x1dfe1608aa3035e 0x1ec40398b3b018d))) (q (q (w 0x111c3bf84429233 0x1dfe08f8b2d1232 0x20ac174830d088d 0x1a4433f8abb1346) (w 0x1ac3bf87ad0d0e 0xa742c78257078a 0x1ae53482a3054a 0x1dfe16e83070fdd)) (q (w 0x246609b8131031d 0x1df616e831f0ef9 0x176a4dec24b0579 0x39a534c74d1692) (w 0xa7c36d4b37961a 0x54c0f94b618d4e 0x70c0de8ad296c7 0x6ec0e08ad296cb))))) (q (q (q (q (w 0x2da620e87ce96cf 0x2dae22283d31031 0x5f25b6c0650125 0x9145b6417d89ce) (w 0xb4c22b4245955e 0x18a6230862888af 0x115232dc4610cb5 0xe8c008445588c2)) (q (w 0x2ade1ce8ab68023 0x136a1a0c3410295 0x10c56744db88ca 0x2c7e03e8b1e959f) (w 0x121257fc23915fd 0x15144184485803a 0x2cce5998b4e9063 0x1faa247c2cf091d))) (q (q (w 0x16844b94b4f8b4a 0xbe1af802e96db 0x29da503c59f140d 0x10c44ca4a778b42) (w 0x2dc60388a7096df 0x21a504c5691411 0x167c54940878296 0x84607f82109527)) (q (w 0x2782335c2e30cd5 0x167c44549e1885e 0x2dd62b68a9696e7 0x2b024c5c3971315) (w 0x3542554ac1929a 0x8e07c80228957 0x912475c0f711d5 0x167c2ce42458202)))) (q (q (q (w 0x271e16e89c696ef 0x1612546c5a71519 0x11744024b798b4a 0x28e62d48a38900b) (w 0x10ea5bdc43107ed 0x116c5194b7d885a 0x27fe14f89fe9467 0x12324fac29d13e9)) (q (w 0x16ac535445b88b6 0xfee2d783fa891b 0x10f2535c4df11e9 0xa7c46d4b7f8b52) (w 0x2e0615087a491b7 0x267a0b0c59702c1 0x16ac523499f8b4e 0x274e2d589d2948f))) (q (q (w 0x21a25c1c42d0871 0x10bc49648698206 0xea621883a8925b 0x262a218c5a716e9) (w 0x15945bb498b8ef6 0x1fae2d887ea96eb 0x2b6a51cc0db1471 0x16944fa4adb8096)) (q (w 0x2dde2d78b8093eb 0xc7a0b0c58b02c1 0xc744e64b8187fa 0x2de61428b78939b) (w 0x267a4fdc4e113f5 0x2e43584b858916 0x2b5e10c8ad68173 0x1aec50384171009))))))) (q (q (q (q (q (q (w 0xa943f34b878c5a 0x103c5034b898546 0x6dc5c286b49717 0x1ae45928019031e) (w 0x166429e85350d62 0xa8c152867f00d6 0x2e2412b87b1018e 0x9c41498b86970b)) (q (w 0x2e1e0f286510d46 0x124c5c38ad70579 0x1ec4035858f0922 0x262256bc2a304ae) (w 0x2c942b18977000a 0x2bbc47881fd014a 0x14dc12188c7057a 0x28742448ad70d72))) (q (q (w 0x6a40d784fb09f2 0x1abc2cc858f0326 0x2e1435b80c7018a 0x19fc5c487b114b6) (w 0x287612b82a3054a 0x63c08f801900fd 0x287435a4ad78582 0x19fc52d8ad7036e)) (q (w 0x1ec406382a3054a 0xe5250ecb8904ae 0xe56067862d1206 0x6bc2f38af30fb9) (w 0x47c16082bd036a 0x10dc21e83950c12 0x163c5c48a1d0d56 0x19fc3d8806b0b36)))) (q (q (q (w 0xe561518257054a 0xc023eec4090805 0x262c2224a1d863a 0x1ad41aa86ab088e) (w 0x63c0da81b70bce 0x1ec41a486af161a 0xa8c12b82a50cfe 0x11f457b47b1872a)) (q (w 0x743f4447d803a 0xd2415187b1068a 0xa8c15287e7072a 0x5c45978a488547) (w 0xe56285850908c6 0xb0415f8969046e 0x1ec61a482a3054a 0x1a742cd858f13dd))) (q (q (w 0x12e40b381588fcf 0x2b5e29d84a494b7 0x2c9611b8233165d 0x2b5a468c2dd11a1) (w 0x9fc5034ad78236 0x150428e86e8970b 0x1bb4151806b0b1e 0x1bac24487b1053a)) (q (w 0x2af429d829d0f62 0x24fc442451d8546 0x4643ff47b192fe 0x95c3d68b3b031e) (w 0x292249fc2a3053a 0x10f255ec2370466 0x163c160811f089a 0x24fc28e806b0b36))))) (q (q (q (q (w 0x2af2226c68d054a 0x147616082bf052a 0x2e1e23184650a0d 0x2b5a5c4c969127d) (w 0x5c40c585070baa 0x2e2459782a302ca 0x2d4449f82bf170e 0x8522eac93f0546)) (q (w 0x8ec1ca89a506de 0x25a408f8017046e 0xa942c782c1057e 0x11342ea893f0546) (w 0xa8c15285d50a3a 0x15043314395927e 0x1292226c013042e 0x163c526451d91a2))) (q (q (w 0x1df443145d58b2a 0x218e29d82a28cc7 0x23461a1831516f5 0x1ffa526c0cf0c61) (w 0x15141514ad780f2 0x1ac2c787c49713 0x2e3e160893e971b 0x1dda5c8c48f0889)) (q (w 0x2e3a5c9c7630916 0x84e15188b10426 0x1a5a5c7c40f14ed 0x84c34d8395171a) (w 0x24fa5c6c2a510c6 0x84c1528395010e 0x10245458a98872b 0x9c44d28215135e)))) (q (q (q (w 0xb0415f811f002e 0x163c5c68693072a 0x218c109869b127e 0xa94109869d054a) (w 0x47e0aa84be802f 0x5e49f844f002d 0x84e42a816302a9 0x1a2a1cacabd0579)) (q (w 0x10242078a9d104a 0x1a6c29285850d22 0x9c42a0853b0d32 0x163c55d82bd0d3a) (w 0x2924577862b0b2a 0x5c0de8abd0386 0xa9414e86830546 0x215602382f0889f))) (q (q (w 0x1a34069806b0fcd 0x2924577862b089e 0xa8c0de8abd0386 0xa7434181c70bca) (w 0x262a00bc2a5002e 0xa94343869112aa 0x267c1a48447088a 0xa74341806b0b32)) (q (w 0xa8c29d869b0916 0x5c34b8b890d26 0xa743418087054a 0x281a00bc2a5002e) (w 0xfc063406b8812 0xa9603c8b0a853b 0x113e0258b0d018e 0xa8a2f2c31d1169)))))) (q (q (q (q (q (w 0x2dea00bc017089e 0x12448542a386f6 0x12fc2d984dc8d07 0x1d7c24587728d1b) (w 0x40c57a8b0a8fcf 0x171a431c1a9035e 0x1b8c119893f95ea 0xc33c498b8e96)) (q (w 0x8cc11d8a998eae 0x1ca25bdc1330352 0x12f25c4c7250a4a 0xedc19f4b8d8a02) (w 0x2e5e1e88b54972b 0x2e661458289165d 0x2e6e14482330579 0x1d62592c4611649))) (q (q (w 0x2e763ab87530a4a 0x19e43fe85251591 0x3b25cfcb9d0006 0x21a25d0c4610006) (w 0x6a456141db83b6 0x2e9653b87689747 0x2e9e3b885250ed9 0x1ce25d4c4310eb5)) (q (w 0xd1a5d5c649081e 0x1a9a332c0490cca 0xb3419f4b3f967e 0x12428d43e787ce) (w 0x2eb60a98a648a37 0xb4c16782d91541 0x2ec60508404975f 0x2b462cd858f15a1)))) (q (q (q (w 0x45e0e48117042d 0x2dba5d9cb470871 0x5b425f4bb58796 0x1474469416d8d1a) (w 0x1f761bc87dc8a3b 0xbe257cc1af15f1 0x2ede18e89c3059a 0x2a8a5dcc3c70871)) (q (w 0x4d61608443026a 0x223a57cc15315f1 0xb4305488f8456 0x28343024bbb802e) (w 0x18644db83d5091e 0x13244954bbd887e 0x181c30f85df0916 0xd1453f89d50082))) (q (q (w 0x165c2cf86190c36 0x1882495c9c30c3a 0x187420484310a7a 0x201c2a189b6977f) (w 0x2f060a586110c32 0x187c5df85370c45 0x189417789c309ea 0x26dc20c841b05d2)) (q (w 0x184430c8bc10a86 0x111c0a54bbf8296 0x29661428a589783 0xc0c187892b0c45) (w 0xba45df8bc11312 0x106c30886190832 0x2f02495c14b0c4a 0x24ae495814b177a))))) (q (q (q (q (w 0x166c2c680d114b1 0x31c00c8b3694b3 0x181c025818f166f 0x122c4ce8193033e) (w 0x177c4db85390c46 0xd8c1b288070c3e 0x2efc30d892b0692 0x24ae0a586110c32)) (q (w 0x18124cec52516f1 0xc3024bbd80f6 0xc2ed4bbf8c32 0xc0744bc38e9a) (w 0x97e00b825e978b 0x2f1e27484e70eb5 0x2f2608480170d01 0x2c720bec01702f9))) (q (q (w 0xa9c34f4b1d802e 0x15c44504bcb802e 0xa9c08688269143 0x2f3e5c38b2e979b) (w 0x1bc5e8c3c916dd 0x15c42b686ce97a7 0x1a7c0a486b297ab 0x2f662d4859c97af)) (q (w 0x1d1431085a913cd 0x10343fb49e78296 0x20025edc5d11002 0x34c0034bdd8006) (w 0x33c2ef4bdf8ba2 0xcc05e4be181a6 0x209e00b882697c7 0x10da5eec73d17b9)))) (q (q (q (w 0x10cc1e885a90296 0x1d2c00185c697cb 0x2fa60a5859c97cf 0x9725f5c3670a15) (w 0x6741574bed802e 0x251e4a3826897df 0x223a5f8c13f02f5 0x52c4374bf3821a)) (q (w 0xc34029802690df 0x25843bc86e680a7 0x25860da82be8ef3 0xafa555c03f1555) (w 0x11c4384bf58376 0x44c0c74bf79032 0x2fe65c485528227 0xb52571c07315c5))) (q (q (w 0xa0451f4bfb8822 0x212e42580c28503 0x10442e64a3f813a 0x104c5fd4bfd8826) (w 0x2fee41782b08827 0x87e114821f0b71 0x160a5ffc09d1589 0x29ba600c4f70a9a)) (q (w 0xf444a4c038142 0x301601f80c4807b 0xa3453b84150c6d 0x12445a4c0784e2) (w 0x12408c818e9813 0x303618e8a0c9817 0x1452607c28d147d 0x64c5a74c119712)))))))) (q (q (q (q (q (q (q (w 0x284618e8a109827 0x9e42d280170561 0x305e1838446982b 0x22ae2b584df1155) (w 0x17bc60cc3750a11 0x6b42de4c1b898e 0x5c2ce4c1d8366 0x135c18c84c0983f)) (q (w 0x308e1b284469843 0x20e2612c537105d 0x20ba613c4430846 0x16941584c298a6a) (w 0xf1420489529857 0x97404a87e0985b 0x9e42b5801704bb 0x243a617c72503aa))) (q (q (w 0x31c06288c7012a 0x1143f148c7802e 0x9e42b588c7121f 0x30c629e86c30db6) (w 0x1b6c3538c2f0d85 0x30ce1128c14985f 0x16f2617cc31185d 0x91c2de4c31852a)) (q (w 0x2bb415f82c1052a 0x30de0fb8be2986b 0x254261cc357138d 0x4140c54c3b860e) (w 0x25a41c48c30987b 0x6a42de4c3f857e 0x310661a8aed035e 0x30c24f1c2e313c5)))) (q (q (q (w 0x59461e4c318526 0xb0410c88c9040a 0x14f438f4c3d857e 0x2fa62d08be89887) (w 0x231e2b5804b118d 0x243e04a890f0189 0x9fc463c53d118d 0x16f43618aed0c6e)) (q (w 0x311661781af0352 0x52c3938b4716fd 0x1c641aa85350e32 0x231e46386c2988f) (w 0x108c03f8bf705d1 0x269459e8be3018e 0x18dc624c24303ee 0x231c138827f057a))) (q (q (w 0x1b0c378871d188e 0x6a42de81b50bde 0x30bc0db8723035e 0x9fc53b48c7988a) (w 0x312e4ac87e2988f 0x121a626cb470aa9 0x146c0c88aa90976 0x1fc1e08019148a)) (q (w 0x1c8429b8c4b018e 0x12c270871f09be 0x30bc0d781b70e46 0x414036845e8a37) (w 0x9fc4878bec9897 0x243e2b58aed0c6e 0x31245774c4f8d86 0x1bc438e8c499862))))) (q (q (q (q (w 0x9fc12e4c518b7a 0x313c5f48c510c6e 0x16f40da856b002e 0x6dc39181af0352) (w 0x231c39281d5185e 0x97628d86c30d4e 0x30f228dc12f1161 0x2d0a458c017186a)) (q (w 0x231e14c81650a7a 0x25a461a82bf0582 0xb0428d8c309687 0x25a44638c4f857e) (w 0x30bc12e82c1057e 0x5c6278c3c918f 0x231c361872503aa 0x9763538c2f04ba))) (q (q (w 0x36431b8c490e31 0x1c7462286130196 0x6d42f7825d0de2 0x30bc0d781a90b7a) (w 0x18dc6288718918f 0x17bc30980cb01b2 0x231c39281d5121e 0x6bc0da81a90b7a)) (q (w 0x97461786c30d4e 0x24d401f85ee918f 0x313c31b82990196 0xafc5a1890f8c26) (w 0x30bc12e88c712d2 0x243c45886c29687 0x9744638969057e 0x2d0c39281d5185e)))) (q (q (q (w 0x1c5a12ec6c30d4e 0xd5c18348b196d2 0x6a40f785bc918f 0x243e15f82bd035e) (w 0x235a5a1c3070885 0x3c47c4c2f8a1e 0x7d40fd808f0116 0x22e2d882b2801f)) (q (w 0x307a47cc01515ed 0x138438f4c3d8aee 0x312629b871e988b 0x1eda627c4e50e3d) (w 0xf6c221449b8936 0x2cb43f147b7953a 0x314e1cd80bc98a3 0x20e2450c0171141))) (q (q (w 0x3156221844507ba 0x25ea62bc1d517d9 0x9743944c598b4e 0x316e0ce8b4e84bb) (w 0x152c34484e91025 0x1ca413c8c2a98bb 0x1f8a615c6c3002e 0x3742f78367007a)) (q (w 0x13a4391871f1856 0x167438c868909c6 0x15ac12e8017105e 0x1ca436186db0b4a) (w 0x31744fa4c2b8296 0x974361814b1856 0x1112615c6db0e52 0x16943938b891082)))))) (q (q (q (q (q (w 0x1c941b187290db6 0x1c8c38f853d0a6e 0x210634484e309d2 0xdd451e89ab088d) (w 0x6740cd87230bde 0x26ae378871d0326 0x1b6c61586890bba 0x20bc361825d0e52)) (q (w 0x318619982e898bf 0x111c631c50910f6 0x17bc1ba8a3d153a 0x1c8c2ee81930336) (w 0x1bc438e810d03b2 0x76639081490e52 0x142451e8c611539 0x1c8c2f784f506ea))) (q (q (w 0x17740c9819d0336 0x20bc62f81d90e3e 0x1a2435386f10e3a 0x97439486db1856) (w 0x5c0bd41d98d86 0x17bc52c863698bf 0x1bc438e8c231656 0x27d43eb872307ca)) (q (w 0x1774111861307ca 0x26ae35389ab0e52 0xcd4189c3130a19 0x11144c483e50666) (w 0x1c8c2f78375088e 0x1c740c9819d0336 0x43440943358de2 0x1c840a4833518be)))) (q (q (q (w 0x21040ec854b1356 0x1a9c36d82791856 0x1b0c394825d0d12 0xcd62748c4283b3) (w 0x96a0bbc177104d 0x21060ea825b802e 0x97a4d5c1c717d5 0x6642f749f58ad6)) (q (w 0x1f8c0048039039e 0x197c38d86ef018e 0x8ac03886128013 0x31c03682090fc6) (w 0x5c19a859c8333 0x1b0c2b5825d0d12 0x1ca438c85a30296 0x31400987e2839f))) (q (q (w 0x8644134a598186 0x9841388179057a 0x5c52c80951142 0x1ca439281d50ad6) (w 0x1a9c00b81cf0b3a 0x1b0c2b5825d0d12 0x1c642d1814b03b2 0x90c15e41798e52)) (q (w 0x30c4595c5bd039f 0x30ae61f81c3037a 0x82252cc09514b1 0xdc036817f145a) (w 0x24ca516c0c50186 0x1c7c08686c3002e 0x86412e86890d4e 0x240ec81930582))))) (q (q (q (q (w 0x1b0c394856b17da 0x2612e86890d4e 0x2444880170331 0x43412f81470282) (w 0x15ac00b853d0e3e 0x1ca452c8727066a 0x1b0c353825d0d12 0xb0403688168013)) (q (w 0x5ec01b8193018e 0x96410241418302 0x14f438f810d02f6 0x27c43448335002e) (w 0x9c415f81930d4e 0x9740ec86c30012 0x6664c487ee8013 0x5060a480170281))) (q (q (w 0x206419ac989088d 0x111c2128988902f 0xd245b64891888a 0x2629a80089267) (w 0x111252cc4690a91 0x138c391836300d6 0x5c2ce87290e4a 0x30fe394859f0ad6)) (q (w 0x2fb42cb80951459 0x1ca42b58017187e 0x18da516c72503aa 0x1c7404b809b1162) (w 0x229204bc0950de2 0x25c00085d301ca 0x197c377825b028e 0x1c942b588a103aa)))) (q (q (q (w 0x7542b58b1c8003 0x42c0008c3e812f 0x1c9452c8097145a 0x1c9c5c487290d4e) (w 0x27e440a80c68003 0x5c000827113e2 0x6353872503aa 0x262422383631015)) (q (w 0x1bc438e84bf0b66 0x1ca42b5825b027e 0x226408681410e42 0x1a9c39281d508d2) (w 0x1a24004800118ba 0x9740ec81790d86 0x5e400480011892 0x97434486c303b2))) (q (q (w 0x14542bf84f8812f 0x22441a480e50b42 0x16ec4b9871d0de2 0x209c08681070b6e) (w 0x224439183490b42 0x18dc0c982191856 0x9f413d82bf057a 0x317404b827104fe)) (q (w 0x2439281d50002 0x1ca42b581d902f2 0x1bc432f871d0e36 0x97434486a70d86) (w 0x39429485148003 0x1112004c5d301de 0xe5c631409786ea 0x41e0de87228137))))))) (q (q (q (q (q (q (w 0x2085c3630a15 0x2dc45ac41418a82 0x66c51c85ef0c26 0x9e438c80170bba) (w 0x27220a3c0010d86 0x1c9c38c861301b6 0x31440a3868882f3 0x1ca413c801702f2)) (q (w 0x1f7a0a3c7270d86 0x105438b8637013e 0x9e450341798816 0x1c940bc8a0683b3) (w 0x51c11886130282 0x1c6400081ff0e4e 0x51e361872904f2 0x16f20bcc36d06e5))) (q (q (w 0x17212ec1c5037e 0x112c455427b8062 0x429d814686db 0x176426a41478db6) (w 0x135624582fc86e7 0x1e522bfc7270e3e 0xecc50f45b7802e 0x2b8c30943b3940e)) (q (w 0x169400b82b10462 0x1c9c36d86c304f2 0x174e34487290002 0x64c0cd8c1b0b05) (w 0x2e2462d8723169e 0x16942b581470282 0x1b6c361872904f2 0x429d85d30e4e)))) (q (q (q (w 0xdac4c484428283 0x17661b589888ba7 0x23fa2e9c5d30889 0x9e40ff8727140e) (w 0x420486c30e52 0x1b6c0a38363088a 0xc9c28f83e68f2b 0x11143ca89890666)) (q (w 0x1bc438e87d706c6 0x35c3094795828e 0x9e4503889a8fbf 0x205600086db0d86) (w 0x226e21189a11121 0x174c1f287df0bdd 0x1f7e22186f10e3a 0xd242d785450afd))) (q (q (w 0x45848689088a 0x5043ef87950e46 0x1a240ce86db028e 0x1c8c36d80011612) (w 0x102440a41418f2a 0x40a0853b0e4e 0x20c02d41418e52 0x3e400782168107)) (q (w 0x1494325400f83e2 0x21dc3ad41478c8e 0x15a4399457f8f66 0x159439b45af8ace) (w 0x1ece0a688d28f2b 0x2dba3efc65d0d51 0x93c21c481580da 0x229624c8bea90ef))))) (q (q (q (q (w 0xec2455c049031d 0xfca458c2c50592 0xd543b843f38092 0x1e562b4879492e7) (w 0x27c62b385650ecd 0x1dd24fcc0490321 0x1e563ca873b0ade 0x10e41aa83c70edd)) (q (w 0x10545684a2d8876 0x2b462b386ba94b3 0x1cd2571c5a10e85 0x7142854b099272) (w 0x63258ec367093a 0x193c30441ab8356 0x25ac306464f91ca 0x544424496b91ca))) (q (q (w 0x2f160818bc497d7 0x24ba5f6cbc70b39 0x8943d2492f89d2 0x306e0ab82688f4b) (w 0x17c25bec40b16f9 0x1c92615c6010816 0x164428b4c3f8aca 0x310e2b5873a8a2f)) (q (w 0x16042c283230bad 0x6fe0df827a8647 0x1a13dc3c70cb9 0xd9c0df45d78006) (w 0x1dc42b586d0837f 0x310e2bb8c429893 0x2dba460c8c10ed1 0x16ac3d24c51878a)))) (q (q (q (w 0x7160e288a48f4b 0x1782452ca3305f9 0x1daa62ec0d501ba 0x16be2d7873b0ae6) (w 0x317e1cb839f0119 0x31863b885690e69 0x30603880390181 0x1742631c28f0b79)) (q (w 0xa841594c658006 0x31a600185ce98cf 0x141a467c1d5119d 0x58c5e24c6b82e2) (w 0x1c942b6872098db 0x31c62b6876a98df 0x1b5a639c56b0d9d 0x1dc263ac5750ace))) (q (q (w 0x1aca63bc5ad0b46 0x180263cc69f0aea 0x3f40e44c7b833e 0x2c643684c7d81f2) (w 0xb45e58bc89633 0x1fc662187f09797 0x1dd2621c465023d 0x1b4a63fc5710ad6)) (q (w 0x31fe63f86d70aca 0x173a640c5690e61 0xa2c5fa4c8389c6 0x15bc2bb86d2990b) (w 0x1b142b88736990f 0x2744704c87990e 0x1aa42bb869e9913 0x323600187f69917)))))) (q (q (q (q (q (w 0x3232634c74f18d1 0xf4436a4c8d8e5e 0x175e2fa85d6991f 0x2f8430180d90bc1) (w 0x2efc0678c6497c3 0x18941e887769923 0x323e647860a9927 0x191264ac4150c91)) (q (w 0x1ca264bc771082a 0x31a264cc6250792 0x1dda64dc1bb038e 0x7041c44c95992a) (w 0x327e1278bb2993b 0x186a3f6c2370fd9 0x102c3124ca18792 0x328e61580d90c2a))) (q (q (w 0x1912652cb751591 0x18fa653c61f019e 0x32466488bbf019e 0x1ca43938b890b09) (w 0x93c5f084388b0b 0x2ec1cf80689953 0x6ec15c4069816a 0x31ce63a8c728177)) (q (w 0x30aa655c31d1595 0x1dd2584c40b1612 0x1daa4f8c9f118e2 0x2db2638cc7518e6) (w 0xa5405d4c73833e 0x32b60e188ea98eb 0x10e46158b0912e5 0x329454c4973887a)))) (q (q (q (w 0x2dd43b64b098b86 0x5243b54c2b8ee2 0xdb43b74ca58dae 0x1dcc3b087691182) (w 0x1dba1b6c6d50eee 0x2d4c50f4c2b9856 0x1e4e2ff87930bf6 0x2d4e081800301cd)) (q (w 0x70c657c49911a5 0xa546344cb181ee 0x229427c4cb395da 0x24543b748a589c6) (w 0xd540cf82fc922b 0x1ed408f4cb58916 0xa540e185c3173e 0x1ed615e82c104e2))) (q (q (w 0x17e42fd84c9132d 0x149453d4cb78c02 0x1d743b1875f0eb6 0x32ee0e08c649973) (w 0x170a65ec0e90989 0x18fc6324cbf8aca 0x1e4c1aa8c9698cb 0x1ca23c9c439087a)) (q (w 0x1e4c1e3872317d2 0xaea5f4c54b0866 0x5440b64c978512 0xa2c05d4ac39586) (w 0xa241458cba8177 0x32ee31f82bd0582 0x10cc64f4cc193e6 0x5cc57787b4993f))))) (q (q (q (q (w 0x327a3dac89918fe 0x2f8444c81731956 0x151c29d87b51987 0x2c0a3dac5410a8a) (w 0xa540e18cc5983e 0x31fc57782bd0582 0xc5465288e6998f 0xb7c0a38ab5082a)) (q (w 0x28dc24484a50aa2 0x102464a8349138e 0x327c21c843d118a 0x10cc5a38bc718fe) (w 0x331c32a814797c2 0x1ed45e385470a76 0x1c8a32ac5410a8a 0x19123dac61f0792))) (q (q (w 0x1c82462c5e106aa 0xf2436148e796b6 0x27bc46249c78c16 0x26fc3b84b5b887a) (w 0x26fe5a38b5b0c02 0x32e465b8cb50b9d 0x5cc1b6878118fe 0x14ec03c81550d1a)) (q (w 0x151432d812d042e 0x78c13882950326 0x2bbc15e82c11502 0x196e2a0865502e6) (w 0x1e241e88cb50bbd 0x14ec3c989150f0e 0x31fc32a84330a8a 0x1e2632d8be10a82)))) (q (q (q (w 0x17a43178a590da1 0x196c3c480170dae 0x1e453846558caa 0x2d1c53985c68cb7) (w 0x151c29d85450cf2 0x10842e485cf0ffa 0x150432a865b0866 0x1e2620a8a068cab)) (q (w 0x17243fe85d10cf2 0x1fd43fe85d104fe 0x5409147938a76 0x2bb416081e3042e) (w 0x48e03980c70a8a 0xaf4160800f1005 0x200e03985410246 0x2dc42a081230f25))) (q (q (w 0x48e0b986551006 0x19560de8c6b057d 0x16402e830d0051 0x1e4e00b8b748053) (w 0x172433c87f50ffa 0x1b4c5ab86d49007 0x245600b860b0dae 0x21820a3ccc3028d)) (q (w 0x320c4014861852a 0x16742748be696af 0x8cc4308b03002e 0x15042a28c7f046e) (w 0x8dc0a34c6b8246 0x8ec2a08c6b0a8a 0x1fe20a3c1230472 0x51c5ab8c6b80f2))))))))) (q (q (q (q (q (q (q (q (w 0x1504091823b0a8e 0x2d5e27485c6828f 0x8ec2a2865b1006 0x48e0a385410246) (w 0x14a0a3c3271701 0x5cc3bc40538016 0x200e03a8bbc8ef3 0x326a5a6c0731699)) (q (w 0x5c1304b818382 0x282600b8a0884c3 0x24fa27ac2e109e9 0xb94559493f8e96) (w 0x1e2e16c878a9567 0x1dfa226c0150899 0x91c09a477f85ae 0x23362d188cc826b))) (q (q (w 0x30e24cbc5a7132d 0xa843c14bbd85b2 0x228e2b588a28f07 0x3a43acb8710e9) (w 0xb7c24d400f83ea 0x24be153892e8937 0x233a3d2c2a70f49 0x11741b948cf8ade)) (q (w 0x11764a68a2286e7 0x154a511c5a90aa9 0xa7c3304c398b3e 0x10be2178a2c9907) (w 0x82a216c42d1329 0x139c44f4995854e 0x28b616f8bf6913f 0x22925fbc9f11971)))) (q (q (q (w 0x166c5e548a58b3e 0x2ace16c8ab29797 0x24c23bfc2e10efd 0x13844cb4931802e) (w 0x126e16b849a932f 0x320a0b0c59102c1 0x2e1c04d4c838b56 0x9a423288688137)) (q (w 0x3192434c879097e 0x170c5648a990f12 0x9c414682890386 0x1e2654182bd0582) (w 0x2bfc54c8b9f1899 0x1e2410c82370466 0x10cc2a0853b03fe 0x1e262a381231506))) (q (q (w 0x2e7c63284c91199 0x27c45e18c690b86 0x233603c80e890f3 0x241413780470f75) (w 0x45c15d4905929a 0x1a34132826701d2 0x151444c8baf1586 0x1c8c5d3889c822f)) (q (w 0x26fa561c61f0ede 0x25ca4dfc4330f12 0xf1c3f149738f12 0xf14048800b0cf2) (w 0x26fc03980c712e6 0x9b40b181568123 0x25ce04e828d0572 0x241605189050189))))) (q (q (q (q (w 0x31c5ef800b11ed 0x24140488be100e6 0x246091817312e6 0x24247bc9b10581) (w 0x2a5c2e440918a76 0x19e42ed85cf0ffa 0x26fe32d89f11363 0x30c5a680cf0ba1)) (q (w 0x93c4df4a978cb6 0x14ec2198973120a 0x1e2409181730122 0x30c0398bb28123) (w 0x1ff2482c433049e 0x1e408b497396b6 0x10cc0b98b4712e6 0x48c3c48091120a))) (q (q (w 0x1f8c1e389728123 0x8c54041178cf2 0x5cc04881170047 0x233435640918f12) (w 0x253406280c30026 0x8c5ef41178146 0x14ec048402397c2 0x1e244f981730046)) (q (w 0x1f8a011c123022e 0x24632d86791772 0x21143f188590b91 0x1e540488a97012a) (w 0x14ec32d8433049e 0x48c4f981170046 0x5ac0e440238a82 0x2741468069057e)))) (q (q (q (w 0x1a611c8233046e 0x1ab62e880cf0c09 0x1e240b980691951 0x8ec2198239168e) (w 0x1e2609181170046 0x93c0488c851921 0x8ec11982370866 0x48c08b80230472)) (q (w 0x83c06140918f12 0x48c048809d13fa 0x2f12011c5470046 0x1cc34a409182ce) (w 0x48e16083c5168e 0x83e2f480d90c15 0x48e5a382390245 0x1b1a34ac1c116a1))) (q (q (w 0x15941f847898f26 0x2416207858487e3 0x182a4b9c0a113b9 0x1cfa4dfc6210ae2) (w 0x13244cb4a978a8a 0x1d1c0918a1e95ff 0x1d143a485250e86 0x8c0b98a970e8e)) (q (w 0x21be43787488247 0x1fb45418b9b17b9 0x13a400b886e952f 0x8c54b86c70e7e) (w 0x48c2a280230e8a 0x19145c587348047 0x1872091cbf714e6 0x186c30f886f95fe)))))) (q (q (q (q (q (w 0x2e92091c1230796 0x48e091876f1756 0x1a34466c8cd0b81 0x9c444c8123175e) (w 0x1d9c466816c8247 0x1db439b840f14ee 0x2264091870d0c8e 0x48e08b819304e2)) (q (w 0x28f4466c349133d 0x1dc45c982e90796 0x48c38a87770c4a 0xa2c14680fb047e) (w 0x45c15e82c11502 0x8c4d281730f02 0xf2c437861a8247 0x2dd2437cac31116))) (q (q (w 0x2a64646840f1516 0x222e138828b18ca 0xafc0e481631495 0x8dc3c081171116) (w 0x5cc09180690466 0x257e5c9895e9117 0x292e3bb86250ee2 0x1db41e587e70aad)) (q (w 0x222c3108a8b8ee6 0x48e09182191496 0x27cc13889050c6d 0x1c5c3948795057a) (w 0x8cc10885bc9117 0x2bfc390888b046e 0x17bc38f8723033e 0x45c09187290e4e)))) (q (q (q (w 0x84651e83ea8247 0x1514091488b888e 0x48e01181731512 0x24162e38aff0bb5) (w 0x26bc1f582db01e1 0x2ed439d49f38886 0x1d9a525ca070c4a 0x1c8254bc6d302fa)) (q (w 0x1ca438f872315fe 0x2d4420e8a4a96a3 0x2c40628037152e 0x1b403c89f30812) (w 0x78c08f821706da 0x31f409684dd0532 0x2a04138819302d2 0x2a244d282bd0582))) (q (q (w 0x5cc44c81230046 0x5cc437836c8163 0x21be3c98b18825b 0x864437812d16a1) (w 0x8c54487810162 0x4b6091817306da 0x1ca44afc95f0c49 0x864561836d025a)) (q (w 0x8c54481230162 0x58c0b6412d82e6 0x59425f49f38392 0x202c4f982bf1192) (w 0x8dc544823f1116 0x27ce4f982be9497 0x2a6400b8b750b85 0x292c4f982951606))))) (q (q (q (q (w 0x22640918023025a 0x8cc11b81730f02 0x2bfc367412d8162 0x2d444af8c1f0d9a) (w 0x31ea4afc1730f02 0x31fc1b6895f10de 0x21be0b987811586 0x21ba4afc9f70d85)) (q (w 0x8c544812d158e 0x86444c812302e6 0x2a2c39241238162 0x2c410c81230c42) (w 0x2c60b980231512 0x2c2091c27f1715 0x2e2c64640b18a8a 0x4b656485c31532))) (q (q (w 0x9c414682891976 0x16f205dc0bb057a 0x2efc5cf8a99113a 0x227610c823310df) (w 0x321408b86950176 0x14416040bb8162 0x1cc11c882b018e 0x196c48285ce80a3)) (q (w 0x192a482c2c10326 0x307c36b49f38132 0x2ec63f836d120a 0x1e0401180b100a2) (w 0x226408f436d82e6 0x137405d817306da 0x269415e82c102d2 0xdb601180b100a2)))) (q (q (q (w 0x1ce45d587c30da9 0xdb62a2836c8f87 0x138c482cc7f1989 0x292e15f8bf51702) (w 0xa60b780410051 0x292c15b865b120a 0x2ec34a836d0466 0x2a2601180b100a2)) (q (w 0x2a24271802918d1 0xdb41198a4b056e 0x196c34a80510176 0x3192014c0230162) (w 0x9c41468289025a 0x9a058c89d057a 0x20ac063800b00a2 0x2e3f680730efe))) (q (q (w 0x1fb454181170161 0x6f443740518016 0xaf415f82190466 0x8c014800b0fda) (w 0x39c24385c68163 0xb84516830f0606 0x13a43eb83631116 0x3234581801714ce)) (q (w 0x2c3f68ba10206 0x1dda05dc2c102d2 0x31a073c6490f86 0xdb603c812d889a) (w 0x8fc34ac3631115 0x2c05d87c395de 0x8c01480510162 0x2ec3e18ac88177))))))) (q (q (q (q (q (q (w 0x2c3f682c102d2 0x2ee05880230052 0x1f5c1b1887b0421 0x8c014800b056e) (w 0x293a058c0bb0162 0xb5c07a40bb883a 0xb6c07a42119116 0x1c323e1c44307d6)) (q (w 0x268438a8711140e 0xdbc3e184090832 0x2ec14c81010422 0xb041b6827102d2) (w 0x2f0a005c00b057a 0x24145d084e71956 0x151443a40bb82e6 0x2ec0de82bf02e2))) (q (q (w 0x144058800b0466 0x2e01180290fda 0x8e2ab8b751725 0xa62118c530885) (w 0x2a62028c2371209 0x2b22058c28b0512 0x2ad205dc28b0512 0x8461f484450f36)) (q (w 0xdbe22183dd1539 0x1672005c53b0015 0xc6c445479b990e 0x1bba18dc9a5088e) (w 0x256c4eb482b9162 0x5c4346486f888e 0x190404c8730913b 0x2e2a0800a92b7)))) (q (q (q (w 0x1a743158b8b0d15 0x10bc2ff49d78d32 0x1cfa217c7470e4e 0x1d243a1874115fe) (w 0x2e7c5cb8bbe9497 0x1d0c539873e9513 0x21a2545c7490e8a 0xf1c363486982a6)) (q (w 0x311439146c38d86 0x31fc5f48877078e 0x1b1c480863a90ef 0x21dc3a487450e56) (w 0x54c5d78a6490ef 0x181c2928b209203 0x1a6c34e86890d26 0x1f9a349c6990d2e))) (q (q (w 0x186a011c5570046 0x189234bc71f0796 0x2a5e3018621170a 0x1ca431b827f0b09) (w 0x11042048a970796 0x138424584fb0692 0x17545f44a97878a 0x2f746328b9f0b86)) (q (w 0x27c413882890516 0x296431745d58afe 0x1b5c36886c70bd2 0x1e243a24a59802e) (w 0x175452c8be90e92 0x1a322eac57f13e2 0x39a3c4c28b02a6 0x39e3938773158e))))) (q (q (q (q (w 0x2e7c2e18a7b18d1 0x9c4144828b1786 0xa2c5244a7b93e2 0x1b1a55acbc90512) (w 0x1d7a48ac017122a 0x1d8a561c76709ca 0x1c8258cc76b09ca 0x147443a4b51989e)) (q (w 0x2c245448bdc8a3b 0x8641198b7b0afe 0x6bc44c82bd10d2 0x1e2453d48698352) (w 0x22640d7886910eb 0x15fc5448b0890d3 0x86411b8bdd1532 0xafc160828b0f12))) (q (q (w 0x21a644c886912d2 0xa243c4887917b9 0xb0415e8ba3035e 0x21c44c88690472) (w 0x16d43e38c6890d3 0x2dec0d4898b168e 0x2a1c10c82330266 0x21a414682bd057e)) (q (w 0x2c04382a90a8a 0x24142708c6890d3 0x6bc15482331316 0x2f8452548798352) (w 0x33c21745d58baa 0x1d1c64a86490c46 0x2b1c43b442f8baa 0x226452c8a8b17c2)))) (q (q (q (w 0x21e415e842f01ce 0x6d40d781931132 0x1cc00740e7968e 0x39c11c82bd0532) (w 0x39e0da81a90a8a 0x1ddc3b48c95120d 0x15fc61580230e8e 0x9c463f8899097e)) (q (w 0x2d1c48a816502e2 0x86411c8165101a 0x25a415f82c10532 0x287c49f402381ce) (w 0xa4c6348a99173e 0x8c5a38879057a 0x39e2a281a9035e 0x2e7c49f83c7143d))) (q (q (w 0x2bb46598bdd1532 0x15140738a871882 0x39e01181af0352 0x10be270874b165d) (w 0x8dc0288c690a8a 0x25a415f82c1052a 0x21c434802301ce 0x2c34940238016)) (q (w 0x16f41e587c6810f 0x262c2da8bbf18d2 0xaf410c823316f6 0x39e0d481af0552) (w 0x226404381af10ea 0x275a043c5450016 0x2ad409a83e30422 0x1a1c348869b1576)))))) (q (q (q (q (q (w 0xaf413880230016 0x2bfc5e142118472 0x64c44c893f0f12 0x5a414481af18d2) (w 0x8440d780b10a8a 0x8e415e82890b6a 0x1a2043c00b010e 0x4cc1198a490376)) (q (w 0x1a42a280e680d3 0x21c14682bd150e 0x2c9443a40698016 0xb041458237157a) (w 0x1a60058069057e 0x222c223830314fd 0x21e245899f0692 0x110c3b6806b0ee1))) (q (q (w 0x1f0a073c3c5152e 0x1dc45038409135e 0x6a414c80870eda 0x21e415e836d04e2) (w 0x8c0058bc90a8a 0x12c585408780d2 0x1e4c366421190ce 0x84404387630ebe)) (q (w 0x151443c82bd06da 0x21e034800b1792 0x31fc07389f70b09 0x1a5c1e284430812) (w 0x9c40c98023010e 0x2f242a28879057a 0x19e2043c00b00d2 0x21e415e808706da)))) (q (q (q (w 0x2c0348bc90a8a 0x2a645cf8b20810f 0x30c449f8bbf18d2 0x21e415e80870526) (w 0x2f242a281a9035e 0x123a043c00b00d2 0x111422383e707c6 0x122c270899f0692)) (q (w 0x2b404940e78b9e 0x39c2e340ad888e 0x3c03b80ad078a 0x6bc14c810103f6) (w 0x8e415e81a9036a 0x2e7c1d98ac8801f 0xa4c65985b5127e 0x6a40d78023001e))) (q (q (w 0x2c0348bc90a8a 0x21c11c82bd04e2 0x1d842db89b2801f 0x7fc2a2800f0ede) (w 0x24d2007c06918fe 0x31a2011c2990096 0x14611b8051085e 0x2f2402882950045)) (q (w 0xafc4b4800b00d2 0x3e2a2800f0582 0x2f3a011cab50729 0x1fb401181b712d2) (w 0xafc5af8bc88047 0x8c07f81bd1506 0xb52005c00b001e 0x1504005400f86a6))))) (q (q (q (q (w 0x8e14a882c8017 0x2e7c2a9848b17cd 0x105c2c0405198d2 0xd3c00740698a56) (w 0x6141a1400f81de 0x9fc03540778982 0x21e402812880d7 0x2a073c23315dd)) (q (w 0x1384366400b8a8e 0x138439f41298da2 0x4fc12d42118e86 0xd3e0ac818a8467) (w 0x16f454c83c717b9 0x1c8c1e3874286a7 0x1b0c36a436d8ede 0x1dbc2708760872b))) (q (q (w 0x105e074868c8767 0x2ae2217c0d90bd5 0x182a260cb3b01ba 0x171a295c6bd01b6) (w 0x253a2c2c5cf09c2 0x17242e387fd0a4a 0x16d600585cf0ffe 0x16d42dbc3c716b1)) (q (w 0x151c0a045b58a82 0x2c3458545d5878e 0x1a5e04e85d08d27 0x1fda217c42f0c19) (w 0x181234dc7f50aee 0x8c43c1407380e6 0x10f427882b48f13 0x15bc2a085c889e3)))) (q (q (q (w 0x3a4137456f8fee 0x15be2b7894d0f76 0x15de35e85770db9 0x19e2278c4f10b39) (w 0x15ac3bb45b58b6a 0x139437247938daa 0x102c3fe47c38dc6 0x176a2dbc5b70872)) (q (w 0x1fda406c5c709ca 0xaac5aa45b78b6e 0x20b632e86d68557 0x15442c1815f08b5) (w 0x149413c8b4f1526 0x10f421c83210822 0x4440c5415f802e 0xbec23841118366))) (q (q (w 0x45e08b85b685f7 0x15442c18489153d 0x21a62048a6e88e3 0x248243ac4091171) (w 0x21de25e8405098e 0x45c3d68bed1791 0x226465547ad8016 0x1eb62db81170f5a)) (q (w 0x16743e1831d10ed 0x1bb429286bd002e 0x24223e1c8990dd2 0x112c43a85250556) (w 0x1b4c36b86cf0a4a 0x2dd2155c0170d9a 0x104a406c2ab101a 0x62c077810505f6)))))))) (q (q (q (q (q (q (q (w 0xc54258813f028a 0x1014117857d0a9a 0xd2454982b108e2 0x10e421e81930812) (w 0x2b0c3b38279169e 0x1d7c3a8870b0ce6 0xbee155880d0da6 0x514158822f06e5)) (q (w 0x12cc256852904b2 0xde418a85130a32 0x10241908403080a 0x1dac21c843d0896) (w 0x19ec3ba86d71632 0x13ac15582fb0ec6 0x5144348438828b 0x16dc08b87ad0f86))) (q (q (w 0x2c2ea800b0b6a 0x31fa08bc541022e 0x1ca208bc1170ade 0x150408b4145987e) (w 0x966347833e822f 0xb0c2e380df02bd 0x1fd42e487fd0ffe 0x57e1bd8a0481bf)) (q (w 0x1fdc2e487fd0fc6 0x45c2a380950f2a 0x1ffc1428b408557 0x2842e885c90ffa) (w 0x45e08b800b0556 0x37a155c8251979 0x2c08b85d518fe 0x36c2ef40df8a82)))) (q (q (q (w 0x35434b411781ba 0x1cc54842fb8ffe 0x1ffc06e80db000e 0x1742039c00b01be) (w 0x34c2f540df81aa 0x19e2190cc5d0c62 0x14044b4437380e6 0x2b2c17b889888e3)) (q (w 0x3022256c31d11b2 0x3fc62144b18232 0x12c349452988c2 0x101420c83868a9b) (w 0x29ca2b7c14b080e 0xb3c19f457d878a 0x2e743c745b5859a 0x15f42e445b78b1a))) (q (q (w 0x1ff42e786790b8e 0x171a2bec54118d6 0x173c33c85db115e 0x15f422083490ffa) (w 0x22645638c6b0296 0x16344d8457d8a82 0x22645638c6b0b26 0x151c2be84090a82)) (q (w 0x31ac3f1457d8a76 0x151c2be85d58022 0x19d4231897c8afb 0x28dc23187be8ce7) (w 0x19cc187897c8ceb 0x1f5c339c3e7063a 0x15f40a583630a76 0x1a4e222814a8afb))))) (q (q (q (q (w 0x15f62a3857d0ba9 0x175623184650a09 0x1a34bc19b18cd 0x1c2e343870518e6) (w 0x52a2bec5450af9 0x16dc3a747518886 0xeec3ba45b78e96 0xb3c18c89848777)) (q (w 0x1d5c38882e88f1f 0x1d5a3d6c3d707aa 0x40407d80ff00a2 0x1d3424588f480a3) (w 0x1d3c3ac87570e96 0x2afc33947bf8b2e 0x111a3e1c3031386 0xf54223480d891e))) (q (q (w 0x21d606689c890d3 0x177a425c0a31095 0x1ec538487781a2 0x21d6142887490f3) (w 0x173c38a87c70b8d 0x1d6443a863e8f8f 0x21d42e848af8b36 0x22bc1f480050e2a)) (q (w 0x21d60a5841d0b36 0x1441f480050f8d 0x106c1e2858d0cea 0x61433846758296) (w 0x297456584c51436 0xcec05183fd0cea 0xee443a80c70186 0x8ac22a853f0a86)))) (q (q (q (w 0x24ac1e9841b0f5a 0x30a1dcc14b07b2 0x2664222467180f6 0x1f1e01b817c8ceb) (w 0x178606680d70bc1 0x111c51e83b710c9 0x175402848758296 0x11141ec892b0456)) (q (w 0x1d5c3578897088e 0x52c2c6887505ca 0xd0a028c53f0afa 0x180a0a3c0c5028e) (w 0x35c30f487790ee 0x1ec1e148978bf6 0x1e3c5ca43c385ea 0x258c3a548af8296))) (q (q (w 0x186463485430456 0x3fc3ab86af0baa 0xf64457810101f6 0x15f40a58bc1078a) (w 0x3cc20b405180a2 0x1abc1dc8444882f 0x15f40a58bc110ea 0x28343f1405180a2)) (q (w 0x2f040a58445091e 0xee602880111042 0xee40a585b50ce9 0x14844ac87ba8ceb) (w 0x118429e83e707f2 0x52c22286fd08ce 0x21d4218875290eb 0x1754530874f0e9a)))))) (q (q (q (q (q (w 0x10243ab82e508c2 0xb9c1f584450eb2 0xee40a58bc100a2 0x52c43480518cea) (w 0xee451689648773 0x14417082d70296 0x21a64ce87628ceb 0x105a43ac88d0a15)) (q (w 0x178415a441781da 0x5ac01a488d92ba 0x22e632782b4915f 0x1440a587c30fad) (w 0x22323e1c3b90cea 0xc0c3ce8a7f0082 0xb7c16b859b0b1a 0x10743e1805105c2))) (q (q (w 0x24ac22386750296 0x166e2be864f0296 0x166a3e1c0d7000d 0x1440a586930fa6) (w 0x14cc3e082bc8d27 0xfe402387bb08a6 0xc0c1f3879d1386 0x1a4c19d8bc1135e)) (q (w 0xb5c2be814b0a7a 0x19d402882e105be 0x4bc16045338772 0x152424381870242) (w 0x270c53f804708ae 0x2f0418783030f3a 0xb5c2be859b0676 0x19d402882e105be)))) (q (q (q (w 0x52c22285330772 0x1460a580510fa6 0x15ba1dcc2230f05 0x14dc17c45338146) (w 0x2084378848f0adf 0x11141f083d70022 0x166e028814b088e 0x51c4cc804708b1)) (q (w 0xf84222859b0b6a 0x51e0a58051088e 0x51c2cd8537176d 0x14422383d707c2) (w 0x164c5bc40518296 0x23c09c8052828f 0x10fc03a87d90fca 0x2c522cdc0510296))) (q (q (w 0x1e3233ac33b12d6 0x35c2be80810c9e 0x26142db87ac8d27 0x150c1ab83c507a6) (w 0x16de028814b06c6 0x27123c6c0d714f1 0xfec4db8637060e 0x1c5c410814b162a)) (q (w 0x28921fdc0110de2 0x103c22186370736 0x22ca3cec4310812 0x112c0e943418682) (w 0x1c1438685c70fd2 0x1458687110d0e 0xe441e185ce8d0f 0x1c2440c89850ea2))))) (q (q (q (q (w 0x1441b183570e9e 0x2ea43b147ad8296 0x150c20487ad11aa 0x1f0629f85b70ea2) (w 0xd242cb858d0775 0x3a42df43bb80a2 0x1aea3f2c57d0096 0xeec22581d30862)) (q (w 0x266a0e9c48b0afa 0x1acc3b3876b0456 0x15f43e0848b03a6 0xe7c2cd892b0f5a) (w 0xe441e187e51576 0x10243df88190b1a 0x14fc1a485b70ea2 0x1440a5854306c6))) (q (q (w 0x17fc639877683a7 0x1f9455d81d30ed2 0x1efc40c83910786 0xd242c685b70ea2) (w 0x52c028836506c6 0x74e29f85430f5a 0x1eb40e9857d0d0d 0xfea0e9c53f0a86)) (q (w 0xeee2be881f044a 0xafc4da851b1731 0x20840c9819f0582 0xd8c4dd857d0002) (w 0x1440a583650bde 0x1e7419d43fb8022 0x1c9c1ab88d70776 0x1c842be80010e2e)))) (q (q (q (w 0xd942f783631376 0x1bc40a588211032 0x74c3fd80510022 0x16343fd84c9115a) (w 0x1c8439383490b2e 0x74c0a583631376 0x1421ddc0510022 0xeea218c1a71266)) (q (w 0x65c1d2451b8a72 0x166e0a5805106ba 0x16f22dbc07f018d 0xafc1218249160a) (w 0xcec53b8271057a 0x1c8438b840f1372 0x1440a583631376 0x166c31b857d0002))) (q (q (w 0x441dd88210de2 0x4428d87290a36 0x9c442586ca8777 0x17f458a86208a37) (w 0x17fc58a86228d0f 0x1e762be864f11f6 0x95446447ad8d0e 0x74a3dfc2c1057e)) (q (w 0x1c2417441d38a72 0x196436047c18e9e 0x174443980950146 0x2c3438a8705129a) (w 0x228c28d4659800a 0x18fc264858d14ee 0x1964403874d0eb2 0x10741b1835d0f82))))))) (q (q (q (q (q (w 0x52c204832d0832 0x1fe228dc3bb00a2 0x172c4fc87e58032 0x52c1ae813f0292) (w 0x191413f825f00a2 0x254051809f0da2 0x1d942c983810806 0xd743e0885b0b9e)) (q (w 0xd8c1dd851b06ae 0x187a2c9c0510296 0x1d3c1ab822b1876 0x52c1b186b50e12) (w 0x1b422e5c57d00a2 0x1db42e5892311c6 0x216c2e780470b26 0x1dbc0e987230776))) (q (q (w 0x1441b1857d0d6a 0xd943d645938296 0x8942c980510296 0x1eb603789308b97) (w 0x17a2218c4310bbd 0x10c458a85e10f96 0xd941c08403013e 0x1862218c0510296)) (q (w 0x10c417485f5162a 0x52c1ae836506ae 0x1872218c82500a2 0x89421885f90d26) (w 0x164c028814b06ca 0x114a218c51b0776 0xfac1c7839901d6 0x74c2be87510a7a)))) (q (q (q (w 0x2094028814b06ba 0x18221ccc51b0776 0x193c21885e7162a 0xd942be83990676) (w 0x10c62c980510296 0x209402883571875 0x256422c44538296 0x146c1dd843108a6)) (q (w 0x188c1cc86748863 0x1ae43ab85ff08a6 0x146c1dd857d0862 0x164c028814b06ca) (w 0x27dc49186868863 0x52c1b285cb0c9e 0x74c000859300a2 0x6424344538afa))) (q (q (w 0x1efc063891700fe 0x100404f8339066e 0x15241f5838f13da 0x74c1dd857d0ea2) (w 0x52c1ae83630a36 0x1e722e5c45700a2 0x193c2298687167e 0x74c2be85cb0676)) (q (w 0x164c028814b06ca 0xf7441144538862 0xd5c28d875112b2 0x114c0a5805106ba) (w 0xf7628d83bb104a 0x164c31185cb0ce9 0x17fc2be86b90862 0x1440a5836507ba))))) (q (q (q (w 0xf761ee867912b2 0xd9430086930b25 0x10c61ee80510296 0x10c419d83990b95) (w 0x1ff44ac83dd0c4a 0x195c202439987ba 0x146c1dd83990146 0x88c58a439980a2)) (q (w 0x1c2440383a487bb 0xd8c1cc83bb0e9e 0x158a218c0510296 0x3ec2338463049a) (w 0x9e453b424d8202 0x206438a87050d82 0x102421f8419049a 0xaa41cc83bb0afa))) (q (w 0x93621880510296 0x1abc2fa83dd0c31 0x10c41268825074a 0xeec028857d06ca) (w 0x126c14b0732 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(1,1026919682631073927),(3,9664774160),(4,549916578125628597215060713394414268252194),(5,1116998822741934174),(7,18777373889420711654804180977653661713),(8,14630510679),(11,516155),(15,891813343278465159),(17,106114617548957),(18,7822338328240803946633),(20,1013427026764472460),(22,12550848575),(23,136905372827849),(30,127007552839815),(40,1704031),(41,114910240563337),(52,38690238463192243219636253),(53,8154023897061214609437),(57,614087779472288341232139903070),(59,8707921663066107158703),(65,65591900248762061748813964),(67,766339072268365679193342763348224099478623042353416699938),(69,3578961118364319481888),(72,1067478468093370536),(75,132506252443793),(77,8892326058356624605360),(84,117659959247000),(86,557138306461838821665126088838),(88,9150454359204419666040),(89,14832607381),(91,8117486213078185050256),(92,100063209373750),(93,8929093430319905046642),(96,84672664182919),(111,702635215658950689),(112,2170465435547780508135207559380998),(113,37178785752499914044407826),(114,194620672491619),(115,106115154485405),(116,13020520582),(117,106115355820211),(118,1859718),(119,14905419600110310195234),(120,13020504198),(121,13020536966),(122,13020602502),(129,107214464712872),(131,7896075755594160406614),(132,95663820357678),(133,132506722246832),(136,1085468127255675049),(137,792729753027199111),(139,684626314707607585),(143,8707921672960638042284),(144,819750800968704134),(145,4612231017210325721117),(146,1035927981128999046),(148,1080990366889271354),(150,6973707030560253329543),(154,1013428676367556761),(158,1121521666642116802),(160,117660630597718),(161,436897548205604886),(162,133055269265494),(163,4612208488217139748893),(165,1835103),(170,102266259734699),(171,128654538801323),(172,128655344107691),(173,128655344124075),(175,37783433386478436409335834),(176,309521584070648515997811310680),(182,1080993118353236138),(187,34760712756848120325087279),(188,8892357580805304238225),(190,481917598943272974),(195,100067437764751),(202,117269494144196338226946082),(203,8412728729037172129949),(204,75264524628598617919791298),(213,788225053955334286),(223,1085462628489371790),(226,132506654679185),(231,136902151209141),(233,15705235551),(236,4612231017210392879163),(237,8412557571359201657000),(239,102266796671155),(240,133053122248883),(241,133053390684339),(245,542278793643060787966607294496),(249,134702725243050),(252,106115422945461),(262,102816753819818),(263,6862873421734660751393),(264,1080990369439408224),(265,73450951463264431780536494),(266,8301953677456122576942),(271,123617129618052973334986786),(281,770182610516664370),(282,837765749569536142),(286,10268893238),(287,123709689503900),(290,75263159416390583672053896),(294,1053944577587404865),(295,123159933321309),(296,1013429777423040668),(298,1116994424628682904),(300,8892357580804834508994),(301,549472143847866410),(302,8892294512816187121750),(303,549472143847800858),(304,549471593488007194),(315,8929061886975671803965),(317,4612231007314721300512),(320,123617277192009961460531234),(334,11745280145),(337,4501523517975896342554),(338,873798944769106062),(341,8670987649120252543110),(353,1097795),(362,14942313105852063088706),(376,132504641192071),(380,8486466158589417947330),(381,7084391982655930638369),(382,4722875446807511826479),(384,8412701696993644462222),(386,1049465171377447046),(387,8412728726838417309849),(393,72846488431829688402452620),(397,74962034905763282190729368),(399,128657491853515),(400,864776900026572833),(401,1427417854162500322854617336213607913999630402),(405,111611974123661),(410,9187505493131415617730),(413,12885680192),(416,118761685803103),(421,13960265774),(423,8633913992795529773222),(425,74961665921321318558793817),(429,1026937277300359313),(432,136902151209143),(438,9150666047630171045977),(439,8892357587952868016281),(441,74961887142613322904117342),(446,136904298954937),(447,1058471271456235674),(450,119861130461395),(451,133055269994707),(452,136902151110825),(453,133055538446547),(457,119309226336310),(458,9150593984536695742522),(460,16644915295),(467,117655596744790),(468,517963990832963654),(473,1117024664419237999),(476,38688024552121536008626193),(477,15705260127),(480,109413622022295),(481,118761685926023),(495,129207314882773),(499,1035947225669828810),(500,68917073748282960992862402),(502,8892380109248801398926),(504,2596457949340327161232015558926418),(505,127005405601927),(509,981902379463729201),(521,122408351372412926619615298),(523,131957167505542),(527,8412710713539151020189),(528,132504104665233),(534,4243188036150737166358),(535,7084234350619175419937),(536,15704391775),(550,6973707030560253272199),(551,1499311),(554,1859799),(555,16242262243),(556,1876102),(557,2454431560583041301546289728946210),(558,8412701696994047139994),(559,265742617940377622),(566,4612122917624928018464),(567,1049399193229869094),(568,1085497816351514805),(573,119861331804371),(574,128106460790951),(577,133056142303399),(578,109413622153383),(582,4464621029226359300121),(583,1026942225639629000),(589,9187564041576979701936),(592,1117024664621465768),(593,1080992019110232232),(594,1117020816129196200),(595,1117024664621220008),(597,4612122919274195460125),(598,73148683042790293212610695),(600,1053944579668435079),(608,864787345319927841),(613,9187505493132019638466),(614,129206374768782),(617,132504104698001),(618,38690090848697359412887599),(621,130307833176236),(622,131957301805228),(630,1085495067505434827),(632,21270122666334068268258469776724525088),(634,1085496168560730313),(648,123709823754385),(651,4280162600086766542898),(653,15705284703),(654,74962293200719305290121384),(655,1121528814205984976),(660,129207985717422),(661,7084387477404552478753),(664,134706416484532),(665,8929210537655118815327),(678,1433734),(685,1103485275215413400),(695,9187442433390380908738),(699,981890284366291008),(702,1499231),(703,131957100691567),(706,131956831469679),(717,1121521664561225823),(727,15705260155),(729,129207784546474),(730,1704131),(731,963870386017124486),(732,15089887040847405711394),(733,3187043),(734,963869287847886934),(735,8486322025257252274310),(736,13020520598),(737,98967590600828),(738,3350845),(739,15436136550),(740,16241442930),(742,15052993570294320398402),(743,16107225200),(744,10470080540),(745,9187505493132220842129),(746,16175112400),(747,810742502202146832),(748,75264044999737504878313617),(749,15704572010),(750,562985691509096496),(752,702640711069343769),(753,15705358563),(754,8080588237275466612878),(770,10201645080),(788,2040035),(806,1040440927074992270),(807,1116992773347090489),(809,3800308533151081553942),(810,132506721984685),(812,128657558888604),(813,12282110087),(814,563003285842886688),(816,38690090632502035633012768),(817,70730646931632092980822150),(818,111062486999175),(819,129206576586950),(821,15101173958),(822,4243165518152532975642),(823,15101239507),(824,14429667463),(825,74962293182698862218494160),(828,16644096120),(830,8053997654),(833,114360954577031),(838,1080993118353195178),(839,1085492868750647490),(842,9150670551779554951320),(843,4722659249833927507985),(845,119859250774139),(854,702645113746890785),(865,8265105217604838694970),(901,579414879939379711497990971472),(918,1035947225669755014),(956,1080969473349263407),(957,1026942225639678146),(958,128657491828878),(959,132506252288153),(960,131956831797359),(961,4722659247634904252433),(962,4058747620858488348719),(963,9150621011629736509529),(964,38690090632493787752112145),(965,1058472370632261837),(966,4464621024826768957457),(967,8670996659068152242379),(968,869298094726357162),(969,136351925100664),(970,16242131067),(971,129207382008018),(972,15839617219),(973,73148055704841109252063294),(975,616566986015765833424005963970),(976,1058448728514674830),(977,33249260347934903160397866),(978,4464621008333423632416),(979,963870387493060671),(980,4722929499351238410332),(981,106115422920874),(982,4243142982560129671193),(983,128657491705979),(984,8892366589103600689286),(985,72846414752945833545949355),(986,8855401009271242760281),(987,9187564041576979857602),(988,896295497529737232),(989,13020586118),(990,123708346867854),(991,74960522097089058780184728),(992,1080980472493310064),(993,648592017982758937),(994,4722911480553876947000),(995,644073574545883183),(996,102266998014131),(998,132506990739681),(999,8412728728488691384474),(1000,14698373270),(1001,123709018415257),(1002,132504104665263),(1003,16175079640),(1004,14429659278),(1005,14429667481),(1006,120406858768467),(1007,65893172346843405939556384),(1008,1433754),(1009,14362394710),(1010,1368199),(1011,9150675058121249792105),(1012,12214911030),(1013,4612122903329330561056),(1014,132504104657065),(1015,132506252411081),(1016,14631256187),(1017,15033958529),(1018,12483346490),(1019,14630830170),(1020,1228935),(1021,119861129740383),(1022,1097852),(1023,12885999680),(1024,15033483360),(1025,14429642776),(1026,2535581007851665260734022372622370),(1027,8412728729038447321282),(1028,127008023118026),(1029,131957301846209),(1030,8412728729037709074632),(1031,1058470170803527855),(1032,1058448728581857422),(1033,8053899350),(1034,680106771759169623),(1035,9187505493131684053186),(1036,1026944424327389378),(1037,16241516658),(1038,8486511180284925698087),(1041,954875284611940486),(1042,14765744323),(1043,517946396499173414),(1044,4243030392569378160662),(1045,117654052954134),(1046,6862625694617493258272),(1047,9150548936445525671993),(1048,127008626122806),(1049,806178421918326806),(1050,11745312918),(1051,64684652643872754857623598),(1052,8412728724089973784721),(1053,544999333096251417),(1054,11812593834),(1055,873801143859667117),(1056,4501523500931586908202),(1057,12550643862),(1058,102814740168794),(1059,1058448728581857446),(1060,1085496717980573866),(1061,120409543901371),(1062,12282183833),(1063,96768768532615),(1064,1085496717980590253),(1065,1085473625686343855),(1066,16174882951),(1067,136352327803005),(1068,36876480672772091640733722),(1069,123709084893296),(1070,16644833409),(1071,15101173935),(1072,132504104575133),(1073,8412584591307564245134),(1074,8412728724089906725062),(1075,131956831969391),(1076,569489294773403208519552344093),(1077,1040432130981970062),(1078,85766269542459),(1079,68009751991583457846370444),(1080,114362699333767),(1082,596757224307512972147276840992),(1083,5756068777309939965976),(1084,14429593735),(1085,132505715417264),(1086,131957100232815),(1087,1058448728716075162),(1088,1053965469784858720),(1089,1121528814205984944),(1090,13557612719),(1091,1080987070167130256),(1092,1085495067169652879),(1093,9150598488137800417432),(1095,4464503913093844484121),(1096,9187505493131415535773),(1097,4611978786491785805853),(1098,127007552815239),(1099,8855121781696299016225),(1100,16242229475),(1101,75264524628598619060584605),(1102,8855504637700055998634),(1103,3947882487389488463886),(1104,517946946456313882),(1106,20771641885501191638727450233615540258),(1107,8892384587557446713513),(1108,103916332564659),(1109,96768768655495),(1111,112162065580173),(1112,51682885525526),(1114,1053944579131490446),(1115,8486484158686758821927),(1116,614073271218727776875710906400),(1117,563003285842771994),(1118,38690238463189494776291420),(1119,129207784661162),(1120,9150639005139001606187),(1121,118211057410183),(1122,8855139796093801996316),(1123,8412728726838752854169),(1125,134703127920821),(1126,63173495063074510966947928),(1127,4243192539750297198647),(1128,62869382044766838754787354),(1129,1085496168627437740),(1130,14429339750),(1131,7651246166),(1132,129207314727054),(1133,436884901674221593),(1134,1053945129088696474),(1135,4612231007314720849945),(1136,102816753819802),(1138,1116976274834137143),(1139,8634085150470546735193),(1140,132506252296390),(1141,1121528814071316649),(1142,15436210278),(1143,9150639008432972570679),(1144,128655344148651),(1145,752161617823416390),(1146,4612194985665601798224),(1147,8855486600208983638160),(1148,1049465169229701263),(1150,10335936647),(1151,7651115062),(1152,1080993115735982255),(1153,14698127502),(1157,114359343890567),(1158,120960977617083),(1159,7896075761641877528662),(1160,4612235524110098776114),(1161,3210026236889792823321),(1164,128104850071694),(1165,33249260347934903093248014),(1166,4612231017210795778098),(1167,123159731953760),(1170,16710811702),(1171,1116999922856960055),(1172,4501523521823851372599),(1174,436896998114123801),(1175,463901001410535438),(1178,103915594293390),(1179,1085463728604979342),(1180,4169401061505165950993),(1181,106662158450734),(1182,7121204400513036157064),(1184,65977879126102),(1185,131950053392449),(1186,1085497268072218825),(1187,56826413369817163855487014),(1188,120409074057386),(1189,132506923581645),(1190,14698438810),(1192,1026944424797208770),(1193,132506252443864),(1194,1171502),(1195,1228846),(1196,1253511),(1197,8486484144393913065499),(1199,9150548933144977547322),(1200,106115489980561),(1202,119861129822303),(1203,13557612679),(1204,12953493680),(1205,1116998270905163831),(1206,1080970025589129360),(1207,563010433071145022),(1208,11208441991),(1209,986394433817034909),(1210,12550643854),(1211,8929282601297611768013),(1212,7084252354570109820987),(1213,4722911482203815600184),(1215,13960298671),(1216,8855301946026721869968),(1217,74962293209726508034818248),(1218,8412728726839155589314),(1219,132506990682288),(1220,9187505493132019597506),(1222,4612235524110098907218),(1223,9150454358654328406168),(1224,8412728725739174199490),(1225,8929070911221921120426),(1226,247725470450499606),(1227,544997684567400496),(1228,8412728729038447247554),(1231,58335135417438933403500624),(1232,8892357587952331268290),(1233,15101264077),(1234,1117016417008984216),(1235,129207314808974),(1236,4340792216068984735397028978540558),(1237,132506721984657),(1238,12953518253),(1245,1080983771698561119),(1246,136902151209113),(1247,1089973374606598168),(1248,1085497268072095913),(1249,129207314809030),(1251,7896044216647773003834),(1252,4464404833902378024992),(1253,4501514521222471753790),(1254,1058469622188466321),(1255,1085497268139204777),(1256,563012083009732682),(1257,596749967542681671561671606297),(1258,8892384613399460028624),(1260,596757225045801650684908077250),(1261,4612109407376003186762),(1262,869297544366366874),(1263,13960265873),(1264,436896997308817433),(1265,1089994819580379341),(1266,1163291),(1267,73148276912643758413807648),(1268,4722929486155488100384),(1269,106115221495953),(1271,38690238350587407785787421),(1272,16242262139),(1273,702629717698109467),(1274,562982942729912346),(1276,96218677297287),(1277,544997684231815238),(1278,106115422896285),(1279,4722659247085215547417),(1280,4722929493302515032126),(1281,869290946491195534),(1283,563016481593065532),(1284,562999985160208413),(1285,119310971904145),(1287,4612203992863983804478),(1288,1085496717913841799),(1289,833236307928842344),(1290,4722911482202070376473),(1291,581901340111485295569820778690),(1292,128106058088617),(1294,8670996655768073355406),(1295,544999334170386520),(1296,13355827335),(1297,544999333096521784),(1298,990898033444233364),(1299,3468402267055859392541),(1300,1261614),(1301,1013422628717961364),(1302,1026944423589068935),(1303,8855446076609772716175),(1304,8929021365024385925136),(1305,2535600816102142132265419658395682),(1306,1053962173532438726),(1308,4464548950739855573017),(1309,1058469622188777682),(1310,15101239504),(1311,106665245892765),(1312,106114483200145),(1313,123708816728209),(1314,15503851655),(1315,596758433233301061579059953696),(1318,7084252339176946802713),(1319,16175079644),(1320,12953452605),(1321,4722803379867624931353),(1322,100616992120878),(1323,129207784521837),(1325,130305752514731),(1326,1080993118353596618),(1327,8966198612941531087050),(1328,1080993118353580236),(1329,837769594638655542),(1330,106664440488106),(1331,4722884457306241327166),(1332,9187532497135450030186),(1333,563012083009781840),(1334,1022377595532795942),(1338,13557612559),(1339,563012083009683516),(1342,15637946537),(1343,13960265903),(1344,8855306451275415355536),(1345,132504104689837),(1346,1085496718383251629),(1347,106115490046105),(1350,4464634545524276068393),(1351,1094504467595583690),(1352,1228945),(1354,120410617757883),(1356,1116991675178483832),(1357,1089973926376063130),(1358,8892357587952868163778),(1360,8855495625551522644155),(1361,8154433764214355206280),(1362,1058452027854921882),(1363,8892357587952868188354),(1364,1117024664621293736),(1365,132502896590993),(1366,1261591),(1367,9187505488733100589209),(1368,136902151110809),(1369,8892389116998885998797),(1371,134706416558269),(1376,8412701700842472407194),(1377,1089999768120082543),(1378,1261713),(1379,8929305124793776562390),(1380,1089970077414260850),(1381,1058470170803519662),(1382,14698127505),(1383,9731956782),(1384,100063813394486),(1385,819754099772031030),(1386,14698373295),(1387,105565398425664),(1388,1053962173196845198),(1389,128657491804335),(1390,83568655515672),(1391,1094478076094881962),(1392,9187325328253854843050),(1393,1080987064529297504),(1394,15101296785),(1395,106114684625049),(1396,106114214731921),(1397,106115490029721),(1398,106115020071065),(1399,106115221594269),(1400,74962293182682366792278184),(1401,7121294492848293650486),(1402,8412584591307564245127),(1403,1049465169229701254),(1404,8671010152272834715817),(1405,7121294495598012334134),(1406,4612167953619255418909),(1408,132504708784326),(1409,837768498281513018),(1411,8264825944946160115767),(1413,106664373108870),(1414,1597615),(1415,38688024583653881232490513),(1416,125359426650257),(1417,14429569159),(1419,41210408780411559450621062945066844192),(1421,6530723931569323991072),(1422,136905372278929),(1423,12282159190),(1425,133055739773139),(1427,8412728729038245871773),(1428,1026944424595701917),(1429,75263528346772307533168726),(1430,11745304711),(1431,8412526042313250930856),(1432,1261703),(1433,1008923974476701785),(1434,864790096045736000),(1435,11745419406),(1436,12215066678),(1438,106664776032399),(1439,9150548930945954291766),(1441,8412728728487684751513),(1442,8375366807148838051878),(1443,1117015867252736089),(1444,9187505475537685807239),(1445,120409141239978),(1446,12282159128),(1447,562985691509030944),(1448,1053968771004096598),(1449,1026919682631073959),(1451,126452830691375),(1454,8929233021562488823895),(1456,963875885588070463),(1457,1103511113872875695),(1458,8892199938323725557814),(1459,7121262966551994310710),(1460,8412728727937257545882),(1461,8412728728488557338818),(1462,563012083009585200),(1463,517963990832963606),(1464,10268844167),(1465,563016481593032760),(1466,4612231017211601076286),(1467,508942495779250208),(1468,4612235521359776063517),(1470,4722929486155488034848),(1471,4464548966684519170080),(1473,4722803382617142657056),(1474,4612231017210392829981),(1475,16175112368),(1476,1089988765688963158),(1478,8892389113699277291697),(1479,4612194984015260254237),(1480,8412728726838685819080),(1481,1117019159747502185),(1484,68915893012529460567990440),(1487,9150675030637351862389),(1491,1090003059340124272),(1494,1058452577610760367),(1495,131957167513787),(1496,990912328102273181),(1498,4464630029828476837910),(1499,8671005662968670716104),(1501,100065759191064),(1502,1035951624051933389),(1503,810742502202212376),(1505,1053941280395296874),(1506,1026919682631098536),(1507,128658296397871),(1509,12215238719),(1510,4243215040154167599151),(1512,4243188036150669549590),(1513,4243188036150669795353),(1514,128655343706227),(1515,8633913996085943459883),(1516,4501550550019692281918),(1517,1008926173768499293),(1518,1008905284121591904),(1519,702640715700379681),(1520,702645114417979425),(1521,66498447197157976588845200),(1522,544988887400448025),(1523,1035926881885814886),(1525,1085496717980688557),(1527,38689795484596856615796783),(1528,6309281903255759478822),(1529,36573806464468972835561497),(1530,106115489964177),(1532,73147907869675892494745656),(1533,41210408780411559450621062945066942496),(1534,123315045737123898500644930),(1535,12550643857),(1536,21270183535853054186399651973841756208),(1537,1058466873409495197),(1538,11745312913),(1539,4340913557165266249597701724053590),(1540,1053944579131490439),(1541,100617126535303),(1542,129207314808967),(1543,106665581437085),(1544,599227661047023988480561299506),(1545,797205857883873312),(1546,562985691509096480),(1547,8412728721890614984857),(1548,1085497267669303441),(1549,8633923006042299809964),(1550,8892294512816187367510),(1551,576527829895462971),(1552,132506923409578),(1553,15101264017),(1554,8523359637939400917049),(1555,68917073725759463754014865),(1556,8966081495708430155833),(1558,132506251403353),(1559,16308289622),(1560,7896075762190894997590),(1561,4612230989720387510304),(1562,7896075755043331186774),(1563,544755279439176704206725947536),(1564,563016481660272696),(1566,576521231751929915),(1571,4612194984015327354909),(1572,131953878589552),(1573,752184154858643506),(1576,977344347165614102),(1578,8412728728487013326993),(1579,4501523500931586908186),(1580,544999334170386488),(1581,4612194960923368480800),(1583,995412625906122888),(1584,131956026073200),(1585,64684505060910222651138134),(1586,810742502202245148),(1588,1080962878159519856),(1589,1499271),(1590,1026919682966642856),(1591,1089999767046414422),(1592,15704998011),(1594,869295894763380881),(1595,16107184225),(1596,1053944579600900150),(1598,1080963428250927248),(1599,16241868923),(1600,1035947769452257382),(1601,544971292731113504),(1602,106115422855313),(1603,133055538217083),(1604,102816753819805),(1605,981886985562972214),(1606,981883686357368922),(1607,9150422813660022513722),(1608,54408008319310178454085665),(1609,1116976278793887833),(1611,869297544769216688),(1612,963853891463290969),(1614,136902151053457),(1616,8486186877131357364311),(1617,8043465042452072341537),(1618,1053944575707963435),(1619,8855139800492855271457),(1621,1058470171944370350),(1622,1121528814071455913),(1623,8892384612846214152361),(1624,1085496168560468137),(1631,810742502201974899),(1632,869297544768921628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d643658c470c7d 0x107432c89510e9a 0xeec0288409087e 0x1c521d2c14b0862) (w 0x20640028b0d0e16 0xf6c02883650692 0x240a1eec3990296 0xafc34882990096)) (q (w 0x3fc0808193033e 0x1d342fa875916da 0x10c41d2844307ba 0xd24126833b06ca) (w 0x9360a583bb00a2 0x31419c85350a65 0x28c1cc81d300a2 0x110a0e9c24d0776))) (q (q (w 0xe640e983e50a36 0x1e3419d41d38296 0x285c1c08a3a849b 0x298452f82d308c2) (w 0x14fc0008011063a 0xd8c1ab81d30afa 0xe66028814b06ba 0x105a1d2c0470191)) (q (w 0x110c40c83910786 0x52c1b181d30682 0x2c34565434180a2 0x74c1a089850f1e) (w 0xd060a5805106ae 0x1a342e0807b1045 0xd0407f82e70dfa 0xd8c1ab81d308aa)))) (q (q (q (w 0x4028814b06ba 0x23621a0c57d0022 0x226420b804705ee 0xe641a08a6105a6) (w 0x52c1b1835703a6 0xfec27d434180a2 0x122c1a485970b1a 0x4428788d70cfa)) (q (w 0x1440a583631376 0x26ec2f7867d049a 0xd8c287853f0c26 0x44028814b06ca) (w 0x54c0b68810849b 0xeee03d87f88733 0x52c1b18baf082e 0xf0e1a081d300a2))) (q (q (w 0x22921eec0110fc6 0xd24224891d03a2 0x29f455441d180a2 0xcec0cf81d1090e) (w 0x1e842078147042a 0x1fe44ba80190c6e 0x2e241ee804705ee 0xd5c2c685490e4e)) (q (w 0x1a9c126872506ba 0x26ec3fd87170afa 0xd942f786ef0cbe 0xf0c38e8819071a) (w 0xd8c1a08baf0022 0x51e02881d30296 0x5441328b490579 0x27fc19d880b097e))))) (q (q (q (q (w 0xe6410a8965033e 0x18dc19c80cb018a 0x51c314859b1542 0x184c35389bb0bde) (w 0x163400883c30e3a 0xd741b283570afa 0x52c1b18341175e 0x2b020a3c1d300a2)) (q (w 0x28c18e8a6108c2 0xd8c1ae8341028e 0x74c028814b06ae 0xf0c3788416828f) (w 0xd8c0e9814712b2 0x105a0e8c0510296 0x4453082d312b2 0x51c1ab836303a2))) (q (q (w 0x460e980510296 0x21da028c32f0979 0x442ce41478bc2 0x7464b586a08297) (w 0x74e2d3859f0ee1 0x1dba10ac9f30e75 0x17e2126c59f0b42 0x4421d433b81ba)) (q (w 0xe6614981ce8683 0x18721e1c011144d 0x10e21eec6e501b6 0x1ec3dd43fb8022) (w 0x10e63f781968863 0x17ca19dc33b0e81 0x45e08b861701ae 0xe2221dcc130a11)))) (q (q (q (w 0x4460f44538386 0xcb419989828a37 0x14ce1b88446865b 0x1b9a2bec16502a9) (w 0x1dda2c6c5a10b4a 0x6bc1c4459383a6 0xf761ee87408b2f 0x1b7a2cdc0111879)) (q (w 0x1bb2217c117085e 0x167642b87770b56 0x16ae2e880cd0c09 0x1ec0638039028d) (w 0x9342c945ab8b56 0x13242d08580849b 0x170607b8cae8b27 0x44a2e5c7bb11b9))) (q (q (w 0x2743ed41138366 0x195e48c84a68bc3 0x16362c689430dd9 0x1d2232cc19314c9) (w 0x154a33acc7715c6 0x445ec40e381c6 0x196632c82b48d0f 0x10f2348c96d131d)) (q (w 0x441fa443d8022 0x10de008843687eb 0xec21d7c011075d 0x441d643b18022) (w 0xfde00883f6875b 0x283a1d5c0110755 0x444ed46938022 0x1d4600889388e17)))))) (q (q (q (q (q (w 0x299a3c6c01116e9 0x44084478f8022 0x12ae00884aa8213 0x28023cec01116fd) (w 0x4445847cb8022 0x202e00889ca8ff7 0x1e6a40fc01110b1 0x444f7479b8022)) (q (w 0x20ae008882a9043 0x2a1f8c01107e1 0x44039400b8022 0x13c600884f080e7) (w 0xdca0f5c01103d5 0x2541fb40118022 0xfde2d1877486e7 0x142417c8329063d))) (q (q (w 0xf84223432986c6 0x1d4c406485786c6 0x1574276480d86c6 0x254a276c3631312) (w 0x215c17c84ed101a 0x1c343a985390a6e 0xe64564480d86c6 0x2e1c0db810890af)) (q (w 0x1d642d286e090b3 0x1c542d286d88eb3 0x21ce20783c28b4b 0x26521d7c2eb075d) (w 0x4344894877821a 0x203629a880c911b 0x3dc09984db0a19 0x143641287b689b7)))) (q (q (q (w 0x111c55b85030ac5 0xaf4160850d1147 0x2b2a456c80d0a1e 0x10fc08189d50512) (w 0x19540db8999091e 0xb0415e850d08a6 0x18a4456855d07c2 0x63400a8124915b)) (q (w 0x195408189989163 0x90c2af850d0fde 0x143645685610492 0x1434456c3630ba9) (w 0x22ce2af85068a1b 0x2cba464c79f0ac5 0x632471c2490486 0x170a47cc18b11f2))) (q (q (w 0x90c47dcc690b42 0x14dc09249058492 0x241e0c6818b002a 0xd02484c5a10ee9) (w 0x24563238913882a 0x245e063807b0b91 0x102c32389030e6d 0x2d3c3ba491d882a)) (q (w 0x248e5bb86989243 0x111a495c0d70f05 0xc5438549318136 0x24ce1a4843c8e17) (w 0x172249cc41516f1 0xe42e4493f96e2 0x37449f85fc9287 0x17224a7c0db0c42))))) (q (q (q (q (w 0x24743ba495180e2 0xf41a48be4923b 0x16b411587c50ebe 0x32745fa88568b5b) (w 0x134c3b685ad0ee6 0x1c945ae86b70c42 0x2b222d6c433122e 0xa5414980af127a)) (q (w 0x3448e85ad10af 0x250c2e480c500f2 0x3642fe894f0dd2 0x18822d6c9510c42) (w 0x16b432380cf12a2 0x24760e08ac88b5b 0x31a49ec3af067d 0x16b62d6894f9036))) (q (q (w 0xb024aec943018d 0x24765208aef123a 0x258e02782b70169 0x52a4b2c5a10295) (w 0x1a64271896b8b4e 0x1dcc26989610eda 0x345a4801710ae 0x25d42e486d3190e)) (q (w 0x247402080c51206 0x215e3a98a4112ba 0x111248ecc7f0295 0x146c369495d8136) (w 0x25b24bec28d12db 0x263c63e8b3d12ea 0x1e54005897d057e 0x1dcc27581d3083a)))) (q (q (q (w 0x11143a9870d1122 0x74e2d6874510ae 0x16642718a7f0211 0x11140cb830303a6) (w 0x16b43a2870d0ea6 0x213c149886283a7 0x10761cd807f17c6 0x20640058917018e)) (q (w 0x8c265804b06ae 0x162c2cc84e30212 0x1dec42b85ad0e8a 0x25b63a9870d03a6) (w 0x206406382a50839 0x8c3bd804b06ae 0x245c02285c88047 0x215c2d687450046))) (q (q (w 0x8e3a9870d03a6 0x2c35b892f11a9 0xf5c01b87730b4e 0x67c2d68745122e) (w 0x215c2fe80230d32 0x2dc04f879a8047 0xfac2d3839b144a 0x16b43a28773134a)) (q (w 0xc243a9870d0ef6 0x8c42b896d03a6 0x16b42658744816f 0x10763a9870d03a6) (w 0xe6c00b8a250da5 0x8c20e83eb016e 0x1d4c0e9877b0612 0x293c3b640238e1a))))))) (q (q (q (q (q (q (w 0x2de2d687450046 0x17220e9c1c30135 0x1db405b819710aa 0x1d1438687530046) (w 0x1e540a540238b5a 0xfae29d800a816f 0x1c343a980231651 0x2c42011c5ad0e8a)) (q (w 0x16b43a2870d0ea6 0x8c32380cb0bfa 0x1c405640238c42 0x25642e4441d811e) (w 0x1f4a011c0230f37 0x344323819706ba 0x16b43a2870d0ea6 0x24fc2fe80230dd2))) (q (q (w 0x1114463844290af 0x1d143868753118f 0x172242bc8570b5a 0x35c2fe829d109e) (w 0x1ba40c988570c42 0x26c21c429d8046 0x6743b68375012e 0x1d4c0c9829d0d32)) (q (w 0x17f42d687450e1a 0x1884066864701ae 0xa7601186e910ae 0x1774369894312e9) (w 0x35c2fe80cd0c8e 0x8c37488570c42 0x20e45058532922f 0x1c343a98423032e)))) (q (q (q (w 0x35c2fe85ad0e8a 0x215c31080cd0c8e 0x245a4a1c0230dd2 0x110c4c487730462) (w 0x290c38687531286 0x35c2fe85ad0e8a 0x215c31080cd0c8e 0xa743ba80230dd2)) (q (w 0xa76150880a8047 0x1dca2d6c3d10cf9 0x138c14e480b8a6e 0xc2418189c2853b) (w 0x5760ae85b88613 0x243242bcad9068d 0xb435e43818702 0x2ed248bcad7002e))) (q (q (w 0x1fe43ff494380de 0x103c40f4917922e 0x1d642d284ec92db 0x15bc3f9859d0b1a) (w 0x26241b483e107ae 0x1fcc3ac859d0b4a 0x1fcc2c687d70b1a 0x98604a826086d3)) (q (w 0x24da276c0031615 0x1e2a2b7c109159e 0xbc34782e90a3e 0x1a845e9860c805f) (w 0x163610689928a3f 0x12fa2cec8b10315 0x193c0e845a58c52 0x193e41c844483a3))))) (q (q (q (q (w 0x52a347c5390de1 0x28841a3475986d2 0x20e60d6883e8fe7 0x196241fcc810ec5) (w 0x53c0d5465982a6 0x22c63e587168357 0x30a24bec59f0295 0x3541a0498b8a82)) (q (w 0x1c74378841f0c6e 0x26562d882df0812 0x28fa4cdc5451849 0x167c005499d8de2) (w 0x1ca4160823b0e4e 0x8ee0a08001038e 0xdd404b81d3088d 0x91c30980cf0e32))) (q (q (w 0xb0414685bd0c6e 0x71c64284d312d2 0x25a0e9c23b0de2 0x36c38c83751262) (w 0x24c60e986db0de2 0x26be3098b710fc5 0xa3c4ce49319262 0x8ee11d893104ba)) (q (w 0x18dc12ec0cd135d 0x74e0e986db0476 0x1ca42d089250015 0x74c391800103fe) (w 0xd241c688a48477 0x1bc411f888b05d2 0x1c9c38e86ef0cbe 0x74c3918729134a)))) (q (q (q (w 0x6d4344819303ca 0xaf4121824112d2 0x1bc411d82891096 0x25d404e896283a7) (w 0xaf40fb896903a6 0x18da0e9c23b0512 0x74c38c80cf1912 0xa2415e82410c26)) (q (w 0xd9403041d38476 0xe244d28139006a 0xa3431b80cf0e32 0xb041238613057e) (w 0x32140e985bd0382 0x97436d41398476 0xe43f141d38272 0x18dc09c814112ea))) (q (q (w 0x23f44ba403983a6 0x169c0834139813a 0x8dc393800b0b7a 0x39c15f82bd06c2) (w 0x35c36d81390002 0x256430980cb0c6e 0x1132005c0390bde 0x31c0058c31046e)) (q (w 0x18dc09c8001163e 0x184c06b80cb0db6 0x2e01c85ef12b2 0xe629d824d07d5) (w 0xdba005c00b0fc5 0x1f8a083c77f032e 0x4b209cc0c300e2 0x1f8c58f8a870472)))))) (q (q (q (q (q (w 0x4e404e81410002 0x2ac009808c825b 0x17e010806100be 0x1b6a046cb170db5) (w 0xa4463140ab96ee 0x74e24c850a8273 0x299211bc12d0c25 0x16f211cc14d0352)) (q (w 0x52a11dc2890516 0x159c4b2425d8ace 0x27ac11d82bc851f 0xd860a2814a8523) (w 0x1c5c39485a10f95 0x1a2427180c50146 0x11363d38001006e 0x1a9c36d819d125d))) (q (q (w 0x113400082910d12 0xa462d08728833b 0x434226819d1351 0x1a2427187a70d4e) (w 0x11362b2814a833b 0x1c9434484e30f4e 0xa440ce871f0a7a 0x88c11b419d8e52)) (q (w 0xbbc4e142378c6e 0xf8c299484b85d2 0x24c60c982be924b 0x138c4b1c7a70295) (w 0x259639485a10d12 0x43438f853d06c1 0x1a2427187a70d4e 0x5ea4bac7290b42)))) (q (q (q (w 0x25d434484e30f4e 0x1e9c4a386a6933b 0x25d4000819d0432 0x24c6498899d027e) (w 0x1c5c104806d0fa1 0x8643d386a70ad2 0x25940ce80010e52 0x14f43c687248fa3)) (q (w 0x1c9c3e8810d0e3e 0x24c415b823b0712 0x138c3d386a70002 0x2ac394819d0d12) (w 0x2c344819d0432 0x6940d080e28157 0x14d4393848b056a 0x1c7c392800b00c6))) (q (q (w 0x13840a582050412 0x14f44c582570e3e 0xda400086a70e4a 0x1a32031c6db16c2) (w 0x266c2ce40e38c52 0x3f407b899302d2 0x2ac275815301c6 0x11ba071c82f0002)) (q (w 0x6762b188131282 0xbfc20988910e31 0x13dc31b80ef0692 0xab4142828309f2) (w 0x67429188bd0b06 0x38c39084df0992 0x1bbc378865f0e36 0x20bc10c83690e3a))))) (q (q (q (q (w 0x1a9c10d8221044a 0x143c0a287290db6 0xc5c5d840e380c6 0xfec38b86370812) (w 0x2abc38c89e91042 0x1ca407183c507ca 0x1c7400586f10002 0x88c309882f06d2)) (q (w 0x52a071c6db0d4e 0x13840a540ef89be 0x1c8463780ee833b 0x38c00586f10cb2) (w 0x2d8436d80630a1e 0x18e00080ab06d2 0x2071c11d13f1 0xa3c39440ef805a))) (q (q (w 0x686077872109be 0x1a3433e84e11689 0x13ac287853d0e3e 0x2ac0d0823902a6) (w 0x69600086f100c6 0x8ec3468af91131 0x816378823902a6 0x11a422483a70a29)) (q (w 0x13ac3468269039a 0x2264378823902a6 0x1bc411c81450d1a 0x69410281530e4a) (w 0x427580ab0342 0x27e43f1406380c6 0x41400080ab02a6 0x159c39441a180c6)))) (q (q (q (w 0xa44077814a834b 0x1c5c2b980ef89be 0x40d087210146 0x814487826a840b) (w 0x12ba102c0ab0002 0x137c0c5813f1282 0x1c8439484c90ace 0x152c03181050342)) (q (w 0x2ac0b98205106e 0x3a110c00104ae 0x122c4cb8a6b0346 0x14f4572871f0bde) (w 0x1c642048b890a5a 0x301c53b858300d2 0x159c26482210e4e 0x1ca431b81270b42))) (q (q (w 0x814138828d0476 0x197c38d81a10e42 0x3ba007c0010dde 0x18a40b64069834a) (w 0x4140a9818b09d6 0x2ac03180690e42 0x20bc32c40638002 0x1b6c034872100c6)) (q (w 0x2ac007836916c2 0x3e00586f10002 0x232031c4691025 0x1a60c981b716c2) (w 0x1c8c37884ff14c9 0xce440840ab801e 0x54c25f84c50a02 0x152c005806881df)))))))) (q (q (q (q (q (q (q (w 0x1a600787230b3e 0x1a405580ef0a15 0x1c8c0008153097e 0x320c36d4069801e) (w 0x1a9c0058193036e 0x154a055c00f0e46 0x2ac53240ef905e 0x152c07741278de2)) (q (w 0x8ec509885281df 0x1b6c41788928343 0x3ba0d1c54b0016 0x170446984890342) (w 0x1a4093814d0156 0x4031859f1712 0x18e394800f0e46 0x1522034c48901dd))) (q (q (w 0x184a093c0630a96 0x158c38c8aaf11b6 0x8340f984ff1192 0x1c7437885b3097e) (w 0x52a0d0cc1d0326 0x54c0d041a596a2 0x6863938723034a 0x23ac28583390989)) (q (w 0x6362ce88f9031a 0x6920f9c00f0e46 0x1b6c0d081f302a6 0x4353836916c2) (w 0x1c9c0318145001e 0x8ec15d41a1824e 0x54c0a688eb11c6 0x6dc0c681b70e3a)))) (q (q (q (w 0x409387270342 0x18e031800f0e46 0x1bc453280ab0e4d 0x115c0a988990a6e) (w 0x1412031c00100c6 0x2264007872308ea 0x73460887268157 0x1c9425b82690a6e)) (q (w 0x51422b88990892 0x8ac51141278002 0x2bb43098b47029b 0x152c38c84150c6e) (w 0x167c1b187190682 0xd24394800b1712 0x1a9c09380ab1026 0x2264234800f0e46))) (q (q (w 0x12dc4e085bc8157 0x1c8c055899302a2 0x422b8899001e 0x2e242cf85828157) (w 0x270429b84c70e4e 0x405582710476 0x1ca444c800f0e46 0x8944e440ab828a)) (q (w 0x288c0968b32824f 0x1b6c35382250e32 0x63631b8b890156 0x2c1ba87830bdd) (w 0x1c6449c818c8343 0x1a2400787230342 0xda40a2872900c6 0x2ac36d86a7044a))))) (q (q (q (q (w 0xda4034418d9712 0x20bc5c4818d10ea 0x18c3d3800b0e4e 0x1b6c1b4800f0e46) (w 0xa1411b40698156 0x2ae00582b3056a 0x1a644c853700d1 0x300a0c6c06312c5)) (q (w 0x2df438b41a1883e 0x1bc41a4800b0342 0x1c7439483630e32 0x139c390800106be) (w 0x1c8c0318689031a 0x244c31b418d801e 0xd240058729031a 0x3c39183630e32))) (q (q (w 0x2e24077418d828a 0x6863d3836081df 0x69624381870689 0x1f8a0d0c0630341) (w 0x142c03481a505ee 0x13a438f800f0e46 0x63403186890342 0x1c9c24480ee831b)) (q (w 0x3c391818d092a 0x1c9c2448bf881df 0x8ec15d8219092a 0x3c391818d0932) (w 0x238415e41a18002 0x30b438c41a58002 0x25445d83f50aa2 0xc5418e8717034a)))) (q (q (q (w 0x1ca411d8489097a 0x51424a87271712 0x13fc24c81bd0b7a 0x1a40c680ef0342) (w 0x1a6000800f0e46 0x1c84077c4e70295 0x1a243d3814500d2 0x13a41b0406980c6)) (q (w 0x1a243d380690e3e 0x8ec595406380c6 0x167c3938a8308a6 0x18c394806986d2) (w 0x18e00787230002 0x1a4005849d17f5 0x400787230e52 0x2c44941458db6))) (q (q (w 0x4e431b86db0e52 0x403181451316 0x70c50c413984e2 0x4e411d800f0e46) (w 0x4e6000802d0002 0x14720a2c1a30c6d 0x4ec47181530a7a 0x6dc429883914ca)) (q (w 0x1c743788b610f4e 0x4031800f0e46 0x4e415f418d8272 0x9ac04e81448343) (w 0x63409c87290002 0x224c4218636828b 0x5140e6820700da 0x439486a70016)))))) (q (q (q (q (q (w 0x20bc36d8727031a 0x18a0d0c1a1028b 0x6860d081a38a6a 0x1e8a0d2c25d0e41) (w 0x4fc46b81f389d2 0x8162de81dd04d2 0x143c3538145037a 0x4007872300c6)) (q (w 0x4dc0c9818d0272 0x23209cc1a30342 0x68c09c8109036e 0x2c0c681a10326) (w 0x3c391872900d2 0x320c393408d8002 0x2c0db86db0a6a 0x18c00787230d4e))) (q (q (w 0x8ec10241398326 0x143c35381c3037a 0x4007872300c6 0x4e434487a70326) (w 0x51405586da828b 0x1a9c0c981390f4e 0x3c391872900d2 0x1a405541398002)) (q (w 0x3c3918729054e 0xe02055c6a70002 0xdd438c88b1132a 0x1bc4285834902f2) (w 0x5162f780690e3a 0x1c8c00080ab0336 0x2343948063001e 0x1a9c27482a70272)))) (q (q (q (w 0x3c1b187228157 0x23400787230a16 0x1a40d241798272 0x2d243dd418d8e52) (w 0xa3461a82bb168e 0xd0421e84150c6e 0xd24283818d09b2 0x1b6c0bc87190a16)) (q (w 0x1c7400586f10156 0x3c391872900d2 0xa9c09c808d0002 0x1a5a055c6a709d2) (w 0x277436d81450016 0x15ec20a86370142 0x1c5c28583490682 0x18c005814b0ad2))) (q (q (w 0x3c391872900d2 0xa9c09c808d0002 0x1c62034c6a709d2 0x1c8c05580690216) (w 0x30bc09c808d001e 0x1ecc532406380c6 0x1a40a9883c80d3 0x3c39186f1011a)) (q (w 0x403186890272 0x1ae42cf86ba8003 0x5c016869e801f 0x1a6193833e80c7) (w 0x178c4c184b505f1 0x1154314846105a6 0xaf40998c6c811b 0x168c41040ab857e))))) (q (q (q (q (w 0x5162d186ba8273 0x2aa20bcc27904bd 0x14dc24385031232 0x66e1b4851a831b) (w 0xd8c08b8b4f0d75 0x66c27086b50ade 0x1a7c645818d0d62 0x5cc56d81530976)) (q (w 0x64c031868300e2 0xd1c00c89f9109e 0x66e350804b0036 0x68602580a30bc9) (w 0x1ae40078b3f0f89 0x2bbc1cc86b10432 0x2bd4052818d0d6a 0x66c0a984bb036e))) (q (q (w 0x27e41a381a115b6 0x6400d884f0d06 0x12c357807b00e2 0x11b435d419b8fc2) (w 0x12c0cd80c68343 0x12c32685be8337 0xdec1b987e08347 0x66e0cd87e8834b)) (q (w 0x2c4a102c40d0785 0xc0c2474221808a 0x8ee1a18345046f 0xd142228237088d) (w 0x26b41b442378686 0x1b5411286bc84bb 0xf8c2478ae48507 0x24941f4428f9846)))) (q (q (q (w 0xd0a148cc2318aa 0xa3c156c3650082 0xbfe2af82ba851f 0xba193c5a10339) (w 0xf1c1fd402f89ae 0xd7e112880a8673 0xd7c15a42b18562 0x1db4406877286bf)) (q (w 0x1821b0c5a10b3e 0x9dc1594373806a 0x6f40e18ac884ef 0x1adc29d87728703) (w 0x7bc05543a78462 0x1dec04d43c3857a 0xfec3ee83ac87d3 0x18942b28620883f))) (q (q (w 0xa86150891688df 0x12fa23ac3690296 0x15ac3b1449582a6 0x6d416044af8d9a) (w 0x31c00d8b0a89ef 0x1476442804b161a 0x1fd2291c1ff0059 0x12c00b80c70032)) (q (w 0x2bbc1498c368a5b 0xc7418c87e1014a 0x6a4296819111e2 0x6d402586cb10c6) (w 0x14b600b829f122e 0x2541fe83f50d89 0x165429684090fc2 0x1fd21fac017062a))))))) (q (q (q (q (q (q (w 0xfd40c780170fca 0xfd628e85230096 0xd6412c847f0119 0xb74171894b0632) (w 0x5c0168680811b 0x9661fa82a703fe 0x285a1fac58f07d5 0x1a2228ec81910e2)) (q (w 0x103c2ca8547103e 0x18ac2a086990d3a 0x254051868b013a 0x14b600b86810cfe) (w 0x14b40618a550cfd 0xfd4150452d84b2 0xa8612c852d00c6 0x96615082590335))) (q (q (w 0xa960258b0d0549 0x966150844f04b1 0xb3c1a342a18296 0xc941a243f5859a) (w 0x167c2e1444f868e 0x1dd22b7ca990a5b 0x39c2b7436186c2 0x26c24781bd047e)) (q (w 0x1f5c22283e70ce6 0x21741b185b50baa 0x151c29d854507d6 0xe601c87ed0072) (w 0x26e144852d0161 0x1da2058c3c70879 0x119404840e78a72 0xfae1e38a228123)))) (q (q (q (w 0xae2296c53513e1 0x2aca2bdc1c1048e 0xb8424d459585c6 0x16ce48283688937) (w 0x7ca286c50d06d1 0x5c44f41f3854e 0x1ce2d480728b7f 0xfa22d4c53b15c1)) (q (w 0x17544ea43e9970e 0x178e2ea89828b83 0x28b217cc5b505f1 0x13a448d45e585ae) (w 0xcb616e832c8bdf 0x13b226dc13b09b5 0xb9404644ed8206 0x13562d384d4811b))) (q (q (w 0x1472278c5b109e1 0xda4159451d800a 0x16cc12646138552 0x1ce2a580728b67) (w 0xda2326c5651221 0xb842f2409b8136 0x197e2d387c48bcb 0xcb2153c2a70bdd)) (q (w 0x167c3d4432d85ca 0x19ce48b87588bdf 0xe12382410005 0x16ba340cad10d65) (w 0x28c46e8c7115aa 0x1dda344c5af18e2 0x1c12345c7690ace 0x2aa34bc6f50ae6))))) (q (q (q (q (w 0xfa43f7469d95da 0x167c39d46a79332 0x24d415f46f18e72 0x5c418947178352) (w 0x5c4284431382de 0x1b5a38cc1bd057e 0x192238dc6d50b3e 0x1bc404c82150b3e)) (q (w 0x192c2d086448e3b 0x1d242b586c68e47 0x326420586148e4f 0xe8c21e83410792) (w 0x14ae29586c68e53 0x1aea3acc5690d75 0x1d243bb86251076 0x1e9e0a7859c8f47))) (q (q (w 0x1972141c2830d3d 0x1ea62a586c5191e 0x21b431782850dad 0x4343ac88b68f67) (w 0x2c8c2034759907e 0x24426247c5880a 0x2e4461147d1897a 0x1f7611f8365055a)) (q (w 0x6400d88d91169 0x31406380a30ffe 0x36421e47e58096 0xd9c1b185eb0dbe) (w 0x7441e5865f0dce 0x14f437185350dd6 0x1b6c2bb82a30dd2 0x6403d860d0f42)))) (q (q (q (w 0xc541a487ff00e2 0x1b741b48885068a 0xa9406280950fca 0x1ffa2bbc04b018e) (w 0x12c06385770036 0x1b6e273851a8aef 0x1b8a3f6c5d5020d 0x141a410c6e709c2)) (q (w 0x12c408883d14b6 0x12ec0c1818c905f 0x64424084be8307 0x221441785010306) (w 0xfb60258a7f07da 0x1ada19bc3371719 0x1c32417c69f0ae2 0x1aea41bc6c10ae2))) (q (q (w 0x15ac376483994c6 0xe5c3bd89d890db 0x50401c800090e3 0x1b7c06885f28283) (w 0x182a190c3210c76 0x1b022f9c6250ad6 0x180243ac7150ad6 0x192a2f4c5e90ad6)) (q (w 0x31fa44fc62f0ad6 0x2845b448b18a6a 0x26444c28c269177 0x13843a548bd9486) (w 0xc2c28184a291a7 0x1b4426f86ce8947 0x704012837291b7 0x74e0e181d2804b)))))) (q (q (q (q (q (w 0xdce30a82230db9 0x18b2016c0390059 0x19340ea89058a8a 0xbb408784728c9b) (w 0x3742ff410f8b16 0xb3c26242ed8e8e 0x7e2487c15305a6 0xedc33349118486)) (q (w 0xb8c01743b7930a 0x244e2d18580805f 0x180c30b80d50c19 0x2466066863a8c07) (w 0x246e367844b0d99 0xc261ef830905d1 0x11121efc4e90f09 0x2cb40744925832e))) (q (q (w 0x21b435e49319556 0xda4436814a926b 0x245e35e886d922e 0x24e61b283630ef1) (w 0x250637184e90ce5 0x145a4a3c28915bd 0x1a1a4a5c52503aa 0x23f448149638ad2)) (q (w 0x31ac3ff48fd813e 0xd9451e49658072 0x260e1e3879c92eb 0x1f5a4c5c0790749) (w 0x128625084a5061e 0xd8c32087ed0c35 0x1d84058873e8fdb 0x1e0423a40b18e3e)))) (q (q (q (w 0x242e009890a932b 0x78e10b854103c5 0x85e30a85690c49 0x31ac2e485650ff9) (w 0x22fc2ed49978a82 0x1a6c07687f50aea 0x1a6e2d1876a8aeb 0x197a4c0c0f91301)) (q (w 0x150c320499b878e 0x21a4d4c4e1133b 0x21e116822f0a9e 0x8b621b84f30bdd) (w 0x16e4660827d0c5d 0x160c14081ed0c62 0x189c31e88c509e6 0x8be095821909d6))) (q (q (w 0x160c27c81ed02b9 0x28cc0f3800882bb 0x8bc0ae84c909a2 0x4ac2488bfd0826) (w 0x189c31e8a1f0aa2 0x169c20885250c66 0x87c316412b8aca 0x18c426881e78072)) (q (w 0x2ff40438a8d02ba 0x18f409583cf086a 0x15942d386330c4e 0x18c2095c4110a4a) (w 0x18bc3d9827d03ce 0x17420aec6270c7a 0x19020f3c15301c6 0x79c31784e10c9a))))) (q (q (q (q (w 0x1904321879706f2 0x138c27084df0c56 0x1552095c4090256 0x87e32485250b4e) (w 0xf1c31b897b1339 0x169c127812b043e 0x4ae31d86490a4a 0x124c51981e90011)) (q (w 0x15942d3855312f6 0xa1a004c4d10a4a 0x21c0f6815d04ae 0x173416a85c50012) (w 0x281c2f784d1099e 0x164c31986270c7a 0x18dc4d485650a4a 0x19241e383cd079e))) (q (q (w 0x1542004c12b0c76 0x18ec0958009045a 0x2632485250b4e 0xde451d88191095) (w 0x278c56384490a26 0x1922043c6390a1e 0x252c043412b8f1a 0x14942b286350c7e)) (q (w 0x13ac31789050c6e 0x137c32184e10c82 0x57644e84be810f 0x190c4d481e7010d) (w 0x138426f862b0c82 0x1924004812b09c6 0x168c27785868013 0x200c06c8006810f)))) (q (q (q (w 0x328439f412b80f6 0x7a629d867883cf 0x1d1a10fc5390001 0x8b63558617111e) (w 0x251419f84b5090d 0xba4117c49705de 0x11e4432427d9842 0x111413e84f50b82)) (q (w 0x24bc3af8363147a 0x111411d8037030e 0x1c343a983630fae 0x31fa0c3c6b70326) (w 0x5b44804281975a 0x279c3b9416d82a6 0xe40f04287893a 0xa240f782bc85ab))) (q (q (w 0x13a446b42d585aa 0x31400985c88823 0x1e5405184138186 0x1a6427182590296) (w 0x73c05544918eda 0x1db44848490839f 0x33c4fe86468923 0x133e3ca82a08927)) (q (w 0xd041a482870a15 0x2d741fd42878e8a 0x1e5415087450822 0x1dd2208c6990f36) (w 0x1d1420884d18816 0x12e447444118e6e 0x150c445894505de 0xa240ab875f039e))))))))) (q (q (q (q (q (q (q (q (w 0xe040c38037125e 0x111c1f4823b0326 0x1c343a98363088a 0x1e6c01c86b70d32) (w 0x10421c0c4911506 0xb541c087450926 0xa1a1c0c79b0c42 0x18843a28493082a)) (q (w 0x1dd44b986470f36 0xb5413580bb0386 0x2eda143c4910702 0x23741bf8499093e) (w 0x70c143810b06c6 0xb543a9826b0176 0x1d9a05dc3810922 0x9644f8826b81de))) (q (q (w 0xe0405180ba850f 0xfdc1b087448177 0x257205dc0bb05ab 0x1f5c38c8155030e) (w 0x1c34271876d06c6 0x52c34c80bb0072 0x61e3ca825905aa 0x1d7c29b83390ee5)) (q (w 0x1dd420582a109d2 0xb5439b87950d32 0x61e01181870e8a 0x133c27485430ebd) (w 0xb5434c81870e4a 0x9641fb891c830f 0x1dfc4cc836e8703 0x106c0cc89988823)))) (q (q (q (w 0xb5414341998f6e 0x11fc40d88d8850f 0x61c05d8cab1132 0x61e1fb82a08177) (w 0x2ee34c80bb050d 0x1ba411880db1245 0x30342e442878176 0x9aa248c9f108ff)) (q (w 0x9641b3849108fe 0x1db405d83690d32 0x1d7a135c621050e 0x14dc33e86b7111a) (w 0x1ba434c82590a76 0x188413587730176 0x18845ae85ac84d7 0xda426883fb0866))) (q (q (w 0x2ec374862101b6 0x1ada135c26b0e6e 0x36c3c442878a76 0x1ba406d83b888ff) (w 0xa1c34c80bb06d2 0x1ba42fe847f0ee6 0x9ac34c80bb06d2 0x88c1d3426b8c42)) (q (w 0xda43c186e9050f 0x18842fe80d70d32 0xad21d3c0bb0dd2 0x1ba4011836904b2) (w 0x25743eb43b98176 0x9ac3a2870d08ff 0x1d141ba83b90326 0x1db2135c3a704d6))))) (q (q (q (q (w 0x8c34c826b16ee 0x188414380bb0dd2 0x9ae49f80bb0dd2 0xa143698a3f0c8d) (w 0x1ba4386827104f2 0x2c3c2fe42878176 0xda434c825904d6 0xa1c05d86e90046)) (q (w 0x12ec0c640bb8eea 0x4740718895068e 0x63602483f305ee 0x1c945ae89331215) (w 0xfdc219802300f6 0x1ba2135c5c912a2 0x140c3b642878566 0x2b0c26f890b090e))) (q (q (w 0x6400d876708ae 0x1e821d3c0bb109e 0x17241dcc0190026 0x27c415044918176) (w 0x172424883a68927 0x1d141b084910926 0x13843af426b84d6 0x236439b859b031a)) (q (w 0x6c00983b90da6 0x172405d87730b4e 0x12465a786e8874f 0x214224fc2d50541) (w 0x6dc14344cf8902 0xafc37444d18326 0x15ac12f827104f2 0xe9e1d380c689df)))) (q (q (q (w 0x12c279c23b088d 0x2f8c0cb835d09f3 0x6bc56481f71456 0xaf44b086470352) (w 0x27d4138827f057e 0x144e05d870d0ea6 0x1ba211bc363046d 0x15ac289817982f2)) (q (w 0xc7404f84048a27 0xd04204840b0e6e 0x2db43b3891505aa 0x6dc518876d06aa) (w 0x1d1416a80bb0326 0x5e427782a90a26 0x96426841798ad6 0xd7c35b43558176))) (q (q (w 0x5e43ba435f8a8a 0x3dc098834e82f3 0x54c28986d28263 0x1b4a1a7c0bb027e) (w 0x9643868659182a 0x134611280230176 0x11f60c7847d0689 0x27c43868bad0701)) (q (w 0x28c21c0c0bb030e 0x2ec12c804d0566 0xe040c983f70046 0xa240e542b384e2) (w 0xa1a0e5c16901f2 0x13ac0e58ac9035e 0xfdc01180bb04b2 0xacc0b482710326)))))) (q (q (q (q (q (w 0xd543b641cb8702 0x9c41fb80230396 0x54c5a541cb8702 0x1e5405d89f10396) (w 0xc7446141cb830e 0x61c0e58c7e850f 0x221424184c4830f 0xc7410287368397)) (q (w 0x12c0c881cb062a 0x38c2e441cb8176 0x61c05d81cb1586 0x1adc4ff86e88397) (w 0x12c3b6886b036e 0x2ec3b38ac309be 0x64c0c383f70046 0xace0118920840b))) (q (q (w 0x218c1cc83a70ed9 0x12c15986e9036e 0x8140c980bb0ea6 0x72c323879b0c42) (w 0x72e0118179027e 0x104a102c26b129d 0x81436981cb012a 0x8c04a81788397)) (q (w 0x20f40a986d3027e 0x72c05d87e10176 0x9ae23e850a840b 0x2b0c159c3f30b91) (w 0x72c0c380bb040a 0x72e267818a830f 0x203c00a8af71111 0x2c0200ac8471022)))) (q (q (q (w 0x12040c8420585de 0x279438b834f0d1a 0x61c3a287750176 0x1ada177c0bb0096) (w 0xbbc374854509a2 0x14dc3b985a70eea 0x13443b942ef8eda 0xda433086e88703)) (q (w 0x1c345d68193036e 0x1adc05d802304b2 0xbbc29b85450ee6 0x6b60d681ca874f) (w 0x9c401182590561 0x151435b86e906d2 0x2b2424c810a87ef 0x61c3a288610526))) (q (q (w 0xbbc05d83f7036e 0x104c1d382988827 0x104c0a781ac8827 0x2ec1fb81b712d2) (w 0xac435b41ad85de 0x8c12c818b0236 0x1b4c3ba827f05aa 0xe9c15f86e90c8e)) (q (w 0x1f3a08dc0bb035a 0x25404c87370d4e 0x1d4c3ba811b069e 0x61c3a282ef0e1a) (w 0x26632383a70da6 0x4fc0c289e502f1 0x46e36980230176 0x6dc1b482770dd1))))) (q (q (q (q (w 0x2ec12c80990326 0x2661d382ef0046 0x5e60c981b70921 0x72a13bc3e90871) (w 0xe6c1ba8be3029e 0x2a74222844305c6 0x2ec386875304ee 0x6b40c3874505de)) (q (w 0x2ec3ba81790132 0xbbc1d386d30046 0x53e15980ba8133 0x9640a585a71015) (w 0x6dc3b684df13e2 0x53c04c87670176 0x8c12c835e8133 0x1ba41b4814f0326))) (q (q (w 0xd8424940998132 0x17f20a7c1870e8a 0x23d40d387e70bb2 0x1d14386875316da) (w 0x5e61a48099030e 0x88c3b983e50c41 0x8c12c82b51906 0xaa41b481870e8a)) (q (w 0x61c1ae8744835b 0x6dc0d686e88397 0x1d143f7887b0326 0x31fa0d6c0bb030e) (w 0x8ac32f427782da 0x111c31083c504ff 0x1db419a8773182e 0x1d4c16e81cb035a)))) (q (q (q (w 0x1d7c0c387450e1a 0x9dc05d41ad8132 0x15220e5c0991132 0x1e544cc81cb154e) (w 0x1c343a9854b093e 0x7fc04c81870e8a 0x22fa0d6c1ad029e 0x1e5445881cb82a6)) (q (w 0x2ec0a780991132 0x53e24f81ad0ee6 0x12e419f89910609 0x142402488f909ae) (w 0x1d4c0db826b0216 0x2b0c0ff80bb0e1a 0x1db40c3874506c6 0x2643af814f09c2))) (q (q (w 0x2ec25c897e835b 0x1d7c270876d06c6 0x26456181870e8a 0x9dc08d850884ef) (w 0x1db40c3874506c6 0x46e04c875f09c2 0x162c01183550a11 0x1db40c3874506c6)) (q (w 0x2643af814f09c2 0xac627f88f884ef 0x7fc1588b1b0a15 0x61c3a283630176) (w 0x2643af84e10eda 0x9e408d82770b16 0x53c0d686e90eea 0xe0208dc0230da6))))))) (q (q (q (q (q (q (w 0x2b245b1820d1192 0x2fac15880150366 0x1dd408d8153092a 0x226405d870d0ea6) (w 0x1db4561858b03fe 0x2643af814f09c2 0x6b437481870e8a 0x1dcc24686208237)) (q (w 0x1c343a98989060e 0x2643af81870e8a 0x46c35b80390dd2 0x6743b6414f878a) (w 0xff42808444833b 0x4440ed887f0502 0x203c0a9816d09b2 0x27c43ca8c7f092a))) (q (q (w 0x1d1405d870d0ea6 0x1adc04c8899030e 0x11143a241118236 0x1d4c27c41ad830e) (w 0x6b405d81870e8a 0x2d3c0b686d2835b 0x17f40bc81a70ece 0x1db4270814f06d6)) (q (w 0x61c3a280230176 0x1ba404c88990ebe 0x1dd408d86b70072 0x1d140d68363035a) (w 0x61c3a287d7030e 0xda404c875f033a 0x96408d86b70072 0x18441db40238222)))) (q (q (q (w 0x159c4be40998c32 0x187427282590c4a 0x150c1eb86230c36 0x44629f80228177) (w 0x184440c80990175 0x183204cc3d30c32 0x5c305829f005a 0x16fa016c3a315ba)) (q (w 0x2643eb40bb821a 0x53e29f8a9a8237 0x308a0bcc9bf0295 0x67c26a41878132) (w 0x186c44c816d0c0e 0x14942c9861d0a86 0x189430f802308de 0x110c204811b0a7e))) (q (q (w 0x61c2ef84470692 0x26629c80990c46 0x186c270853f02f1 0x169c04c802d0a86) (w 0x14e4311811b0c3e 0xd9c01e8604805b 0x138c274861f0c36 0x60c1a3403d8c0e)) (q (w 0x187c270861b13be 0x6c0dc8191116a 0x274302884f0032 0xf4602803f018e) (w 0x26629e8022807b 0x181208dc8790c09 0x2eec0a541798cb6 0x85c01e85b102f2))))) (q (q (q (q (w 0x185c154860307de 0x14d4011403d822e 0xf4566861482f3 0xf608b82a90c06) (w 0x2f820c1c8fd0c09 0x60e30b81830236 0x8a0c3c5a30c49 0x61c30b419d9142)) (q (w 0x67e01c8690830f 0x1ad20d3c81d0459 0xaf20d6c61f00de 0x203428782c11146) (w 0x1d041f283690496 0x1d041f284430d36 0x1bc00041db8d36 0x1d6c086853908be))) (q (q (w 0x7540ed85370c3a 0xda401c86b3101a 0x76e3b2869b0e82 0x76c460859f1949) (w 0x7e20edc1730d9e 0x114c5418bc314d2 0x76c3b5859f0ed2 0x1daa0edc3690eca)) (q (w 0x32920edc1db0b42 0x76c0a486c70b46 0x1c542cf8710841b 0x40407d856e845b) (w 0x15bc04d879084ef 0x2a9c19985090386 0x8b413b89851342 0xf5c1e9824d1506)))) (q (q (q (w 0xda2140c13f06d2 0x136c160429f8f56 0x2a0c14f856f0386 0xaa621f8369049a) (w 0x1bc2868b6f1919 0x20342298b65177e 0xbe2159c3690072 0x3ec16ac48f0a6e)) (q (w 0xb0412e82b311f6 0xda401c8001078a 0xaa41f083e5087e 0xaa42b0813f0502) (w 0xda41548911027e 0x70c45342a9827e 0xda41268a830ade 0x1bc3298be68567))) (q (q (w 0x2a0c5df8ad30a6e 0xf941b480390b1e 0x1f042d0871485df 0xf8422283570996) (w 0x20cc134430587b6 0x163c35a81ad0667 0xcfe10c83690072 0x1aec312806f0665)) (q (w 0x23ec145833f0b42 0xacc1f2824905de 0x414f858f0432 0x4fc1b480390502) (w 0x23ec07d83048503 0x4fc154829f149e 0x15ba154c28104ba 0x974154824d0386)))))) (q (q (q (q (q (w 0xda414f82810582 0x128c2234281827e 0xaf41608ab70ac6 0xa043eb429f86d2) (w 0x3f414585a88553 0x2adc09b85628567 0x16cc16082bd053e 0x9341b485370566)) (q (w 0x18042d085fa85df 0x1aec2d086b48667 0x110a19fc3690072 0x93429a813f05de) (w 0x1f5a140c2810552 0x43c07042a9878a 0x82c10e822703ae 0x1b242c7806f0412))) (q (q (w 0x38608681490d7e 0x38430583e50fad 0x524366871b101a 0x203429b891b043e) (w 0x329438d85a10da2 0xda401c828117ae 0x170a070c1db0292 0x2444087cbdd0b46)) (q (w 0x21741b48a8308a6 0x386070820d0cea 0x75e38a85a10e11 0x76e39f85a30ec5) (w 0x836312859f0c45 0x1aaa10ec289021d 0xa2c10e4145828a 0x2f4c39d421d86d2)))) (q (q (q (w 0xda401c8144843f 0x89e15e8368828b 0x15bc29b81f317cd 0xe40f7828196ca) (w 0x6f40e1819301c2 0x7be1b482bd06d2 0x1f221a7c5a10c49 0xacc1b443558072)) (q (w 0xaf42d9816306aa 0xafc0f7824d06d2 0x16843ae416386d2 0x14d412641ef8ec6) (w 0x7c41b4803903c2 0x143c0f042b382c6 0xda401c880d06ab 0xd5e159816303e2))) (q (q (w 0x15bc145825b0e35 0x73407083690b12 0xd5c0b181f104e2 0xda401c88a886bf) (w 0xda401c800e86c3 0x21dc46a807e801f 0x30c062806d0026 0x143c1b0826315ce)) (q (w 0xd7c0b181cd0072 0x7841ab800f06d2 0x58c0f883690072 0x5a40e1828083c3) (w 0xda401c81e10326 0xacc0b181f101c2 0x1b1c2d186d682d3 0x7342c4825b03c3))))) (q (q (q (q (w 0x32b410e41f184e2 0x5a433a885d03e2 0x58e070836902c6 0x5a61b48cad10b9) (w 0x5e40f8c5891081 0x9c40a2885d01c2 0x98e0b4821d03c2 0x64c29b81f303b5)) (q (w 0x98c42e82430576 0xa060a280e106d2 0x127408781bd05fd 0xa04131836910ba) (w 0x2f342c681e08567 0xaec28382190122 0x8c0b4810f037a 0xacc29b853503b6))) (q (q (w 0xda401c82630502 0x15ba048c85d028a 0x2b9c558896915e2 0x229a0b4c46906d2) (w 0xda401c825304aa 0x2b4c0b8898684c7 0x98c406824903e2 0x9c404880e10072)) (q (w 0xca20f8c1f506d2 0x11a424d82638a72 0x1b2c0cc871b0d82 0x2440f8871b0d82) (w 0x5a61b482c102d2 0x314051877d04c5 0x40c0868181006e 0x163c2c5824915f6)))) (q (q (q (w 0xa2414584690072 0x38404881690582 0x4ec085418186d2 0xa2c16081810136) (w 0x42e048836902d2 0x5a63b1859f0ec1 0xda4145809b1962 0x114c29b8be68303)) (q (w 0xda414582890302 0x1b3442086b08303 0xe42c4880d0a6e 0x60413880e106d2) (w 0x11fa0f8c0910216 0x1c7412f426386c6 0xe42c487bf0822 0xa0638d822d06d2))) (q (q (w 0xa0414982950add 0x7c40b48cb1170e 0x3841b4810b0302 0xda2085c2710122) (w 0x42e0858181857e 0xc540f8c3630685 0x5f60be8873006e 0x1b3415e82930c82)) (q (w 0x2f9c12187630eb6 0x42c0c981bd0386 0x7e41b480910a6e 0x1d2c1218199116e) (w 0x6f40e18be70e02 0x42c01c80910a6e 0x5f431641f986d2 0xaf414482930d3e)))))))) (q (q (q (q (q (q (w 0x1aec0cc8243116e 0x1abc35286b316ca 0x42c0c981f9021a 0xda401c80910a6e) (w 0x64c2c7858b02f6 0x1da20bdc0e10216 0x306a0bec76b0b3e 0x42c0de81c30136)) (q (w 0x5ec0b1817306d2 0x11143e3823a83f3 0x7e438d83630fae 0x6f40bd827702fa) (w 0xda4048810b0326 0xb3416788e88123 0x5ee28785488217 0x5f63b585a10ec9))) (q (q (w 0xd3a0fcc5a10e69 0xda401c81ad00de 0x14dc0f741ad867e 0x14d42984281821a) (w 0x4dc22185630846 0xc12159c3690582 0x3ec44882b3087e 0x19d40eb81731502)) (q (w 0x2441268399009a 0xa440c42b386d2 0xa5444882bf02d6 0xda415985b301fe) (w 0x24433a81d7049a 0x9341be867482d7 0x2bf439a42b38122 0x40d6893c85ff)))) (q (q (q (w 0xf5c1f0843f091e 0x9341b48039078a 0x97a194c0910cea 0x1b4212fc6d7042a) (w 0x1c8c0be85a105fe 0x97c0bec09102d6 0xa2c13880e10b12 0x2440b583690b66)) (q (w 0x75c1948447100e 0xda4126824b0cea 0xacc04885b301fe 0x3fc0eb880684bf) (w 0x19d422382b30b66 0x19b40bc42ff8122 0x1b5c10a873b0002 0xca417f817d0a72))) (q (q (w 0x10242d980ff0072 0x5ac126824b0566 0x73c13483690122 0xda42d980ff04be) (w 0x58e048824d02c6 0x9341eb843f05a9 0x58c54080fb0cea 0xda402681730122)) (q (w 0x55c29a82ee82fb 0xa6433a824d02fa 0x3e412e816b057a 0x5cc04881631502) (w 0x205a07cc369009a 0x75c07c82dd05be 0x2a04126867501f6 0x1340b9809102c6))))) (q (q (q (q (w 0x2a0407d813d06d2 0x5cc1b4804d02c6 0x24433a81d7049a 0x3ec07f88fa809b) (w 0x7cc0f740f98202 0xcfc12680e10a6e 0x16cc16081930122 0xa7a070c09106d2)) (q (w 0x294062413d8a6e 0x5bc1b2886e82c7 0x9745fa81bb0496 0x134199836901c2) (w 0x32740488675049a 0x9341b4804d0666 0x168436b404d8122 0x5cc56540918da2))) (q (q (w 0x38616782d3009a 0x40c0b5c289039d 0xda42298a83098a 0x75c16786fd05a6) (w 0x1cea070c04d01c2 0xa0422f410383f2 0x5e40d6833f03aa 0x308c2af88f682df)) (q (w 0x158a0bec17306d2 0x20640a8839d0b66 0x3e4221844705de 0x6b4628804d02fa) (w 0x38429c80010046 0x14d408183690072 0x14e4000816f0122 0x110a048c3690072)))) (q (q (q (w 0x106440b4103860a 0x24407c81030836 0x15743cf409181c2 0x244081c8ad0fae) (w 0x972048c0e1009a 0x8da070c56f04a6 0x25a40c9817f006e 0x4041b4858f0b16)) (q (w 0xda20a8c091049a 0x71c60c416f992e 0x13fc23f417d86d2 0xc0c445417f89fa) (w 0x150c4b48501088e 0x9a20d6c369090e 0x7340ea871b0512 0x1bc103800f06d2))) (q (q (w 0xe42c789910002 0x11c41b441ef86d2 0x3c08081ee83e7 0x100437841ef83e6) (w 0x41e2838f16de 0xe454e8aa70886 0x10fc13e41f386d2 0x134080822d072e)) (q (w 0x11c422341f98122 0x7bc10081f303f2 0x8b41b481ad096a 0x5a410681050202) (w 0x2440a8800f021a 0x8b40bf804d09ae 0x5fc0d641ef8122 0x41411681ef096e)))))) (q (q (q (q (q (w 0x3c0868169009a 0x5a404c809102a2 0x2440a8800f021a 0x25a4281888a82ff) (w 0x4340b484970a86 0x1f341b48091001e 0x244126815102fe 0x2441b4803901c2)) (q (w 0xda40e1826281c3 0x244116824d01c2 0x38611682628123 0x2a0c04d8aeb0add) (w 0x84c0ce409b86d2 0x2bb44b482710e3a 0x1c6c007817315d6 0x93420889c10136))) (q (q (w 0x2441b4804d045a 0x9341b489c10ade 0x3c0de8986801f 0x9da007c24d06d2) (w 0x25a42b7409b81fe 0xda460b81350a02 0x2b9a0a8c09b060e 0x13640a841698386)) (q (w 0x8b404d800f09ae 0x3e1268091009a 0xda42b782410839 0xc1c174817d073e) (w 0x5a404d815106de 0x165432a83690efe 0x134116877f094a 0x2441268169001e)))) (q (q (q (w 0x2cc047400f86d2 0x15c1868027001a 0x4d422184471546 0x92c1f289bd1562) (w 0x3e1b48091001e 0x9e1b482431195 0x15e39d85a30e55 0x24637c85a30e29)) (q (w 0x26e1b481bd1509 0x3c0fe8453021d 0x90c08740b386d2 0x43a0a8c3690492) (w 0x54415d81c3004e 0xda402685590136 0x156404d80b3001e 0x20a40f04027809a))) (q (q (w 0x2ce0a2810d0b1e 0x273c08f821d044d 0xda40a8862902e6 0x15a08fc04d001e) (w 0x61c037830916de 0x23408f8465155e 0x14e429a80010046 0x13401c8563078a)) (q (w 0x51401381510122 0x1574013c00f06d2 0x7ec047818680af 0x514036822700de) (w 0x23e00780b2811b 0x64c27f8bf10b49 0x4046808f02de 0x15c29a85390046))))) (q (q (q (w 0x434013849d021e 0x162c0a8853703b6 0x51402680390b1e 0x2122013c00f06d2) (w 0x6f402682bb02ca 0x162c5368369004e 0x76c086809b0912 0x9c26c81bd1106)) (q (w 0x3c1b48145009a 0x2362c58a6c80af 0x14d40f088270045 0x15c10c808d17d6) (w 0x220c24481db021a 0x9c0de84d90136 0x3c0268369028a 0x3c42e800f0cea))) (w 0x6dc070885c801f 0x163c0078109049a 0xda4558802786d2 0x9b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,8412584594056007590023),(3,9664774160),(4,74959156763271189135605788),(5,14362001441),(7,1056815),(8,9150620989088540393569),(10,596758131813975842204123791535),(11,516155),(15,891813343278465159),(17,1982578),(18,4300385880692871854407159949525137),(19,2031745),(20,1013427026764472460),(22,123709487775768),(23,75264524660125465249947842),(28,1581239),(30,1008889883777048600),(38,11812413569),(40,1058470171273437386),(41,114910240563337),(47,534852967607865303783185719431),(49,12214329398),(52,121509995192518),(53,8154023897061214609437),(57,1035928528602734689),(59,8707921663066107158703),(65,65591900248762061748813964),(67,309521886228307428464094838833),(69,3578961118364319481888),(75,132506252443793),(76,1892466),(84,117659959247000),(85,1026926830530494635),(86,557138306461838821665126088838),(88,614087780985281643245237567520),(91,1089990965181923390),(92,100063209373750),(93,3948067134974747598862),(96,84672664182919),(111,702635215658950689),(113,127005338452103),(114,194620672491619),(115,128657289838698),(116,13020520582),(117,106115355820211),(118,1859718),(119,576527829693874223),(120,13020504198),(121,13020536966),(122,13020602502),(124,16108003457),(129,1121528814138826946),(131,8892357587951122882713),(132,11677450286),(133,16175079619),(136,1761394),(137,1085463728806281351),(139,1008889889078911009),(141,118207701721112),(144,819750800968704134),(145,4612231017210325721117),(146,1035927981128999046),(147,4464404833902378016800),(148,1080990366889271354),(149,968356942677024801),(150,117658281517142),(152,8634125667475641458857),(154,1013428676367556761),(156,563003285641101341),(158,616567287878236309411385901185),(160,14362820694),(161,436897548205604886),(163,702645114417717281),(165,70376932360254),(166,4464634536726706446361),(167,968376736437059738),(170,102266259734699),(171,128654538801323),(172,128655344107691),(173,128655344124075),(174,1080993118353334442),(175,37783433386478436409335834),(176,309521584070648515997811310680),(177,119859250954382),(181,9187505475537820098731),(182,1080993118353318063),(187,34760712756848120325087279),(188,2039922),(189,1117019165787865203),(192,12617908353),(193,8265127751547974066200),(198,129208119844999),(202,117269494144196338226946082),(203,8412728729037172129949),(204,9187564041576979849410),(205,12215246902),(207,74962256122560483270262928),(208,55009703870691876067000352),(209,896316393150300294),(210,6456909928180908482634),(211,5030607101830246737927361733836847),(213,1058442131310518414),(223,1085462628489371790),(226,132506654679185),(229,1058470171944378543),(231,1121521664494370987),(232,1116998272919207993),(233,1085494517749522601),(235,16107724929),(236,4612231017210392879163),(239,102266796671155),(241,6863017558368784269462),(243,8486511163792654278743),(244,12282019960),(245,66196141802131443843530784),(248,132506252296334),(258,132506654949577),(263,6862873421734660751393),(264,1080990369439408224),(266,981870488995717147),(267,119856968982552),(271,65891032479494859290763289),(272,14429839495),(279,8892389116447989244070),(281,770182610516664370),(282,837765749569536142),(284,873804443132747949),(285,1026942225639669902),(286,10268893238),(287,123709689503900),(290,75263159416390583672053896),(295,123159933321309),(296,1013429777423040668),(298,1116994424628682904),(300,63),(301,549472143847866410),(304,698125016411553834),(305,132506252230832),(309,8892267492317867663502),(317,4612231007314721300512),(319,4464621029226359218201),(321,9150449853955188408377),(323,1058466323385147527),(327,125359426314385),(328,8412728727937257513105),(334,67077793128495),(336,8590934126),(337,4501523517975896342554),(338,12282355863),(339,463901001343385614),(340,16175079513),(341,8670987649120252543110),(342,15101149329),(344,72846525437937515333279914),(353,1097795),(374,9150593946049359388705),(376,132504641192071),(380,1035945575999684808),(381,7084391982655930638369),(382,4722875446807511826479),(384,8412701696993644462222),(387,8412728726838417309849),(388,8670996655769617268930),(393,72845455328593169156866193),(397,74962034905763282190729368),(399,128657491853515),(400,1008911880117420065),(401,1427417854162500322854617336213607913999630402),(403,563017031214751806),(405,111611974123661),(406,1117025214175879373),(410,9187505493131415617730),(411,8892389113699277267121),(412,4722911471757045719072),(413,8634085111984552419361),(416,576514084792041504),(421,13960265774),(425,74961665921321318558793817),(426,100067639189619),(429,1026937277300359313),(436,1572993),(438,9150666047630171045977),(441,8043645190834743615543),(447,1058471271456235674),(450,119861130461395),(451,133055269994707),(452,136902151110825),(453,133055538446547),(457,119309226336310),(458,9150593984536695742522),(460,136902151151773),(466,10335993991),(468,517963990832963654),(469,396364601467912214),(470,48384350765078),(471,109407313256470),(472,47834259308566),(473,1117024664419237999),(476,1058448728514551943),(477,1761415),(480,109413622022295),(481,1026926830530486443),(494,8634085138375918829601),(495,463924642386993199),(499,1035947225669828810),(501,544999333096513592),(502,1085496718316322991),(504,316950433269082905423695798354),(505,127005405601927),(506,1597582),(509,576514084792107040),(520,8892357587952800907417),(523,131957167505542),(527,542264285573855104046893105174),(528,132504104665233),(534,4243188036150737166358),(535,1008911879848984609),(536,118210520572055),(539,576514084792107088),(541,72846488431801645016768544),(542,576514084523606048),(550,576529479498580030),(551,13758939278),(554,1859799),(555,16242262243),(556,1876102),(557,2454431560583041301546289728946210),(558,8412701696994047139994),(566,4612122917624928018464),(570,105561304449071),(573,119861331804371),(575,1085491219214647472),(578,109413622153383),(583,1026942225639629000),(586,1062978719843836079),(592,1117020816129401000),(595,1117024664621220008),(597,563003285641371677),(598,73148683042790293212610695),(599,126456320450662),(600,1053944579668435079),(608,864787345319927841),(613,9187505493132019638466),(614,129206374768782),(617,132504104698001),(622,131957301805228),(630,8412526041763293757582),(632,302091525319101603154722488352),(633,1026944424931360910),(634,1085496168560730313),(635,106115221545105),(648,123709823754385),(651,4280162600086766542898),(653,70376932360251),(654,581901340111485295569820303495),(655,475423986818706656885985697856),(657,12549873719),(660,129207985717422),(661,8265006138415116664865),(662,16712024187),(665,123709555286161),(678,1433734),(685,1103485275215413400),(698,102265990987899),(699,129205502599232),(701,869298093518168209),(702,103916332499115),(703,131957100691567),(706,131956831469679),(715,136902151102633),(717,70376126898235),(718,8486322025807343861928),(725,968359691992703009),(727,15705260155),(729,131953811882113),(730,1704131),(731,963870386017124486),(733,3187043),(734,963869287847886934),(736,1085496168627806416),(737,98967590600828),(739,15436136550),(741,8633950027639795433606),(743,16107225200),(744,10470080540),(745,9187505493132220842129),(746,16175112400),(747,810742502202146832),(749,15704572010),(750,562985691509096496),(752,118210050629785),(753,9150670557827942711496),(754,15101141127),(756,102264246067216),(761,102264782938136),(770,10201645080),(777,292768064666468384),(788,2040035),(807,8412728728488221622417),(811,9150666052577034363022),(814,563003285842886688),(815,544997684231733304),(817,70730646931632092980822150),(818,111062486999175),(819,129206576586950),(821,15101173958),(822,4243165518152532975642),(823,15101239507),(824,14429667463),(825,105561304449088),(826,16107962497),(828,16644096120),(832,128655075270710),(833,114360954577031),(835,549505682375450686),(836,15704932475),(837,136355146326136),(839,16711704662),(841,563013182722416702),(842,9150670551779554951320),(843,128657491779707),(846,8412584595705207955609),(854,702645113746890785),(865,8265105217604838694970),(877,576527829693849647),(901,914299450007707730),(907,106114617548942),(915,123157785567328),(916,65892065555709782181675040),(918,1035947225669755014),(936,508960090112655377),(940,8486484158688973414439),(956,1080969473349263407),(957,1026942225639678146),(959,132506252288153),(960,131956831797359),(961,4722659247634904252433),(962,4058747620858488348719),(963,9150621011629736509529),(965,1058472370632261837),(966,563016481593212990),(967,576523981604741182),(969,136351925100664),(970,16242131067),(972,15839617219),(974,544988887132012576),(976,1058448728514674830),(977,9150593966942228283508),(978,4464621008333423632416),(979,71032878224385271357874344),(980,539798077787411095000730517536),(982,4243142982560129671193),(983,128657491705979),(984,8892366589103600689286),(985,102265050898493),(986,8855401009271242760281),(987,9187564041576979857602),(988,896295497529737232),(989,13020586118),(990,123708346867854),(991,74960522097089058780184728),(992,1080980472493310064),(993,648592017982758937),(994,1089991520709853338),(997,576529479162880062),(998,132506990739681),(1000,1058470170803470504),(1001,123709018415257),(1002,132504104665263),(1003,16175079640),(1004,14429659278),(1005,14429667481),(1006,1026944424729608337),(1007,65893172346843405939556384),(1008,1433754),(1009,14362394710),(1010,120409409577024),(1012,12214911030),(1013,4612122903329330561056),(1014,72846267147471889801379864),(1016,14631256187),(1017,13557153927),(1018,12483346490),(1019,14630830170),(1020,1228935),(1021,5839020054),(1022,1097852),(1023,12885999680),(1024,15033483360),(1025,14429642776),(1026,2535581007851665260734022372622370),(1027,8412728729038447321282),(1028,127008023118026),(1033,8053899350),(1034,680106771759169623),(1036,1026944424327389378),(1039,4501523518525920698394),(1040,1080990367291924544),(1041,954875284611940486),(1042,14765744323),(1045,14361845782),(1046,6862625694617493258272),(1047,1089973376619864118),(1048,127008626122806),(1050,11745312918),(1051,133053994713211),(1052,102266796204086),(1053,544999333096251417),(1055,126458467934310),(1057,12550643862),(1058,102814740168794),(1062,12282183833),(1063,96768768532615),(1065,1085473625686343855),(1066,16174882951),(1067,128657491804302),(1068,1085493417230188590),(1069,123709084893296),(1071,15101173935),(1072,132504104575133),(1073,8412584591307564245134),(1074,8412728724089906725062),(1075,131956831969391),(1076,569489294773403208519552344093),(1078,105560498765883),(1080,72846340947973834647601346),(1082,13087752315),(1084,14429593735),(1086,131957100232815),(1088,1053965469784858720),(1090,13557612719),(1091,1080987070167130256),(1093,9150598488137800417432),(1095,4464503913093844484121),(1096,9187505493131415535773),(1097,4611978786491785805853),(1099,8855121781696299016225),(1100,16242229475),(1101,75264524628598619060584605),(1103,102265051373596),(1104,517946946456313882),(1106,20771641885501191638727450233615540258),(1109,96768768655495),(1110,16175112417),(1111,112162065580173),(1112,16711630971),(1113,1121528814205608112),(1114,1053944579131490446),(1116,614073271218727776875710906400),(1117,8412728727937257791645),(1118,8412728725738234290321),(1119,129207784661162),(1123,1026944424864137369),(1126,63173495063074510966947928),(1127,4243192539750297198647),(1128,62869382044766838754787354),(1129,126459206049903),(1132,129207314727054),(1133,1080992565912526906),(1134,1053945129088696474),(1135,4612231007314720849945),(1136,102816753819802),(1137,75264044855604722401665196),(1138,1116976274834137143),(1139,8634085150470546735193),(1140,132506252296390),(1141,1121528814071316649),(1142,15436210278),(1143,9150639008432972570679),(1144,128655344148651),(1145,752161617823416390),(1149,1080962878159519873),(1150,14698127495),(1151,7651115062),(1153,14698127502),(1155,9187298300608306823336),(1157,13959880839),(1158,120960977617083),(1159,129205704024239),(1160,136902151200949),(1161,4612235521360850067548),(1163,105565599416384),(1164,8264843959344669401113),(1167,123159731953760),(1170,8412728721890346549405),(1171,1116999922856960055),(1172,4501523521823851372599),(1173,4722659247634904195089),(1174,436896998114123801),(1175,463901001410535438),(1176,1085474174569488529),(1178,105565599522880),(1179,1085463728604979342),(1180,1013424828008767535),(1181,106662158450734),(1184,1035933475599286319),(1185,4464630029828477083673),(1187,1094480824873951402),(1188,120409074057386),(1189,309521584070639497802768932919),(1190,14698438810),(1193,132506252443864),(1194,1171502),(1195,1228846),(1196,1253511),(1197,8486484144393913065499),(1199,9150548933144977547322),(1201,4612231014461949567038),(1202,1499200),(1203,13557612679),(1204,12953493680),(1205,549505682576883774),(1206,37783433386475137605541914),(1207,563010433071145022),(1208,11208441991),(1210,15101239441),(1211,8929282601297611768013),(1212,7084252354570109820987),(1215,13960298671),(1216,1080969475833340048),(1217,544988887064903712),(1220,9187505493132019597506),(1221,12282183815),(1222,4612235524110098907218),(1223,9150454358654328406168),(1224,8412728725739174199490),(1225,8929070911221921120426),(1226,8855473088859674198063),(1227,1499259),(1228,8412728729038447247554),(1229,4464621029226963460152),(1231,58335135417438933403500624),(1233,15101264077),(1234,1117016417008984216),(1235,129207314808974),(1237,132506721984657),(1246,136902151209113),(1248,1085497268072095913),(1251,7896044216647773003834),(1252,4464404833902378024992),(1254,1058469622188466321),(1256,563012083009732682),(1257,596749967542681671561671606297),(1263,13960265873),(1264,436896997308817433),(1272,16242262139),(1276,96218677297287),(1277,544997684231815238),(1278,106115422896285),(1281,869290946491195534),(1283,563016481593065532),(1284,562999985160208413),(1288,1085496717913841799),(1290,4722911482202070376473),(1294,8670996655768073355406),(1295,544999334170386520),(1296,13355827335),(1297,544999333096521784),(1300,1261614),(1303,8855446076609772716175),(1306,1053962173532438726),(1308,4464548950739855573017),(1310,15101239504),(1311,106665245892765),(1314,15503851655),(1315,596758433233301061579059953696),(1318,7084252339176946802713),(1320,12953452605),(1321,4722803379867624931353),(1323,129207784521837),(1326,1080993118353596618),(1328,1080993118353580236),(1333,563012083009781840),(1334,1022377595532795942),(1338,13557612559),(1343,13960265903),(1351,1094504467595583690),(1352,1228945),(1354,120410617757883),(1356,1116991675178483832),(1357,1089973926376063130),(1358,8892357587952868163778),(1362,1058452027854921882),(1363,8892357587952868188354),(1364,1117024664621293736),(1365,132502896590993),(1366,1261591),(1368,136902151110809),(1378,1261713),(1379,8929305124793776562390),(1381,1058470170803519662),(1383,9731956782),(1389,128657491804335),(1394,15101296785),(1396,106114214731921),(1398,106115020071065),(1399,106115221594269),(1401,7121294492848293650486),(1402,8412584591307564245127),(1409,837768498281513018),(1411,8264825944946160115767),(1414,1597615),(1422,136905372278929),(1423,12282159190),(1427,8412728729038245871773),(1428,1026944424595701917),(1430,11745304711),(1431,8412526042313250930856),(1432,1261703),(1434,864790096045736000),(1435,11745419406),(1436,12215066678),(1438,106664776032399),(1439,9150548930945954291766),(1441,8412728728487684751513),(1443,1117015867252736089),(1446,12282159128),(1447,562985691509030944),(1449,1026919682631073959),(1451,126452830691375),(1459,7121262966551994310710),(1460,8412728727937257545882),(1461,8412728728488557338818),(1463,517963990832963606),(1464,10268844167),(1465,563016481593032760),(1467,508942495779250208),(1470,4722929486155488034848),(1473,4722803382617142657056),(1474,4612231017210392829981),(1475,16175112368),(1479,4612194984015260254237),(1481,1117019159747502185),(1484,68915893012529460567990440),(1487,9150675030637351862389),(1491,1090003059340124272),(1498,4464630029828476837910),(1499,8671005662968670716104),(1502,1035951624051933389),(1505,1053941280395296874),(1506,1026919682631098536),(1507,128658296397871),(1509,12215238719),(1512,4243188036150669549590),(1514,128655343706227),(1517,1008926173768499293),(1519,702640715700379681),(1520,702645114417979425),(1521,66498447197157976588845200),(1523,1035926881885814886),(1527,38689795484596856615796783),(1529,36573806464468972835561497),(1535,12550643857),(1536,21270183535853054186399651973841756208),(1540,1053944579131490439),(1541,100617126535303),(1542,129207314808967),(1543,106665581437085),(1546,562985691509096480),(1547,8412728721890614984857),(1553,15101264017),(1561,4612230989720387510304),(1564,563016481660272696),(1572,131953878589552),(1573,752184154858643506),(1579,4501523500931586908186),(1580,544999334170386488),(1581,4612194960923368480800),(1583,995412625906122888),(1584,131956026073200),(1586,810742502202245148),(1589,1499271),(1592,15704998011),(1594,869295894763380881),(1596,1053944579600900150),(1599,16241868923),(1602,106115422855313),(1605,981886985562972214),(1606,981883686357368922),(1608,54408008319310178454085665),(1609,1116976278793887833),(1614,136902151053457),(1617,8043465042452072341537),(1619,8855139800492855271457),(1621,1058470171944370350),(1631,810742502201974899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f40fd8b2d0159 0x6d433a88fb07ca 0x1340db81af0352 0x163c00781090496) (w 0x110a026c02706d2 0x15e0138535027a 0x6a447d81d71679 0x3c08481b7035e)) (q (w 0x642046c3690b1e 0x23406385b70032 0x19d42d9805707ae 0xe40db81af0352) (w 0xda42c7800f0212 0x241a026c04d004e 0x3c08480390712 0x13401383690b1e))) (q (q (w 0x23629a8026809b 0x16cc16081af00ad 0x163c007810902ca 0x15e33a804d06d2) (w 0x15c02680f9039d 0x238a02bc369004e 0x9c16082bf02ca 0xda40db8b87009a)) (q (w 0x23e2c7800f0212 0xa240b1405780ae 0xda2048c3690526 0x5940c0409b8582) (w 0x134047809b0b66 0x2444bb88f0811f 0x2f140c2808d057a 0x6a42d9804d035e)))) (q (q (q (w 0xf5c07c81d71312 0x6dc01380570cea 0x163c0078109011e 0x3e45e2816b06d2) (w 0x23c0db81af0352 0x3c0848027009a 0x215a007c58f06d2 0x3c0a540278036)) (q (w 0xb941738428809b 0x1dda02bc7dd15ca 0x2012046c7390ad2 0x3c3e5408f8452) (w 0x18742b386248123 0x2b601e860c8137 0x2f8a059c00f17dd 0x7dc0fa80bd0662))) (q (q (w 0x3e6091864281c3 0x3192087c00f0a35 0x3c226411f971e 0x5161c18022827b) (w 0x8a0a5c5410045 0x14bc011415183ba 0x5ae290802282d3 0x115a0b7c4510045)) (q (w 0x3c15a417d8a1e 0x60600782ae82ff 0xfea0c3c00f0879 0x3c2aa419d801e) (w 0x6be0078556835b 0xe2a0dec50f070d 0x3c2c041d78a1e 0x776007858283b7))))) (q (q (q (q (w 0x10da0f0c00f0681 0x3c27d41ef801e 0x7d6287889883e7 0x1e3a0fcc00f1429) (w 0x2a3c01141fb801e 0x806287897683fb 0x2e0a106c50f158d 0x3c17e4213801e)) (q (w 0x89e2878ba6843b 0x166a114c50f173d 0x3c3c1422d801e 0x90e0078322846f) (w 0x31fa124c50f1325 0x3c1f8424d8a1e 0x7ae00781ea84bb 0x4212fc50f0959))) (q (q (w 0x3c1504011801e 0x9f600788b884ef 0x294a140c00f1255 0x3c19c429f801e) (w 0xabe007841e8543 0x2a6a159c00f0e51 0x143c3ca42b58a1e 0xb7628789f085ab)) (q (w 0x20ba16fc50f0f89 0x3c36d42ef8a1e 0x3c28780b685fb 0xbfe2878836816f) (w 0x8a181c00f16f9 0x3c0584023928e 0x3be00780ee8163 0xba2007c00f1801)))) (q (q (q (w 0x1f4418c87c111a6 0x93c0ce43058afe 0x886110854c861b 0xc8e39583c70e71) (w 0xca62cc84e70211 0x132198c2590211 0x10240ce43338afe 0xcfe43c88008673)) (q (w 0xd0603183930099 0x7721a1c87d0099 0x14442f341dd898e 0x10545c2434f8196) (w 0xd7e5b887e886af 0x33c06986090bce 0x18c09e86ba86c3 0x18c026413d8726))) (q (q (w 0x327457982be86d3 0x63a1b5c0db0d42 0x6c608a81b1007e 0x1fa21b7c40903c1) (w 0x122c05c437590f2 0x7f435986bb14d6 0x1ae44cf848b0d62 0xcbc19286b507ca)) (q (w 0xe4c09e86090692 0xd3c2228a9d078a 0xb8c35286af1346 0x24435d40b98c5a) (w 0xd8435541fd80c6 0x2e631680b9064b 0x24341a7c0910d51 0xe3c35d80630f7e)))))) (q (q (q (q (q (w 0x174c221864f0726 0x33c35586a50d5e 0xd86316835f0c12 0x6d40f288a50cfd) (w 0x1ae41b0819316ce 0x174c1c686b50692 0x1aac3278097088a 0x19441af8609019e)) (q (w 0x1aec35286af0d46 0x2d0c35540978c5a 0x179c06580d30c12 0x18b435286af012e) (w 0xc9431640978172 0x22604480608173 0x1abc148c29100ad 0x2692192c0b90d4a))) (q (q (w 0x268c09e811102f2 0xcd21afc3250172 0x2e435286af06ca 0xdc4012436186be) (w 0x94c02b89990832 0xb044b4836104aa 0x2e404b86a50d5e 0x2292012c35f064a)) (q (w 0x10a41c68a3d0692 0x25c35d86a30ca2 0x1ad40c9835f0172 0x19fc5b381e5038e) (w 0x79635c8025036a 0x22bc188804100b5 0x7944cc853306e2 0x2e404b86a50d5e)))) (q (q (q (w 0x58a02dc02506be 0x24441b880551332 0x945b3805b066a 0x25c35286af06be) (w 0x8f406340258172 0x942f380cb0c12 0xe4c1a740558c5a 0x1abc60b84470836)) (q (w 0x182435d80630d4a 0x2e401285e70196 0x317a02dc62d012e 0x14c1f78251047a) (w 0x16c3bd8055026a 0x32c30486af0d4a 0x25c05c80250bce 0x201c35440258c5a))) (q (q (w 0x25c02d80b9004a 0xa42012c6af0d4a 0x1abc06a86ab0d4a 0x33430480d10bce) (w 0x9631680250d42 0x20e42b488bb0d51 0x1aec35286af0682 0x1abc5944053804a)) (q (w 0x14e02980250d4a 0x19fc02ac4e30099 0x18c32f86b10362 0x86435c8375168e) (w 0xa3441c8af30582 0x179c5b3836b131e 0x1aac06d86a101b2 0x9459c860900a6))))) (q (q (q (q (w 0x25e41c836880b7 0x4ec02d89ab0d69 0xdac4c782c115e6 0x36435085e716ce) (w 0x9402986ab01b6 0xafa02dcb390c12 0x9406d86a10526 0x2e602d8b390c12)) (q (w 0x1ae435d806312c5 0x138c012805b0732 0x71c35a81b50cfe 0x36c35080d90bce) (w 0x1aac05c8b390c12 0x240c02780b480c7 0x18c354404f813e 0xa4c57781f7009e))) (q (q (w 0x36405c86a10bce 0x182401286ab01b6 0x2da2012c05b1672 0x14c012404f813e) (w 0x1aa445d8096804b 0x14e35286af03fa 0x264202dcb6b0885 0x16c0cb842506ba)) (q (w 0x1a943578b2680b7 0xe4c22140638726 0x19fa029c05300c6 0x132c59440638336) (w 0xd240f740b99122 0x66e24481ae826b 0x1a0f2c2ed0dd5 0x13a402641ef81a2)))) (q (q (q (w 0xc010809283ef 0x24e0c6854c8007 0x1b1a0fec3290099 0x21e43ff420f841e) (w 0x186406c85f484a3 0x36c48c42558e7a 0xa4452686de8523 0x32c30a4291815a)) (q (w 0x3192176c5f10c72 0x152188c5d701a6 0x35432043258ae2 0x19221a0c73f0dc6) (w 0x61a1a7c5ff01a2 0x1304400435d8692 0x14940fc4045808a 0x6721b0c74706bf))) (q (q (w 0x37c3ff4369968e 0x200406e87fe81bf 0x88c11b436b800e 0xdc616a8474846f) (w 0x2aa21bac4df0099 0xbdc2438503026e 0xfcc08e8137948a 0x5f629b817d0a9a)) (q (w 0x68c24083ed02d9 0x12c0a987a101c6 0x4e20b6c17d0a8a 0x15145e541398792) (w 0x1bb20b6c16d0212 0xc120bec7b312f2 0xb9c17084610f9a 0x3ec37e846508c6))))))) (q (q (q (q (q (q (w 0x32fc02681a38202 0xbde07f80fb0202 0x26ac1a48255030d 0x1cf423284630a0a) (w 0x954182804c84ab 0x118417b873d0792 0x14dc37e82e705c2 0x3ec0808179197e)) (q (w 0x158c125861901fe 0x13212ac46708c6 0xc540d242f7997e 0x453087d10e5e) (w 0x15142a181090e9a 0x68c27184df0132 0x3ec17284610b22 0x1d320d1c4eb0202))) (q (q (w 0x15a42b3872f14c2 0x170c1728461009a 0x13ac08080ff01f6 0x22b43a741a38346) (w 0x21620d1c2590346 0xb84230830509d2 0x3fc5f386fd05ce 0x1b2a0d2c10101f6)) (q (w 0x4240c984950fd6 0xc14274874d170e 0xb9c170846109ca 0x68c39e86fd08ca) (w 0x3ec07f8be70b86 0x32fc026837d8202 0x3ec07f853702f2 0x25bc39743818202)))) (q (q (q (w 0x1cf4172846114c2 0x3ec08085c30346 0xf1412a438381fe 0x16f40d1873d030e) (w 0x3ec08080ff0a72 0xbe212ac3810dc2 0x1d3422589d1062a 0x170c170874f0706)) (q (w 0x3fc07d810117ce 0x9541a485d50692 0x14e41c086e1034a 0x23a12ac1790a6e) (w 0x3164503891303da 0x8a450f8435079a 0x170c37d8669197e 0x1d5c08080ff01f6))) (q (q (w 0xd242ea874f06a2 0x25aa047c1a30e7a 0x1cbc5db874d0ace 0x23c08883530cba) (w 0x3ec2e182e117ce 0x9543ab810101fe 0x1cf41a485d50e9e 0x260c2de408f8346)) (q (w 0xbe665f868683db 0x68c39e811103d9 0x40407d82550eae 0x68c39e82f901fe) (w 0x40407d82550eae 0x23c35741ed81fe 0x1d5c3c685c2811f 0xbe607d80ff0202))))) (q (q (q (q (w 0xbe404c814b011d 0x1cba047c25503da 0xd4c10681610816 0x137c04c85430e9a) (w 0xb84230874f060a 0x68c39e86fd05ce 0x40407f80fb0b86 0xd4c3ce41618eae)) (q (w 0xd2407d80ff0202 0x119423181610a0a 0x7b60d1873d0eae 0x4040d2837d1669) (w 0x83604780ff01f6 0x23c106854303d9 0x303c294408f84aa 0x6dc18883290e9a))) (q (q (w 0x3fc07d8101038e 0x2e1c0d1873d0dfa 0x175c5b8845883db 0x2cd406d80dd0c32) (w 0x68c39e816103da 0x23c08080ff01f6 0x3741b385d682c3 0x6941828b350a0a)) (q (w 0x3ec17084610202 0x119423182e701fe 0x23c0d1873d0dfa 0x69429b8160834b) (w 0xb8447e882282c3 0x69637e82e705ca 0x5842e189630e79 0x40407d80ff0346)))) (q (q (q (w 0x69439741ed8eae 0x2dc441141a583da 0x4040d28c910622 0xb9407f80fb05c2) (w 0x68c39e86fd05ce 0xbdc0bc408f811e 0x3fc07d8101011e 0x13c2047c25902c2)) (q (w 0x7aa07dc225078e 0x2c7c4b280db0792 0xa9c11e87e90c0a 0x3fe4aa8013006e) (w 0x2f9c2a182df0131 0x32ac2ed814901fe 0x3c4076826f1606 0x1eec07480f301ea))) (q (q (w 0x4c02589551002 0x7da07fc3f905a2 0x2d1c1d6410184b2 0x58616e82768293) (w 0x5f60be87b30d79 0x1cc20d1c08f118d 0x1320d2c73509c2 0x1e0402641eb8fe2)) (q (w 0x83612c833283db 0xb4411ec66f1031 0x266423d4255811e 0x1fc3e98447088a) (w 0x111a170c08f05a2 0x95448582e1076a 0x6f60de814a84ab 0x95403e84410722)))))) (q (q (q (q (q (w 0xb841c781bc85c3 0x9da03ec25500fa 0x8f403e41bd932e 0x1caa03ec08f05a2) (w 0x8c40f4423d8566 0x1b417583aa83d3 0x2d3458f83c906f2 0x277c140800684ab)) (q (w 0x9642a6810904aa 0x1e45a6896503d2 0x25941e480db06ba 0x1e44008b1f169a) (w 0x52400041e980fa 0x7a403e837900da 0xb8c18b83848293 0x75c0bc814884ab))) (q (q (w 0xffc0624149863a 0x9540238149063e 0x5261df81e900fe 0x3d40bc83530759) (w 0xc740eb80f301e2 0x1f41bc82d100da 0x52403a800100e2 0x1a240fe425583d2)) (q (w 0x9542a687bb0bb6 0xb4412c814900e2 0x52416883008293 0x1f420280ff011e) (w 0xec4000407d8292 0xde403682eb077a 0x2fc0a4834681ff 0x7f45e1425580fa)))) (q (q (q (w 0x3c407a85751956 0x153407680e901e6 0x1f405182550036 0x3fa03ec2d104b2) (w 0x2ec3fa40ff83d2 0x2fc262826f0bb6 0x3b43dd8347006e 0x7a43f482d101d2)) (q (w 0x221408480990b8e 0x259c12c814901fe 0x171a05dc0ff0292 0x75c03d854303ee) (w 0x221408480bb05aa 0x9640a4807d01fe 0xa3434e826c80fb 0x23c45e40bb811e))) (q (q (w 0x3fe126804c817f 0xba2084c7df0d75 0x23c4324149811e 0x7a6047837e83af) (w 0x2a9a0fbc08f060d 0x23c3bd41fd811e 0xa060478af484ab 0x123a159c08f100d)) (q (w 0x23c59742e1811e 0xb96047886285c7 0x2f12173c08f1731 0x23c22e42e9811e) (w 0xbe6047899885ef 0x13b20cbc08f032d 0x23c4714301811e 0x41e0478106860b))))) (q (q (q (q (w 0x264211dc08f0475 0x23c1474307811e 0x2ae04780aa851f 0x2d4a188c08f06b5) (w 0x23c28e4317811e 0xd4604788708667 0x2872017c08f005d 0x23c279435b811e)) (q (w 0xdfe047892486fb 0xf0a1c0c08f0821 0x23c0cc4383811e 0xc2604783088333) (w 0x174a0e7c08f039d 0x23c3db4385811e 0xcd60478334870f 0x16a1c4c08f1135))) (q (q (w 0x23c027405b811e 0xe2e0478b28809f 0xa05cc08f0171 0x9c40074003811e) (w 0x86416082bd0326 0xb24165898c801f 0x9e4093408f8aca 0xb2c2b88928857b)) (q (w 0x23c389438d8592 0x26429b808f8e1e 0xf2c0a186f6871f 0x2564485860f06c6) (w 0xb1406382c300da 0x1bbc0bc870f0096 0xe461c681438222 0x12c53f84850f41)))) (q (q (q (w 0x1254158850b0366 0x54c1c7814303ea 0xac60ff83910d7e 0x521c8c38d0d7d) (w 0xe440fa84950a02 0xe3c0ff81430562 0x541ef8684802b 0xe3c37f82cb058a)) (q (w 0xb2c16283de802b 0x1e1434241438dfe 0xe4e29c882a8563 0x5438185670e25) (w 0x4144fc82c2872f 0xe5c259813f08e6 0x139416582c7058a 0xe3c37f80150e06))) (q (q (w 0x5438184e50562 0xb2c162838f0dfe 0xac64fd870e802b 0xb1404c81790dfe) (w 0x14dc0a142c78596 0x5e40a1c685011e 0xb2c16289fa871f 0x1bfa1cbc0150e0e)) (q (w 0xe3c38783970132 0x5bc65541438286 0xe3e270827682df 0xe5e00a87070dfe) (w 0x15cc38188f30f41 0x1bcc11686bf072e 0x1bfc27082cb058a 0x50c02580150e0e)))))))) (q (q (q (q (q (q (q (w 0x20d403687fa845b 0xe5e0a181110dde 0xb2c16288b10561 0x28c02680150e0e) (w 0x1bfc270822d072e 0x8b612c80150e0e 0x72e16e81cb05a9 0x146438782030725)) (q (w 0xb140e589fb08e6 0x13840a182c90596 0x7d41c880150e0e 0xb1a0e5c6ff045a) (w 0x80e00a8707071a 0x72c04c85650e25 0x5c29186be845b 0x54c07182c2802f))) (q (q (w 0x137c38182030d7e 0x5c00a8707009a 0x5611681430396 0x5e00a814b0d45) (w 0x254a026c1b3031d 0x14ec04740e385f2 0x5600a86a3002e 0x303200bc1150099)) (q (w 0x136530831d00a2 0x7a416a80a30499 0x1ff2028c2d505ba 0x3dc3d3408f80f6) (w 0x1b6406e85ec822b 0xaf436841438df2 0x1dc437386b50ede 0x6ce0b9899482a7)))) (q (q (q (w 0x5320e5c17303d9 0x22c413b414d8a4a 0x24612c809083d3 0x2da0f6c1e70e3d) (w 0x96410340b784b2 0x81e0da86e68407 0xd6a116c2590685 0xf8c0cb42b18082)) (q (w 0xaf612c8bf2832f 0x5aa093c259024d 0x65c0d142c38ab6 0x6a408a41978716) (w 0x5fe12c817e822b 0x6020d1c2590c25 0x964104418184b2 0x82612c820a8353))) (q (q (w 0x2722105c2590d25 0x96444942c584b2 0xb2612c878c858f 0x7ea165c259148d) (w 0x9644e941fb84b2 0xe2e12c8a388687 0x223a1c6c01508b5 0x964343439184b2)) (q (w 0x5600a82428727 0xc9a121c25904f9 0x964045427d84b2 0x2612c80088117) (w 0x69a077c25901dd 0x96405941a784b2 0x15612c80548167 0x3fa07dc25901f5))))) (q (q (q (q (w 0x96419240ff84b2 0xc9e12c8374864b 0x54a0f5c25903d5 0x9640e5415384b2) (w 0x7360e682028397 0x382075c03901d5 0xe241c340e181fa 0x9665e382768407)) (q (w 0x1b943678c330ed1 0x9da1bac76b0d66 0x3b4155438797aa 0xd240cd850a8557) (w 0x514201419b830e 0xe265b78098828b 0xace22182b3088d 0x216c1cbc37d0889))) (q (q (w 0xe760c9817e8737 0x24da1cfcbb50c3d 0x4cc180403b8076 0xcca099c18f03c6) (w 0x8d4099898112ea 0x151c2a2818f0072 0x4ce08c80490f42 0x7c417884b90bc5)) (q (w 0x4cc2a2853b06c6 0x1e402481190322 0x4ce2a181408093 0x27f4146838304d9) (w 0x36430d41e3813a 0x25a417141f18bee 0x142c09d825284db 0xaaa09dc2c112d2)))) (q (q (q (w 0x4ea171cc0d063a 0x12c59b413b836e 0x81e0dc820685e3 0x81c26f857707b9) (w 0x81e01f818f036a 0x17ec270818d03e1 0x6dc2a6809d116a 0x364025818f0fc2)) (q (w 0xbc41038be1085e 0x81e040843301b6 0xe404081c504a5 0x71c21089690a6e) (w 0x43da8388838b 0x240c036807b0e6a 0x7140208a910b9e 0xe419884e30102))) (q (q (w 0xd9c057805c838b 0x71c2698041158a 0xd20e2c1c50f02 0x134c266805d0626) (w 0x190c0208367038e 0x33c04081c5194e 0x81c19884e30652 0xd9c52287fe838b)) (q (w 0x36c0e286e70dc6 0x81c19884e909c6 0x4ac5e88000838b 0x240c06385f100da) (w 0x10cc217803901b2 0x1a095c08117c2 0x7c404c812b008e 0x81c19884e9038a)))))) (q (q (q (q (q (w 0x1814040c08101b2 0x2ac44a5867881b3 0x14dc4a58a988257 0x1fdc3fe812b0386) (w 0x218405d87f51956 0x138c2e7809915da 0x171c0768543025a 0x1ff205dc33109d2)) (q (w 0x25404f87f702be 0x150c04c812d0176 0x942c880d90b8e 0x176c19884e90072) (w 0x19b410740bb8652 0x26404a809d1946 0x186c06286150002 0x11c47e87f900f6))) (q (q (w 0xcc427480bb12b2 0x2ee01c80810866 0x187c270818d0c35 0x644278c09036e) (w 0x31c2a6809d00e2 0x20405d804b0fc2 0x2f844ac8bde8177 0x25642a640bb8176)) (q (w 0x2b44ac800681b3 0x1e21980bb0102 0x1c06e89590ffd 0x20421980bb015a) (w 0x4ae4ac85ce800f 0x2b406c833109c6 0x37a096c4330102 0x1c0968367148a)))) (q (q (q (w 0xd4c1d4809881bf 0x3d43fb80f10a6e 0xbcc00580df037e 0x29144ef89a705d6) (w 0x1041fa812d06ce 0x195a06fc433000e 0x322096c4870a6e 0x414104826100da)) (q (w 0x12f2064c1d5027e 0x121c45a818f09fe 0xb3c16682d7025a 0x3a417f80ed0192) (w 0x3263fa87e90132 0x30e410c87d5124d 0x12f2096c7fd0a4a 0x129c07b813109ba))) (q (q (w 0xb6416782d701da 0x1224388812d0a6e 0x6240c284870a6e 0x3a416680ed0192) (w 0x2b2c0ad40c983fe 0x3a416780ed0192 0x3242a286a48193 0x1c22064c09901d2)) (q (w 0x4b626f80f78216 0x76c26387990bb6 0x1c442b2852504ee 0x102421585370132) (w 0xb6c4a688250142 0x3a406487fd05b2 0x174440a88428143 0xf142a187e3081e))))) (q (q (q (q (w 0x76c52b87048263 0x56e2b482cf04ba 0x1c4429280ed0262 0x150c3f1837b0a6e) (w 0x110c204815a8263 0x1c4429280ed0262 0x1f8c3fb837b0a6e 0x56a098c7fd0a86)) (q (w 0x149409888010816 0x14dc3f1871106f6 0x1ff43fb80ed0a86 0x32407480a10132) (w 0x1fa453a82a68143 0x2842e382cd027e 0x6f407482cf0662 0x2842e3833109d2))) (q (q (w 0x3a443a82768193 0x1a5c13384068263 0x4c448782770d12 0x32407482cf05a2) (w 0x1bd41b788248263 0x1c2da83490606 0x23a440083470086 0xb3c16685850ffa)) (q (w 0x4c406480e90142 0x4c613c82c48143 0x9da09fc08104ed 0x444040805180a2) (w 0x57e27b833082b7 0x9da0c2c25701fd 0x10cc0c182d50176 0x2ee088815b0236)))) (q (q (q (w 0x2002016c02d0c2d 0x46e05d891f0ff2 0x176a0adc04102c5 0x4442b882fd1956) (w 0x58e0b987f501da 0x56c05f82cf0559 0x2fe43c811b02c6 0x2524061894d0861)) (q (w 0xe40a7415b8146 0x53e43c81730192 0x5cc064815b00ad 0x2fc43c814f013a) (w 0x3fc08840bf8236 0xbcc33383068193 0x1914321864106c6 0x3dc02d414f8c6a))) (q (q (w 0x19ac183416389c6 0x32c2fd87b906c6 0x13a407b8163029e 0x5cc1d184e30652) (w 0x70c40484a081ef 0xf541eb835105c2 0xd8c3eb81fd08fe 0x17ec0658644829f)) (q (w 0xb407b80c882c7 0x32605f811b0176 0x3de30080cb0c95 0x58c17684e30121) (w 0x152c0cf828d01ee 0xb405f80c902e6 0x2840ad40918176 0x53a07bc0a30ce2))))))) (q (q (q (q (q (q (w 0x3dc048815b8216 0x17fa048c11b0192 0xb429c86490196 0x16c04880bf0176) (w 0x1a3c388402d8236 0xb61d18091005a 0xcc2048cb0d0661 0xb601680bb8442)) (q (w 0x2632580090c89 0x82205fc3d91845 0x24bc05d40c9820a 0xb040c985430b8e) (w 0xb2207bc7d9006e 0xadc0c5833109d2 0x46e12586790142 0xafc0c9892f12a9))) (q (q (w 0xdc3fe85c70236 0xe41238125004a 0x44407b87d90a86 0x1fe40168039004a) (w 0x2aa016c02d00ea 0x32c31840758afa 0x9da055c1470bd6 0x1043ec40cb8f5e)) (q (w 0x3de01682910642 0x171c08dc1010661 0xeec092c5430a9a 0x60e555833082c7) (w 0xde01b892f0661 0xcc20c4c4770985 0x934088418b8372 0x1f0c401416382c6)))) (q (q (q (w 0x58c3ff884317fe 0x7ba0c6c3bb005a 0x6342d585d1017e 0x2fe1dd802d0ffe) (w 0x36c12840f781ee 0x1784056842f067e 0xb40b180bf01ee 0x2b608085c6805b)) (q (w 0x21e405085750249 0x1c430e40bf97fe 0x28c06785db0186 0x3ac0f185af0c86) (w 0x2ba45e140f78d12 0x16bc47e85da824b 0x3dc37280d50c86 0x58e5b885da81ef))) (q (q (w 0x10cc37283dd0676 0x6e600985da831b 0x63414982950249 0x6d40e3822c824b) (w 0xc45e182410572 0x634092857b01ee 0x2a440dc80828063 0x31d400185da8107)) (q (w 0xc12a80828007 0x31d45e18065017a 0x634092857b0e0a 0x95404440038062) (w 0x4d402f85da80cb 0x2d405e840900ca 0x1da41e380310e0a 0x6ec016800b0496))))) (q (q (q (q (w 0x15ec00182411786 0x18202fc18d024a 0x17c03380850622 0xc1208bc30376) (w 0x634092857b0e0a 0x4fc30e40038062 0x9da001c0f70006 0xe07b8003000e)) (q (w 0x17e406781630c39 0xe001864301a6 0x1a22018c5af04ed 0x25642ed405f81d6) (w 0x12c03e80c680c3 0xc32e876a80cb 0xd12041c73300cf 0x2161a48435075e))) (q (q (w 0x239a044cc7104ed 0xf443b484330a72 0x1a2205ac0610c3a 0x1d442fc40f7839a) (w 0xc0db81b50eca 0xb9c18282ba824b 0x22cc42941358472 0x16740ac816502ce)) (q (w 0x5842bf88eb026a 0x1c140bc8537024a 0x1d9209ac0b50072 0x1d6c32f813f8336) (w 0x18430e822b024a 0x4d43b480390d66 0x5662a18003016a 0x1acc030892d0c39)))) (q (q (q (w 0x28c60441638072 0xde420185db023a 0xce40ac872102c6 0x4fa08ec0b50006) (w 0x4743ad81251336 0x2d400181590e42 0x187409a87690456 0x20c01c86b300c2)) (q (w 0x18741e880e68107 0x10cc041806111ce 0x9dc29b8bc68107 0x20e04183310a5a) (w 0x20c3b483d100cd 0x1fa033c0610c3a 0x20ec2048525028a 0x23f4061876b033a))) (q (q (w 0xc0338733013e 0x1da41e880390d66 0x190c030861d0106 0x1fe2928a2280cf) (w 0x1daa05ac22b01ed 0xf440ce8067082a 0x18430e80830ed2 0x12ac39540618006)) (q (w 0x19e31c86dd0e76 0x8c41c5857907d5 0x11ac1c8408384ee 0x1b1c21686c481cf) (w 0x41608281a881ef 0x22a08ac0390229 0x21e2058279010e 0x22e36283951059)))))) (q (q (q (q (q (w 0x47616780a10989 0x49635a84e10d61 0x4d639f838f0e85 0x1ad2045c08b0d8d) (w 0x1d2209fc6b3064e 0x1c5408341459866 0x1834083863082b3 0x5961ca865c82c7)) (q (w 0x10ea034c0691469 0x59e292827903ba 0x4ca0c6c5430729 0xdec4684133878e) (w 0x10241ae82e28337 0x41c324419d878e 0x5f409341a98c46 0x38e10280e28373))) (q (q (w 0xf34275801503c1 0xa0c2058a23079e 0x149436481650a8e 0x5961d98276802b) (w 0x98a0ddc3630685 0x10240ec41c38326 0x7362b28166838b 0x1cfa0ecc82104ed)) (q (w 0x12c419841db8fda 0x6760ce82a083bb 0x18920f0cc0b0661 0x14cc17c415982b2) (w 0x149439c41ef8886 0xc6a0fec5150e76 0xaca103c363020e 0xd941be42098612)))) (q (q (q (w 0xf8417c420f95ca 0x22020f7c1ef070a 0x1d02001c3290006 0x10c135406180c2) (w 0x39c4f0421986ce 0x88608086b081cf 0x822092c12504ed 0xdc1be4209977a)) (q (w 0x11fc222813b0326 0x42c1b180390172 0xb4c002811c806f 0x222c18785c0823b) (w 0x56c1598199088a 0x1b5209dc3630702 0x1b34368860b04fe 0x80c02d82068333))) (q (q (w 0xdf419e83e680b7 0x56c3eb844500d2 0x4bc180406986c6 0x63c0d5815f12d2) (w 0x10e0b98043036a 0x22141e080710a99 0x2362097c33112ae 0x25643fc80470782)) (q (w 0x4bc0b98cab01da 0x22d20adc039063a 0x20020afc04b166e 0x56c02f41ab92b2) (w 0x182101c7f100bf 0x56c103c15f0652 0x2bba115c20304ee 0x113c172842701c2))))) (q (q (q (q (w 0x1a0c00d884f110e 0x10c2a680c7014a 0x3863c087e10096 0x1ed2116c3bb0b9d) (w 0x102c11682130256 0x138c3a187710e6a 0x4ae07080930662 0x15340db884f018d)) (q (w 0xeec2e3422d8096 0x8e64ac85c68463 0x102c118821303da 0x13a43b187310e7e) (w 0x8c6095822d0662 0x6dc38b801704d9 0x9ec3fb40178096 0x1ff40a0804b8cf2))) (q (q (w 0x185a0dbc5430456 0x1d243a3835f0356 0x50429b81b70357 0x8ac11880990a86) (w 0x8f20dbc20304ee 0xd2404a83150546 0x242c0a080c5068e 0x25643fc80470036)) (q (w 0x8c404c81b70776 0x81c115820304ee 0x9da0dbc20304ee 0x4fc01c8c8b0256) (w 0x46a095c0391916 0x4ac645811b845a 0x6dc11580390d62 0x102c41882128257)))) (q (q (q (w 0x8ac35486ab0d76 0x4ae0958039036e 0x1d603a80fd02a9 0x19e201fc03f1405) (w 0x233c0fe413f965a 0xfd20aac1d505aa 0xb6416b85b5145e 0x2984197897e836f)) (q (w 0x7f618e8cab097a 0x32ac45f82870141 0x81e10f86248407 0x2d210fc95b18ad) (w 0x2943f040b580de 0x6664af81988457 0xa2116cb2d082d 0xa0401981490526))) (q (q (w 0x8ac2f287f9109e 0x10c2a6811510be 0xce0da83308053 0x1e2c0fb80370851) (w 0x53c3eb8a3d088a 0x111411d88ed06c6 0xde0ad83630fae 0xcd2021c13b00d1)) (q (w 0x10a017c363005e 0x65c00441038206 0x1dc40fc81230c3e 0x1b443b782270e6a) (w 0x24c19880b709c6 0x2640ad85430282 0x4860b981208013 0xcc208cc1190661))))))))) (q (q (q (q (q (q (q (q (w 0x5cc0ab4149831e 0x63e0c8833082af 0x7220c8c1730f01 0x5cc43e419782e6) (w 0x72645a8330836b 0xcc2118cadb0661 0x8d4198423b965a 0x7e00f8330846b)) (q (w 0xcc211ec2e50661 0x213c1984241906a 0x92e3328330848f 0xcc2128c7b10661) (w 0x1dc1984253939a 0x9560b98caa80ef 0x237212bc17304bd 0x5cc2e5425d82e6))) (q (q (w 0x986180833084bf 0xcc2089c1130661 0xa9419842678e2e 0x9fe3f2833084db) (w 0xcc2140c5770661 0x22ac19842879262 0xa561dc8330851b 0xcc20cfc173033d)) (q (w 0x6c4198426b84d6 0xa962a683308363 0xcc2022c0450661 0x124198403b8076) (w 0x24e04983308093 0xcc208ac1150661 0x364198406580ca 0x5be0b9816e81b3)))) (q (q (q (w 0xa00bc0170661 0x5cc03a400382e6 0x5ce10c833080eb 0xcc209fc13f0661) (w 0x57c198403f807e 0x866115833082bf 0xcc2115c22d0661 0x165c19840298052)) (q (w 0x28600280a0845b 0x952005c02d0015 0x5ec16142a794da 0xb401c80eb15de) (w 0xd1c10c84bb0526 0x6c0c7823d11b2 0x31c4ac8019048e 0x4ac4aa8065054a))) (q (q (w 0x3ac0c881ea81d7 0x2bc14c40eb82b6 0x25a402e850902e2 0x2b141b381c709a6) (w 0x1fc408d405d8082 0x7c2057c0eb02b6 0x174057873f0472 0x982057c0eb0256)) (q (w 0x45411682190732 0x3ae057815b12aa 0x22c402e80e104ed 0x2ba070c0af02b6) (w 0x1c39f40af83d2 0x4ac07080af09d2 0x3860af80af81d6 0x184273805f04ed))))) (q (q (q (q (w 0x139c06580af01c2 0x17e057806101c2 0xfc4b48267062d 0xce0d88033159e) (w 0x14940fc80d90c2d 0x9dc00387470e92 0x17c01980990016 0x93402f85370256)) (q (w 0x2da019c05f0132 0xfe02f809902b6 0xdb400388151521 0x2c01687350e86) (w 0x17c04c815b0256 0x2be019803f09c6 0x2c0d5805d000d 0x26401f80af0256))) (q (q (w 0xfe02f853700be 0xc030856d04ed 0xce0958033007e 0xce019809900bd) (w 0x4aa01fc02d0151 0xce0198039004a 0xe435884e900c5 0x2240ad81ea80bb)) (q (w 0x2a629b810280bf 0x1b4446d84e30125 0xa2057c05f0252 0xcc2bf819102b6) (w 0xa400480328053 0x1b4064400980be 0x6d44aa80c70392 0x17c05781d50012)))) (q (q (q (w 0x2be04c80288013 0xa405785370011 0xdc019400980be 0x135c0c440298012) (w 0x7dc1a882e103ae 0x28f422287d70efe 0x8bc445403786c6 0x74c03a8121006e)) (q (w 0x150c1b18017148a 0x2401480330072 0x1da407c876a8053 0x139c02d87330d9e) (w 0xa402180170276 0x5e019805f0012 0x5c01480990085 0x2405480090066))) (q (q (w 0x47438240098066 0x17c004812d002f 0x1ac35d40098066 0x18b434f813d0886) (w 0x18c27480968053 0x16e01c80090d62 0x14c02d80290131 0x1ae401980390012)) (q (w 0x16c29b80090072 0xa60ce80008013 0x762019c01d0519 0x91c063405b8012) (w 0x8942c2817f0326 0xb5413b819112aa 0xa6088802880bf 0x45a035c0451275)))))) (q (q (q (q (q (w 0x1d614082a512b2 0x36c01e823b00d5 0x1af4410886c80d7 0x7f402f40978012) (w 0x54a02fc09703ea 0x444000809701f6 0x4d40ff800900be 0x1fc418e812e80bf)) (q (w 0x312202fc1ff00be 0x89402f81cb16ee 0x2448b405f812e 0x1bb42b58392812f) (w 0x2435e86df1042 0xa944ac803c8153 0x2be0c882110102 0x32602f80a904ee))) (q (q (w 0x227c2f4809f0561 0x1c9c3f880d501ba 0x17c05481b70192 0x17c3c9816480bf) (w 0x25c274828080bf 0xe3204bc0090dc6 0x149c0c381af069a 0x2fc3d18c930c02)) (q (w 0x5f413a827301b2 0x23c12080951142 0x19ec11281ff0012 0x214150408f8dae) (w 0x364312806f053e 0x7fc04780858002 0xd6a047c76312aa 0x2464aa8091013e)))) (q (q (q (w 0x406c80e70c49 0x25c3b1808f0222 0xca047c27703fe 0x269c46c87f5066e) (w 0x240fa80150d8a 0x1ea200ac9550952 0x12ac31780d90122 0x17c00a81110d86)) (q (w 0x23c619808f012e 0x4043b14015812e 0x30cc08086cc8067 0x5604b80150066) (w 0x1fc2019c7b3024d 0x7fc00a824d0052 0x540a286c6802b 0x60c0a14015812e))) (q (q (w 0x2d5a014c06b0142 0x36c01e827712b2 0x17c00a80970052 0x15ac3fa406b8012) (w 0x17a404f80c10ffa 0xf403587f1113e 0x25c06a80dd01b6 0x8ec400406b802a)) (q (w 0xd9c00e89de811f 0x62c567814901d2 0x1b7c04781170306 0x1cfc39381010df2) (w 0x17c004801500d6 0x7660a8776802b 0xa400e813f11c9 0x1bac36a874700be))))) (q (q (q (q (w 0x1d840808009002a 0x5aa00ac0150f26 0x77c15180bd0742 0xc5419584bb052e) (w 0xd1c3de84231302 0x91c000818f046a 0x1ec00c801b0666 0xa9403281a5012a)) (q (w 0x2404880c5018e 0x660c8895503fe 0x7600488210066 0x9aa014c0090501) (w 0x7fc1b18955073a 0x25541cb4033844a 0xcc014405f86c6 0x7600a8277003a))) (q (q (w 0x28f419683090851 0xa61b187d7088a 0x1b343718c330ec5 0x2413b801d09d2) (w 0xce0048934803b 0x21d4004804f0371 0x5400e80330fe2 0x2441298146803b)) (q (w 0x7400a80658456 0x2e4c0f9406b80b6 0xd240c988970bba 0x242c12381990f7a) (w 0x31c4ac80190036 0x544aa82a50432 0x16c112801d005a 0x219c13b406b80d6)))) (q (q (q (w 0x194019406b80d6 0x5403588750fe2 0x19600a805f003a 0x192035c041041d) (w 0xa9c3f8407b8396 0x12bc624810d0916 0x1ee032819100f6 0x194047c0091281)) (q (w 0x19608080648123 0x1040ed80d70bed 0xd8c0148397014e 0x10cc04880650e02) (w 0x19600a807b003a 0x13c2f980cd113d 0x21d43f880330702 0x5400e807b00ca))) (q (q (w 0x743c98165003b 0xcc02f80148067 0x1e4c00e87610202 0x22c402d4015803a) (w 0x7a400a401d802a 0x13e0bc80148067 0x1b5a02dc2230f59 0x1b3400a88b104fa)) (q (w 0x297415540658da2 0x1d8a026c31d009a 0x187a03dc4e1010e 0x1dc460a822301b2) (w 0x20840fe81a500f6 0x2403280330422 0x72c0fa80151162 0x1fd2032c0151162))))))) (q (q (q (q (q (q (w 0x1ee004852b0476 0x1ec00e80af021d 0x72c03280151162 0x86200ec0151162) (w 0x22c40fe82770032 0x72c00a801d03ea 0x6602780151162 0xd6418c80770a11)) (q (w 0x1c2c262401d89ae 0x1404125404f8466 0x80c4d38251097a 0x3da032c955063a) (w 0x430589c700de 0x19406c86c703fe 0x5429c801903ea 0x1d2406c820680df))) (q (q (w 0x305406c837280ef 0x1bc03b80090dba 0x1940ff85390002 0x1ee00a801903ea) (w 0x13a043c0d90a3d 0xdec205808704f2 0x305406c8b06809f 0x1dc03d804f0dbe)) (q (w 0x14e4000806f03aa 0x19445881ff0012 0x13e00c801503ea 0x9e412d81750fd5) (w 0x1b8c39f876303aa 0x2402784e90d9a 0x5e401980151162 0x62c0b9404f802a)))) (q (q (q (w 0x84122406f80ea 0x1e2c0df8be70b8e 0x1b8c3808341007a 0x2041b38b1d0082) (w 0x1bc019800709d2 0x240ff8019002a 0x1cfa010c04f005a 0x1bc45880210202)) (q (w 0x7fc00c8015009e 0x7419a40218012 0x6401083630216 0x13a4105401d802a) (w 0x2436686bd0dae 0x9dc274821e8067 0x95405c817d0066 0x42c458800903ea))) (q (q (w 0x5400c8021003a 0x24c00ac01502f2 0x5644a1873a8033 0x192c0688600803b) (w 0x1af43d286d08043 0xce00480190daa 0x15c400480550dcd 0x43a01ec0330032)) (q (w 0x8942b8817f02ee 0xf4019804f8032 0x1bc14e876e80df 0xcc2b88019007a) (w 0x6402a86d08067 0x15618e82de807b 0x1cd4037c44904a9 0x138c11385170a2a))))) (q (q (q (q (w 0x93401e81d5030a 0xce019800b0032 0xcc36a83250edd 0x81417b40338032) (w 0x1b74318831d013e 0x4376827b06ae 0xcc0ff86df0a86 0x2400a86eb0d7a)) (q (w 0xc7418480e2807b 0x58a03ac5430402 0x1d436e812303f2 0x403bc6ed0a4a) (w 0x1af4375803d0a86 0xcc004801503fe 0x63403f86d6807b 0x1ee36a82830d8e))) (q (q (w 0x11c12b407f8012 0x2d3a049c6790123 0x55204bc5bb032a 0x305410d809701ca) (w 0x1ddc2a180010126 0x1fc02786770eaa 0x5423484a903fe 0x1f5a027c019007a)) (q (w 0xb2c30584d703ee 0xd8c00086d706be 0x13c00a81ff0a86 0x1fe01e82250066) (w 0x740be82151141 0x1d400081cd0012 0x7fc03f854306c6 0x13c01e8033002a)))) (q (q (q (w 0x16c50481a880ff 0x1d400087390eee 0x1fc36a81d50a86 0x540ff803d009e) (w 0x37c07f403d8066 0x1caa027c0090d8e 0x14944a5851500de 0x75400580df0e92)) (q (w 0x6402781850ae2 0x660048015007a 0x61400c80df0e8d 0xf40048015009e) (w 0x1b5c1e28b728033 0x7fc36a82830fae 0x13e01980190012 0xe6c00e80410041))) (q (q (w 0x6b200ec00b09d6 0x1d400e85250552 0x760058077044a 0xd3c08381d10bb9) (w 0x98c1cb81930082 0x74375877706c6 0xcc01e8019009e 0x474004801503fe)) (q (w 0x5429b80150132 0x72200cc387002b 0x7544aa80c71896 0x6600a801911b6) (w 0x6400ec1b504ed 0x72200cc01517aa 0x114063806d020a 0x832010c0150012)))))) (q (q (q (q (q (w 0x5400c8c710132 0xce09687048033 0xf62fc80d10c85 0x11630f80cd0c89) (w 0x792027c0150111 0x8944728927050e 0x2f1c0af40218042 0x8202dc015009e)) (q (w 0x2010c0190012 0x9fc2a186dd010e 0x7fc37286df09ce 0x24027805b002a) (w 0x16c0ff807a80df 0x255404240758012 0x7fc3a487770a86 0x305406c88e480ef))) (q (q (w 0x1d4037805b00ee 0x1da4477813080ef 0x1d403b84e70ed6 0x13c00a800900de) (w 0x1c143860c80df 0x8436c86df0102 0x6400a806f0006 0x16a010c009009e)) (q (w 0xdd2010c0210132 0x17c010406f89ce 0x7fc037805f8032 0x1be00a804f0012) (w 0xdfc445828f0079 0x17c27386e506c6 0xcc27a806f005a 0x16c00a80090042)))) (q (q (q (w 0x16c29b804f0032 0x255a00cc125002b 0x93400c802184da 0xce00a80628033) (w 0x1514012403d8a8a 0xcc00c814a809f 0x16e33188568033 0x19400cc03d0031)) (q (w 0x1cec19b819a80bf 0x3640158b4f003e 0xec08989650326 0xa9408c81e110aa) (w 0x265c00c81410116 0x7d402f809512aa 0x151c019826d0482 0x1cb4223401f8066))) (q (q (w 0xd8c024834b0a8e 0x660198019003e 0xcc00c81dd0549 0xcc0a580330a76) (w 0x840124019807a 0x1aea00cc0150032 0x1a7c01286b518b6 0x6400480150d42)) (q (w 0x7c4cb81ca803f 0x54110401f8032 0x5441c40218032 0x23c00c40218042) (w 0x82015c021132e 0x59c3b14033837a 0x1cc39f83630296 0xcc27486cd0ec2))))) (q (q (q (q (w 0x844cb801f0032 0x2844052402b8056 0x2154002836306fe 0x151c1a480b0800b) (w 0x1400c803309d2 0xac0108079074a 0x11b43b1403b803e 0xf1c01d8c0d0e62)) (q (w 0xcc27487610e7e 0x151c4b281410032 0x8403c83a5000a 0x6412c801f0056) (w 0x2b2002c021132e 0x944cb801918d6 0xa72002c015000a 0x5400486a105de))) (q (q (w 0x862a28004803f 0xc7415581c50d75 0x2435080190122 0x42400a86b90d3e) (w 0x5435c80050266 0x5bc0d086a88057 0x2435080190056 0x5435c80050266)) (q (w 0x2601080150d56 0x31e435980ef0031 0x260108009002a 0x4f400f87d70d69) (w 0x26400a80090032 0x13c0028545000a 0x882002c015000a 0x5445880190a6e)))) (q (q (q (w 0x16002853b000a 0x1b9a004c10b0385 0x2ac3064015808a 0x1cc4004019828e) (w 0x8655682ae803f 0x12015c1510009 0x28c00240338512 0xf604e80048077)) (q (w 0x12022c2690009 0xa2c002404984de 0x17e1328004809f 0x12031c8450009) (w 0x23840024065954a 0x1ce642800480df 0x1203aca3f0009 0x974002407783c6))) (q (q (w 0x1ee12f800480f3 0x1203fc2490009 0xad40024081952a 0x8e0118004810b) (w 0x12043c2950009 0x252400240899222 0x23e17d80048117 0x68a002c16d0009)) (q (w 0x7c33c4091850a 0x8c4510805a803f 0x28a202dc0bb12aa 0x23c40040938076) (w 0x16c04382a4811f 0x16e0498955018e 0x14c31680910d75 0xdcc16340538d42)))))))) (q (q (q (q (q (q (q (w 0xd12043c73b0c72 0xc8c033409188f2 0x19c127881e80cf 0x47c646406785aa) (w 0x262049cbc30b86 0xb7a002c05b000a 0x16e16a831d0a72 0x1be019806f0575)) (q (w 0x26aa03fc15d00fd 0x182048c3670122 0x3a4042409781de 0x27e01d80b6813b) (w 0x2141aa80fd02ad 0x151400f407980f2 0x11c1ad80b6803f 0x1aa2050c161013a))) (q (q (w 0x14ec00f4087810e 0x27c050898b0142 0x1514008873e803f 0x1400f84e90a76) (w 0x2865988011813a 0x150c29b804b0fc5 0x3d407985c70b86 0x12e01d880101e2)) (q (w 0x150c63580670001 0xf401d80950a6e 0x1427480a10096 0x21a44094067803e) (w 0x28e01e86410746 0x1034051881f0e3d 0x1cc4371873f0c82 0xf401d809500ce)))) (q (q (q (w 0x164400284e90142 0x1041b5401f803e 0x19e06180c50026 0xc841488b71011d) (w 0x7e00f8067007a 0x1d843c3814d0c35 0x13a402e873f0ec6 0x14e42a1805100bb)) (q (w 0x14600f87db000a 0x8a42e184c71225 0x3cc5ed80ed097e 0x200407480f101ea) (w 0x14e401d82d5007a 0x1f6402e8276811f 0x14e404780470a86 0xec16a801f000a))) (q (q (w 0x139c04f405d80a2 0x14028805d00c2 0x79c1094051803e 0x2dc27487310e7e) (w 0x18601c809c80bb 0xddc4e0806f05d1 0x14dc24381370616 0x242c4b88065158a)) (q (w 0xd1c25c84bb089e 0x17402383a50036 0x1540428071049e 0x1403b8011074a) (w 0x7c01c80510002 0xb7404b80048023 0x12a008c01f0022 0x1403181fb09d2))))) (q (q (q (q (w 0x84c398404b8022 0x1761b4853703da 0x1cfc30b853706c1 0x13a402e87490d56) (w 0x93c01c8001016e 0xec01e804b12b2 0x7c00280510022 0x18e406985f08023)) (q (w 0x2002003c00703f6 0x1852025c03d0d5a 0x138c0fd8639019e 0x1465f08367194e) (w 0x1d2431d896d0e55 0x12c3fc890b00a2 0xf416a80950016 0x1400880a10076))) (q (q (w 0x2d5c020809080a3 0x200420b81fb17be 0x14028895900c6 0x7c00880a1007a) (w 0x33c5b88614803f 0x18c3958639000e 0xf400f800303f6 0x1400880a10076)) (q (w 0x1eec0748048800f 0x17dc11b861a8023 0x1429b86b10dc6 0x1263388010803f) (w 0x16c48583630395 0x440028537074a 0x1460028079000e 0x87439a839f0edd)))) (q (q (q (w 0x12ec0bd84870912 0xd1c1a483631272 0x154036801b1216 0x2140238971074a) (w 0x40088007000a 0x1403c80510092 0x272008c0111316 0x4442680c300e2)) (q (w 0x31400980608023 0x1ea008c0110186 0x4e06180c50026 0x3a407a829b0089) (w 0x4401e87bb01e6 0x11601d83708037 0x1b9a024c2430ce5 0x12602484e30486))) (q (q (w 0x1b72022c1b50089 0x7c27481fb010e 0x15c00c80050a76 0x4401e80070076) (w 0x14602f81ce803f 0x294202ac62900fd 0x3c42e78093032e 0xec002803d01e6)) (q (w 0x9c3fc405b8022 0x15c02a805b008e 0x22401c803b007a 0x9e008800700a2) (w 0x53c29b802f00d1 0xec003801f004e 0xb54024401f8022 0x1de401e80190076)))))) (q (q (q (q (q (w 0x1420b8c6b00d6 0x11400f8011000e 0x5ea00cc011000a 0x29141a282f518d6) (w 0xd8c00f801b008e 0x1ad200cc0070032 0x1dbc30f877106be 0x115400080b709c6)) (q (w 0x140cf805f02ba 0xf401d8057003e 0x1c00c80110072 0x7c0a786948037) (w 0xec0038019047e 0x7200cc011007a 0xb5400280190036 0x173a00cc0110076))) (q (q (w 0x138c2e385db006e 0x3a40fd84e909ce 0x4400c895900c6 0x5e4003c005000e) (w 0x6600381108023 0x1cfa00dc0070131 0x7630b8747057a 0x7e34580b50135)) (q (w 0x5600a803d007d 0x1341ad804701d9 0xe4400040278076 0x44375860d0222) (w 0x1a8400d86e3021a 0xbe00280070296 0x9c0d98b7718c1 0x6c00881d1000a)))) (q (q (q (w 0x9e01780070296 0x11c07680e9117d 0x23201bc03b06b6 0xdc41f8217057a) (w 0x4400280190002 0x116003814b0036 0x12600281010ec1 0x1363b188df0e61)) (q (w 0xaf402681bb0e7d 0x401380050796 0x1140248019006e 0x52c00d8011005e) (w 0x40430d4037800e 0x6c0028045006e 0x1aac0048052806f 0x1aec27488ff0106))) (q (q (w 0xdc30486b10d72 0x6c0088005004e 0x2601780070296 0x1a2401d8b310f75) (w 0x962013c0090b5e 0x1400d80270012 0x19c01e82908013 0xde01d803e804f)) (q (w 0x23410b87590721 0x51c0f78056807b 0x24013802f0172 0x1c0a58036807f) (w 0x51a024c009006f 0x9c017807500ae 0x52024c0490012 0x2cc0c9893908fe))))) (q (q (q (q (w 0x74402482710302 0x240178027007e 0x2600380050296 0x44401c801f0001) (w 0x240038011008a 0x1c04c8208802b 0x64000803d003f 0xe400280990022)) (q (w 0x2013c009000e 0xec00480390042 0x2d1c00d801d061a 0x1400880190002) (w 0x7600480770072 0x72a009c0130009 0x2403b80050052 0x24a010c0110036))) (q (q (w 0xbe01d85cf01e2 0x13c01780470fe5 0x15c0cf82710066 0xec017c31f0086) (w 0x269400d80210026 0x5400e80110032 0x560048077000a 0x6400081390d75)) (q (w 0x5431686090d56 0x6004803900ee 0x1ad4445848b1199 0x1dc00f8029047e) (w 0x1435884e90002 0x4459f86b90036 0x6400a80090072 0x1324007865e803b)))) (q (q (q (w 0x1acc34080430d6a 0x4435c8b3f003a 0x1ac427480190d76 0x1400a80010036) (w 0x5aa000c0090072 0xac01181690976 0xc4402c81c11922 0x242c01a800d068e)) (q (w 0x1f4266804b0782 0x1cc5488041158a 0x2c00281a717c2 0x2401c800100ee) (w 0x1e008801b000e 0x9400380270041 0x1e00480390002 0xc4005c0370001))) (q (q (w 0x400380050006 0x4c4d2802e8007 0x2c00180110036 0x40168077000e) (w 0x22a000c0050012 0x30c03880e90f76 0x2b2001c0010076 0xc64685690036)) (q (w 0x3cc07880f50ffa 0x6000800512b2 0xb3c000400385a2 0x1a5c08e8000800f) (w 0x139c00b40098002 0x20400482770002 0x280070006 0x0))))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h69 h73 h79 h80 h95 h103 h123 h125 h126 h128 h143
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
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
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1349,(R (R Z2323 u111 111) u125 125),(R Z3917 u126 126)⟩,⟨Z565,Z1513,(R u123 Z2635 123),Z4018⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2901,Z4092⟩,⟨(R Z1155 u151 151),Z2096,(R Z3198 u190 190),(R Z1155 u151 151)⟩⟩,⟨⟨Z172,Z1399,Z2364,Z3937⟩,⟨Z654,(R u63 Z1562 63),Z2695,Z4035⟩,⟨Z964,(R u34 Z1916 34),(R Z2963 u125 125),Z4119⟩,⟨Z1197,(R u98 Z2163 98),(R u63 Z3266 63),Z1197⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z1432,(R (R Z2482 u111 111) u128 128),Z3955⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z4052⟩,⟨Z1025,(R (R u103 Z2006 103) u111 111),(R u127 (R u123 Z3057 123) 127),Z4136⟩,⟨Z1225,(R u123 Z2216 123),Z3496,Z1225⟩⟩,⟨⟨(R Z405 u80 80),(R Z1473 u157 157),(R u98 (R u82 Z2577 82) 98),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R u63 Z2811 63),Z4072⟩,⟨(R u18 Z1094 18),(R u103 Z2044 103),(R u123 Z3107 123),Z4156⟩,⟨(R Z1285 u73 73),Z2266,Z3896,(R Z1285 u73 73)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1366 u59 59) u155 155),Z2329,Z3923⟩,⟨Z611,Z1527,Z2647,Z4023⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),Z4096⟩,⟨Z1167,(R Z2115 u73 73),(R u63 Z3232 63),Z1167⟩⟩,⟨⟨(R Z191 u66 66),Z1403,(R Z2380 u126 126),Z3942⟩,⟨(R Z695 u142 142),Z1606,Z2700,Z4040⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z2969,(R Z4123 u126 126)⟩,⟨Z1210,(R (R Z2191 u59 59) u171 171),(R u63 Z3270 63),Z1210⟩⟩,⟨⟨(R u103 Z345 103),Z1438,Z2488,Z3959⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2755,Z4057⟩,⟨Z1038,Z2011,(R u123 Z3068 123),(R Z4140 u126 126)⟩,⟨Z1231,Z2230,Z3635,Z1231⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1495 u95 95) u125 125),Z2594,Z4002⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R Z1745 u66 66) 98),(R u63 Z2824 63),Z4076⟩,⟨(R u82 Z1113 82),Z2051,(R u63 Z3127 63),Z4160⟩,⟨(R u18 Z1293 18),Z2270,Z3902,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u123 Z1371 123),Z2341,Z3927⟩,⟨(R Z616 u80 80),Z1534,Z2664,Z4027⟩,⟨Z948,(R u98 Z1840 98),Z2919,Z4100⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R u63 Z3238 63),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1413,(R u63 Z2394 63),Z3946⟩,⟨Z707,(R Z1629 u160 160),(R Z2724 u181 181),Z4044⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),(R Z3016 u126 126),Z4127⟩,⟨Z1214,(R (R Z2196 u59 59) u171 171),(R u63 Z3274 63),Z1214⟩⟩,⟨⟨Z385,Z1443,Z2525,Z3983⟩,⟨Z791,(R u98 (R u65 Z1694 65) 98),Z2768,Z4061⟩,⟨Z1058,Z2028,(R (R Z3092 u59 59) u188 188),Z4147⟩,⟨Z1239,Z2242,Z3765,Z1239⟩⟩,⟨⟨(R u79 Z543 79),Z1500,(R (R Z2619 u59 59) u179 179),Z4010⟩,⟨(R u82 Z901 82),(R u103 Z1779 103),Z2869,Z4082⟩,⟨(R u82 Z1120 82),Z2055,(R u63 Z3137 63),(R Z4164 u126 126)⟩,⟨(R u82 Z1319 82),(R Z2297 u173 173),Z3908,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1394,Z2356,Z3933⟩,⟨Z628,(R Z1551 u126 126),Z2680,Z4031⟩,⟨Z960,(R u103 Z1881 103),(R (R Z2938 u59 59) u185 185),Z4115⟩,⟨Z1188,(R u98 Z2157 98),(R u63 Z3245 63),Z1188⟩⟩,⟨⟨(R u79 Z331 79),Z1426,(R Z2458 u176 176),Z3951⟩,⟨(R Z720 u80 80),(R (R Z1653 u80 80) u95 95),Z2736,Z4048⟩,⟨(R u82 Z1010 82),(R u103 Z1988 103),(R u127 (R u123 Z3050 123) 127),Z4131⟩,⟨Z1218,(R u123 Z2206 123),Z3328,Z1218⟩⟩,⟨⟨(R Z400 u80 80),Z1452,(R u34 (R u18 Z2551 18) 34),Z3990⟩,⟨Z795,(R u98 Z1731 98),Z2783,Z4066⟩,⟨(R Z1074 u69 69),(R u103 Z2040 103),(R u123 Z3099 123),(R Z4152 u126 126)⟩,⟨Z1260,Z2256,Z3817,Z1260⟩⟩,⟨⟨(R u79 Z555 79),Z1504,(R u123 Z2628 123),Z4014⟩,⟨(R u82 Z907 82),Z1796,(R Z2883 u184 184),Z4086⟩,⟨Z1142,Z2064,Z3184,Z1142⟩,⟨(R u82 Z1329 82),Z2307,Z3913,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1355,(R (R Z2325 u111 111) u125 125),Z3918⟩,⟨Z600,Z1515,Z2636,Z4019⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2904,Z4093⟩,⟨Z1156,Z2102,(R Z3199 u190 190),Z1156⟩⟩,⟨⟨Z175,Z1400,Z2368,Z3938⟩,⟨(R u79 Z660 79),(R u63 Z1566 63),Z2696,Z4036⟩,⟨Z966,(R u34 Z1917 34),Z2965,Z4120⟩,⟨Z1198,Z2170,(R u63 Z3267 63),Z1198⟩⟩,⟨⟨(R u103 Z336 103),Z1433,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3956⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1659,(R Z2751 u125 125),Z4054⟩,⟨Z1027,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4137⟩,⟨Z1226,(R Z2218 u111 111),Z3559,Z1226⟩⟩,⟨⟨(R u1 Z420 1),Z1479,(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R u63 Z2815 63),Z4073⟩,⟨(R u82 Z1103 82),(R u103 Z2045 103),(R Z3123 u128 128),(R Z4157 u126 126)⟩,⟨(R Z1286 u73 73),Z2267,Z3899,(R Z1286 u73 73)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1367 u59 59) u155 155),Z2332,Z3924⟩,⟨(R Z612 u80 80),Z1528,Z2652,Z4024⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z4097⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2116 u73 73),(R u63 Z3234 63),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z193 u66 66),Z1404,(R Z2381 u126 126),Z3943⟩,⟨Z702,Z1607,Z2706,Z4041⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z2977,Z4124⟩,⟨Z1211,(R Z2192 u171 171),(R u63 Z3271 63),Z1211⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z1439,Z2499,(R Z3960 u126 126)⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z2761,Z4058⟩,⟨Z1039,Z2025,Z3071,Z4142⟩,⟨Z1234,Z2233,Z3639,Z1234⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1496 u95 95) u125 125),Z2613,Z4004⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2859,Z4077⟩,⟨(R u82 Z1114 82),Z2052,(R u63 Z3128 63),(R Z4161 u126 126)⟩,⟨(R u18 Z1297 18),Z2273,Z3903,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u123 Z1376 123),Z2343,Z3929⟩,⟨(R Z617 u80 80),Z1538,Z2665,Z4028⟩,⟨Z949,(R u98 Z1841 98),(R (R Z2933 u59 59) u185 185),(R Z4101 u126 126)⟩,⟨Z1182,(R u98 Z2151 98),(R u63 Z3239 63),Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1421,Z2435,Z3947⟩,⟨Z716,(R Z1630 u160 160),(R Z2726 u181 181),Z4045⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R Z3017 u126 126),Z4128⟩,⟨Z1215,(R u123 Z2199 123),Z3317,Z1215⟩⟩,⟨⟨Z386,Z1444,Z2537,Z3984⟩,⟨Z792,(R u98 (R u65 Z1695 65) 98),Z2776,Z4062⟩,⟨Z1064,Z2030,(R (R Z3093 u59 59) u188 188),Z4148⟩,⟨Z1247,Z2250,Z3773,Z1247⟩⟩,⟨⟨(R u79 Z544 79),Z1501,(R (R Z2620 u59 59) u179 179),Z4011⟩,⟨(R u82 Z902 82),(R u103 Z1789 103),Z2871,Z4083⟩,⟨Z1129,Z2056,(R u63 Z3138 63),Z4165⟩,⟨(R u82 Z1323 82),(R Z2299 u173 173),Z3909,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1395,Z2357,Z3934⟩,⟨Z637,(R Z1552 u126 126),Z2690,Z4032⟩,⟨Z961,Z1886,(R u123 Z2940 123),Z4116⟩,⟨Z1190,(R u98 Z2158 98),(R u63 Z3246 63),Z1190⟩⟩,⟨⟨Z332,Z1427,(R Z2459 u176 176),Z3952⟩,⟨(R Z721 u80 80),(R (R Z1654 u95 95) u128 128),Z2745,(R Z4049 u126 126)⟩,⟨(R u82 Z1011 82),(R u103 Z1991 103),(R u127 (R u123 Z3051 123) 127),(R Z4132 u126 126)⟩,⟨Z1222,(R u123 Z2210 123),Z3488,Z1222⟩⟩,⟨⟨(R Z401 u80 80),(R Z1469 u157 157),(R u34 (R u18 Z2557 18) 34),Z3991⟩,⟨Z796,(R u98 Z1732 98),(R Z2804 u126 126),Z4068⟩,⟨(R Z1075 u69 69),(R u103 Z2041 103),(R u123 Z3101 123),Z4153⟩,⟨Z1262,Z2261,Z3854,Z1262⟩⟩,⟨⟨(R u79 Z556 79),Z1507,(R u123 Z2629 123),(R Z4015 u126 126)⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R Z2884 u184 184),Z4088⟩,⟨(R Z1151 u151 151),Z2076,Z3187,(R Z1151 u151 151)⟩,⟨(R u82 Z1331 82),Z2309,Z3914,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1363 u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z3921⟩,⟨Z605,Z1516,(R u123 Z2640 123),Z4020⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4094⟩,⟨Z1158,(R Z2112 u73 73),(R Z3200 u190 190),Z1158⟩⟩,⟨⟨Z186,Z1401,Z2370,(R Z3939 u126 126)⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1568 63),Z2697,Z4037⟩,⟨Z967,(R u98 Z1932 98),Z2966,Z4121⟩,⟨Z1200,Z2183,(R u63 Z3268 63),Z1200⟩⟩,⟨⟨(R u79 Z343 79),Z1436,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3957⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4055⟩,⟨Z1032,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4138⟩,⟨Z1227,Z2223,Z3604,Z1227⟩⟩,⟨⟨Z497,Z1481,(R u98 (R u82 Z2586 82) 98),Z3998⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R u63 Z2817 63),Z4074⟩,⟨(R u82 Z1107 82),(R u103 Z2046 103),(R u63 Z3125 63),Z4158⟩,⟨Z1288,Z2268,Z3900,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1369,Z2333,Z3925⟩,⟨(R Z613 u80 80),Z1529,Z2655,Z4025⟩,⟨Z935,(R u98 Z1838 98),(R Z2911 u128 128),Z4098⟩,⟨(R (R Z1179 u95 95) u119 119),Z2117,(R u63 Z3235 63),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1407,(R u63 Z2385 63),Z3944⟩,⟨Z703,Z1617,(R Z2721 u181 181),Z4042⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2978,Z4125⟩,⟨Z1212,(R (R Z2193 u59 59) u171 171),(R u63 Z3272 63),Z1212⟩⟩,⟨⟨Z353,Z1441,Z2511,Z3981⟩,⟨Z789,(R u98 (R u65 Z1689 65) 98),Z2762,Z4059⟩,⟨Z1051,Z2026,Z3086,Z4144⟩,⟨Z1235,Z2235,Z3641,Z1235⟩⟩,⟨⟨Z512,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u59 59) u179 179),Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2862,(R Z4078 u126 126)⟩,⟨(R u82 Z1115 82),Z2053,(R u63 Z3135 63),Z4162⟩,⟨(R u18 Z1299 18),Z2274,Z3905,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u123 Z1377 123),Z2345,Z3930⟩,⟨Z618,Z1540,Z2678,Z4029⟩,⟨Z950,Z1852,(R (R Z2934 u59 59) u185 185),(R Z4102 u126 126)⟩,⟨Z1184,(R u98 Z2152 98),(R u63 Z3240 63),Z1184⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1423,Z2446,Z3948⟩,⟨(R Z718 u80 80),(R Z1631 u160 160),Z2732,Z4046⟩,⟨(R u82 Z1008 82),(R u98 Z1949 98),(R u127 (R u123 Z3045 123) 127),Z4129⟩,⟨Z1216,Z2200,Z3324,Z1216⟩⟩,⟨⟨Z389,Z1445,Z2538,Z3986⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2779,Z4063⟩,⟨(R Z1070 u69 69),Z2031,(R (R Z3094 u59 59) u188 188),Z4149⟩,⟨Z1248,Z2254,Z3813,Z1248⟩⟩,⟨⟨(R u79 Z545 79),Z1502,(R u123 Z2622 123),Z4012⟩,⟨(R u82 Z903 82),(R u103 Z1790 103),(R Z2880 u184 184),Z4084⟩,⟨Z1133,Z2057,(R u63 Z3139 63),(R Z4166 u126 126)⟩,⟨(R u82 Z1325 82),(R Z2300 u173 173),Z3911,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1397,Z2359,Z3935⟩,⟨(R u79 Z647 79),(R u63 Z1557 63),Z2691,(R Z4033 u126 126)⟩,⟨Z962,(R u103 Z1892 103),(R u123 Z2952 123),Z4117⟩,⟨Z1191,(R u98 Z2160 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1191⟩⟩,⟨⟨(R u103 Z333 103),Z1428,(R Z2460 u176 176),Z3953⟩,⟨(R Z723 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z4050⟩,⟨(R u82 Z1012 82),(R u103 Z1997 103),(R u127 (R u123 Z3055 123) 127),Z4134⟩,⟨Z1223,Z2211,Z3493,Z1223⟩⟩,⟨⟨(R Z403 u80 80),(R Z1470 u157 157),(R u34 (R u18 Z2560 18) 34),Z3992⟩,⟨Z797,(R u98 Z1735 98),(R Z2805 u126 126),Z4069⟩,⟨(R u18 Z1087 18),(R u103 Z2042 103),(R u123 Z3105 123),Z4154⟩,⟨Z1268,Z2262,Z3866,Z1268⟩⟩,⟨⟨(R u79 Z557 79),Z1509,Z2630,(R Z4016 u126 126)⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2897,Z4090⟩,⟨(R Z1153 u151 151),Z2077,Z3194,(R Z1153 u151 151)⟩,⟨(R u82 Z1332 82),Z2311,Z3915,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R Z1364 u59 59) u155 155),(R (R Z2328 u111 111) u125 125),Z3922⟩,⟨Z607,Z1521,(R Z2643 u119 119),Z4021⟩,⟨Z922,(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z4095⟩,⟨Z1161,(R Z2114 u73 73),(R Z3201 u190 190),Z1161⟩⟩,⟨⟨(R Z190 u66 66),Z1402,(R Z2376 u126 126),Z3941⟩,⟨Z671,(R u63 Z1571 63),Z2699,Z4039⟩,⟨Z970,(R u98 Z1936 98),Z2968,Z4122⟩,⟨Z1202,Z2188,(R u63 Z3269 63),Z1202⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z1437,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3958⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2753,Z4056⟩,⟨Z1037,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),Z4139⟩,⟨Z1228,Z2229,Z3613,Z1228⟩⟩,⟨⟨Z498,Z1490,(R u98 (R u82 Z2587 82) 98),Z4000⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R u63 Z2821 63),Z4075⟩,⟨(R u82 Z1109 82),(R u103 Z2047 103),(R u63 Z3126 63),Z4159⟩,⟨(R u18 Z1290 18),Z2269,Z3901,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1370,Z2339,Z3926⟩,⟨(R Z614 u80 80),Z1532,Z2656,Z4026⟩,⟨Z937,(R u98 Z1839 98),Z2912,Z4099⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),(R u63 Z3236 63),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1412,(R u63 Z2388 63),Z3945⟩,⟨Z705,(R Z1628 u160 160),(R Z2722 u181 181),Z4043⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3001,Z4126⟩,⟨Z1213,(R (R Z2195 u59 59) u171 171),(R u63 Z3273 63),Z1213⟩⟩,⟨⟨Z382,Z1442,Z2513,Z3982⟩,⟨Z790,(R u98 (R u65 Z1692 65) 98),Z2767,Z4060⟩,⟨Z1053,Z2027,Z3091,Z4146⟩,⟨Z1236,Z2240,Z3756,Z1236⟩⟩,⟨⟨Z522,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u59 59) u179 179),Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1778 103),Z2863,Z4081⟩,⟨(R u82 Z1119 82),Z2054,(R u63 Z3136 63),Z4163⟩,⟨(R u82 Z1316 82),Z2276,Z3907,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1388 u95 95),Z2348,Z3931⟩,⟨Z624,(R Z1548 u126 126),Z2679,Z4030⟩,⟨Z951,(R u103 Z1880 103),(R (R Z2935 u59 59) u185 185),Z4114⟩,⟨Z1187,(R u98 Z2154 98),(R u63 Z3244 63),Z1187⟩⟩,⟨⟨Z300,Z1425,(R Z2456 u176 176),Z3950⟩,⟨(R Z719 u80 80),Z1643,Z2733,Z4047⟩,⟨(R u82 Z1009 82),(R u103 Z1985 103),(R u127 (R u123 Z3049 123) 127),Z4130⟩,⟨Z1217,(R u123 Z2204 123),Z3325,Z1217⟩⟩,⟨⟨Z398,Z1447,Z2539,Z3988⟩,⟨Z794,(R u98 Z1730 98),Z2782,(R Z4064 u126 126)⟩,⟨(R Z1072 u69 69),(R u103 Z2039 103),(R (R Z3096 u59 59) u188 188),Z4150⟩,⟨Z1251,Z2255,Z3816,Z1251⟩⟩,⟨⟨Z546,Z1503,Z2623,Z4013⟩,⟨(R u82 Z906 82),(R u103 Z1791 103),(R Z2881 u184 184),Z4085⟩,⟨Z1136,Z2063,(R u63 Z3140 63),(R Z4167 u126 126)⟩,⟨(R u82 Z1328 82),(R Z2302 u173 173),Z3912,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z139,Z1398,Z2362,Z3936⟩,⟨(R u79 Z648 79),(R u63 Z1560 63),Z2692,Z4034⟩,⟨Z963,(R Z1903 u69 69),(R u123 Z2953 123),Z4118⟩,⟨Z1192,(R u98 Z2161 98),(R u63 Z3265 63),Z1192⟩⟩,⟨⟨(R u79 Z334 79),Z1430,Z2472,Z3954⟩,⟨(R u79 Z761 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨Z1023,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4135⟩,⟨Z1224,(R u123 Z2212 123),Z3495,Z1224⟩⟩,⟨⟨(R Z404 u80 80),(R Z1471 u157 157),(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨Z830,(R u98 Z1736 98),(R u63 Z2808 63),Z4070⟩,⟨(R u18 Z1089 18),(R u103 Z2043 103),(R u123 Z3106 123),Z4155⟩,⟨(R Z1282 u73 73),Z2265,Z3895,(R Z1282 u73 73)⟩⟩,⟨⟨(R Z562 u73 73),Z1510,(R u123 Z2634 123),Z4017⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),Z2898,Z4091⟩,⟨(R Z1154 u151 151),Z2091,Z3195,(R Z1154 u151 151)⟩,⟨Z1341,Z2320,Z3916,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
