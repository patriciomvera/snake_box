import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1368215) (lf 132506990739664) (lf 9518817198302440800262)) (node (lf 936828446616682632) (lf 11953940565911115726914) (lf 83572547584016) (lf 936828446616682632)) (node (lf 10335993998) (lf 132506252353737) (lf 11677777966) (lf 10335993998)) (node (lf 12685025453) (lf 6376054863) (lf 16912449638) (lf 12685025453))) (node (node (lf 13355901063) (lf 4501275802401721630746) (lf 8389615731) (lf 13355901063)) (node (lf 117108525703317) (lf 14564335817) (lf 85772107743256) (lf 117108525703317)) (node (lf 1400995) (lf 14832836821) (lf 138550948364346) (lf 1400995)) (node (lf 96768768688270) (lf 1908965) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624369291) (lf 106115557187741) (lf 139104597410012) (lf 13624369291)) (node (lf 972878684850667668) (lf 14027432139) (lf 102265050841116) (lf 972878684850667668)) (node (lf 11342766215) (lf 119311240331416) (lf 13825261646) (lf 11342766215)) (node (lf 106114751766673) (lf 4501501008774590709802) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 113811198713999) (lf 9298023808193998979228) (lf 8658067577) (lf 113811198713999)) (node (lf 12550627467) (lf 114363102445710) (lf 1335382) (lf 12550627467)) (node (lf 102816082665643) (lf 15101304989) (lf 128657893703776) (lf 102816082665643)) (node (lf 12685058227) (lf 8855504637150434525356) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 12953526453) (lf 549502933931933778) (lf 1204363)) (node (lf 5570224147) (lf 1745101) (lf 102264245534736) (lf 5570224147)) (node (lf 10335993998) (lf 8265082710607389065360) (lf 11677925422) (lf 10335993998)) (node (lf 15906349229) (lf 4722803383716721328160) (lf 138554169589866) (lf 15906349229))) (node (node (lf 92919001325703) (lf 102816351084699) (lf 8255332411) (lf 92919001325703)) (node (lf 10268893331) (lf 14564270217) (lf 105563317338136) (lf 10268893331)) (node (lf 1417379) (lf 14832803989) (lf 15369502784) (lf 1417379)) (node (lf 35737416622097) (lf 495453140528414758) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 918828891648401546) (lf 103916399599773) (lf 1139544861982818492) (lf 918828891648401546)) (node (lf 1269787) (lf 14832771277) (lf 123155772080156) (lf 1269787)) (node (lf 11879653543) (lf 14765670602) (lf 13825409102) (lf 11879653543)) (node (lf 132504104607913) (lf 1062978719843958954) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 11745222791) (lf 1581121) (lf 8658034801) (lf 11745222791)) (node (lf 12550627467) (lf 53331750412305) (lf 15704809578) (lf 12550627467)) (node (lf 129205167038635) (lf 14832738461) (lf 138553498501216) (lf 129205167038635)) (node (lf 12416622741) (lf 7584211047) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 1543626759) (lf 12416524441) (lf 68727597867123) (lf 1543626759)) (node (lf 14161191059) (lf 1630279) (lf 123154966773776) (lf 14161191059)) (node (lf 35736342732817) (lf 12470512450370236071954) (lf 12482953274) (lf 35736342732817)) (node (lf 4058562945784431820814) (lf 15101296856) (lf 983154) (lf 4058562945784431820814))) (node (node (lf 9597722763) (lf 102816283967642) (lf 68727329366109) (lf 9597722763)) (node (lf 10268893319) (lf 129206509478091) (lf 15369175064) (lf 10268893319)) (node (lf 1876137) (lf 423386749323493398) (lf 12885835840) (lf 1876137)) (node (lf 106114751783085) (lf 66528037642343) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 9731956875) (lf 139101174472885) (lf 1056831) (lf 9731956875)) (node (lf 1286299) (lf 1695823) (lf 131951865233436) (lf 1286299)) (node (lf 11879653513) (lf 14094516378) (lf 835670) (lf 11879653513)) (node (lf 8855234388183685070992) (lf 68727060930667) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7600842263877932630150) (lf 4722659250934311682080) (lf 8657969217) (lf 7600842263877932630150)) (node (lf 121508719730837) (lf 132505178595533) (lf 1335416) (lf 121508719730837)) (node (lf 129205167022219) (lf 139103322218701) (lf 16108003440) (lf 129205167022219)) (node (lf 16443154581) (lf 7449960527) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 10134610055) (lf 67624059232299) (lf 1135041811574325428) (lf 10134610055)) (node (lf 12013756563) (lf 1646665) (lf 131951059927056) (lf 12013756563)) (node (lf 53328528744465) (lf 14564368595) (lf 128655343566906) (lf 53328528744465)) (node (lf 97318524477583) (lf 63229100089443) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 10403045515) (lf 68723570860061) (lf 4722929499900524331068) (lf 10403045515)) (node (lf 119307280507029) (lf 13893197963) (lf 10201481240) (lf 119307280507029)) (node (lf 1026919682631073954) (lf 66526426882073) (lf 933955) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 1925227) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96216999387271) (lf 139100905971869) (lf 909407) (lf 96216999387271)) (node (lf 10537361547) (lf 114912858300559) (lf 11678277678) (lf 10537361547)) (node (lf 15637749897) (lf 68725987057693) (lf 983126) (lf 15637749897)) (node (lf 12148170899) (lf 139104127639757) (lf 12148170899) (lf 12148170899))) (node (node (lf 97316511015049) (lf 12953551032) (lf 3195205) (lf 97316511015049)) (node (lf 990895282651873428) (lf 123709085573265) (lf 113261375242286) (lf 990895282651873428)) (node (lf 8633913990596238000266) (lf 139103053652125) (lf 15704342630) (lf 8633913990596238000266)) (node (lf 1515671) (lf 7449731119) (lf 1515671) (lf 1515671))))) (node (node (node (node (lf 1138823) (lf 101167016493206) (lf 132506990739632) (lf 1138823)) (node (lf 936845489248256140) (lf 1679561) (lf 85771570872336) (lf 936845489248256140)) (node (lf 1261718) (lf 123709085524113) (lf 128654538260526) (lf 1261718)) (node (lf 11879686285) (lf 1843297) (lf 131957099724906) (lf 11879686285))) (node (node (lf 13356032135) (lf 103916399648939) (lf 8389615723) (lf 13356032135)) (node (lf 954862087250813074) (lf 15638077641) (lf 10939990040) (lf 954862087250813074)) (node (lf 1466531) (lf 16443449557) (lf 113262583201856) (lf 1466531)) (node (lf 96768768655502) (lf 1941733) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13624500363) (lf 139101174472891) (lf 139104597409980) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 14832738507) (lf 105563585773596) (lf 7969822186296669536392)) (node (lf 11745419399) (lf 14832787659) (lf 128656685744206) (lf 11745419399)) (node (lf 132504104607917) (lf 130307900137643) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11745222795) (lf 4362592315) (lf 8658067569) (lf 11745222795)) (node (lf 1269899) (lf 113813011087502) (lf 15033720928) (lf 1269899)) (node (lf 96218878664843) (lf 16980353237) (lf 131956428636256) (lf 96218878664843)) (node (lf 12148170901) (lf 9298226494919463764140) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1335435) (lf 12416622745) (lf 549502933931933746) (lf 1335435)) (node (lf 10134659219) (lf 1876173) (lf 105562780467216) (lf 10134659219)) (node (lf 18143888220177) (lf 8855378520966094717072) (lf 138550143057966) (lf 18143888220177)) (node (lf 1433647) (lf 4722803383716452892704) (lf 16107061360) (lf 1433647))) (node (node (lf 900812294115631238) (lf 103366643826858) (lf 8255266875) (lf 900812294115631238)) (node (lf 10268893331) (lf 15638012041) (lf 113259898847256) (lf 10268893331)) (node (lf 1482915) (lf 16443416725) (lf 12885737536) (lf 1482915)) (node (lf 62126769446959) (lf 495453140528185382) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 918828892453707914) (lf 139100906021037) (lf 1056891) (lf 918828892453707914)) (node (lf 10537361555) (lf 15906513101) (lf 15369207836) (lf 10537361555)) (node (lf 12416524455) (lf 120960373571738) (lf 138552290541646) (lf 12416524455)) (node (lf 132503030800529) (lf 129758144315562) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 13892706439) (lf 35738356260921) (lf 8658034785) (lf 13892706439)) (node (lf 103914386186389) (lf 62127843434513) (lf 16107462768) (lf 103914386186389)) (node (lf 102816082649227) (lf 16980353181) (lf 835685) (lf 102816082649227)) (node (lf 16443187381) (lf 7584211023) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 9597689991) (lf 106115288703129) (lf 139104664330421) (lf 9597689991)) (node (lf 10403111059) (lf 56630687948871) (lf 15369109520) (lf 10403111059)) (node (lf 53328528777233) (lf 14295916691) (lf 123157785346106) (lf 53328528777233)) (node (lf 4058562945234340462606) (lf 15101296848) (lf 16912449650) (lf 4058562945234340462606))) (node (node (lf 10403029131) (lf 1548349) (lf 4722929499901061333084) (lf 10403029131)) (node (lf 1237139) (lf 15772262603) (lf 10201382936) (lf 1237139)) (node (lf 1482925) (lf 1777753) (lf 12885884992) (lf 1482925)) (node (lf 132503030849709) (lf 108807456308923179341512744) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 1007727) (lf 96216999387275)) (node (lf 102814874558611) (lf 4058707078566841499718) (lf 10469916700) (lf 102814874558611)) (node (lf 15637815465) (lf 1810525) (lf 15704342614) (lf 15637815465)) (node (lf 8855301943827363070096) (lf 139104396091627) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1187857) (lf 4722659250934043246624) (lf 8657838145) (lf 1187857)) (node (lf 121508719730829) (lf 123709085573321) (lf 16912769148) (lf 121508719730829)) (node (lf 6862972516324592599178) (lf 123709890863261) (lf 1876082) (lf 6862972516324592599178)) (node (lf 12416606359) (lf 7449960495) (lf 12416606359) (lf 12416606359)))) (node (node (node (lf 11208351879) (lf 67624059232283) (lf 576527280542384216) (lf 11208351879)) (node (lf 14161240211) (lf 14027399367) (lf 9664610320) (lf 14161240211)) (node (lf 53330676293657) (lf 14832804051) (lf 131953878499386) (lf 53330676293657)) (node (lf 96218744414351) (lf 15302680738) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 11476787339) (lf 68723839311901) (lf 139104664527037) (lf 11476787339)) (node (lf 119307280507017) (lf 129206509461643) (lf 10201530392) (lf 119307280507017)) (node (lf 1368103) (lf 66526963769369) (lf 13825130574) (lf 1368103)) (node (lf 106114751783057) (lf 4501501009324950700106) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 113809185431687) (lf 139100905906333) (lf 909375) (lf 113809185431687)) (node (lf 12550643867) (lf 114363102478534) (lf 12483584058) (lf 12550643867)) (node (lf 8560118009301034123400) (lf 15101305045) (lf 16912449622) (lf 8560118009301034123400)) (node (lf 12550824083) (lf 139104127639725) (lf 12550824083) (lf 12550824083))) (node (node (lf 114908697059465) (lf 12953551024) (lf 3342675) (lf 114908697059465)) (node (lf 990895282651873420) (lf 132505178595473) (lf 11677646894) (lf 990895282651873420)) (node (lf 11879686315) (lf 9298167940976408625308) (lf 16107044966) (lf 11879686315)) (node (lf 12013854871) (lf 1974385) (lf 12013854871) (lf 12013854871))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 132506990543024) (lf 1204359)) (node (lf 936845489248256136) (lf 1745097) (lf 10939924496) (lf 936845489248256136)) (node (lf 1261710) (lf 132506252353681) (lf 131953073193006) (lf 1261710)) (node (lf 15906250925) (lf 4722803383716721393744) (lf 15704408170) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 103916399648923) (lf 8389615675) (lf 7305658333200028598407)) (node (lf 954862087519248530) (lf 14027399305) (lf 95667712540696) (lf 954862087519248530)) (node (lf 1859747) (lf 14564368533) (lf 12885606464) (lf 1859747)) (node (lf 96218677297294) (lf 2007269) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 7453250302387237781643) (lf 103916399665309) (lf 139104597278908) (lf 7453250302387237781643)) (node (lf 972878684850667656) (lf 15906480331) (lf 113260167282716) (lf 972878684850667656)) (node (lf 783718705347707014) (lf 14832722075) (lf 131955220676686) (lf 783718705347707014)) (node (lf 132503030833297) (lf 129758144512202) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 13892706443) (lf 4362592303) (lf 8658067553) (lf 13892706443)) (node (lf 1532059) (lf 1712209) (lf 1876131) (lf 1532059)) (node (lf 129204361732267) (lf 14832803997) (lf 15033319520) (lf 129204361732267)) (node (lf 16443154611) (lf 9298240007367613317292) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1335443) (lf 12953526441) (lf 549502383035138098) (lf 1335443)) (node (lf 10403094675) (lf 1876181) (lf 113259361976336) (lf 10403094675)) (node (lf 35736342732825) (lf 8855446076609772716176) (lf 105565599039546) (lf 35736342732825)) (node (lf 34637770743847) (lf 123709890961617) (lf 16107110512) (lf 34637770743847))) (node (node (lf 900812294652502150) (lf 103366643826842) (lf 2072701) (lf 900812294652502150)) (node (lf 10268893319) (lf 1663051) (lf 10201251864) (lf 10268893319)) (node (lf 1417385) (lf 52232641470535) (lf 128655746220096) (lf 1417385)) (node (lf 62125695688721) (lf 495452590436827174) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 1171471) (lf 139100906021021) (lf 1056879) (lf 1171471)) (node (lf 10537361547) (lf 14027432077) (lf 10469818396) (lf 10537361547)) (node (lf 15637749927) (lf 14765670554) (lf 15033172054) (lf 15637749927)) (node (lf 132504104607889) (lf 129207784521898) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 113811198697607) (lf 4722659250934311747632) (lf 8658034753) (lf 113811198697607)) (node (lf 121506572230805) (lf 62128917192721) (lf 933923) (lf 121506572230805)) (node (lf 129205167055019) (lf 139103322218709) (lf 1876070) (lf 129205167055019)) (node (lf 12685058197) (lf 7584210991) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 11208302727) (lf 106115288604825) (lf 138554908639412) (lf 11208302727)) (node (lf 12013723795) (lf 113812943986823) (lf 9664512016) (lf 12013723795)) (node (lf 53330676293661) (lf 14228807826) (lf 15369453626) (lf 53330676293661)) (node (lf 97318524510375) (lf 15101264080) (lf 16912449656) (lf 97318524510375))) (node (node (lf 11476770955) (lf 35738222026781) (lf 4722929499901061333052) (lf 11476770955)) (node (lf 1237127) (lf 13758980235) (lf 128653061865496) (lf 1237127)) (node (lf 1876141) (lf 66526963769431) (lf 138551351017536) (lf 1876141)) (node (lf 106114751783081) (lf 132506789159081) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113809185431691) (lf 139101174472877) (lf 1007711) (lf 113809185431691)) (node (lf 10537361555) (lf 4058707078566841499662) (lf 10469965852) (lf 10537361555)) (node (lf 12416524425) (lf 68725987057749) (lf 16107044950) (lf 12416524425)) (node (lf 1466419) (lf 132507057873101) (lf 1466419) (lf 1466419))) (node (node (lf 2951695242168969052168) (lf 106115557171377) (lf 3326211) (lf 2951695242168969052168)) (node (lf 846763051944411276) (lf 132505178595529) (lf 102266258800686) (lf 846763051944411276)) (node (lf 8633913991695816810658) (lf 139103322218653) (lf 1876088) (lf 8633913991695816810658)) (node (lf 12416508055) (lf 7449927759) (lf 12416508055) (lf 12416508055)))) (node (node (node (lf 13355835527) (lf 4501284810151336230938) (lf 576527280542253112) (lf 13355835527)) (node (lf 14161436819) (lf 14564270279) (lf 9664659472) (lf 14161436819)) (node (lf 53330676293649) (lf 16443416787) (lf 12483182650) (lf 53330676293649)) (node (lf 792729753094504590) (lf 860261) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 13624270987) (lf 106115557187765) (lf 139104664395965) (lf 13624270987)) (node (lf 828746454143238280) (lf 15772246155) (lf 10940022812) (lf 828746454143238280)) (node (lf 11745435815) (lf 123709622493337) (lf 123159127523406) (lf 11745435815)) (node (lf 132504104607919) (lf 4501501009324950700074) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11745239183) (lf 7084401006900703232156) (lf 778303) (lf 11745239183)) (node (lf 12550627475) (lf 936862535504150670) (lf 12886237248) (lf 12550627475)) (node (lf 1400875) (lf 15101305037) (lf 15369764960) (lf 1400875)) (node (lf 837768498751226002) (lf 139104396091597) (lf 837768498751226002) (lf 837768498751226002))) (node (node (lf 114910844559501) (lf 12953518256) (lf 3211625) (lf 114910844559501)) (node (lf 10403111055) (lf 132506252353741) (lf 123156980039726) (lf 10403111055)) (node (lf 12684992683) (lf 6510338135) (lf 933990) (lf 12684992683)) (node (lf 1466535) (lf 62129856946257) (lf 1466535) (lf 1466535))))) (node (node (node (node (lf 1335431) (lf 66524816023577) (lf 132506722107568) (lf 1335431)) (node (lf 936845489248239752) (lf 1876169) (lf 95667175669776) (lf 936845489248239752)) (node (lf 1228942) (lf 8855446076609906966728) (lf 11677876270) (lf 1228942)) (node (lf 12684992653) (lf 4722803383716721393696) (lf 15704457322) (lf 12684992653))) (node (node (lf 92918464454791) (lf 103916399583387) (lf 8255332459) (lf 92918464454791)) (node (lf 1237015) (lf 15638143177) (lf 102264782405656) (lf 1237015)) (node (lf 1384611) (lf 16443482325) (lf 123158187999296) (lf 1384611)) (node (lf 1450033) (lf 495453140528414790) (lf 1450033) (lf 1450033))) (node (node (lf 86321394720907) (lf 139100906021045) (lf 139104060407996) (lf 86321394720907)) (node (lf 972878684850651272) (lf 13758980237) (lf 10469687324) (lf 972878684850651272)) (node (lf 7046897705) (lf 14161633435) (lf 13825359950) (lf 7046897705)) (node (lf 106114751733905) (lf 129758144512170) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113811198697611) (lf 4228341807) (lf 8658067521) (lf 113811198697611)) (node (lf 12550627475) (lf 62128917192783) (lf 1335398) (lf 12550627475)) (node (lf 102815948431499) (lf 16980353229) (lf 15033368672) (lf 102815948431499)) (node (lf 12685090997) (lf 7584211051) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 89070240874630) (lf 12953526425) (lf 2007157) (lf 89070240874630)) (node (lf 12013707411) (lf 125358554317000) (lf 9664380944) (lf 12013707411)) (node (lf 53328528777241) (lf 1728595) (lf 113262180548666) (lf 53328528777241)) (node (lf 4058562945784431853582) (lf 123709823844560) (lf 138554572243056) (lf 4058562945784431853582))) (node (node (lf 5033287691) (lf 103366643761306) (lf 68727732084797) (lf 5033287691)) (node (lf 1253527) (lf 13893214411) (lf 123155503644696) (lf 1253527)) (node (lf 1482921) (lf 423386749323591750) (lf 131954281152576) (lf 1482921)) (node (lf 62126769446929) (lf 1908841) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 106115557138589) (lf 1056863) (lf 43433863553039)) (node (lf 12550643867) (lf 15906611405) (lf 128653330300956) (lf 12550643867)) (node (lf 12416589993) (lf 14765605018) (lf 1876054) (lf 12416589993)) (node (lf 7084346957107568115856) (lf 1941613) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 13892968591) (lf 4722659250934311747616) (lf 8657969249) (lf 13892968591)) (node (lf 103914386186381) (lf 123709085573325) (lf 1335410) (lf 103914386186381)) (node (lf 129204361715851) (lf 123709890928797) (lf 15705350250) (lf 129204361715851)) (node (lf 16443220149) (lf 7449960551) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13355786375) (lf 1531963) (lf 134705476960436) (lf 13355786375)) (node (lf 14161207443) (lf 13423403142) (lf 128652524994576) (lf 14161207443)) (node (lf 35736342700049) (lf 1744981) (lf 12483084346) (lf 35736342700049)) (node (lf 97318524510351) (lf 1859683) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 13624254603) (lf 68723839311931) (lf 4722929499901061201980) (lf 13624254603)) (node (lf 48932092846089) (lf 15772278987) (lf 131951596797976) (lf 48932092846089)) (node (lf 1876149) (lf 53332287348761) (lf 835651) (lf 1876149)) (node (lf 97318524493969) (lf 128108407095464) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 9731956871) (lf 139101174472861) (lf 1007679) (lf 9731956871)) (node (lf 102814874558603) (lf 4058707078566841466894) (lf 138548935098396) (lf 102814874558603)) (node (lf 15637881001) (lf 68725987057741) (lf 933974) (lf 15637881001)) (node (lf 12550840499) (lf 132507057873069) (lf 12550840499) (lf 12550840499))) (node (node (lf 97316511015053) (lf 106115490054320) (lf 3350935) (lf 97316511015053)) (node (lf 990878240020267148) (lf 132506252353743) (lf 105564793733166) (lf 990878240020267148)) (node (lf 8633859947400709554314) (lf 139103053717661) (lf 16913309820) (lf 8633859947400709554314)) (node (lf 1515687) (lf 7449927727) (lf 1515687) (lf 1515687)))) (node (node (node (lf 11208417415) (lf 4501284810151336165402) (lf 576527279736946744) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 138548129792016) (lf 7748434236364146507923)) (node (lf 1368227) (lf 14295916693) (lf 12483231802) (lf 1368227)) (node (lf 96768768688294) (lf 1876195) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476885643) (lf 106115557187757) (lf 139104127525053) (lf 11476885643)) (node (lf 972861642219094152) (lf 1053955576194228362) (lf 95667980976156) (lf 972861642219094152)) (node (lf 96218610196615) (lf 123709622395033) (lf 15369617486) (lf 96218610196615)) (node (lf 132503030849681) (lf 4501501009324950503466) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13892722831) (lf 9298010295745849426076) (lf 576527829895462974) (lf 13892722831)) (node (lf 1269907) (lf 114363102478478) (lf 13825761358) (lf 1269907)) (node (lf 58827831894059) (lf 16980386013) (lf 15033221216) (lf 58827831894059)) (node (lf 12416622771) (lf 139104396091565) (lf 12416622771) (lf 12416622771))) (node (node (lf 792713258540826760) (lf 680003) (lf 3219847) (lf 792713258540826760)) (node (lf 10335993998) (lf 123709085556881) (lf 15369355310) (lf 10335993998)) (node (lf 15906218155) (lf 6510338127) (lf 983142) (lf 15906218155)) (node (lf 1466519) (lf 132507057660081) (lf 1466519) (lf 1466519))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15022cbc3eb05a5 0xa3a2ccc3e907d6 0xa6c16f459b8542 0xfb4280459d85c6) (w 0xfdc282459f8af6 0x9ca2cfc59f07d2 0xec420d45a18352 0x16961f4845e8b47)) (q (w 0x166a2d3c2b70691 0x5b40d242c18582 0x16ae172838a8b53 0x4122d6c1ab04e5) (w 0x41a2d7c1070126 0x4641c545b1815a 0x99c27b45b385da 0xf9c1f7857a8b6b))) (q (q (w 0x16e60af818e8b6f 0x16ee132826309e9 0x11842dec3b1083d 0x17061e984008b7f) (w 0xb022e1c2f70801 0xd341c883930632 0xf4c1e245c5869e 0x14d412085208b8f)) (q (w 0x172e19f83948b93 0x172412b824d0a19 0x173617b83948b93 0x4122e7c0af0205) (w 0x138400745d180de 0x9c22eac0630ba7 0x72413e45d784c6 0x176e18083948bb3)))) (q (q (q (w 0x177606a80d9001d 0x178606d85df89b6 0x3a2f1c4f3001d 0x138c00745e589ba) (w 0x136e26d800e8bcf 0xa3a2f4c18104bd 0xdc41b685eb85e6 0x17aa2f6c391072a)) (q (w 0xbbc1c945eb86ba 0xcfc19e828f06e2 0xdb414745ef8bda 0x61413d436d86e2) (w 0x148a2f8c255088e 0xabc1a745f38572 0x19429e45f586ce 0x19400745f78bce))) (q (q (w 0x17dc1be84e10a76 0xdfc1c0854c8bef 0x13f22fbc5f70bf3 0x14922fdc53d00de) (w 0x13ea2fec52706fa 0x17ec1be853b00de 0x17fe177828e8bf7 0x3a300c5290a46)) (q (w 0x180e14784e589ca 0x181606f80e3001d 0x1102303c38109c2 0x1102304c3a3074a) (w 0x182e14784170596 0x183610780af0179 0x9ea0b1c1630341 0xa3a307c2550362))))) (q (q (q (q (w 0x1bc084461186ce 0x18561ad828e8c27 0x4e230bc0650209 0x15dc279850b0362) (w 0x186e30485c48c33 0x10da30ec06f0341 0x6d4285461f8842 0x138409c46198c32)) (q (w 0xe9422146218a9e 0x13cc09c46238746 0x25c1a644f38aee 0x189e03181048c4b) (w 0x374314c0a90205 0x18b6074822e8c57 0x422317c03f0455 0xdf4288463181ca))) (q (q (w 0x1942f246338a26 0x19403184f88c6b 0x18e60b6819e8c6f 0x38431dc0630211) (w 0x18d631a85228c7b 0x3a31fc0df0205 0xd7c1a6464181be 0x119c23085328c87)) (q (w 0x11a423885328c8b 0x119423085668c8f 0x11a423785668c93 0x149c23585328c97) (w 0x11cc23685668c9b 0x70c13d464d8c9a 0x3c4052464f84aa 0x194604581ed0652)))) (q (q (q (w 0x194e06380c50722 0x195604680eb0149 0x194c081832503da 0x83c13c80af0c1a) (w 0x195e15c83488ca7 0x196611b823509ad 0x196e26982350a39 0x197625f823b0a15)) (q (w 0x18d226cc4d9001d 0x29232fc60701be 0x3b6046832901da 0xca629d83f50aa1) (w 0x29226fc4df001d 0x47c0a241e383c6 0x100c15183b6828b 0xfa42c14661880a))) (q (q (w 0x11ac2c6466387de 0x8aa325c64b0ac6 0x101a332c23d03ae 0x1412333c2a1054e) (w 0x140a334c58307e6 0x19a633483ed07ce 0x19ae27d83350a11 0x19b61d182cb07c9)) (q (w 0x1594337c4110839 0x19ce0fc81068ce3 0x19ca33ac23b04dd 0xdf41c0853d00de) (w 0x19e60af821e8cef 0x34428984c90472 0x117422a80c901ca 0x15842b481050cf7)))))) (q (q (q (q (q (w 0x19de1be867709fa 0x2a425783390ce1 0xdf42b38205089e 0x19f619c841c8ce3) (w 0x17dc06f86710205 0x14f42b4867700d6 0x8b2338c38106fa 0x100c2b1467781ca)) (q (w 0x153233fc3cf07a2 0xb2c1f146818ce2 0x4c40ab84070806 0xd4416182be8d07) (w 0xec0824685869a 0xd6411d861e8d0f 0x1a2e18784088d13 0x10ca344c44f0d11))) (q (q (w 0x7e4081468d87a2 0x79c12f468f81be 0x19c434785d28d23 0x19c429d806500d6) (w 0xf8a338c68106fe 0x19c433946818746 0x77c0f3822c8ce3 0x1a3e07281048ce7)) (q (w 0x5da349c15f0325 0x1a56116823102fa 0x1bc34bc0e500ca 0xdfc270853b0a22) (w 0x4ec349469986fa 0x102c0ea82030d32 0x154405984110732 0x1ac2e985590aae)))) (q (q (q (w 0x156c29d85fb00ca 0x11541bf837d0aa6 0x134338845d08b2 0x80c09d83ac8d27) (w 0x102c20481d5065a 0x2cc196c45908aa 0x14f4032806b0bce 0x17e42a684110732)) (q (w 0x15842b385650abe 0xeb633886930ad2 0xaa349c1db0d2d 0x6408146978552) (w 0x1a7606f85d28d37 0x187a34fc2ad0775 0x2cc08146a18472 0xa5a352c0df0d47))) (q (q (w 0x1a9e17182df0536 0x1aae00186a98572 0x1ab605a80b3001d 0x412357c0d10209) (w 0x115433c46b1875a 0xf4421c46b388ba 0x113c0de85550d6b 0x5f40bc46b788aa)) (q (w 0x13ec35b81a104ee 0x13841ac85530d66 0x8e407280e30192 0x1ace35784c70ab6) (w 0x18ca35bc411086d 0x153435880e50d66 0x10e2358c3ad0ce2 0x8f409c814d0cfe))))) (q (q (q (q (w 0x9dc0be86ab02f2 0x115422781a30342 0x14f42b0855d09c6 0x1ad42b1467f8bf2) (w 0x1154227867f037a 0x8cc13c467f8ac2 0x37c31281088d67 0x6940c081788c4b)) (q (w 0x41c00f827904fa 0x18942f3810501ca 0x14f4355867f06a6 0x1acc1be84e30bf2) (w 0x1ac41be85690ce2 0x115410f467f875a 0x19ec08446b388ba 0x37c2f3467b816a))) (q (q (w 0x1ab433d81090d6b 0xdf429e84e30d56 0x158433f84fd0bf2 0xeb4358837d0ad2) (w 0x19fe0bd81788cf7 0xcb4355c6ab0d59 0x15942af84110732 0x15842a6853d0ace)) (q (w 0xeb433884e30ad2 0x1044344432d8bf2 0x19c61be85570ab2 0x19fe0d2867f0345) (w 0x156c0688671098d 0xcb433d85fd06fa 0x692196c3ad020a 0xeb633f811f0242)))) (q (q (q (w 0x9da33dc3990781 0x1a260e4867f84be 0x5ca358c0e50699 0xec06d85dd00da) (w 0x1ae617a828e8bbb 0x10da35dc3530865 0x25c18a46bd8472 0xc6c360c1030d7f)) (q (w 0x40a361c351069e 0x39436146c5812e 0xcb429d8511056e 0x19b2361c37d06fe) (w 0xb7c0d185fd037a 0x131c03781430ce2 0x37c06881730ba6 0x1b0c10b855b007e))) (q (q (w 0x4841cd83c502fe 0xdfc29d82b70a9e 0x5ca338c32d06fa 0xc5400480b30c26) (w 0x19c41a8834f0636 0x85c1cd83c502fe 0x153c29d86c3056e 0x4841be837f065a)) (q (w 0xadc1cd83cc8ce3 0xcb42a784e10a76 0x19c6338837d06fe 0x1b0e092839f0735) (w 0x10ca363c06b020d 0x1041e646c986b2 0xf3c21a46cb807e 0x19b41ff81a28d9b))))))) (q (q (q (q (q (q (w 0xf14011817f02e6 0x1ac17182df079a 0x1b0c2fc853d056e 0x1b3e33884e3065a) (w 0x179a368c2b705c5 0x39406f80e30d9e 0xa8c18446cf8ce2 0xf32369c403080a)) (q (w 0xd4236ac03b007a 0xadc2fb86c58d8a 0xcb42fc853d00d6 0x42236bc6cf0ce2) (w 0xd3c18d86d70d7e 0x14f235fc6cf06a2 0x19c435f82b70bf2 0xdf429d432d865a))) (q (q (w 0x17e415b86718a7a 0x1b3e1e983c68d7f 0x110236bc0230345 0x10fc1e246d987a6) (w 0x1a1e01f86868db7 0x19c2308c3630c21 0xdf42f346718bf2 0x19c236ec0210ba6)) (q (w 0x38c06f86dd05c6 0x1afc36fc105020e 0x1b1606f86c48dc3 0x1afc338806b0bee) (w 0xc8c20b45f78dc2 0x1b860f284448d7f 0x1102371c0e70699 0x682372c44703de)))) (q (q (q (w 0x682373c17f030a 0x111c374c17d0302 0x5240d046eb8dce 0x1bbe01f81a48ddb) (w 0x57c1df46f1875a 0x19e633c84fc8de7 0xab422c84550cf5 0x13f40af855f0dbe)) (q (w 0x18cc2fb85610de2 0x8c2b2810901ca 0x138c312800f0dba 0x1b7636f86710572) (w 0x684379c6f309f9 0x5e41f083ff0deb 0x111422083cf0312 0xab4196845908aa))) (q (q (w 0x138c36f82b9055e 0xb842fb85610aba 0x1bde31986710dba 0x9da37cc31d0629) (w 0x5e437a46fb841a 0x11541e783df07fe 0xae4156832d08b2 0x158427186710dbe)) (q (w 0x9237ac6330bee 0x100c0a681590d56 0x9609c825d0392 0x9409681810cc1) (w 0x3442ae86f5088e 0x1bdc20986f9069a 0x3c36e82e10d1e 0x1b7c15c84e30c4a))))) (q (q (q (q (w 0x961be832d0ce2 0x117422a86eb0cf1 0x8cc2fb8561065a 0x9c0e3807e82b3) (w 0x564025813904ba 0x1894007855d055e 0x1b7c33882b909c6 0x1b9c37941598c66)) (q (w 0x56422383cf07c2 0xa142098025061a 0x1574156845908aa 0x34406486330ac2) (w 0x1a3c37b86f9069a 0x19c415786dd05c2 0x18941be832d0bee 0x4cc20b40258dbe))) (q (q (w 0x19c436f82af07c2 0x105a0acc5f70aba 0xbd40ac844703de 0x1a3c37b8025051e) (w 0xabc19686dd05c2 0xdf42ae86710dbe 0x941a28104804b 0xbd417040258dbe)) (q (w 0x18961ff83e082b3 0x9433884e10d55 0x8cc1e784468cf3 0x116422a821f077e) (w 0x189437243bf88ba 0x8c09f82e10272 0x13ec37886eb0342 0x153c2a9815d02be)))) (q (q (q (w 0xd1400783bf09c2 0x19e408480c901be 0x154c270868f0c66 0xab415782b9004a) (w 0x17dc19686710dbe 0xefe345834c804b 0x138403586c5001d 0x19e6012867100ca)) (q (w 0xf0622c84550781 0x57c34c80950205 0x154c2a685f90bf6 0x1ac00780df0bee) (w 0x94338806509c2 0x154c1cc855689c3 0x13841e085510bee 0x17dc2a98679055a))) (q (q (w 0x17e6119827089c3 0x111a33cc0e50205 0xab41e0468b864e 0xe6406f830f06a2) (w 0x1a4c319815f0aca 0x194035800f0316 0xdf42b084e30ce2 0xe0401285fb0bee)) (q (w 0x115420643c189c2 0xdf42b085650732 0xf061e084e10bee 0x82433083df0271) (w 0x80c2b185fd041a 0x4ec0d381ad0352 0x117422c8193031e 0x12442ae804d065a)))))) (q (q (q (q (q (w 0x18cc0af86ad00be 0x1ac007818b0d26 0x1584271867100ca 0x942fd85f706fa) (w 0xf040ea84e10702 0x96270837d0abe 0xe441ca835b0bd5 0x64e17b838e831f)) (q (w 0x6b6035806f09b1 0x6b427c806909bd 0x41c081803901be 0xf0603585b0865b) (w 0x136a270c3af083d 0x48434a44e381be 0xaa404345618462 0x16c612184448553))) (q (q (w 0xd3c04d80e30bc9 0xbcc30045eb8692 0xd7414745f78a46 0x18061ae83488bf7) (w 0xa3a319c2390985 0x1bc16f46718642 0x148c03586348d1f 0x1a4e06f81088c6b)) (q (w 0xeda34ac4110d79 0x1a66200840502a6 0x1012355c18104b9 0xd1408146bd85ee) (w 0x9408382d90726 0x1b761c085248d8b 0x18d2362c6c50a46 0xb6c17185f70626)))) (q (q (q (w 0x1b1c2f546df8a46 0x1b1429283810a46 0xd6c2fb82da8dcf 0x14942fe83810a46) (w 0x17ea379c6c50dce 0x197c08146f586b6 0x1b7429182df003a 0x185232fc6f30d8a)) (q (w 0x197c14d86e70592 0x197e2fe86f30a52 0x69230bc0e30c2d 0xadc16d46c582de) (w 0x137415c86ac8dbb 0x14941c085230cbe 0x115422784388d5b 0xd2401086de8dcf))) (q (q (w 0x14941c086ad0bd6 0xe522f5c65f0bfa 0x18d416e86df853a 0xd74147865f012e) (w 0x17ac1ad85f70a52 0x14941c085230bfa 0x8416e46358d5a 0xd4216ec60501fa)) (q (w 0xd6c2fb82dd0c6a 0x17f432f84dd0bd6 0x1ab429283810a46 0xbce17985fe85bb) (w 0xb6a26ec06f05c5 0x128c00745eb85ee 0x9f40f3827a8947 0x10f40f784188bef))))) (q (q (q (q (w 0x49e093800e8833 0x41221ec301051d 0xb241c845fd80a2 0xa241a085ff872a) (w 0x24c08346058506 0x153c1c0853e8c6b 0x137c1c085d28cbf 0x9f40c082788d5b)) (q (w 0xe4c15083908de7 0x1bf619184408def 0x1bfe2a183810aa5 0x1c0624783810919) (w 0x181a381c0b509bd 0x13ea382c703016a 0x1c12383c4f90702 0x41407181070d4a))) (q (q (w 0x1c26176838a8e0b 0x1c2e1b382b3069d 0x1112386c2350bad 0xbfc1c9470f86be) (w 0xd2402082be8e23 0x119c33a4713869a 0x1c56236826e8ceb 0x117a1f1c2cf07c5)) (q (w 0xcf4147471788e2 0xbf421e4719867e 0x10040c283e2887b 0x7bc11543e3880e) (w 0xcec20f471b83ca 0x4c016471d8762 0x692016c0870106 0xe416f46ed8dda)))) (q (q (q (w 0xfe422f471f8082 0x1c8e103841e8e43 0xb82392c3d90789 0xaf41e6472780be) (w 0x3fe02880fe8e53 0xe1a395c0a70661 0xba41c5472d8676 0x1cc61a983868e5f)) (q (w 0x9e2399c1490289 0xa4c198473584ae 0x1ce61ac83868e6f 0x141239dc42508bd) (w 0xec41d3473d8b46 0x1cf639e8500874f 0x41239fc29305a5 0x7416d4741807a))) (q (q (w 0x81413e474385be 0x1d1e17b87428e8b 0x121a3a4c3330721 0x1d0c14b474b80be) (w 0xa4c197474d85b6 0x1d4607284f48e9f 0x9ba300c2b30c01 0x11a420d4753821a)) (q (w 0x4743a547558762 0x1d5e07483508e97 0xe223acc0e50b75 0xc841ca475b86a6) (w 0xd6c2d3475d8726 0x1d86231845e8ebf 0x78a3b1c2070e29 0x48c0ee408f811e)))))))) (q (q (q (q (q (q (q (w 0x78e1d2841683bb 0x5d20b9c12102e5 0x4840bc41758242 0x5de090817682f3) (w 0xf8220ac3a50829 0xe8c1f243e18746 0xede1d083b687cb 0x1afa0d6c0650359)) (q (w 0x4941cd4417874a 0x106619384188737 0xc421cec39d0765 0xe8c312427f84fe) (w 0xece03186c48623 0x19022d9c46f0b65 0x11bc384462589e2 0x168e23685a28c83))) (q (q (w 0xe422eec1210bb9 0xdf419846bf86de 0x1b16239838686fb 0x1c72384c46f0709) (w 0x1824305471d88d6 0x623a80008c17 0xa0623f84790501 0x3a000c4770001)) (q (w 0x4ac007411f823e 0x496092800e8257 0x3a090c121001d 0x4a400741238246) (w 0x11d6273800e8253 0x3a23bc4ef001d 0x12f4007447989d6 0x12f6278800e88ff)))) (q (q (q (w 0x3a273c4e9001d 0x1c09c400f890a 0x2e0058138800f 0x1062006c00d0271) (w 0xb2c1884139874a 0x106615983c48623 0x101a242c3ef08bd 0x1a040c2812d076e)) (q (w 0x2c003812289d3 0x13be01f817689d7 0x13c6004809b0ac1 0xd3a3b2c2370bad) (w 0x1d3215ac0e5056a 0x19a422f4767855e 0x1dae1f8845e8ed3 0x100420381850d01))) (q (q (w 0x1dbe103826e8edb 0x1dc6222818907c1 0x334082803101ed 0x1dd6129827a8ee7) (w 0x3ec04581ed0145 0x1c423bbc10301ee 0x1c26c471186e6 0x13d23bcc00b001a)) (q (w 0x9bc25f823701b6 0x34425f46758cea 0x81c33a877b821a 0x1df6187834c8ceb) (w 0x18523bfc2f70725 0x2cc26c461589fe 0xc742224781816a 0x1e160bf83e48f07))))) (q (q (q (q (w 0x117a3c3c3c5079a 0x104439e478987d6 0x1e2e00d811e8e7b 0xe423c6c2070b79) (w 0x1d54280478f8c2a 0x41a3c8c5050822 0x2d4185879380ae 0x37c1f084d90ebe)) (q (w 0x1e4428584410be2 0xc8c19985070726 0x1d6427b83490082 0xa3c3c78319069a) (w 0x1d523afc61509fe 0x1d7c28447918822 0x1e56187832e8ebf 0xb9417b873f09f1))) (q (q (w 0xab4280845b0726 0xe4418c84fb0692 0x185427f828f0ebe 0x1d7e213845e8e7f) (w 0xd1c38f874309b1 0x1e5e214845e868f 0x142c387824309ea 0x1cf628283eb0e7a)) (q (w 0x1c3c119877b04dd 0x19d610386750a16 0x13e433a873d09ed 0x2d426c4675869a) (w 0xe4c16c80df020e 0xd241a680410cea 0xa4c28042d98666 0x140233ac2e505a6)))) (q (q (q (w 0x13e41c9867507ea 0x1dfc33ac349055a 0xc8c27d84a505b2 0x1cfc3c78319067a) (w 0x142430a84ff051e 0xf4421a42d98a0e 0x1cfe05a81068e7b 0x195c06f84d9035a)) (q (w 0xe4418c8707069a 0x185427f828f05b2 0x9e40c081d085b3 0x8fc13d461584fa) (w 0x1e24282477b8386 0x1dc63b884408f13 0x140a3c3c2b70f0d 0x7bc223476b8ed6))) (q (q (w 0x1e660f781e28f1f 0x3da3cdc20f04f1 0x7423cec1030172 0x9e413e818102a2) (w 0x111a3cfc653041e 0x1de23ccc4410f32 0x454362477989fe 0x51e0a3839c8f43)) (q (w 0xdde1bb8379051d 0x1e641bcc3210df9 0x1bf60e6827a873b 0x1e8e10a82130ef1) (w 0x1e9614f829b0801 0xa8e20282a30805 0xb4c01780110001 0xfd422f400185ae)))))) (q (q (q (q (q (w 0x9fc000847a8023 0x619783310112 0xbe220831d0f31 0x11f420d81470839) (w 0x4428040898502 0x9440e387788023 0x17c413c827d028f 0x45408984f7090e)) (q (w 0xa061ea841884ff 0x9fc27b87a30949 0x1a3213fc115021e 0xd4c35842d38822) (w 0x106615e834e87ab 0x7940f1447b81d2 0x91c1a2822c83cb 0xa143bc879903ae))) (q (q (w 0x10140e581c5078a 0x141424383d30d32 0x13fc17282e705d2 0xc3c3a7447d8d86) (w 0x1404335838507aa 0x109c281847d09f6 0x1084285842909ea 0xe2a008c0110a0e)) (q (w 0x92c0bb43d585ce 0x894222447d8462 0xa8415385c08d1b 0xd3c04d83148e9f) (w 0xd7415986010f47 0xb4433a46018512 0x19d600884fd09f6 0xd4c1b086a1097d)))) (q (q (q (w 0x4427e85090822 0x13f427f85c48d43 0x19d418a809b0022 0xb6414286a10ceb) (w 0x141c00884fd0c02 0x10f41c946a18a16 0x1a86350876a8f4f 0x13d23d4c2a70ed9)) (q (w 0xa9c1ca46a18d42 0x13f430082d88f57 0x19d23d6c76b0022 0x75c3bc4675850a) (w 0x70c0e48345045a 0xf3c27b83c50546 0x187c21982330cba 0x19d41a983610d86))) (q (q (w 0x141c208801109fa 0x1a8428587ad0a12 0x274278465d8ed6 0x1e2233ac31509e3) (w 0x1084283465d8cba 0x31a32ec50b0cba 0x194613c80c50ca2 0xb6416582890f31)) (q (w 0x176a350c6f70726 0xd7c350476b8e9e 0x4600884fd0cba 0x26c32ec2bf069d) (w 0x1a8638983150012 0xa3a3c4c205083d 0x9f21b2c36906ca 0xb3c3c24369839a))))) (q (q (q (q (w 0xe223c2c3c5079a 0x10c41dd47ad85ce 0xd3c18782ad0812 0xd6425f80d1069a) (w 0x102602681048777 0x13da218c0570e7d 0x9fe13f81150be2 0x166a3d7c43f045d)) (q (w 0xd222cdc3210592 0xacc39247a38f46 0xf6c12584468e4b 0x1ece1af83908f63) (w 0x96c22347b58a16 0xa2416c47b787b6 0xb9420347b9850a 0x1ef6164828e8f77))) (q (q (w 0x12fc3dfc0db0209 0xf7c22147c1822a 0x1f1611f82768f87 0x1e8a3e3c05f0209) (w 0x1e1e3c387850512 0x1f262d383190f45 0x12fc24380d10f8d 0x1d323e3c10f0232)) (q (w 0x169a3e5c2db053a 0xabc3d147cd8632 0x1f460bf81728f9f 0x169a3e9c3db0885) (w 0x1f3a3eac327063a 0x44c1c447d78512 0x109c24247d985da 0xadc3c347db8a06)))) (q (q (q (w 0x1d2e3a587c08f0f 0xa5c01080170185 0x861b2834e802f 0x1e623e0c0a90359) (w 0xb7a3eec28f07b2 0xc843e647df8076 0xd3c04d83468f9b 0x187a1a3c2b70b4e)) (q (w 0x9443bc461f8822 0x9e40e081468fc3 0x9543f0414784fa 0x1f843e987788fc3) (w 0x1f8e0a382150426 0x8aa3f2c2b70789 0xff421947e78486 0x11121fec411070a))) (q (q (w 0x44c25f836b04ae 0xcb2219c7e3090e 0xb6c1488331014e 0xe1417284f9056e) (w 0x13f433584fb0022 0x117c1f78500865b 0x78a196c32d0a06 0x10cc1b1814703d6)) (q (w 0x129427b8347090e 0x1f1c3a582e505da 0x13e42828387070a 0x142c27e866b0022) (w 0x140c21484f50842 0x51e283832d084e 0x51c1e9839b0789 0x109c2858503056e))))))) (q (q (q (q (q (q (w 0x13fc283832d0842 0x19c20a3c01109f2 0xb1420042c38586 0xbc617886b8865b) (w 0xe6e14182b10e99 0xf4c3a78379051d 0x10ce16284e886f3 0x1a62196c32d0ed9)) (q (w 0x1e401544338866 0xd4c2d5834689d3 0x4427c84fd028e 0x106e208841a868f) (w 0x10841cc83ef0775 0x3441a782b70a06 0x51c1a98359097e 0x140400884f909fa))) (q (q (w 0x1e621ddc50b0a0e 0x1f6a281c28907ba 0xd1e2838501068e 0xd1c2d5c66b09f9) (w 0x19c614483e0868f 0x34435787c10205 0x40235cc7c7094a 0x1ae425f474b8196)) (q (w 0x13f400884f904fe 0xeec1a3814706a6 0x9fe1b08392828f 0xa7416d82b70ed1) (w 0x1ee4179835d05b2 0x13fc00884f9028e 0xbcc1c9850b0842 0x4427c81470f72)))) (q (q (q (w 0x1b743b6434789fe 0xbcc16c82a7053a 0x1f3a1ddc4ff0f72 0x1ee41a383bb06ba) (w 0xe5400884f9028e 0x13e40a387b905e6 0xd1e28384ff0022 0xe4a1ddc36d0fb9)) (q (w 0xbcc1a386b986be 0x13e40a384ff0f72 0x1f8413c40118022 0xd1e18c8712828f) (w 0x1da61ee83d3051e 0x1f06008846b0a11 0xc523e3c4610a11 0x1da41ce47cf813a))) (q (q (w 0x142a3b4c35f09fe 0x1f0427e87c70d72 0x11a428247db8022 0x1f6c15085090ed2) (w 0x1f0427e87c70a16 0xd7c3bf47698022 0x13f428585050f83 0x1424235846108d2)) (q (w 0x1ed23b4c0110ed2 0x11ac27e876908c2 0x64a008c0110a12 0x614221476986be) (w 0x1f1e07181048f6b 0x44c25f47db80a2 0xd6421b47dd8c82 0x1fa605781068fc7))))) (q (q (q (q (w 0x19ba1cbc3970751 0x8343bc47eb88a2 0x187a3f6c1e704a6 0xb1c02447ef88a2) (w 0x43c3f484a4858f 0x1de412784bf00be 0xbb427c8487038e 0x11441c3838505ce)) (q (w 0x4413c827d0302 0x28c18f834a8fe3 0x6426c8773007a 0x34408186a3015e) (w 0xd6425f824f0d5e 0x1e430a40a386a6 0x1fce062810702a2 0x9e4051866b0fe1))) (q (q (w 0x19ae27e850b0a0a 0x7043f8c2090ef1 0x53c1c282ed090e 0x1fd6008845104f6) (w 0x17c3bc81870105 0x121c25284f9042a 0x44c08782e505ce 0x1fb425f8387070a)) (q (w 0x11443fa827503ce 0x1dc0e847f58022 0x34435780fb0306 0x28c25f827b029e) (w 0x14143fa835306b2 0xcec10784a48147 0x142c33580a30a12 0x1cc41a640a389fa)))) (q (q (q (w 0x60e398834e81f7 0x8c2335c16b045d 0xcec32047f582da 0x1fe60b882308fef) (w 0xa3a3fdc1ab04e1 0x8c23fec37306de 0x200611787ff83c2 0x222401c0db045d)) (q (w 0x1f8a044c35706aa 0x6fc0d043558cb2 0x20160b6822e86af 0x682403c1a90ec9) (w 0x2a4084480987fe 0xadc3e4480b81be 0x17ee19085fa8f93 0x20361a7809b0691))) (q (q (w 0x203e19083190699 0x2046127821304f1 0x9e23bac1c10ee9 0x6142234813849e) (w 0x26411548158302 0x6042024817845e 0x3e40c380489033 0xc740f1404981ee)) (q (w 0x20760af83bc9037 0x64240fc6110699 0xbd416d48218276 0x25400c812285b7) (w 0x4b40d986609047 0x209e0f08260904b 0x25409148298302 0xd3c18d87bc9057)))))) (q (q (q (q (q (w 0x69214dc29b06a2 0x1c323dec121023e 0x20b60d4870d8222 0x1cfa35ac0e30d69) (w 0x1f441e2482f80d6 0xa6c16f47d1879a 0xadc1e6429b85c6 0x20ce0e187c49063)) (q (w 0x42241ac18907c9 0xd3a41bc0df012e 0x174a41cc0d106d6 0x8b241dc0b50166) (w 0xc6c1a7447d88fa 0xae441ec757062a 0x210618d8314907f 0xb820acc29502b1))) (q (q (w 0xa5617a876d053e 0xa141b18783103d 0xa5e17a8296853f 0x80a3c1c1a904e1) (w 0x7840ee48219042 0x211606681049087 0xf32205c3990815 0x1cea423c3c7058a)) (q (w 0xa4c16b473b88c6 0x212e173848c9093 0x40a426c46f07a9 0xf5c1e3484f819e) (w 0x214e072822e90a3 0x211c1e38835045d 0x126c0dd8530906b 0x2c003847690ab)))) (q (q (q (w 0x6c400348578ae6 0x1c26d4859836a 0x41a42dc5150016 0x217e056885d80d2) (w 0x67a430c0df0c51 0x2c0038121023e 0x67c01c878a90c7 0x3442d478b8342)) (q (w 0x219640b878a90b7 0x8ba431c00d10c5 0xc9c0f1486590ca 0x21a622388678886) (w 0x1792435c0e70461 0x14a4003800b001a 0x21b6073878a8a53 0x1fba437c0690bc9))) (q (q (w 0x1a409547ef86b2 0x8e43f7487180c6 0x21be031886e8fdf 0x143413384f70de2) (w 0x2bc1dc810301ca 0x13da1dcc20f10c2 0x14342f282670286 0x202c08480e501c6)) (q (w 0xcd4292480b815e 0x514430886e90e7 0x52c107880b0036 0x3842f243b98772) (w 0x16d4286480b81ba 0x99c33c850c8b6b 0x149243ac20f09ee 0x14a243bc52b0526))))) (q (q (q (q (w 0x5940a788798416 0x21ee10781a50346 0x14bc1e383b1072d 0x82c29481b3030a) (w 0x4ec1dc852d08b6 0x654107852b0296 0x656107853310ea 0x82e107816510f1)) (q (w 0x52c10581950341 0x83c1dc852d10f6 0x37c437419590ea 0x83c43a8103032a) (w 0x79c1154195815e 0x53c0a5819e8417 0xf6c43387b08297 0x1a2c0f143978496))) (q (q (w 0x1a2e1ef88248773 0x8ba3d8c0690211 0x82a374c1610dd2 0xee420a41df83be) (w 0xba417685448417 0x37c07284da8773 0x38c26d441581c6 0x98c42f841490cf)) (q (w 0x198220ac5cf032a 0x1d6243ac13507ae 0x6562e78195082a 0x1144320884b0715) (w 0x43c252441588ba 0x16ec2da4759897e 0x212e21e84068b6b 0x1cbe22e84510e5d)))) (q (q (q (w 0x140427e871d0a09 0x146a43cc509094a 0x1bbc084487b8e3a 0xcec2d9487d80c6) (w 0x21fe1e984028b67 0x412440c3590c3d 0x18c00746f18de2 0x40a441c06900ba)) (q (w 0x9943bc488581c2 0xd6439648878a52 0x127c208849a8e5b 0x222e228841c9113) (w 0x8ba3f5c33b0fd5 0x223607081050076 0x223408288230459 0x223e11e82789047))) (q (q (w 0x8aa448c2cf07c1 0x48c1184893848e 0x40c04b8684912b 0x22660b683cc912f) (w 0x41c44dc01f0b51 0x225e0048896913b 0x224622188910889 0xd4c3a4489f83d6)) (q (w 0x1174228872c8e93 0xbfc181828e8e5b 0x6400f81a285ff 0x22863088446803f) (w 0xd3a0b2c16510a1 0xc22428c2bd01b2 0x93440148a38512 0xf4c3c786d89007))))))))) (q (q (q (q (q (q (q (q (w 0x2296239845e8f1f 0x110a453c43d071d 0x36c1a648a987a6 0x22b615b82de9157) (w 0x19242b4846b0b29 0x22be0ca80c08c93 0x1294284833909f5 0x15fc42485489163)) (q (w 0xe54026806f05ca 0xcdc19c8567020e 0xb9416b48b38666 0x12bc25583950526) (w 0xcd4026806f0966 0xccc45984bb020e 0x1a72459c2671162 0x41c081806900c6))) (q (q (w 0xecc03186f08d3b 0x1a74100883b0767 0x8041d984bc8d3b 0xce445980b3016a) (w 0x22c434e845d08b6 0x128a45ac21704ce 0x2cc05a82010766 0x85c34e88b51166)) (q (w 0x99c458845d08b6 0x128c19c84bc8767 0xcd419c84ae8d3b 0x12ec19b85669167) (w 0xcec25644bb9166 0x83413e48b38a9a 0xeae14983aa916b 0x22de14282890615)))) (q (q (q (w 0x47a45cc4dd0a45 0x156245dc0df01c6 0x69225dc4bb1166 0x1592459c043007a) (w 0x9da19bc4b9066e 0x67a45ec1b104aa 0x5443bc48bf8076 0x9e413e818103da)) (q (w 0x16d405788af018a 0x14ca460c1950666 0x231629388c390e6 0x23407582850149) (w 0x31408181ed0056 0x6ec42f80af115e 0x231413c827d036a 0x98c10b83331182))) (q (q (w 0x2961d9819504ce 0x6d40dd82a50055 0x21ba062c27d0ca2 0x41c4578103011a) (w 0x3141c848af815e 0x65442f88af072a 0xa3c1528394818b 0x13fc3dc85ff0ca6)) (q (w 0xccc05280c50b6a 0x99c1318451042e 0x22fc0d140a58766 0xa0c38c85da818b) (w 0x54c0a681a28767 0xa561418294829b 0x76c084819b0461 0xa4c1be419b8166))))) (q (q (q (q (w 0x8bc0b5882a8bb7 0xd4c1a645ff845a 0x22fe1b085c4915f 0x230621e82ff03a1) (w 0x9c22dcc3f30b71 0xc42462c235022a 0xdc1634311830a 0xb1e2338764806f)) (q (w 0x187a275c00d09d5 0x2b43c9461f88c2 0x1a2e09a868a8f27 0x2132051c0250145) (w 0x11bc3d6484d86fe 0xe5e099839688df 0x19ba3d6c42b1039 0xa3414f466f88c2))) (q (q (w 0x20760968874853f 0x117a43ac0df112d 0xa0c3b3489788c2 0x1dbe235876e8ecf) (w 0x16b23b0c3e70ec1 0x11641fe48c784ca 0xdfe1bf846e87fb 0x201a237c3f30f59)) (q (w 0x4d441247ad88ce 0x20962108896900f 0x1dba3b2c4730ec9 0x108c3b0476f8236) (w 0x225e23888c68ec3 0x216a1fec44d07f9 0xfa41d3444d8a2a 0x6244318778874f)))) (q (q (q (w 0x216e20384050742 0x9f413d85f7041a 0x1422463c2e504ce 0x107e2288205083e) (w 0x127e2a582e9093d 0x232624182e90989 0x10c465c17f02f1 0x1bc34781a10786)) (q (w 0x67c06288ca919b 0x218c10482769197 0x8341048862919f 0x5e401a808291a3) (w 0xd602e81a102fe 0x85c2da813d076d 0x5e611c861e8107 0xba429387ab0105))) (q (q (w 0x232c29180350916 0xb942038405119a 0x231c13182170b6a 0x114420d8530806b) (w 0x10141e98535014a 0x231c131803505ca 0x98c4638533075e 0x1cac08440358f76)) (q (w 0x14ac052845d0526 0x50c2f2803f0a4a 0x1a9443781a10346 0x20e13182170b6a) (w 0xa5e347829709b9 0x10c14b80830a45 0x68c0d081430bca 0x85c2da86a510de)))))) (q (q (q (q (q (w 0x1174198408384c6 0x1eae10687f08837 0x9f40ca87590715 0xd4052845d08a2) (w 0xd627e82670106 0x1d6613e87ed04f5 0x1eee1d083a30805 0xeda3f6c5f70105)) (q (w 0x6243f8c4030546 0x1eec3f68863118f 0x152c14985808fdb 0x20c3f6827a9197) (w 0xb623f6c083116a 0x83442d86050602 0x9f413d85f7032a 0x1fb4041826708a2))) (q (q (w 0x216e097814485b3 0x1fb43ac82d90069 0x198201ac08304ce 0x210c1014083827a) (w 0x1f8a16cc0050032 0x1492330c45708a2 0x32c35147599092 0x88622b82208fdb)) (q (w 0x48a395c45d0e55 0x68c0d08143007e 0x22ea421c09910de 0x212610b85b50286) (w 0x21243c4c7890405 0x294228852b0762 0xd429788430a66 0x210e13182170b6a)))) (q (q (q (w 0x1e2a424c10f0985 0x2d405985e5007e 0x98c10b85b51086 0xa4414988b89087) (w 0x684021852b0836 0x2cc292886f0bca 0x16d405280a7016a 0x42445cc263042e)) (q (w 0xec41d548bb9086 0x116c3ac852a8757 0x184c29182eb08ba 0x122c13182170b6a) (w 0x22e445d804d00ba 0x85c29785b51086 0x4823acc03504c6 0x1a427248438166))) (q (q (w 0xa4c26f48b991a2 0x29c059883b0662 0x29422885bc9177 0x1d62469c205119b) (w 0x1cbc24e48d584fa 0x5f406f88b88e5f 0x23540fc827b0206 0x1d640d1819f018a)) (q (w 0x1cde22e87369173 0x47a422c0631089 0x18fc08181070072 0x22e446a81f50286) (w 0x18fe06f861283eb 0x142401a88cd0a09 0x7d4280826703ea 0x10c0b9403584ce))))) (q (q (q (q (w 0xd20fac3c7078a 0x9e201ac7590e8a 0x7043f087458f56 0x29420f4759838e) (w 0xd4c3d3441f84ce 0x1424208843709fe 0x9e428582330a0e 0x115c22887b9028e)) (q (w 0xd40e187ab0392 0x1f86133826309ee 0x142c28387ef0a11 0x1de440984bf028e) (w 0xd40e187ab0392 0x1f8427e826309ee 0x1ac0ac414784ce 0x14241d8841e897f))) (q (q (w 0x8140ca8878883f 0x1cd43ee47e184ce 0x28c3ac84870fc2 0xd4052845d09fa) (w 0x51c282826309ee 0x1bdc305448784ce 0x13f61af82510726 0x6b416c803100e1)) (q (w 0x1abc32986a30eee 0x5440a4836101a2 0x6043bc825f038e 0x141c1a9861e8063) (w 0xc409788c10726 0x60427e850b0a12 0x107c27f82790466 0x51c28284870f72)))) (q (q (q (w 0x13dc10b803508a2 0xc6133850104c6 0x51e05980b50f79 0x121e037841f820e) (w 0x41c2d780b5001d 0x41c2d7870289fb 0xbac29e4703890e 0x80437747598922)) (q (w 0x1bbe0318107020a 0xbac38147dd8062 0x1a9400744fd89fa 0x824101470385d6) (w 0x1f86351800d0132 0x14fc26f87ef8166 0x13f403481990e06 0x6c40dd87dd090e))) (q (q (w 0x121e01a8031036a 0x13f6437873f0bc9 0x148a381c05d020d 0x1c0c24582eb0c7e) (w 0x1f7424384fd0166 0x169a243c03104c6 0x5bc20f44fd86a6 0x211c1f2441f832e)) (q (w 0x1b0c20f83e5878e 0x41c10086f08c7f 0x1bc43a88708de3 0x944099863f0de2) (w 0xd41fd821704f2 0x22ec101463f8062 0x18c034806f0332 0xc401a80a508ba))))))) (q (q (q (q (q (q (w 0x2d436585e48fbb 0x41c08286f10166 0x74c02e86f18d86 0x85c09781330c7e) (w 0xfec018803504c6 0x211e00687bc8c7f 0x6c40da88590016 0x21d43ee847490eb)) (q (w 0x216400584eb001a 0xc40da81b10c7e 0xd7c2ae47dd806a 0x18643048353070a) (w 0x15cc2ba87550822 0x117422887dd0ada 0x121c01a80a504ce 0x26410142678c7e))) (q (q (w 0x66405986a3070b 0x85c13386f110de 0x99e018803504c6 0x2164005800d08e9) (w 0x157a243c1b50362 0x16f425e463f8c82 0x814052845108ea 0x7dc01881f910fa)) (q (w 0xc40fc885d04ce 0x82424341f784ce 0x234c0fcc56d0a56 0x98c01a803104ce) (w 0x6c4104800c8b7b 0x7dc2de85750a66 0xd41318267029e 0x3425e41f78062)))) (q (q (q (w 0x99e2ba80070016 0x16f60a781b10412 0xc378c2bb0d4d 0x18fe31f84948fbb) (w 0x21662ab84110ab5 0x149414980a50835 0x42220dc2630a56 0x148c20dc41b014e)) (q (w 0x7dc2978031052e 0x106c2f9487d84c6 0xc443e8109028e 0x37c3de441b84c6) (w 0x106c071841b0062 0x37c3ca809e8837 0x80c29281e90526 0x66405981d90a46))) (q (q (w 0x117420d886f00de 0x6cc294852b014a 0xc40fb852f0372 0x8820ecc263006a) (w 0x222c102820303aa 0x57405282390822 0x130c0648531034a 0x2d408482630a66)) (q (w 0x76401880690286 0xf4c1a283c4814b 0x29429a81e98f1e 0x14bc0dc81b30a52) (w 0xeb4131803503ee 0x50c08486c3042e 0x2d401880690006 0x2d408480d103b2))))) (q (q (q (q (w 0x29601881d900d2 0x11e20ecc6270061 0x41403481990fde 0x15c40da81b103b2) (w 0xd401880a5037a 0x1f8423c41d983ee 0x6c4034819901fa 0x6660de8571036a)) (q (w 0x6f40ec80df08f1 0x29401a803103ee 0x69420f83ac8443 0x85c0cc82210286) (w 0x7dc01a8031014a 0xc60ec80e303b2 0x222a01ac20904f1 0xdac22240a58676))) (q (q (w 0x766049822c8333 0x4cc33284ef0459 0x72437d41f7847a 0xf7c10587c28443) (w 0x106e19c873684c7 0x15da20fc39f11a1 0x13be2ba85730822 0x12f42f1841110ad)) (q (w 0x13bc003800b001a 0x2c006812489df 0x13aa2f9c39f000e 0x6c43e246fb83ae) (w 0x126c17585468e6f 0x163c208858a8f2b 0x1b436b82e28f87 0x1b5e0b6886485c7)))) (q (q (q (w 0x117622e84510fb1 0x8c23e2c2bb0799 0x50410147d981d2 0x1d5e15e87568fc3) (w 0x8c437d8249045d 0x16602c81a48fdf 0x227a43ec4bb070d 0x19c40f1489f8266)) (q (w 0x8c2338c89110d2 0x76c43548b98126 0x22ee36a85a890d7 0x2306338818510d1) (w 0x23361f28185078d 0x1d52468c1d70ce1 0xa4c00048d38672 0xe440a886508003))) (q (q (w 0x104421a48d584fa 0x8b246bc3d108c6 0x1d041a848d9848e 0x2d4251474181c6) (w 0x3425148db8166 0x12c400384b10016 0x2c00384e691bb 0x205a46fc56f001a)) (q (w 0x1c09048e182c2 0x1c26f48e3801a 0x239629f800d0016 0x15e210fc031043d) (w 0x13d2473c3f707e6 0x16e227ac0110062 0xe1c2b248e98062 0x23ae012844b084e)))))) (q (q (q (q (q (w 0x218a476c2c10f45 0x13c2a348ef8f76 0x10a4213851891e3 0xe26235838891e7) (w 0x2c00680070bcd 0x44c087848091eb 0x23e6005800e91ef 0x11d247ac55d11e9)) (q (w 0x15b4005800d000e 0x23f6128827891f7 0x1cea42bc00d10ad 0xc410e473b8062) (w 0x23fe018845e843b 0xaa480c02508bd 0x163203dc2a500f6 0x1c62152c47108da))) (q (q (w 0xdce2a784c706e6 0x9ea481c05d06ad 0xfd416b49058382 0x4fc0d149078526) (w 0x17ac36f828e827f 0x174a2f5c54f087a 0x40a36fc105019a 0x242606788239046)) (q (w 0x1efa485c3f308bd 0x216421a490d80ba 0x34e06985d2921f 0x18b2314c0cb0c51) (w 0x174082462d82e2 0x244e0b781a09223 0x203248ac3e70e75 0xd642634917856e)))) (q (q (q (w 0x246e06685fc9233 0xb7a48ec2b70e85 0x242202ac0550572 0xca422f491f8482) (w 0x248e0d382c69243 0x9ba3a3c2b70e8d 0x249611b84670062 0x249e0dc81b30c41)) (q (w 0xbdc3a682850bd5 0x1d3601889008bd7 0xe522f5c2b70bd5 0xdbc17f490185f2) (w 0x1c64494c3950722 0xfc2e947118e22 0x1d2e054874a9257 0x1a403188610ba5))) (q (q (w 0x68400f892a925b 0x94c310401f8126 0x94c10a86208127 0x24ae408827b04fa) (w 0x18823b3c2ef0ecd 0x24ac40881b50362 0x24e12780929257 0x217c303892d0209)) (q (w 0x24b638c83908c0f 0x30405e80150d2d 0x1c6200ac1e703da 0x11c413942cb8596) (w 0x231623988c48d2f 0x174a497c42911fd 0x2184357885f007a 0x2a42ea49319072))))) (q (q (q (q (w 0x1b7a2eac103020a 0x174a499c74b10be 0x24cc2ea80630196 0x7c08245d590be) (w 0x10a43a6401f820e 0xe4c19e82fe90bf 0x10a42d249338722 0x24de2148556926b)) (q (w 0xb1a49cc2550c41 0xfdc2a8493b8356 0x109421b493d89f6 0xa3a49fc23708ce) (w 0x25062028667059e 0x153c4a1c35b0879 0x15524a2c391072a 0x251e1e783d10d7a))) (q (q (w 0x25262dc804d0d5d 0x24e24a5c0d10205 0xf4c202493984a2 0x15542478305129b) (w 0x253e0d381ab0352 0x25024a8c3050725 0x70c2aa49538642 0xe44165839c92ab)) (q (w 0x101a165c35f0726 0xb2c256495785ee 0x256e49d855492b3 0x10942a684730e99) (w 0x1094452474d8a22 0x24fe49f851092bb 0x1534256811b0e29 0x175448c495f8ab2)))) (q (q (q (w 0x1d322eac54d127e 0x21644af85d5127a 0x14442ad82370062 0xc44ae45d58ab2) (w 0x1b5401f829a8e9b 0x8dc30f46d5879a 0x1b4248cc5590a22 0xa143e680a1002e)) (q (w 0xf343d1834f0bba 0x15542a982b702ca 0x1b0c19483e907de 0xd4c1ac84c70aa2) (w 0x24f42a685571232 0x14442a680250e9a 0x17541028207095a 0x188200bc55b0ab2))) (q (q (w 0x14920b2c1cb038a 0xf4c3f24017802e 0x154419483ef0aa6 0x20c0cf45d58d86) (w 0x17543cb85568107 0x11cc01285110062 0x154a2eac5550a9a 0x175429245dd890a)) (q (w 0x24d42a84017802e 0x9428880310aae 0x5c292854d08e6 0x16e40268106802f) (w 0xc42d245b98062 0xbdc1cd85ea8bab 0x10940188921002e 0x1494288855b08ce)))))))) (q (q (q (q (q (q (q (w 0x187c3a487548bd7 0x17ac2d285548da3 0x156c23384250062 0x17742a885250a22) (w 0x119c21280310aa2 0x177629285110ab6 0x12b430087191289 0xc42a7826f040e)) (q (w 0x144411b8467002e 0x1c0a2f5c5590a4a 0x81c24784ad015e 0x1554163826f035e) (w 0x8dc23380310bd6 0x156429285110ab6 0x64c1a986e68bd7 0x153c3b389470e32))) (q (q (w 0x1b9c303853a8dcf 0x9bc0d38207095a 0x119c00b8031058e 0x1494288855b046e) (w 0x17ac2a985dd0ab2 0x15541e8890e8bbb 0x10942f585530bba 0x14442ad823708ce)) (q (w 0x177627d85590a4a 0x7d41e3817b1039 0x8dc23384250d9a 0x1b0c0c585250a22) (w 0x1494288855b12b6 0x17ae2ac88590bba 0xe4c3ae89410729 0x15540d3848f060a)))) (q (q (q (w 0x153c46b82c70f5a 0x17ac2a98237084a 0x156c2ac85dd0aae 0x17762888525002e) (w 0x1c441e983d90615 0x111c2f783930dee 0x81c26384ad06ea 0x175c1398233046a)) (q (w 0x175e23680310a9e 0xca42aa83d30d79 0x1542194c55107d2 0x1e3c4934485890a) (w 0x15441f483290aaa 0x5c018835f08be 0x10a42ac852508da 0xca628885dd0aae))) (q (q (w 0x10a419484850aa5 0x11b428880310aae 0x175a194c5250ab2 0xed41474485929e) (w 0xd2437c84408baf 0x11bc15683cf101a 0x155c2a883990cf6 0x14440af83f30856)) (q (w 0x13ec1af84850aa6 0x149428885590652 0xe42194c5dd002e 0x177400b835f073a) (w 0x64c34f87ca88df 0xc641c8419385ee 0xe640c987130d42 0x11641e983dd0aa6))))) (q (q (q (q (w 0xd7c23783cf08aa 0xca42a88557002e 0x17400f41938bba 0x7e0d381af091e) (w 0x8d42568931098d 0x7c1398271040e 0x144401881930aaa 0x1564194844f0a4a)) (q (w 0x81c4ac401f8bba 0x13ec0c985550b5a 0xc42a78559003e 0x177400b85250a22) (w 0x171200fc329089e 0xbfc2e5419381a2 0x43408884ad091e 0xd6c1ae84c7051e))) (q (q (w 0x202194c54f06c2 0x34426340818176 0x24cc2e7848f0222 0x20ec4a540bb8a9e) (w 0x43419284c70ee6 0xe4405d84ad0682 0x5c29283290dee 0x541014017803e)) (q (w 0x241200ac1e1025e 0x82410686211272 0x71c49c401f802e 0x5c00f827904fa) (w 0x134c20884d6803f 0x16dc33185788177 0x16141f885468653 0x1166414822e87bb)))) (q (q (q (w 0x1d7a237c0db0fdd 0x19c376448587e6 0x108c210858489af 0x8bc41382308b5b) (w 0x5b402c45b782da 0x177603681a480b3 0x12622f5c06d0dd9 0xee61dc848d05ce)) (q (w 0x150224cc42108ed 0x181e1fc85ef87ee 0x17ba22ec35908b9 0x12922f7c45f0e42) (w 0x238a331c4a904ca 0x109c2a3467b8016 0x15cc42b469f8a86 0x1b9e1dc838a8d7b))) (q (q (w 0xf2a37cc4270b15 0x13c2454711857a 0x109c2b747218a46 0x136413285e48e93) (w 0x23e195808e89b3 0x1302195c4210aad 0x35c069474d8e72 0x2c37d88d881a7)) (q (w 0x3a407384de81af 0x1c00688f88ebf 0x1eb621485468f2f 0x120a3f2c04d00fd) (w 0x160a3f7c115023a 0x31a211c58f0846 0x3423f40a18142 0x1132063c00b000e)))))) (q (q (q (q (q (w 0x3fa12dc25b04b2 0x3423c40ff819a 0x131240ec00b000e 0x16d422f4827822a) (w 0x100e0c484029053 0x161242bc4290a19 0x2166479851d0856 0x188c33881c909d5)) (q (w 0x109c2a948d78486 0x109c2c445538aae 0x143c215854291c7 0x95412885f291f3) (w 0x147c2158586921f 0x127c39c88c89233 0x4cc0e8449f8716 0x109427948c9825e))) (q (q (w 0x10942c94921889a 0x108428e49278852 0x49a493c9270a42 0xfb423c4931857a) (w 0x24f611f8904926b 0x14ba13bc1c304ed 0x207249fc4b70236 0x19ec3f3481d8ae2)) (q (w 0x251631189418df6 0x251e2568119091d 0x120a249c4930f2d 0x1e5e47b84a10232) (w 0x23de46e810f018d 0x1762482c2551209 0x209435e45d9841a 0x237408784ca929f)))) (q (q (q (w 0xf4c0fa48f791ee 0x256e32786c312b3 0x16b62d688e30b25 0x22ac116829f0f9d) (w 0x99a471c0db06d6 0x126a4a7c4f3129e 0x162a4aec54705d2 0x16224afc58f104a)) (q (w 0x16324b0c52102be 0x147c2ca8587122a 0x7de0eb81f6922b 0x258e40e83d511c9) (w 0x117a4b2c95f0b19 0x95413b49678b5a 0x1b8612886e084ef 0x22424b4c8e708bd))) (q (q (w 0x9543e947b58f6a 0x147c43d85168fa7 0x1b8637081dc90f7 0x9541ed820b0fa5) (w 0x2044129881c8417 0x224639c84ce8fa7 0x117a4b5c18503a1 0x1b340fa496d924e)) (q (w 0x94c0e484f309de 0x1f42366c27d0466 0x71c33f496f856e 0x102a33fc12f025a) (w 0x102e2c585830f86 0x25c615b87dd0fa1 0x16b423d88410ead 0x25ce09083cc9083))))) (q (q (q (q (w 0x1af44bac42109e5 0x31e26580c692ef 0x8b433d81e903ed 0x188c41986fb0fce) (w 0x4b434441e98486 0x1304396851e8d13 0x1cb601884a70a42 0x62c40986cd04f1)) (q (w 0x25ba366c6c3124e 0x17be2f788338c2e 0x25be36189270316 0x1b3636687970e5a) (w 0x113446f80311291 0x9f412981a70392 0x25b24a4c81304f2 0x1e5c396897991ce))) (q (q (w 0x146a366c6cd1292 0x129c244851f0b66 0x1a1c0b9472d8062 0x62c2cf896c82e7) (w 0x117a343c6cd0e5a 0x1e4423a46cd8b3e 0x11e42f184bd0976 0xda43f6891b08ee)) (q (w 0xda634384310706 0x12f4396c3590c3d 0x8e423b85e308fe 0x252626d85e308fe) (w 0x78410180b30fb6 0x9f40a281c104be 0x10c41b4867f04f2 0x1cca0e0c18b0d0e)))) (q (q (q (w 0x9f40ee82030036 0x2bc08387ed1022 0x9f400a85e886d3 0x17a6057836904f2) (w 0x19fc0a283851291 0xe42f4879306d2 0x7040578103020e 0x21ec25341458316)) (q (w 0x70c201827a8383 0x178c018882486d3 0xe1623b84bd09b6 0x148428e87eb0a3d) (w 0x25e2201c031094e 0x24d41c245e992de 0x83c20185e88cff 0x126a0a2c145040a))) (q (q (w 0x4c03d45e991e2 0x1a1e05788da80f7 0x121a12dc24d04b5 0xe0448344878ada) (w 0x20960f3889e8fd7 0xb62105c1330415 0x2540ec42d98036 0x76610a88d4812b)) (q (w 0x1682232c4650d91 0x2442045a184ca 0x98e09982628d93 0x520cdc0dd0335) (w 0x11ac20e401583ce 0x210612688e2883b 0xeca000c3810001 0x1b2449343b3850e))))))) (q (q (q (q (q (q (w 0xff622983fc8d93 0x254a43dc0311189 0x108c205489f8f76 0x108e01e883c8817) (w 0xf1c11583a309d5 0xa1445146658cca 0x31c1e884649147 0x237c40e84f309de)) (q (w 0x2d442144658b5a 0x1634205857a9087 0xc6c144865c8817 0x19f232ec685062a) (w 0x12dc2c685550f86 0x178c16984768cfb 0xb4e25e84e708f2 0x144343810f08fd))) (q (q (w 0x10c408281030d46 0x108c4218894918b 0x41408186a30032 0x5160a288d581ca) (w 0x6140bb88d70455 0x7de12181f710d2 0x25020bfc17f0cf5 0x7dc1068209072e)) (q (w 0x188c446827904f6 0x7de0a2818b0486 0xee42fa83e1005d 0xe1c1a9834d0716) (w 0xd3c15b86e6805f 0x62c4ad838706a6 0x1f840934397828a 0x4bc07180df03ba)))) (q (q (q (w 0x50449883cc8beb 0x4bc36181dd0406 0x17d405a81268dcf 0x71c01780e301be) (w 0x9e412a827d03ee 0x32410f402f828a 0x237c02f815f020a 0xbc30a8963089a)) (q (w 0x8cc0c581f710b2 0x51413c825504a2 0x12ec05787f2805f 0x1b822fac27d0666) (w 0x40c101808d01da 0x5443cb860d015e 0x9f439a81c70292 0x16e2370c27904a2))) (q (q (w 0x23dc22688df015e 0x69c2fa802f0dc2 0x9e413e825104aa 0x7dc0a283830e6a) (w 0xbb4007402f8316 0x2074006800b000e 0xe2c1a985f10c12 0x23fc22645b9870e)) (q (w 0x16e43f0c9050f2f 0x12ec0c5866910b2 0x46425345b98706 0x19a442c88ff0912) (w 0x82410785b90fc2 0x2164334802f041a 0xbe0fb81450316 0x37c49880b50dcd))))) (q (q (q (q (w 0x71c1cb86cb0fa2 0x25c21cbc18b0d86 0x1854487896300be 0xbc1058173072e) (w 0xe0c2fa827d03ee 0x51413c82510316 0x16e609d8202872f 0x87402681d51041)) (q (w 0x10a405780c9020e 0x23dc46283ed0062 0x185440e844d0d7a 0x9440d383970dc2) (w 0x1cd413c827d0466 0xbc10581f70316 0xfb4497421d828a 0x207422686bd072f))) (q (q (w 0x87410682090cd3 0x7dc0a2802f0416 0x32420488e8805f 0x113446f815f043e) (w 0x8cc12881a70392 0x82e13c827704fa 0x113446f80311215 0x82c10682090c9e)) (q (w 0x62c017895b10b2 0x17d2017c1f7028a 0x22d20a2c4bb041e 0x82447e41f7838e) (w 0x87621484888417 0x10a425342778936 0x10ac25344098972 0x6341d445f5896a)))) (q (q (q (w 0xf4422f8399077a 0x1d520c6c3ed0842 0x10442b18567028a 0x157c2b385650ad2) (w 0x223a0a2c02f0316 0x1dec47a83a98412 0xfdc49743bd8bb2 0xbc1de85130abe)) (q (w 0x5160a2802f0aca 0xd020c6c3b10319 0x181418583950eba 0xc943b98126877b) (w 0xd841c886f70682 0x1fb40ee8203016a 0x604464814904be 0x1e7c13c827d0c2a))) (q (q (w 0x7760c588d5028a 0x14621e8c8ff0a41 0xf4439d8517031a 0x249c48a818b0b3e) (w 0x64094418d8cfa 0xaf408281030d46 0x25ac0bd83cb068a 0x6241e3417b83a2)) (q (w 0x5ec13d869102fa 0x1e1c1de86f706c2 0x62c0a2879f031a 0x83410286c311aa) (w 0x23fc28e417b83ba 0x249c0c5859f02f6 0x1e413e417b91aa 0x2bc1078653020e)))))) (q (q (q (q (q (w 0x1f6c352867e80f3 0x5ee0bd88d50862 0xaa0c6c9270f2d 0x194c083801300f2) (w 0xae2ec80af0766 0x1e60f0885b0405 0x74605a82d9020d 0xd04192877300e1)) (q (w 0xe4c1c886f705ee 0x4aa0eec6af06c2 0x7863ae83150e82 0x38c082803d0695) (w 0xd0418c812b0697 0x78418089430722 0x7340ee825f026e 0x9e413e81d10302))) (q (q (w 0x776352802b0316 0xfcc472883311bd 0x62c0c685f307f2 0x70c463827a83c3) (w 0x23540ee820903c2 0x5160a2817b0bb2 0x99a0bdc20d0319 0x1af20eec23f047a)) (q (w 0xe4a0f0c23f047a 0x17ee2fd83d191da 0x18561c8833d0f4d 0x15942b183970a25) (w 0x1f341884397805e 0x1bdc1e8839d077a 0xe5c1af83930722 0x90c13e81f70262)))) (q (q (q (w 0x544329814504f2 0x9e4121839704fa 0x90c12a8669028a 0xc460a2820b04f2) (w 0xf6c0bf86fb0fcd 0xe5e31188691182 0x158c28983ed10bd 0x105c22243d18aca)) (q (w 0x19a61af83db8722 0x83413d839707a2 0x514105802f0622 0x1af4497844c87a3) (w 0x167c1e8824304aa 0x82c0c58311041a 0x19a447a4311828a 0x82c2ec864f005e))) (q (q (w 0x186e1af861a87a3 0x237c0af821f0192 0x90c4ad844d10b2 0x176447a83d10466) (w 0xbc0c583110c9e 0xb2017c1450416 0xf92016c3950552 0xd7c2f841458312)) (q (w 0xc461af86088553 0x23721e8c1db0245 0x1992052c4ef014a 0x190428945f182da) (w 0x1996018851b0912 0x19f628883350a25 0x151233fc0310cca 0x15ee2cc857b07ea))))) (q (q (q (q (w 0x12942ccc41111a5 0x142428584fb0a02 0x145a252c5070a0a 0x148428e851b0b32) (w 0x23fc285c4a70a22 0x142a2ccc3290b5a 0x198422f450b8062 0x23d406384ef09e6)) (q (w 0x16b4119823d047e 0x117426046618652 0x148428d85130912 0x198422f845d8062) (w 0xf92330c3290b5a 0x2072370c23f02da 0x237c27784f30e7a 0x16b4119823d047e))) (q (q (w 0x1cd63c3857a8dcf 0x13d411e823f0ef1 0xc420185128ef3 0x16141f7857c8807) (w 0x16241f785808f2f 0x157c1fa853c8b13 0x1f861fa854a8f3f 0x10443f3c80d08ed)) (q (w 0x10e621c843506a6 0xca44a780a511e9 0x17c410282090b7a 0x6c40da86c304f2) (w 0x1b9e37086e68be3 0x17c636181b50be2 0x99c19480a5129d 0x1b84102820d11ea)))) (q (q (q (w 0x17dc13d827d047e 0x1d52052c6c30be2 0x119447a45f1866a 0x1cdc0da823d0dc2) (w 0x294107827d04f2 0x2072052c0a30d86 0x7e425d86190b7e 0x8240a785bd0362)) (q (w 0x9e413d879b040a 0x28c13480a50482 0xfa440e40a5805e 0x9a410481f9031a) (w 0x117a0c6c1b1036a 0x1b0c493845d0e6a 0x6d40c682790cc2 0x2bc00a445d8376))) (q (w 0x117a232c25f002b 0x249c36183c70652 0x83c201817d0312 0x9ec13e825f040a) (w 0x201c45d0bee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943730260033700543557558457627852834),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,95663820357678),(10,103915996782736),(11,12886425686),(15,139100704350294),(16,1026931779137937562),(18,1835103),(21,132506252222617),(22,68009751991583457846370444),(23,106111462785071),(24,516155),(26,12953551029),(27,111611974123661),(36,66498447057536491931697290),(42,114363102011531),(44,8670811983992216232071),(60,6973698021711127167110),(61,114910240563337),(64,65591900248762061748813964),(65,8892393618396201476266),(68,1427417853996346823380293926303540348698820674),(71,134702188167317),(73,869298643206905942),(74,103366643605651),(80,7969952807728763314312),(81,9298240000218438680622),(82,76171182081789450544742494),(93,1134992876125462556),(98,96768768655499),(99,810742502202245148),(105,842259452384034902),(107,76472970648190606449524875),(118,121508115734677),(125,63474287703456819140296736),(127,86321730297995),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,92918531571846),(148,95117554827398),(149,99515601338502),(156,16443482301),(159,792729753027199111),(162,76171182140359338062487722),(163,96217402032266),(165,101716571013289),(166,128104850071694),(172,1085481323139809415),(177,792729753295634571),(178,1085466478122246230),(185,102266259734699),(186,1053944579064430763),(187,1053937981860438154),(188,4612231017210392829981),(189,5111645121197261821750847061475422),(191,1067478468093370536),(193,61056436064227560790884384),(198,5111761489676611747831186124177502),(199,125359426830543),(201,125359426863261),(202,12416393279),(204,139104597016733),(205,102816082616467),(214,113809252540462),(224,8855274908480669433912),(232,103916332580999),(236,1013428676367556761),(238,869298644482064504),(239,102816753819818),(240,869298644482064498),(241,16443408564),(242,16443408563),(244,626470505997831819368219394216),(250,8707921672960638042284),(251,12953395345),(252,833263249587486784),(261,16980123829),(270,837748703783444496),(271,549472143847800858),(272,132504104698025),(301,1139514620849135674),(305,139104395690157),(307,98967590600824),(315,102264246067216),(319,15101198493),(320,132506923581645),(330,9298244509316563935374),(331,1085481323207188614),(333,1026934528051200142),(335,139102516641946),(337,132506990485680),(338,16107184193),(340,139103321989293),(346,120960037904523),(352,1026940026280878283),(353,1026942225639629000),(355,562985691509030944),(357,139103523578009),(361,5111761502066625447662413260210268),(364,851282596503609479),(365,1085481323207401670),(366,12885680192),(369,932356185352691847),(376,1085492868750647503),(377,1026944424327389391),(383,1026944424327389329),(392,16980418785),(404,16108044399),(405,8389615702),(406,9298244509318241714379),(411,1008889887065841751),(419,8634067137725399154892),(421,14765670539),(426,41873846240073453147504390578498920477),(427,1085463728873414798),(434,125359158263965),(436,132506721984685),(438,1139536065151606984),(441,8302030247994227081244),(443,1139536064882999453),(444,9335137998015148269772),(446,436897548205604886),(447,508960090381475872),(450,76169189482118478851588190),(452,4464548966684787605536),(459,626470202548869288847690047656),(461,129206576603341),(462,139104060408025),(467,544997684231815238),(468,12953542837),(469,36574175502955780592230438),(470,8633913992245169733770),(473,132506252288153),(475,15638003880),(476,1080977169931051089),(477,9335110972568891982024),(478,8855450578559863816336),(479,8117261013852812632162),(480,13892788359),(488,102816350814342),(490,38689795628729638756933664),(493,1139534415548350644),(494,128656685809775),(496,1080994218401956012),(497,76171219020335037466517712),(498,9298240006267967209642),(510,309521584070648515997811310680),(513,5111761499046045108764093002547294),(516,102264782938136),(517,1135039063197089842),(522,62264992881406720961142816),(523,16443449524),(524,129207381475467),(525,36573806464478319221088278),(526,544999333096521784),(527,8375691105908857102508),(529,842257802512687243),(536,1187975),(537,76171219020332837100937416),(540,4097388451892218077183195667595324),(542,1085492869623087313),(550,837768498281513018),(556,623979815139061685968404971674),(562,76169300342745599378137232),(567,1026923530787553437),(570,80273610948710),(571,80273610948722),(572,1080944184179867760),(573,129207381745803),(574,76473192009122789901680778),(575,702641815480746012),(578,4722884455656973647919),(579,869293696008708198),(585,810742502202146832),(588,657601420892020859),(591,5111677298569826727285816853987360),(593,684627416971264024),(594,1135039059170885678),(605,15033630809),(606,80273610948728),(607,132505044328583),(619,932341341543014539),(620,7084333430913241235519),(621,837749804301860922),(622,113813011087535),(623,927821796849270862),(624,1049409090042396728),(625,837754752104185914),(626,125903880405126),(627,1053922586415644778),(628,7379494858986439647366),(629,1026919683100868776),(631,1135006073687965813),(632,1053958323832209555),(633,1135006073687965820),(634,102266259095598),(638,129206710820957),(641,139104395952333),(645,9298239979324965855295),(660,864790096045736000),(681,15704481878),(688,8633918497494601515146),(701,16107815023),(708,138554169589871),(715,4169387543009098809414),(716,623994323982922515897876684894),(717,125359158403281),(718,113813011112078),(719,16107552879),(720,4722659247634904252433),(721,4464634545523806371905),(722,4722915984153504366654),(723,129207381934287),(724,1058448728514674830),(725,123156979982382),(726,16913350779),(727,1204366),(728,1139544860908855483),(729,4464621025928226742289),(730,105565599940671),(731,623992811276126011666770133146),(732,101167016362023),(733,102266258858047),(734,869296444787777656),(735,4612231016111619637304),(736,1139543212648366288),(737,1085497268139466959),(738,125359426863258),(739,1139543212648317130),(740,851266649557827642),(741,123709018415257),(742,132506252411087),(743,1261721),(744,13892968602),(745,80273610948694),(746,4722915984153504366651),(747,8892380107599735521449),(748,16174817449),(749,3800466176732373311510),(750,932341341542989959),(751,837755852756664378),(752,86322065752122),(753,1134987379708313724),(754,864771402066083904),(755,1008886590141939808),(756,927820695726317583),(757,932341341543014535),(758,1139536065151566031),(759,4766925861977370197057594825621551),(760,4464634545523806445655),(761,124806650757288),(762,1053944577587634200),(763,12953493680),(764,6973445756352802979872),(765,1026944424662958280),(766,10335953035),(767,6936818041062713122950),(768,15772426445),(769,7822338331537795268742),(770,15101173912),(771,13825335343),(772,16980418780),(773,9335043409777314562228),(774,106113140949128),(775,139101174358189),(776,139103523545288),(777,113811198787734),(778,1085492869623152793),(779,1695883),(780,9298028306845622304814),(781,16980385946),(782,113811266068650),(783,563016481593065532),(784,98967590600790),(785,16980418748),(786,85221413273720),(787,11745312907),(788,10537345171),(789,12550611091),(790,129205234262155),(791,846779546229497995),(792,12550586510),(793,7084252354570109820987),(794,10403078286),(795,78624410157102),(796,1058448728581857446),(797,96217603424395),(798,102816082477195),(799,67705159069675301429248032),(800,4169401061505165950993),(801,139103322128538),(802,12885958781),(803,12885958769),(804,16913268865),(805,16107962497),(806,15033958529),(807,139104395731117),(808,8154433764214355206280),(809,123708011389064),(810,954867036932235413),(811,120960373612683),(812,1134992872366907451),(813,837755300248821821),(814,1053955572838318218),(815,15369617503),(817,864786796167815192),(818,594278925565718316634610327584),(819,132505715417264),(820,139103321948340),(821,846779546028163211),(822,1135039063399211180),(823,563016481593032760),(824,9335133493863080427692),(825,102816753819802),(826,1053958875198742702),(827,12617998514),(828,1532054),(829,1026919682631098536),(830,1008908579233275962),(831,594278925565718331478419955744),(832,1135037413930401964),(833,76171219020309195453202601),(834,1053957775351300234),(835,10134568984),(836,623994624701744423106663227548),(837,139104395583661),(838,9335151500564941398171),(839,114363102478511),(840,9298010295746184970396),(841,10067533966),(842,316950433490470860304020889629),(843,4169256928722756698144),(844,1085497267870892232),(845,10335936647),(846,5608467799828595417175),(847,128656685883470),(848,1053963273312518348),(849,1261715),(850,147),(851,113813010628742),(852,113808984072326),(853,7084401006900703273116),(854,927821796849270879),(855,1286286),(856,14765670587),(857,427874953908797466),(858,123155705282656),(859,38690238463192243689455676),(860,16980386000),(861,8154037410059590205548),(862,98967590600818),(863,123709555384477),(864,14228807834),(865,227),(866,3579091739248066830368),(867,13892763783),(868,16912572539),(869,129207784136843),(870,8855220852092679471166),(871,1139543212648317098),(872,557110801074918627490304679996),(873,72846488503903778604712080),(874,8670996659617236861067),(875,1058449279075877039),(876,1139544862318485724),(877,9335110971469111836861),(878,129206576603334),(879,707145415376552022),(880,623994324019996170574473158831),(881,120960373448851),(882,139104060407989),(883,5111761499650508032088804817174656),(884,842269349196808334),(885,1139531663749259406),(886,96218677321870),(887,1433739),(888,1058459721416138886),(889,12953518253),(890,125359426871496),(891,15101296841),(892,131949650641003),(893,1026923531391565992),(894,132504104698001),(895,128656685744223),(896,113259362115600),(897,11745280145),(898,13825589343),(899,113261375381550),(900,4169401061505434845264),(901,139103993176218),(902,4722659249284238778385),(903,139104597319868),(904,129758144053387),(905,1053963273178300620),(906,4464404833902378024992),(907,4501514521222471753790),(908,1026944424662892697),(909,134702725243050),(910,4464621029226963206169),(911,114363102093451),(912,7600923328665922953231),(913,4722911475605067800601),(914,139103993348301),(915,114363102445713),(916,129207784259723),(917,680091928083611711),(918,4612231017210728382493),(919,43525757161601888250486816),(920,8154037394664548139040),(921,97318457368710),(922,1135039063265132655),(924,38690238350587407785787421),(925,563012083211026491),(926,38690238463189494776291388),(927,1163399),(928,1720459),(929,114363102478471),(930,869298093853868078),(931,1085496717913743495),(932,128658229387379),(933,86321931640974),(934,3772914462261706088087365051957280),(935,1139543212648243401),(936,95667913965614),(937,38688024583653881836445721),(938,544999334170386520),(939,129206710657163),(940,8265069165717538734161),(941,8154037394664548073504),(942,15101239504),(943,927844337978490958),(944,563012083009699902),(945,4464404833902377828377),(946,4612122903329330561056),(947,15101190349),(948,1139543211977146575),(949,1139543212648308937),(950,9298244509318241714380),(951,4464548950739855573017),(952,9335151511563212128460),(953,120956816359563),(954,106114483200145),(955,8117522241875204046988),(956,7121294488450246623278),(957,132504104689837),(958,14765211731),(959,132506252443855),(960,95667646185518),(961,38688024583653881232490513),(962,9298240006267967611082),(963,1135039063265132751),(964,53803323967493790816338008),(965,792729753094414482),(966,38690090848697359949897753),(967,1139543212648267957),(968,4612231017211802476632),(969,10268844167),(970,927820695726858321),(971,15704408175),(972,139104060408020),(973,12953551001),(974,8117544759873340907660),(975,123159127646304),(976,3579091739248066830365),(977,14765686986),(978,132506990485703),(979,1085492869623152852),(980,76171219020326789786992841),(981,869296444586426414),(982,113257952690235),(983,9335119975917305544858),(984,96217603424391),(985,16980386008),(986,9335151511563211866289),(987,1139539913106366621),(988,1013427025824710702),(989,16175112368),(990,788210208669253766),(991,12550643854),(992,139104395993295),(993,1135039055613829232),(994,1058470171138932875),(995,1163403),(996,129207381991631),(997,119310971953354),(998,129207180632271),(999,14228807859),(1000,8670987639222433071242),(1001,72542670471362901456396400),(1002,134705946730703),(1003,14765646029),(1004,102816283967627),(1005,1187979),(1006,129206508961931),(1007,936862535503929483),(1008,1135020364117434471),(1009,38690238463189493702164509),(1010,792713258406576143),(1011,990902977958035570),(1012,1253518),(1013,463918595744325646),(1014,1286291),(1015,702640713217089569),(1016,132506990280872),(1018,1058448728716075162),(1019,36574175444404033942659089),(1020,1058448728715903115),(1021,38689795484596856615723040),(1022,1026944424931295389),(1023,851283146058317978),(1024,102816485294234),(1025,139100771664029),(1026,1058449279075868826),(1027,132506990272685),(1028,8892398111550401233038),(1029,864793943195304000),(1030,14765605011),(1031,14564368538),(1032,106115020071065),(1033,106115221594269),(1034,139102986313901),(1035,103366643761299),(1036,1085497266528559277),(1037,16443400372),(1038,1080962878159519856),(1039,1139536064144801946),(1041,12617998490),(1042,1139542662825058485),(1043,7600761173241754034209),(1044,58035302313994332433924190),(1045,98416425255046),(1046,4722659249284171669521),(1047,1695879),(1048,129207784562858),(1050,76171182131347188388020378),(1051,14161174670),(1052,16980197533),(1053,10134569046),(1054,909829939401998475),(1055,932347937538850955),(1056,16980074653),(1057,11476852874),(1058,11745337483),(1059,564555066033151200969620537478),(1060,7084252339176946802713),(1061,8892375604000980631728),(1062,508960090113040416),(1063,12550643862),(1064,129207381500043),(1065,12617998506),(1066,797233348962942992),(1067,864793391291850816),(1068,15704998011),(1070,11745280135),(1072,1253523),(1073,8412526042313250930856),(1074,846779546095444138),(1075,837754752641056826),(1077,12550750355),(1078,842269899086971035),(1079,864787345521631296),(1080,99517547561103),(1081,864757655418904640),(1082,8412584591307564245134),(1083,105558418448448),(1084,8855446057364828389422),(1085,436884901942657053),(1086,67705454285131726413594656),(1087,1139543212648366256),(1088,38690238458685344318980125),(1089,96217066496016),(1090,12550586507),(1091,7084360467906450227263),(1092,1134986279055695888),(1093,544999332492337208),(1096,4746470123236986308970879430361120),(1097,1139513522210095274),(1098,6899847980176219652230),(1099,508942495779250208),(1100,1058470170803527855),(1101,8670811983991209574535),(1102,1058448728514478215),(1103,1085489020795486384),(1104,1139540463399272636),(1105,1008923428546789520),(1106,4501501003276764061758),(1107,8892357587952868196564),(1108,1139544862318485692),(1109,120960373448861),(1110,129206576603278),(1111,14094123101),(1112,95667712892974),(1113,111612175630475),(1115,1080981022584717456),(1116,842270998262898835),(1117,8670987630975357599883),(1118,1139516820946280621),(1119,125359426347162),(1120,9335133493863080427697),(1121,105559626555456),(1125,1135020364117237831),(1126,9298240006267967250602),(1127,68915893008019813559533736),(1128,76473413581726355333472428),(1129,4464634545523806363673),(1130,187),(1132,1139513522210095258),(1134,810742502202212376),(1135,1053941280395296874),(1136,846779546028318867),(1138,927840490828922958),(1139,15704383535),(1140,481917598943272974),(1141,8264695346606092517408),(1143,8892141388229699272872),(1145,128655343706227),(1146,1008905284121591904),(1147,54408008319310178454085665),(1148,1053955574985613390),(1149,98967590600806),(1151,576527829895462971),(1152,123709555335313),(1153,132502896590993),(1154,139101174341777),(1156,12617998493),(1158,102816082534545),(1160,11745312913),(1161,1058442681200525451),(1163,129207381909651),(1164,128655343706232),(1165,10537279627),(1166,129206576603271),(1167,12953542813),(1168,9297996781647895527547),(1169,797205857883873312),(1170,562985691509096480),(1171,16912957563),(1172,1026944424595398801),(1173,869290945887281238),(1174,1026944424864219289),(1175,576523981604765755),(1177,1026944424863801489),(1179,8255094843),(1180,1139516821281767510),(1181,4612194960923368480800),(1182,106115422855313),(1183,8855301930079440609313),(1185,1085492869623161041),(1186,76471679380617293550944424),(1187,684626314707779617),(1189,1286294),(1190,1139543212648169648),(1192,132506252443793),(1194,869292046472314966),(1195,1085495068646301872),(1196,76473450479738993033724076),(1198,927820695726727249),(1199,76171181617874153536995390),(1200,9298212957725321977899),(1202,9298239938640216834110),(1203,9298212925838545633342),(1204,8633652754324891615279),(1206,9297996753056431849534),(1209,8670987639219748421766),(1210,9297969755651815989363),(1211,1135006073687965819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c2778755090d 0x63413c824f103a 0x6c40da84030976 0x13bc2f8848688bb) (w 0x20443e988f504ce 0x6c422e879b1256 0x218a22ec403036a 0x5ec40e83e90ada)) (q (w 0x9ec13e8253041a 0x294201845d0bee 0x1292051c02f0146 0xce42df40a5805e) (w 0x186446e881d0c42 0x81410485bd03f2 0x6c40da826904f2 0x1b0c05281b50dce))) (q (q (w 0xcfc2fd40a5805e 0x13fc3dc877903b2 0x83c13c80a3005e 0x1b8439e88de82f7) (w 0x20744bb82330d86 0x13bc0c0823d036a 0x8f430c817b036a 0x29410782790302)) (q (w 0x107c37340a5805e 0x9f411f820d0f56 0x29601780a504f6 0x5ee052850b12d9) (w 0x1bc2d787dd0f79 0x16640e8817b0af6 0xbc27a818d04f2 0x21c43e3417b814a)))) (q (q (q (w 0x5ec35281d1097a 0x63413c81b104be 0x5ee01780a509ea 0x207413384ef11a5) (w 0x93c049848711ba 0x6d40c6827902f6 0xbc05284f50362 0x63603387dc82f7)) (q (w 0x9e40d881bb08c9 0x1b4435e41f9841e 0x1f4c30c848709de 0x6d405181f9049e) (w 0xbc05284f50362 0x5ec10782790466 0x28c00a82668147 0x6c40bd820f04f2))) (q (q (w 0x29427a81b50376 0x1cd41944015805e 0x249c36180a388be 0x175428f417b8a16) (w 0x5ec0ddc58d0afe 0x9f410780a5124e 0x1de43a24015802a 0x6f42fb88ee814b)) (q (w 0x20a052c5d9014a 0x9ec27a818902fa 0x29409a81c30ef6 0x144a00ac02f002a) (w 0x156a041c5210e9a 0x145a0bdc569066a 0x133a0fcc51907de 0x1652107c4cd07de))))) (q (q (q (q (w 0x122211fc5910842 0x93e25385130fee 0x204a129c96909e9 0x834344425f8412) (w 0xfc42a04403825e 0x11763f08580883f 0xea413c820d072d 0xe5e00a824304f6)) (q (w 0x98c4a2820903d1 0xe5c12182210d86 0x1a2c46741e9802a 0x7a41cb8221037a) (w 0x7a600a82430c46 0xbe0f4802f09e9 0x88628d83e90a2d 0x113440e84290ba9))) (q (q (w 0x9f424381b50d7a 0x5445e81e90416 0x10a435e4397805e 0x23ec01885a508cb) (w 0x834307844d103a 0x7a400a83970412 0xcd447a41e9805e 0x11321cbc62104ce)) (q (w 0x10a42b2446588ca 0x10a428d44878a26 0x13be1f4863e894b 0x16342aa83350ac5) (w 0x142e214851e89ff 0x24dc33e45998b22 0x16be2438599066a 0x9f22dec67d0a3d)))) (q (q (q (w 0x1a2c05245bf836a 0x540f4802f0316 0x7a60b0867a805f 0x93e28f824f0a35) (w 0x244a2eac13d0189 0x246c22c45f180a6 0x1b2422f445981c2 0x128c10388968bf7)) (q (w 0x128a30cc5e508f2 0x1b8a31fc5e5040e 0x190424546618e62 0x21e233ec2650a5e) (w 0xe0c33e84f7040e 0x1b2424c467d8cc6 0x1e44298449988be 0x46424546898a6a))) (q (q (w 0x1b8606e86a28da3 0xd3a330c0970cc1 0x14ba373c2b901c6 0x25b2344c52b0d12) (w 0xbc46a859f0b6a 0x20f415c84148e6b 0x1904007441581ca 0xe0c25d8415001f)) (q (w 0x12dc103841c882b 0xbc20a852f0f86 0x67220ac3830976 0x5ac11881fb08b2) (w 0x4240a3805d0212 0xbc20a805d01ca 0x66c101419d8e6a 0x1f0a0cdc1db0166)))))) (q (q (q (q (q (w 0x17420e88890c82 0x2cc06e82050212 0xe0c25d819d0336 0x474441419d8e6a) (w 0x46c25141fb90de 0x414070880b082b 0x20d222cc6e103f6 0x1cf6194873782da)) (q (w 0x178a3a2c6c30bf6 0x1cf43a284998932 0x23343c547458d86 0x12623a6c32902da) (w 0x1b0c3a2874d01d2 0x8c40b689668933 0x205a39ec6c30e7a 0x39c39e47458312))) (q (q (w 0x11640ce849903b6 0xe120cec735005e 0x1ce4260891b0fda 0xc422d8521049e) (w 0x28c0ce83830976 0x28e0ce89270d86 0x93e286811b094d 0x46c22f83e90965)) (q (w 0x24fc12780310d12 0xbc0ce89270146 0x259a051c3830976 0x614336419d8652) (w 0x19c0d083cb05be 0x11d21c2c16f0576 0x136224cc47907d2 0x19b605788850c56)))) (q (q (q (w 0x11d42f184110b45 0x66c31e85e508ee 0x168e3368195015e 0x1a260cd863d08f1) (w 0x19b42d18195015e 0x41a2d1c02f0146 0x16aa39ac0af03f6 0x1cf61c188c304ca)) (q (w 0x1d3629782650a09 0x2bc0cd863d0ba5 0x168c19a873d0eab 0x168e051802f032a) (w 0x11dc23a87910bc5 0x1de62fc822c8e7b 0x28c2fd862b0e79 0x167c4af859f0b46))) (q (q (w 0x1b2c41a45fb8b46 0x1b0c0b5819d0ef7 0x1e2e2d1845e833b 0xca42bd816d1061) (w 0x39c39b47ab8d86 0x1cf43d5878b0b5a 0x17ec2d186c3033a 0x1cde3158734833b)) (q (w 0x11e23bdc16b0ef5 0x5b41e383e50e8a 0xca44af43e58ef6 0x1b0c2fd819d07ca) (w 0x10840bd419d8b46 0xfa42a8417b8aae 0xe0c19a817b08be 0xe0c2d1819d09fe))))) (q (q (q (q (w 0xbc2cf882882f7 0x19fa0cec17b124e 0x2bc3818489023a 0xf961c180310a1a) (w 0x1cf41fe8353122d 0xfa41c285810afa 0x1cd21fec3290af6 0xff422f45a38fda)) (q (w 0x5ec0ce83e5124e 0x20321fec02f0146 0xe1423c82b70f0a 0xff422f83290af6) (w 0x6741f289270d86 0x28e01780a302f6 0x28c0cec335002d 0x1b12051c17b005e))) (q (q (w 0xe162d3817b86a6 0xf96245805109b1 0x176c30c86170a45 0x149429580a70166) (w 0x17c1ea852287fb 0x13dc33e83fd0212 0x1a8c1f243fd805e 0x198c1fe8119020a)) (q (w 0x202c2e7802f1016 0xf960178873005e 0xec401787230cc5 0x19b41f282650a02) (w 0xf9413285ab005e 0x92c06b43e58706 0x38431343fd845e 0x18fc38e847489b3)))) (q (q (q (w 0x37408144f78946 0x136437084f68b57 0x18f4381800e89ef 0x13dc0ca80af0336) (w 0x12ec0ca8754801f 0x116227bc383066a 0x13dc00784598e6e 0x13de0b587d8801f)) (q (w 0x3e017800f07c9 0xc425382070381 0x2bc38186648383 0x14342da83830382) (w 0x7060178031001e 0xf9601883830b79 0x173c39a80cb0981 0xf940e0824f022a))) (q (q (w 0xbc00785b50a1a 0x136423c400f8062 0x16ac23c41c18166 0x99428281c10c7a) (w 0xc4007852f0a36 0x10c0c1400f805e 0xf962d2852a8383 0x11ec15e87af0795)) (q (w 0xf94213852d0382 0x12a419d85e50a62 0x20320e0c5e501d2 0x11f411682b70db6) (w 0x76c1ea852301ce 0xcec36181c10012 0x93441141c18952 0x70408784c31016))))))) (q (q (q (q (q (q (w 0x202c2e741c18952 0xff40b380d687cb 0xbc1f281c081af 0x12020e0c00f0146) (w 0xf9644b8641040e 0x241ea883f0955 0x3c0088897040e 0x76c3bc43d58382)) (q (w 0x6ac01783d50c32 0xf5600780110382 0xf5407480e70c31 0x12ec0078011005e) (w 0x210425043d58706 0x28c1ea81150236 0x59c46843d58382 0x17e4117822d02e2))) (q (q (w 0x3c0e080110356 0x76c09041678146 0x17e40b8c22f045a 0x440e081ab02ce) (w 0x4220b3c0e5001e 0x1d242b943fd8846 0xf562e783d48a0b 0x38406e80cf08fd)) (q (w 0x7040b3811507aa 0xaf4242858282cf 0x24008858b107a 0x160a0e0c167001e) (w 0x18ac25b43d5884e 0x11e40b882330ede 0xbc297800f0382 0x39c23c41c182ce)))) (q (q (q (w 0x7042d5c0e9090b 0x21dc1be416782ce 0x10ac29687dd0a46 0x1904245805108be) (w 0x5c053859f0a1a 0x17d41a984188383 0x81c250845f0f42 0x7041f2891b112e)) (q (w 0x167c1c1802f0976 0x2bc0b3800f0022 0xee43ad834e8383 0x4240288065007a) (w 0xdf63d6850e80a3 0x1202028c1c100a1 0x12a20e0c5cf0bfa 0x173c2fe83e58da2))) (q (q (w 0x47408d81c08833 0x14601780510832 0x14401786a30bc9 0x81c34381028383) (w 0x4ac232442b912e 0x42094c1270252 0x3c0e080510856 0x16f62e784a28857)) (q (w 0x704215811b0d46 0x43c254405180a2 0x33408384c3015e 0x38c02841c18072) (w 0x17d600786cc8857 0x10ac2fa80df0251 0x1282028c16700a2 0x162a215c0cd015e))))) (q (q (q (q (w 0x167c22f85f58852 0x1440b3851b001e 0xca4378857a80a3 0xd4c3be840c82cf) (w 0xb9c21383990712 0x135c45d85230a5a 0x14ac2948531027a 0x5ac11886c303aa)) (q (w 0xca43e2857a8713 0x4f41d180d6881b 0x17e60b588bb078e 0x8cc13881a70189) (w 0x35c09e816b045e 0x103422f85f90a0a 0x91c12586c30712 0x316017816b045e))) (q (q (w 0x1141ec807d0619 0x19c0d082df0b3a 0x15ec0b782bb0796 0xae447c40458652) (w 0xb9c1a9834f057a 0x1ca203ec38b070e 0x67403e422f82de 0xbc062804508be)) (q (w 0x14400780a30706 0x3c22f404581c6 0x5b40ed823080fb 0xa6c03084ee818b) (w 0x15b42bd8383056e 0x3140ce832907d2 0xbc03e83290932 0x8c203ec04500a2)))) (q (q (q (w 0x4a41c4c1230242 0x14b421385308797 0x76c330878887b3 0x141433d813d066a) (w 0x8c446c824b0aa6 0x10360ed80c502e2 0x18413b82ed0e11 0xadc40686a706a6)) (q (w 0xbb6214850e80c3 0x2164030884d06f9 0x1034030c017066a 0x109c2be437d8762) (w 0x15f21d8c0c50af2 0xdf41d885170852 0x28c017807d0796 0x117a03ec04500a2))) (q (q (w 0x114073837d8932 0x15ea1d8c07d001e 0x6744528329070a 0x14ac03e837d0136) (w 0xbc00780450b4a 0x394094437d8762 0xe140738060870b 0xbc022807d06fa)) (q (w 0xdac1a6404580a2 0x179408d85bc80c3 0xbc351862700fb 0x12821bec04500a2) (w 0x70406681150236 0x16921c2c0090e6a 0x1fb426643b1801e 0xec42958475022a)))))) (q (q (q (q (q (w 0x144022837d070a 0x189c094437d805e 0x1cd420a41298d46 0x4a41c280df0bca) (w 0xbc022837d08b2 0xadc0c1404580a2 0x3c22f83290af6 0x4a6022838309fe)) (q (w 0x1b0c2c585f907a9 0xdf62fa851a8307 0x1be42c141838306 0x60c1be8479018a) (w 0x11402880a30252 0xe40b3845e8147 0x169a094c0a3001e 0xca42bd81678e62))) (q (q (w 0x11e404d84ff114a 0x14bc00783830252 0x3e0518045005e 0x28c00785ab06f9) (w 0x168c268400f808a 0x14bc007893f022a 0x3e0178051008a 0x14cc2c682650b49)) (q (w 0x3c2bf8509005e 0x12ec2ed8548808b 0x20f405380af0572 0x241c1863d0ab2) (w 0x146022800f0afe 0x12ec2a4805d0e5d 0x2cc0ca86130212 0x12f422f83830336)))) (q (q (q (w 0x16342bf83e900a2 0x3c0dd8045001e 0x1460598612808b 0x20f421382bd0b0d) (w 0x1422051c0090b22 0x6bc0d5849d0be2 0xdac26a887b034e 0x109415e8595069e)) (q (w 0x14cc051851f1232 0x4a63fd85088147 0x3142c384270b21 0x115c0b882330252) (w 0x14cc02280a3097a 0x1664007858d005e 0x38c022c045001e 0x116022800f0c4a))) (q (q (w 0x28e06e80e10979 0x12743f6891b0979 0x11408a811d09aa 0x3e017800f0a66) (w 0x14b2022c2930a8d 0x1f7a094c52b07de 0x14c1ab41838086 0x1e6339807880a7)) (q (w 0x6ee062816d1129 0xd5e23a83ef09cd 0x15f21bec0ab0405 0x20241e44045808a) (w 0x5bc15d806705be 0xaee2c4845e80cf 0x94a1c2c1b90ba9 0x5f413142538b6a))))) (q (q (q (q (w 0x222a1d8c9590d9e 0x4f40cf426b84d6 0x2441e43c98372 0xf2e42981710086) (w 0x20f21eac66b02e1 0x31606281bb057a 0xefa20ac8cb065d 0x5b439443bf86a6)) (q (w 0x24bc28644598376 0xbc46a82528933 0x13d436185ee84a7 0xbc46a82530b6a) (w 0xd3c1e786ba84a7 0x148c15b849d878a 0x14ac24c812907ea 0x1b0c29885350822))) (q (q (w 0x104413586b68933 0x10441cc83bf04d7 0x145c28e85210a32 0xa9c06143bf8062) (w 0xa3c178876d0556 0xaae04b83130122 0x150c15782b909ce 0xfbc1fa856f096a)) (q (w 0xae415583568977 0x12cc1f88541055e 0xd3c25d856d0af2 0xd4c1028207069a) (w 0x7e411b83870e2a 0xefc15d83bf08be 0xaf435184da8557 0x14841358353069e)))) (q (q (q (w 0x143a135c0310a3a 0x302157c51707ea 0xa3c16381a70cce 0x137c04b83130122) (w 0x2461fa853f0956 0xc4c14782990111 0x14dc2b5856d08ea 0x1adc20883fb0122)) (q (w 0x81c45782af046e 0x8dc35b8715040a 0x127415e82b7055e 0x226140841108be) (w 0x19c1e283cf0871 0x117c1fa8547056e 0x22428e857d046e 0x1264155826b0d86))) (q (q (w 0xadc20a801680cf 0xd4c1a6834f061e 0x12641558067070e 0xbc00788d504a6) (w 0x19e46a802f033a 0x22631d8613057d 0x136a048c33501f5 0x22404b82011166)) (q (w 0x206a044c34f0a06 0x224060c6d90f1e 0xcd401880910e62 0x3c1298067002e) (w 0x22622f88d5005e 0x14615c805106ad 0xd3c1f783f50a86 0xfc402885408123)))))))) (q (q (q (q (q (q (q (w 0x3041a780910af2 0x3c1298067069a 0x5c19a87310112 0x148a028c02f11aa) (w 0x107c2bc406790ee 0x1ccc0a782028113 0x25dc098828f0546 0x8c403c817d0786)) (q (w 0xe240ed80970626 0xd341a7847b02e2 0x1b0c2d68281124e 0x1e407882608123) (w 0x76c118817d013e 0x27c055887c813f 0x16b43ab81710712 0x1440488353124e))) (q (q (w 0x27e0178383001e 0xb6c46584210089 0x156a022c32f0522 0xcd402240ab8656) (w 0xdec1d180210156 0xc3c1a1831b078a 0xa041c18091013e 0x1b0c00780510b5a)) (q (w 0x14449385ad08b2 0x109c25c40458d86 0xec442c4091896a 0x1b0c028800f11aa) (w 0xe1406b409f808a 0xebc0dc84068157 0x1034189800d05e2 0x140c0558389057e)))) (q (q (q (w 0x91c0bd834d069e 0xf642a983d5066a 0x14401788590a0a 0x3c04f80450d16) (w 0x1cc4060834c8157 0x27c05580c50b5e 0x1440078383008a 0x179411d872c808b)) (q (w 0x3a423f84770bc6 0x130a028c0db01ce 0x258204fc53506b2 0x196410f815f1122) (w 0xe0c0418387013e 0x127c172871e8107 0x20c27a80530716 0xfe064803f01b2))) (q (q (w 0x23fa029c03109c5 0x20e2d684db06ae 0x4a4107841106a9 0x117c3cb858903f2) (w 0xfc029808301aa 0x1440ce80510b5a 0xfe022800f005e 0x178c2f2823b1101)) (q (w 0x36c073847f08ee 0x1b0c022802f0d96 0xadc4b94051807e 0x11d447f83f509be) (w 0x20e49386c309b6 0x14d4261809f0d29 0x27e493850d0a62 0x10da055c23b0fc5))))) (q (q (q (q (w 0xfd432c84c509fa 0x2ae05584cd0982 0x249c05587390175 0xfd40b3854a8157) (w 0x25b404f80ab0b02 0x14c041809b01aa 0x1440ce86c30d96 0xfe022802f007e)) (q (w 0x150a028c0e50089 0x20e04483ef07ea 0x114071805308bd 0x1a9a029c05110b2) (w 0xd5a020c0410072 0x114041804101be 0x35412e404180a6 0xd14090878f088e))) (q (q (w 0xec436583c5100e 0x14402083d30d9e 0x3c01786c3007e 0x46c240403f808a) (w 0x2bc2fe8041823a 0x1a8c081807d0832 0x45408d842a808b 0x14601c81c1020e)) (q (w 0x11fa029c08d017d 0x1442f280d1022a 0xfc01786a5008a 0x130c089848a807f) (w 0x8142dc40458fde 0x15617d805480a3 0x40a03ec18f0049 0x113c4164089816a)))) (q (q (q (w 0x68c0d3870c811b 0x234383814300d2 0x5c1c0850f098a 0x10c4380844f05ba) (w 0x1c1ff85f6811b 0x100c1db836903ea 0xe4c37b83bd0762 0x10c400187d1068a)) (q (w 0x194c03486c30cbe 0x9405a81070026 0x19a204dc0d1011a 0x8e413c854b0412) (w 0x57c35980250466 0x1aca04fc50f098a 0x23a40d3827b0466 0x27c1c0851102be))) (q (q (w 0x1a4383809b0dfe 0x3440468107009a 0x2d408180b50192 0x23605a86c711aa) (w 0xa6a04dc237043d 0x1b0c3e8409f856e 0xeb2055c003056e 0x7a205dc14300da)) (q (w 0x3060d181a5029e 0x2a062c16b0461 0x11f206ac87502c6 0x20f206cc0e703b6) (w 0xc52078c00901d2 0x941a8834f06b6 0x4a6199879081f7 0x1c3a0afc399074d)))))) (q (q (q (q (q (w 0xe740998189082e 0x1f241f0416386be 0x1d9c1af839d02c6 0xd7c304807d004a) (w 0xb143d1407d804a 0x38c35641678512 0x1ab20bdc80d01f6 0x59c1f082bd0d4a)) (q (w 0x1f40bd839d02c6 0xe44046802506be 0x11da03ec02506be 0x11e425e84750252) (w 0x1f404686a50bc6 0x4a601283910dce 0x58e22a844f05a5 0x58c07182b901f5))) (q (q (w 0x1f43c3808d0d4a 0x1f609483530d86 0xf407d41298e0a 0x1a9435680e30252) (w 0xcb203ec07d011a 0x9207dc4330742 0xcb2094c07d0f82 0x1f2c15b80fb054e)) (q (w 0x940b1c2f70b9a 0x1002094c12900fa 0x920bdc3a10746 0xc543a0418f8726) (w 0x63c1ad86a50d5a 0x63e0948025011a 0x4240cec1ff0461 0x1a941a586ac8383)))) (q (q (q (w 0x941ad808d0632 0x63c21e835b0722 0x4a4012807d0cbe 0xae438f834e804b) (w 0x1c4c15e834880fb 0x4a615c80f0811b 0xe4a0c7c1110901 0x45c24141e98dea)) (q (w 0x63c25041f9821a 0x8060708478831f 0x17f2107c571051d 0x1bd4496423981c2) (w 0x63a129c30105fa 0x434260418f83f2 0x9422f41f9894e 0x11a4230858e84d7))) (q (q (w 0x1184231858c8503 0x148c08e848c8523 0x9439d42998a7a 0xaae01283868537) (w 0x10425781170921 0xae649184048083 0xaee29183f50a55 0xb1616482cf0d31)) (q (w 0x23fa164c3030729 0xa042ca42d3804a 0xb6e10a85be8503 0xa9632382a50a5d) (w 0x149a151c3d30545 0x151216ec04107ca 0x99a187c54908d2 0x148a18dc8f508d6))))) (q (q (q (q (w 0x11b429a432b904e 0x1fea196c6450b2a 0xa44140432f84ca 0x7140e5844c8503) (w 0x4fe0dc813e838b 0x4820e5c91b0945 0x8cc432429182d6 0x9be139826f034e)) (q (w 0x2282195c32b0a79 0xd2e311834387a6 0xcc21aac0250715 0x9416a4331804a) (w 0xb5e01282d685ab 0x165a1abc0250c81 0x94497437b804a 0x4601280108703))) (q (q (w 0x16ca1c3c0250ec1 0x9438b4389804a 0xe6601285a48717 0x2921cec02512c9) (w 0x9401740a5804a 0x560128014805f 0x3a01fc025007d 0x15cc37a400f804a)) (q (w 0x6f400840258726 0xab416a43a78f76 0xcc21a4c349075b 0x1343f543318526) (w 0x1f6c02b8476875f 0xdfe1bf8564877b 0x134a1dfc3610721 0xb1c2c943e186c2)))) (q (q (q (w 0xfc644b850687cb 0xe52201c70d09a5 0x21342a3440d913e 0x105e43d84d2882b) (w 0x12e220cc2e506a9 0xf7c40c441f815e 0x10ce4ae83548857 0x173c065879308ed)) (q (w 0xfb413540ff81fe 0x2b448d8476886f 0x46420f44398152 0x11da20fc91b0936) (w 0x1aba223c0ad0152 0x12e408c849b077a 0x107e059841f088e 0x12e424d87db088d))) (q (q (w 0x107c269810f0226 0x11360e386bc883f 0x854109c2130d79 0x115620f8102889f) (w 0x44c24d80df0779 0x115408380d109a6 0x32c1de441f883e 0x9f222ac1070206)) (q (w 0x11363ba8813089a 0x1de03b827501e9 0xc144a880f3010d 0x162c14d851c81e7) (w 0x164c0aa80f30482 0x9ec2fb82570d7a 0x151c04583f900ee 0x17402f83bd0a0e))))))) (q (q (q (q (q (q (w 0x1de226877501fa 0x1aba045c46904d5 0x107c2b2845500ee 0x3ce455892680ef) (w 0x3d620f827f0ac9 0xc943b980d10091 0x107c2b286050682 0x3d415085730b36)) (q (w 0x72444f407780ee 0x107c1b0856481eb 0x107c2b280770722 0xbc234859080ef) (w 0x1af40c3802c81fb 0x1bf42fb839501ea 0x162c0e6830512a2 0x134c085849b01fa))) (q (q (w 0x107c2b284b900ee 0x15941d98024805b 0x15cc129802d083e 0x96016841f0aca) (w 0x942c5808b0b21 0xfac03bc02d032a 0x22e012858b0a8e 0xbbc23b871900a5)) (q (w 0x15cc03d808b0782 0x41c0818039005a 0x784493841f0aca 0x151a029c255025a) (w 0xfb41f580110d1e 0x172c1c982c300ee 0x107c2b28573072a 0xb40ca80250b16)))) (q (q (q (w 0x78412a892700a6 0x3b405f4053825a 0x18042c240778722 0xf6c2c58593070e) (w 0x1ec03b87190b36 0x65409681330ae6 0x1594083802d0206 0x7a203bc025083e)) (q (w 0x15cc02980770b96 0x14e016841f0aca 0xfac008863701a9 0x1de096813307da) (w 0x15942b982cb0d91 0x1dc135802d083e 0x16442348053088e 0x162c0168573032a))) (q (q (w 0x1fe2012c6f3004a 0x2bc016405381c2 0x76403d865080ef 0x13a203dc391072a) (w 0x1af40f680bd0026 0x54432a80bc8117 0xcfc19e808b025e 0x1dc083810300f6)) (q (w 0x94227827d04f2 0x96016841f0aca 0x126a016c3030de9 0x134c19f81110592) (w 0x15942b9837506da 0x1de0128531083e 0x107c2b2811107c1 0x1ee24d80250a62))))) (q (q (q (q (w 0x1ea045c43901fd 0x1440c840bd8fb6 0x141c2dd81ab04da 0x1c0c06e8099009a) (w 0x111c23b81070206 0x1e4c23383eb017a 0x1ec04584d30476 0x9429880770b26)) (q (w 0xcc040890080a3 0xbe40828107088e 0x1594028854700be 0x9aa019c07b083e) (w 0x1a62028c54707d6 0xe5438c82cf0766 0x1594019858b060a 0xce03d8573083e))) (q (q (w 0x24ca03bc6010b59 0xcc20f85650ae6 0x134c166879c80f7 0x1c6403d849b0222) (w 0x159401983910ae6 0xe4c0128531083e 0x344019841f0aca 0x1ec24d811109a6)) (q (w 0xef2019c0250a62 0x2434283407b812e 0x20601882650a3a 0x126c08684d304d6) (w 0x119c01984b9022e 0x151a045c0250a62 0xa7404583f90e4e 0xdbc3fe82ff0592)))) (q (q (q (w 0x126c20f85650ae6 0x12e408684d3022e 0x2f601285310066 0x25442c583ed0115) (w 0x126c20f8565017a 0x14c401984b9022e 0x11c421b408b804a 0x164c1ba89510b16)) (q (w 0x107c2b280810116 0x43426981170936 0x9429880330972 0x1740a387028117) (w 0x134c040808b0022 0x12e408b849b021a 0x20601285310066 0xcc25c810d07c1))) (q (q (w 0x107c2b280250a62 0x11c06680f68117 0x3cc0688060808f 0xc640238081017b) (w 0x22c1c982ff064a 0x43424d84d31252 0x14c401984b9022e 0x15cc20f8565004a)) (q (w 0xce4268564804b 0x412023c3190179 0x1ee067884f00f6 0x1dda040c44b0865) (w 0xdc04085650e32 0xd3c15b82b300f6 0x15cc484824d01e6 0xde0678333004a)))))) (q (q (q (q (q (w 0x184040c7cf0459 0x11c01b85ad049a 0x9244844037819e 0xe4c0194037806e) (w 0xb042a383790b16 0x216441c82b70566 0x942b98037124e 0x202019c0470666)) (q (w 0xde12688ab01b6 0x162a023c2650715 0x16c42984081912e 0x22e01882650a3a) (w 0x107c173847106a9 0x2fe3588858817b 0x2f42a383190f9a 0x22c13583330642))) (q (q (w 0xfb423883230642 0x8cc103826c817b 0xcf422285910972 0x11c40d580bd0aca) (w 0x2f619183210116 0x164423680bf04d5 0x16141f9808b0632 0xc8c05e858b0db2)) (q (w 0x1e5c135408b8642 0x2fe11d832e817b 0x1b72066c35f06fd 0x164206ac2a1053a) (w 0x1bec44940db88d6 0x22e2076c5730d7a 0xbac16b40f383b6 0x3f601f853281ef)))) (q (q (q (w 0x76c09181fd0bb9 0x47e073811e81ff 0x2a099c36104c1 0x61e0b586e90dda) (w 0x17920c8c03d01e1 0x2d440580b30846 0x202c08280310a1a 0x6ae018850d016a)) (q (w 0x8c40ed84230245 0x72607283cb02fa 0x143407281ab0205 0x1c42341ab8062) (w 0x11cc47a40078016 0x4dc09881350a52 0x19343b482a48017 0xbdc00541d9865a))) (q (q (w 0xa841c9400b82f6 0x19340ec832d06be 0x18443bf864c83b3 0xa9419681d90016) (w 0x5dc02180f08017 0x3c61bc87128087 0x13416a41778632 0xcb414680f083b3)) (q (w 0x193417e838d0016 0x3c621e864c8017 0x2a0f0c6090659 0xe340f080f10632) (w 0xdc4281400b8c9a 0x1934005839281e3 0xa94326832d06be 0x2c3d9832c8017))))) (q (q (q (q (w 0xd7c453400b8c9a 0x10e021817483c3 0x52016c54f0059 0x7c2ad855908c2) (w 0x3d41ca4175802e 0x43c2a6830512a2 0x18842638215095a 0x1bf42fb827d0482)) (q (w 0x3d60ba81cd127a 0x1534182840d12a1 0x73607a85250236 0x18ac3c982390ba5) (w 0x7b6256817503d3 0x91448441cd839a 0x5960ba81cd02ca 0x594263810d03d9))) (q (q (w 0xba07ac0f50a4a 0x7c0b2c55b08c6 0xea400fc0f50aaa 0x25c01686e281eb) (w 0x15c02585d3010e 0x55408281030bfa 0x131c087854d0c0a 0x854256827b0482)) (q (w 0x3d431081c704fa 0x1fa016c01f127a 0x37402585d300ae 0x1534302802d01c2) (w 0x55426384ad021e 0x9ec13e8241042a 0x24f407a8621038e 0x7a4256401f803e)))) (q (q (q (w 0x7c2928017021a 0x17f441d884e805b 0xb4263801f002e 0x5c01684c7019e) (w 0x1d2c36f401f803e 0x251c2478113098e 0x173a016c01f0a9a 0x18a401685d30072)) (q (w 0x251c2478113098e 0x1e6a016c01f0a9a 0x41c009860d01d6 0x131c01680ad0206) (w 0x47408989470a4a 0xb600f848f0a9a 0x4c0678653002d 0xb405681070206))) (q (q (w 0x41c00986528097 0x131c0888525015a 0xb400f848f0096 0x33c34d87be8027) (w 0x188423489548097 0x83402bc559005e 0x149412f827b04f2 0x12b408584c7022e)) (q (w 0x21e00f848f0026 0x21c049820d05b1 0x131c025883b020e 0x12b408b810b0a4a) (w 0x7c24780030026 0x131c12b81648027 0x123c32984ad0216 0x17642aa802d003e))))))))) (q (q (q (q (q (q (q (q (w 0x12e106827d02a2 0x12b401582810029 0x24c49c84c70216 0xb400f848f0096) (w 0x8341048056802b 0x5600a827b04f2 0x12e1d987fd0c29 0xefc1b980b90ee5)) (q (w 0x34c31581030ba6 0x45c08884ad098e 0x4c00a80170a4a 0x4e00f848f005a) (w 0x24cc1b6833f0591 0x7e0b6826e802b 0x9aa016c16d0d9d 0x1bd41a3405787e6))) (q (q (w 0xc043d44087851e 0x2b61fa826a8127 0x1a2205cc233043d 0x50c09e881d03ce) (w 0x3ae0a185aa81a7 0x34c07581c90211 0x50c1ea40d38286 0x26410040eb81a6)) (q (w 0x584115814301d6 0x18bc242409981a6 0x4f42b880990df6 0x2660a180eb01a6) (w 0x34e0d280390845 0x67c0a581811039 0x40a075c09903ce 0x692075c0eb044e)))) (q (q (q (w 0x88c23c80f580d2 0x264075820303b6 0x43e42980eb8c7a 0x76c11487b108f1) (w 0x20942c7414b8c7a 0xce403480c10cde 0x12dc116858d0b56 0x52c1018205032a)) (q (w 0x15c42aa810f02da 0x30607580990b16 0x67c11186710815 0x102a0a5c1d50c72) (w 0x1a42d441559182 0x88c07a416582aa 0x754096814b02ca 0x6141e3815481eb))) (q (q (w 0x20740b0819f0302 0x75404c86c301ea 0x18f40ed847903ae 0xe74412867081eb) (w 0x5b40b0832901d6 0x30407a8203021e 0x16ac06240998132 0x26405980b508f2)) (q (w 0x3040ff80988183 0xafc2f581228133 0x30401e86ec8183 0x4b41ef87f0807b) (w 0x31619a82aa8183 0x1592075c35f124d 0x164207ac36b082e 0x1f5436c410f88c2))))) (q (q (q (q (w 0x48e17a82f10c22 0x1f400e880d024d 0x7636e88ad056e 0x162a03ec2b70da9) (w 0x1b0c3cb83e90d9e 0xfac16a412d8afa 0x53c0f586bc8297 0x21620aac27b04f2)) (q (w 0xd94147870b006e 0x1ec02440378ae6 0xacc147831f0d92 0x249c45585ad0042) (w 0x8601b857306ca 0xde2b983770699 0x213203dc24d01f1 0xadc2c585470b5e))) (q (q (w 0x9403d88590db2 0xcc35f8565063e 0xdc010831d1072 0x1b02010c57306ee) (w 0x3440308021050a 0x1e3c0e2894c8043 0x1d7424382e70a36 0xce172836b10b2)) (q (w 0x121c28d8379071d 0xcc13b82e905d6 0x14541b58859051e 0xacc3d1403385ca) (w 0x96c22240378512 0xcc28787d5003a 0x216401b828f05ca 0x1fa00ec36b0a2a)))) (q (q (q (w 0x16c01380ab036e 0x96c3a18391061a 0x1b6422285e101de 0xadc3ea87cd069e) (w 0xdac28a8037051e 0x1b640c983068067 0xcc1b58515006e 0x1f941a4405b90b2)) (q (w 0xc1c18481c5004e 0x7422980ef0722 0x178419180330a1e 0xa3c02d831d069a) (w 0xdac28a8859006e 0x1afc183407b825e 0xd0c03d846480ff 0x16c191807f0826))) (q (q (w 0x145401b828f0f6e 0x16e42c803306d6 0x1ee4a681530b81 0x16643b780a10811) (w 0xdac22b838f090e 0x53c21685c90466 0x203a03fc25b02a2 0x21203fc07f01a2)) (q (w 0x12426d802703b2 0xd3c18f8313055a 0xdac22980d100c2 0x143c010842904b6) (w 0xa3c00e807f0066 0x16c28a8859006e 0x761b580210852 0xa3c00e80d1053d)))))) (q (q (q (q (q (w 0x14541b58859006e 0x1e6200ec0210852 0x9e1b5801d050a 0x10ec1b580d101f1) (w 0xa140f181f1004e 0x1bb2019c199003a 0x402024c45303b2 0xb54127804d015e)) (q (w 0xb9c0248011065e 0x172412d86f7090e 0x143c019823304ae 0x20e415682b70786) (w 0x9c1e9851b01a2 0xdac0108429003a 0x114c22b844b10b2 0x5242d4401d885a))) (q (q (w 0xeea010c16d0342 0xd52013c33d067e 0x166c44f4033866a 0x16e0d984ea8093) (w 0x1860eb83c9033e 0xf4203fc59f04d5 0x9940d54085816a 0x14c402385068143)) (q (w 0x108c08240478b16 0x21604281db01c2 0x2ae1dc87590ac5 0x1742077c16d078d) (w 0x1d4207cc06f0c6a 0x1e0408141018062 0x2cc0d681048293 0x40627c81010206)))) (q (q (q (w 0x53e0508451005d 0x39430941018202 0x1bc0c6814682a3 0x596037810682a7) (w 0x1bc0a380b50d51 0x143a0b2c10102ca 0x5d60b280310c62 0x5d403486e109bd)) (q (w 0x40401881650a1e 0x5d431b863082eb 0x59428781010316 0x136428741758062) (w 0x2d405984df0062 0x4060b2810102ea 0x241440e846904cd 0x59614081f70416))) (q (q (w 0x1dc20bac2f30d71 0xc8418c82810b4e 0x17b40ba82890646 0xc3c09882810c96) (w 0xaa440e4175805e 0x616140864b0416 0x61423482a904cd 0xbc140864b0416)) (q (w 0x1184279417582ea 0x164a0c6c267030b 0x58c324410f821e 0xba0b1c175005e) (w 0x82c18d41938c92 0xbc0cac5d90c9e 0x58c3e0817502c6 0x82c472416382ea))))) (q (q (q (q (w 0x58c0ba85d90c9e 0xbc230854882eb 0x58e0b181750a96 0xd411e818503b9) (w 0x173c25a4035831a 0xd9c3eb4175821a 0x11dc0368158830b 0xa3c0f7822d01ce)) (q (w 0x1a820acc1e303ca 0x6662818713063a 0xc9c09c81e50ced 0x4e62d6819910b2) (w 0xbc40ac81830e35 0x4fc003415983c6 0x195c23b806d0dd6 0x564209831d0dc6))) (q (q (w 0xd9c0ac406d8a06 0x141409c806d064e 0x21b2036c8590b5a 0x1bc0d14139844e) (w 0xd3c1c2813d057e 0x1af40dc81390a06 0x16b403684450496 0x1b4222413990b2)) (q (w 0x21642d68139048e 0x94062855680db 0x1b41a9835f0aca 0x1b62d6844b0b22) (w 0xc42c80e50cb9 0x1a3440f40c5800a 0x22c061831f011e 0x56c1da828f0c22)))) (q (q (q (w 0x84401480b10406 0x22e22584e08053 0x255c20384190ac9 0xa404882070116) (w 0x10c07680c5030a 0xbc06083d91082 0x442d685050896 0x22e42c845700da)) (q (w 0x3040a0804301d9 0x216403685ad0116 0x3c40a080288117 0x10c2b284b901da) (w 0xf6442083350672 0x22c01785570182 0x442d685050896 0x164442c845700da))) (q (q (w 0x6741fe84768053 0xd7c35880e509e2 0xfc06085650086 0x112c2c880250052) (w 0xa603685ad10b2 0x40a045c5d71095 0x39440a8043033a 0x1b401485ad10b2)) (q (w 0xc25f86848053 0x394225803f0cea 0x1844036859110b2 0xd7c2b283630a0a) (w 0x11da014c5ad0052 0x1ac32e406d81d2 0xc05a806b8212 0x412047c0e5000a))))))) (q (q (q (q (q (q (w 0x23c42c40c380d2 0x31606c8476811f 0xa4047844b001d 0xad440d877081db) (w 0x3b42b2835f069a 0x3a406b812f0052 0x23c0c580c50a0a 0x1b2062c5ad10b2)) (q (w 0x92c35e406d81ce 0x162c1a980cc81db 0xf41a740cd804a 0x135c34f80cd056a) (w 0x240b580d70462 0x1b401485050b5a 0x115c0628011011e 0xc4c0f1403d90b2))) (q (q (w 0x11dc1a6809d11b2 0x16b4047806d007a 0x59c220406d90b2 0xa42d6806d0ee2) (w 0x23ac31583368053 0xd4c23b80250b0a 0xa42a985ad06be 0xa642c808f007a)) (q (w 0x242004c00901b1 0x115c058803d8ec6 0x16b412183d90466 0xa4213858710b2) (w 0x80c112806a80db 0x24093814100da 0xa4213824b11be 0x1ae42c85ad048e)))) (q (q (q (w 0x90c1ec80e502e9 0x109c2d6824d099e 0x702036c8590052 0x1b403580e90846) (w 0x2164004824b0086 0x1d4c04840098b5a 0x112c00482050422 0x90c1ec823308ae)) (q (w 0x133c123824b11be 0x109c42c85ad049a 0x76c1be40098052 0x88c07f865c8087) (w 0x49c0588203044a 0x1ae09e82110086 0x10c035816b01a5 0x237c004813d0422))) (q (q (w 0x91c01484270496 0x1b401e88590b5a 0x90c1ec823308ae 0x109c2c388590b5a) (w 0x2d408440098052 0x10e07280c2807b 0x1ae42c80090ced 0x23c27380e90795)) (q (w 0x109c42c806b03b6 0x5fa004c0090052 0x59400540298746 0x1b61f580f680d7) (w 0xfa047c1950015 0x195c046403f88d6 0x24623880be811b 0xf8a024c7bb0091))))) (q (q (q (q (w 0x5ec34c40b182f6 0x31620d8100817f 0xb12066c0e50795 0x2c07e40d38506) (w 0xd601a800a81af 0x206cc0e1030d 0x11b4135400187ea 0x3de0b681a081e3)) (q (w 0x362069c28b01a5 0x62434040d980c6 0x92c12385f281fb 0x49e0d7869681ff) (w 0x64c017808f0c95 0x23c0498394811f 0x632049c02f0502 0x9e413d82090386))) (q (q (w 0x250c04941398502 0xd6c2bb8093851e 0xd7c140846106ba 0x24a09fc08f005e) (w 0xd741ad813f0aea 0x23c017835f0502 0x4fe0de840c8127 0xaf41a280890bc5)) (q (w 0xd40b986a5079a 0xe542ec80490386 0x11842bb843d027e 0xa0404986c306b6) (w 0xd6047802f06be 0xaf41a280890979 0x6f40b986a5079a 0x4e402481dd0386)))) (q (q (q (w 0x10f436183950bb2 0x24c01a857506b6 0x23c017835f0502 0x189434881d0806b) (w 0x203c046836901a2 0xc6414486f7076e 0xe442ec813903ba 0xd401782810f4e)) (q (w 0x21a024c08f0aea 0x18141c8816305a2 0x12423085770056 0xbc14080350dee) (w 0xffc0fa402b811e 0x294279818b0bee 0xedc01583690d86 0xd41c985d90dee))) (q (q (w 0xbc02484610502 0x3942e2402b811e 0x12423085770056 0xae01a808f005e) (w 0x18243d382fd02ed 0x22dc30540498d72 0x82c37b804900d6 0x58c16886b90722)) (q (w 0xd4047802b005e 0xbe12189448057 0x147a01ac24f0a25 0x1482024c4a7040e) (w 0x1ae32c84c10476 0x15fa02dc1b900b5 0xf32043c54907ea 0xd52014c3c50052)))))) (q (q (q (q (q (w 0x4d423240898232 0x72046c1370262 0x249c004836b10a2 0x249c1b38036811f) (w 0xac00b40378012 0x24e1b5825c802f 0x132429381110921 0xfa42b64045808a)) (q (w 0x4661fa84aa814b 0x1eca09cc29302bd 0x454254413f8e32 0x13220a0c4a1095e) (w 0x354147410d821a 0x1ec0e740d58f9a 0xb943f5407b929a 0x374034847482b3))) (q (q (w 0x140431e8103020e 0x56e01885170142 0x27a044c2e90111 0xcc2af415f8192) (w 0x2ea019c5510afe 0x3cc09240038006 0x25c09040bb879a 0x4a405d822706a2)) (q (w 0x25e00482b7105e 0xadc41781210175 0x18b404b80950012 0x49204ac009012e) (w 0x159204bc3cd10d6 0xd8401f85690842 0xf1421f8261047e 0xd3c0b880790d86)))) (q (q (q (w 0x25c0b681690056 0x20bc15b80950252 0x121a03cc0e50012 0x48440680eb007e) (w 0x20bc0048599056e 0x1b0c1e6409580f2 0x2540048097856e 0x234361807c812b)) (q (w 0x1e604a80790012 0x1ffa03ec145078d 0x2362ff80d902d6 0x414313806909b5) (w 0x2ee034873e812b 0x1b5a04ac6a30129 0x1f60b6807d119a 0x1e542be87eb0aad))) (q (q (w 0x134037805d0a8e 0xf601e80cc81d7 0x13dc42180eb0211 0xfec22d8457008e) (w 0xac018851d0462 0x1a40318476808f 0x3340428630819b 0x1474050850703b6)) (q (w 0x11e01580470062 0x3ae01880e50a39 0x1a0c35e4047808e 0x20dc0be8673032e) (w 0x1a1432e82310336 0x404168867709ee 0x141c3fa80470b16 0xc428e802b0142))))) (q (q (q (q (w 0x55c0ac840681e7 0x6e409e804d0406 0x92c42186bd0212 0x2364116823101b2) (w 0x4042b9857d01e6 0x1474023858b0aae 0xac05085070062 0x3ce018851d01ca)) (q (w 0x16c01e82230341 0x15cc0ed81d7019a 0x3ac07980310a3a 0x141a01ec0470b16) (w 0x9ac01ec03d029e 0x16e4308476808f 0x3ae19d80251099 0x3ce1d986f50c29))) (q (q (w 0x11da02bc0570b09 0x4961e088610c2e 0x14c4103811b07e1 0x17c45641298056) (w 0x24743f3413d8012 0xaac1a98057056e 0xf417d8055027a 0x14c408d800b0a0e)) (q (w 0x4a42c5833b0056 0x4f6005804680ab 0x8cc21788a90b25 0x2420e876f081e) (w 0x1542a383f9027a 0x81c19d81290b16 0x14c425c8507007a 0x4f202ac5910056)))) (q (q (q (w 0xfdc2be41298056 0x1e4094413d8a0e 0x1d20a2c547027a 0x46c04485a1016e) (w 0x141c02782e90352 0x126c01585310016 0x13e25c8055028a 0xac298800b0b41)) (q (w 0x81c2c840558a0e 0x126c08b805500eb 0x15601585310972 0x94005803d04e5) (w 0xe4a044c02b0a62 0x69c0278565081a 0x13c2b283050112 0x94283808100aa))) (q (q (w 0x12e403a802b0a62 0x1da027c02b0a62 0x9e0048719004e 0x156027857301e5) (w 0x941b0809109a5 0xac29880550b16 0x9c1c885930a0e 0x15cc027813d0252)) (q (w 0x4f409480270f66 0xd42013c573009e 0x10ac1314055875a 0x1f6c02d407580f6) (w 0x15202dc04f0f26 0x147203bc861062a 0x1dc07280d10806 0x151c2f488a307f2)))))))) (q (q (q (q (q (q (w 0x13c013800b024a 0x16c24d81a905ca 0x13e283802b0a62 0x8ec28e890909a5) (w 0xac2988233046e 0x16c3c1849a80ef 0x940058507007a 0x1de03b802b0a62)) (q (w 0x15942c883350aad 0x1d42c58357004e 0x13c01380250aca 0x16c24d80770b26) (w 0x2402b40278056 0x141c015800b004e 0x36c0234027807a 0x9e43078212809f))) (q (q (w 0x14202bc02705b6 0xf405a847701f2 0x1462c58471004e 0x41c08180cb0199) (w 0x9c32d801d00a2 0x33444e8476803b 0x146013880501ba 0x7402dc02b0a61)) (q (w 0x1b2a00ec23300a2 0x7431380758d86 0x3ac2c8401d804e 0x1ee402851c80ef) (w 0x1fd2040c3990b15 0x9c23b882b01ba 0x246034889a8113 0x232044c0270112)))) (q (q (q (w 0x9c4298408d8ae6 0x3760df858a816f 0x22401380910119 0x1e5c03ac08900ea) (w 0x5540de87b48113 0x43c121860f04f6 0x2402380270016 0x151a03ac0750112)) (q (w 0x6f405b4089815a 0x15cc0af408d834e 0x3ae12380ec815b 0x1094015809b0a61) (w 0x3b64a687968137 0x236013803d0119 0x15cc17a83430f2d 0xf74151834281f3))) (q (q (w 0x8cc2b980ed01f2 0xddc209844881db 0x15f207cc2f505e2 0x3e4087c54707ea) (w 0x6cc35e857307fe 0x1e5a07cc0270372 0x65c17041258f1e 0x4941bb87a5025a)) (q (w 0x6cc35e810f0ae6 0x1e5a092c0270372 0x196c07c812507a6 0x8cc07681bd0a62) (w 0x164c10b8027043e 0x4f616980ed8136 0x2c01381bd04f5 0xf1205cc13d0172))))) (q (q (q (q (w 0x53402686c3075a 0x1fc40048453004e 0x253417281230a8e 0x241e9857310fe) (w 0x1e3c1af80f48247 0x6cc0dc85310d7a 0x2409181a7037a 0x26c2c980270172)) (q (w 0xf400e82708173 0x164c298800b0172 0xf9c16940f58136 0x162c07a80090b0a) (w 0x3d600581a70172 0x26c2c9825102a9 0x9c0da81b10d7a 0x1af4128870f01ea))) (q (q (w 0x4f601381b50362 0xe2402bc0570971 0x9a442a80b90b16 0x6c435e82510b22) (w 0x164c01380f5036a 0x3d409e85650136 0x87a05cc09b0b26 0xfa4023401d803a)) (q (w 0x1ea023c58b0afa 0x32401380090436 0xf4078407b8466 0x7c492851c81e3) (w 0x7e0128027007a 0x162c01280790829 0xe0c2d789270246 0x1744ae40f5809e)))) (q (q (q (w 0x11dc2a3809d00aa 0x67c118801b00f2 0x5b40c8886d009a 0x13c00480f501ee) (w 0xb9c06e401b804e 0x156168802712ba 0xf4039827110a9 0x69c06d8025004e)) (q (w 0x74a039c2330036 0x2760c0812f047a 0x27435e81b5016d 0x94013803d07f6) (w 0x60411981a701b6 0x162a039c01b00e6 0x36c0128073011a 0x5b4429801b0466))) (q (q (w 0x1ce0278009004e 0x1af403b825100ad 0x14c42c581b1036a 0x9c01e8271011a) (w 0x6c0d380db004a 0x15e0278073124e 0x2e203bc04f00f6 0x9403b80570432)) (q (w 0x1cc28e801b009e 0x57401185dc80af 0x38c06f80b908ee 0x1bc26e809f015a) (w 0x147402b8547056e 0x13c004801b00e6 0x6e01280270ae6 0x162c0de887b0a61)))))) (q (q (q (q (q (w 0x9c04b854707d6 0x6c3cb81a70036 0x13e3cb801a8047 0x94163812d0b25) (w 0x5740d3805b0036 0x49202bc0250172 0x6c1e9825901f2 0x9c0dc81b30d7a)) (q (w 0x16e0de853107ca 0x1ce12280cf1009 0x9c03a863d00a1 0x3ac07285b680a3) (w 0x6cc35e807300a2 0x14601381bd0372 0x1442c583e90af9 0x5441ee40518036))) (q (q (w 0x6c013807500a2 0x9c03780ac80a3 0x13c028851d00ae 0x151c02a835480e7) (w 0x2a42ab833700e6 0x15606d8383004a 0x8c2c5805b09a5 0x4242a3819707d6)) (q (w 0x9401380550c26 0x15c06481a70036 0x8e02780510a3a 0x32401180cd0209) (w 0x9c028851d00ae 0x3b400e85928047 0x5b428e80ad0136 0x1bc30e815d08a6)))) (q (q (q (w 0x1e5c01180270036 0x43c00d401d8036 0xd7c3c7401b803a 0xa143a781e0803b) (w 0x1ae403e89268047 0xf4c01180be804b 0x15cc17b80bd0047 0x1594015800b007a)) (q (w 0x1e404080790036 0xac005857d007a 0xac0788530809f 0x15f4027854707ea) (w 0x23c12e40518b22 0x24016834b0f1e 0xc04345836d00a2 0x6c2b280270ae6))) (q (q (w 0x2016c02b0d86 0xc5c00a84b90672 0x14e4276828f0616 0x13c2a3857d0ae6) (w 0xb42c8855705ca 0x2400d85650c02 0x1e8c156837a8003 0x15941af8001050a)) (q (w 0x155c14982e50036 0x162c02785470afa 0x2c01e826b005a 0x13c2a383f50056) (w 0x1e342c540018afa 0x8c2c883330972 0xd7c392838f0e32 0x15cc00080510012))))) (q (q (q (w 0x1b0c2be801b0aca 0x601585310016 0xf2437d80e50fe9 0x3bc0b6807d07ae) (w 0x9c2b98009124e 0x11a011c0010d86 0x9e011802b0016 0x151a016c0230251)) (q (w 0x15f43cb83f50736 0x12e4103801e808f 0x9ac3cb80470e32 0x159401e85730b22) (w 0xac298800b0036 0x601180010b26 0x401382f70111 0x15f400d8565007a))) (q (q (w 0x6011802b0016 0xb41fa85cd0a8d 0x6c2b280010afa 0xac005857d0102) (w 0x72a000c023007a 0x50402084310fda 0x464259401b84d2 0x2e015800a803f)) (q (w 0x9aa011c2f705bd 0x76c25e40278016 0x200406c402d8186 0x5b41188575005a) (w 0x5b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,1053956124741853319),(3,8412526041763293757582),(4,1917051),(5,129),(6,1026919682631073939),(7,131950388969569),(8,11677450286),(9,704545),(10,1139536065151049873),(11,1523798),(13,1008889883777048600),(14,1139543212648308917),(15,113259899117592),(16,1058448728514699406),(17,1085491219147604110),(18,72544220164529618775564411),(19,8188182590),(20,1058470170803470504),(21,193),(22,1058448728514576504),(23,9334921798841533825192),(24,516155),(25,1008876692120928288),(26,8265006138415116664865),(27,13758840955),(31,8993579105),(33,12550791303),(34,1008911880117420065),(36,837753097937174585),(37,1085492869622636697),(41,129205167079563),(44,8670811983992216232071),(48,72846193189350567685996710),(51,113262583144512),(53,1135009371148263485),(54,508950193299922958),(60,1695867),(62,9298240006267967332527),(63,1080959576671469630),(65,15705161839),(66,12550824087),(67,13825409135),(69,72846193360505497414140073),(71,12483534971),(72,1058448728514551943),(73,76472712416300919709663404),(74,102266326695994),(76,131953946124400),(80,12885418031),(81,102814740168824),(82,15368855663),(85,1080987069696835665),(88,9298244509318241820880),(93,1433735),(96,139104395591853),(97,11745312903),(98,4464575984432314523670),(99,810742502202245148),(105,16175046861),(106,1058471271321952460),(107,105562109648960),(119,1062978719843836079),(121,132506453811353),(125,9298244509316631060680),(126,1135037413930401981),(127,1139535512979595432),(128,639039),(134,8264843959344669401113),(143,842264949942206598),(144,94018043199622),(147,4169256928722756567057),(149,99515601338502),(153,76170628665955890754912428),(156,36574249303445074409611343),(159,1139536065151467673),(163,96217402032266),(164,95667847512110),(165,508950743660183566),(169,129206509232279),(173,105563183431743),(188,4612231017210392829981),(199,702645114417717281),(205,102816686661779),(206,102815746965655),(213,12885426239),(221,8670811983991410868358),(239,102816753819818),(252,6862891440529069260833),(253,7084337934513203847201),(263,1080980472493310064),(270,837748703783444496),(272,131953878491194),(279,129207784300683),(328,842269349062525062),(330,9298244509316563935374),(331,1085481323207188614),(332,8265069192107898028065),(341,576514084792107040),(343,113262180819002),(348,72846488431801645016768544),(349,113262583472192),(353,1026942225639629000),(357,139103523578009),(366,1008911879848984609),(369,932356185352691847),(374,927843786075037774),(392,16980418785),(404,16108044399),(405,8265069192108703334433),(408,463919145969901590),(421,1139543212648104124),(427,508960090112655377),(448,70376462598203),(459,1008905284121591897),(467,1085493417230188590),(469,36574175502955780592230438),(471,644071377401937999),(472,9335137998015013798062),(484,132502896591017),(488,102816350814342),(490,846779546028163206),(536,1187975),(558,138552290541679),(567,1026923530787553437),(570,80273610948710),(572,1080944184179867760),(575,702641815480746012),(579,123157785567328),(585,810742502202146832),(593,684627416971264024),(594,1080966173405634672),(606,80273610948728),(621,837749804301860922),(623,927821796849270862),(626,125903880405126),(633,1135006073687965820),(645,102262836756595),(660,864790096045736000),(688,8633918497494601515146),(701,16107815023),(724,1058448728514674830),(727,123157785567321),(733,102266258858047),(737,1085497268139466959),(739,1139543212648317130),(742,132506252411087),(743,1261721),(745,80273610948694),(751,837755852756664378),(753,1134987379708313724),(754,864771402066083904),(755,1008886590141939808),(760,1058442681200550027),(766,10335953035),(769,7822338331537795268742),(771,13825335343),(772,16980418780),(777,113811198787734),(779,1695883),(780,4868253719796054703968757376999456),(781,16980385946),(783,563016481593065532),(792,12550586510),(793,7084252354570109820987),(801,139103322128538),(814,1053955572838318218),(825,102816753819802),(828,1532054),(834,1053957775351300234),(835,10134568984),(837,139104395583661),(841,10067533966),(846,5608467799828595417175),(848,1053963273312518348),(849,1261715),(850,147),(853,7084401006900703273116),(855,1286286),(858,123155705282656),(865,227),(871,1139543212648317098),(873,72846488503903778604712080),(880,1532051),(882,139104060407989),(884,842269349196808334),(887,1433739),(893,1026923531391565992),(897,11745280145),(904,129758144053387),(912,7600923328665922953231),(914,139103993348301),(917,680091928083611711),(931,1085496717913743495),(934,1080969475363045439),(943,927844337978490958),(945,4464404833902377828377),(946,4612122903329330561056),(947,15101190349),(949,1139543212648308937),(960,95667646185518),(969,10268844167),(975,123159127646304),(989,16175112368),(990,788210208669253766),(992,139104395993295),(997,119310971953354),(1005,1187979),(1006,129206508961931),(1012,1253518),(1014,1286291),(1018,1058448728716075162),(1024,102816485294234),(1025,139100771664029),(1045,98416425255046),(1047,1695879),(1057,11476852874),(1058,11745337483),(1060,7084252339176946802713),(1061,8892375604000980631728),(1062,508960090113040416),(1067,864793391291850816),(1070,11745280135),(1072,1253523),(1075,837754752641056826),(1078,842269899086971035),(1089,96217066496016),(1090,12550586507),(1091,7084360467906450227263),(1100,1058470170803527855),(1110,129206576603278),(1112,95667712892974),(1119,125359426347162),(1136,846779546028318867),(1139,15704383535),(1145,128655343706227),(1147,54408008319310178454085665),(1149,98967590600806),(1153,132502896590993),(1160,11745312913),(1166,129206576603271),(1167,12953542813),(1168,9297996781647895527547),(1170,562985691509096480),(1171,16912957563),(1181,4612194960923368480800),(1189,1286294),(1192,132506252443793),(1210,9297969755651815989363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb401ec0690145 0xf435184bc805b 0x12a201ec06900c6 0x2c1c0401b8036) (w 0x11e00582728083 0x10d2027c00b0555 0x2c00740518016 0xce0058032801f)) (q (w 0xa3a005c00b00fd 0xa4158820f014a 0x179a014c3290af6 0x15603480630dc2) (w 0x40c02f80cb0089 0x15ec0134057820e 0x1461e7805080b7 0x22fa02fc35902f1))) (q (q (w 0x454289407381a2 0x43203ac50d0982 0x212429340778236 0xd7c00dc01b00ee) (w 0x31a03bc02b06d6 0x179a03dc4930226 0x1fe031806903f6 0x14d2040c0df10cd)) (q (w 0x14fa044c06b0c66 0xe7c1fa80290b86 0xe8c1d0828d050e 0x4dc098813511f6) (w 0x9a046c975004e 0x234000409792ea 0x23609a8131026e 0x10c350813307a9)))) (q (q (q (w 0x394015888701de 0xc4080851505a2 0x4c41cf8137011a 0xe8c146828b026a) (w 0x1e4c272408d8622 0x23dc03d88610fb6 0x157409a8131026e 0xe8c1d2844304ae)) (q (w 0xfdc1d3409b811a 0xa34143839f0052 0x4dc098813511f6 0x13e1cb804e813b) (w 0x157409a8131026e 0x18241a9809b011a 0x110c09a81370126 0x24e30483a3074a))) (q (q (w 0x4543048353009d 0xe94221824d0996 0x14a4046855d0746 0x4dc0988093005e) (w 0x1d9428a402f826a 0x1eec00881a701de 0xfbc01483f70ade 0xe8c1468287073e)) (q (w 0xbc279808d0aba 0x4dc098813511f6 0x4dc0178096809f 0x24e00081350262) (w 0x4dc04e804f0a51 0x13e04981350262 0x14fc08e82fb0925 0xa41fa85290802))))) (q (q (q (q (w 0xe7c09b88fb013a 0xa3409a8131050e 0x2342ae83a30742 0x24840134029809e) (w 0x4d40988137123e 0x180a014c029005e 0x1ec43087930fb6 0xa1c09b802911ee)) (q (w 0xa3414581350262 0xa6027808d0aba 0x12c42498793007d 0xa4294811b023a) (w 0x157409a8131026e 0xa62ba804f011a 0x221c2ba8043007d 0xa401885150056))) (q (q (w 0x4c409b808d0aba 0x1ac2864029826a 0xa4006402f8112 0x13e01482c2801b) (w 0x1bea035c0291095 0xa4165407b8052 0x1e01480068113 0x12a046c02908dd)) (q (w 0xa400a404b8052 0x22e014808a802b 0x4fa030c02900c1 0xa407940938052) (w 0x26e01480d4812f 0x6ea014c02900e5 0x1ce0a1822f023e 0xbb428583ab002d)))) (q (q (q (w 0x1b0c229813b00e6 0xfec0078486813b 0x1aba04fc9270c36 0x213408e80751106) (w 0x10a428684870b5e 0x63c02481268147 0x2d43818093043a 0x115c00280a3011e)) (q (w 0x10a4015850d05da 0x1649386c30e4a 0x1426d80df013d 0x16361822f0852) (w 0xfec0a582e50049 0x6ea012c04d0d86 0x10c04fc22f0ebe 0x226415685a9004a))) (q (q (w 0x9604e80050d86 0x12341ab83350059 0x14f429d809f00b2 0x200c2d4802b0656) (w 0xb60b683fb00fa 0xb40a5805d0155 0x16a4156804d004a 0xfec04e80051132)) (q (w 0x26428d40058d86 0xb61a286e4804b 0x843748801000d 0x62c005402182da) (w 0xac012874c8017 0x2ec04040258062 0x6ac2dd8031012a 0x10e44280318056)))))) (q (q (q (q (q (w 0x13ea02cc6310061 0x10c01580a10e56 0xac05084fb0526 0x3842e788b10202) (w 0xac05085010062 0x39401580a10292 0x19e401840438062 0x6740b5865c80fb)) (q (w 0x66c08082d10fea 0x1f40ff80310086 0xc2021c03101ca 0x256061808181ca) (w 0x2cc0f982910461 0x254040803100b2 0xac02180a109f6 0x18c35185d280b3))) (q (q (w 0x13ec04a808100b2 0x40202cc02b0142 0x1ac02a409d80da 0x4e424b40558062) (w 0xc4c02a8025013a 0x40416882930d0a 0xfc02e804d00b2 0x340ab8095007a)) (q (w 0x10c04080310ce6 0x65c09080b302b6 0x5ac0b080950056 0x96000803102da) (w 0x1a1c23a80c50979 0x9408480a70166 0x204018809502d6 0x204082402580b2)))) (q (q (q (w 0xec3c0807c807b 0x9401580a1007a 0x8c40f98102804b 0x10c0188081004a) (w 0x20c013c027004b 0xee1fb80268063 0x16a01ec329004d 0x940234043804a)) (q (w 0x460128010808f 0x2a026c0250ec5 0x239c013400b804a 0x15603c8026804b) (w 0x157a02cc16f0e21 0x16e2958495023a 0x63c245810b0985 0x1f6481801080d7))) (q (q (w 0x42040c1bf0021 0x8400840958366 0x1600280108043 0x9a04ec84d05d9) (w 0x81c492409f8442 0x8dc02882b88143 0x6bc02340518822 0x28e4938026808f)) (q (w 0x972052c50b004d 0x741a586ab0182 0x108404f401d8ed6 0x2a642b8026813f) (w 0x42023c0470911 0x3ec01140038006 0x1312011c2f7052a 0x1c9436940ad87ea))))) (q (q (q (q (w 0xfac2b140b787a6 0xa9c05840b98a7a 0x2b605684cc8163 0x5b4008405f80be) (w 0x2f60a180108177 0x1c2034c0690021 0x68c00840718316 0x3060dc8010817f)) (q (w 0x42031c0630021 0x1bc008405d80ba 0x30e0cb801080df 0x42062c7bd0021) (w 0x220c00840c78d16 0x32e30980108193 0x42066c1470021 0xa5c00840cf85c6))) (q (q (w 0x356381801081a3 0x4206cc8e10021 0xf2400840db90da 0x3861ea801081bb) (w 0x42075c18b0761 0x62c2b040ed8be2 0x3c6488801081df 0x42003c0070021)) (q (w 0x26400840f38fea 0x18603080108133 0x4207ac1530021 0x24400840f7908a) (w 0x3e614880108123 0x4203fc07f0021 0x164008407380e6 0x3ee42e801080b3)))) (q (q (q (w 0x1f72008c6ef0021 0xac054406580ca 0x1fe03f80c48153 0x17341c980d30135) (w 0x11c28d409b85ee 0x23c04981f8808f 0x33a01bc0370852 0x22b406883c507fe)) (q (w 0x14aa049c06f056e 0xdc493403b8076 0x32e06f80ca806f 0x41a067c8f3004d) (w 0xf2068c06f01ea 0x34600080d111e6 0x185c06680cb0189 0xe001806f80de))) (q (q (w 0xc361809301a1 0xc03c800a8007 0xac01d80028017 0x1442c0403b80f2) (w 0x157c17b80010f82 0xfdc28b857f007e 0x1e4005800300aa 0xb94019403b8076)) (q (w 0x1d1c001805507ee 0xec48e800b0076 0xe03c8003004a 0x45425e87ed09a9) (w 0x15a012c0d7007e 0xce41785e70166 0x19441780250136 0xee001800b0056))))))) (q (q (q (q (q (q (w 0xe4c3e580b1009d 0xcc17b85cd0f82 0xec4178617004a 0xe015800b0006) (w 0xd403a85df0b9d 0x24ec2f1400b8056 0x16bc04e403388f2 0xc2bd8003004e)) (q (w 0xd42528042806b 0x2bc06a40358006 0x2e424380268077 0xd60008003006a) (w 0x11c29080890091 0x10e0208035013e 0x11e001857b0152 0x11d426f869d0661))) (q (q (w 0x29c05a80b301c6 0x11c06a80f10076 0x5e0008003002e 0x179201dc0b501f5) (w 0x11e35287db0862 0x122c390806700d9 0xac2978523008e 0x5430c40478006)) (q (w 0x10c425e84db0066 0x11c01586a50fb6 0x15ec0218035002e 0x400b80470006) (w 0x4020800a802b 0xc2bd80150862 0x2ac1d787e88017 0xac14c82dd00b6)))) (q (q (q (w 0x2c00a80130006 0x2a401b80268017 0x5400580030af6 0x1ac254400b8002) (w 0x1a4c0904013831e 0x2f403e80ed1086 0x2c040805d017e 0x5e04180ce802b)) (q (w 0x42200ac003002a 0x210c0608007005a 0x1b3c02c80b70186 0xc06383d30b8e) (w 0x17c22e40078016 0x28c15780870f3e 0xb605780031296 0x21c22e80a1003d))) (q (q (w 0xc01582bb055e 0x1c0168927004e 0xc00b80150d86 0x2c07580a2800f) (w 0x1c00186070d86 0xc30380ce802b 0x249a003c007002a 0xa401388f3003a)) (q (w 0x56003800b0056 0x5e001802b0575 0x2b400f82350099 0x2c04b8003055e) (w 0x5400b80070052 0x1e00a8003010e 0x32402581170945 0x3dc062807f0bca))))) (q (q (q (q (w 0xec005802b0fda 0x215c00b8026802b 0x44406440178056 0x44352847f018a) (w 0x1c00a80170076 0x181c04780268023 0x1ad200ac0030022 0x173c0228431007e)) (q (w 0x942b3802b0036 0x10c42e787e90072 0x1c01580450036 0x25c0054017802a) (w 0x1f6c2f1401b802e 0x1dc017861f0d4a 0x2c015895106a6 0x1c015801b0026))) (q (q (w 0x4a00dc017002a 0x2c0158431012e 0x4400186068017 0xc00d80a48007) (w 0x1c00a80170016 0x1e12380038002 0xa005c0bb0005 0x39c001401181d2)) (q (w 0x5607280028027 0xa00bc22b0005 0x92c001401b8462 0x7e0ef8002803b) (w 0xa012c07b0005 0x36c001402981b2 0xbe0708002805b 0xa019c0ef0005)))) (q (q (q (w 0x3cc001403580a6 0xe60468002806f 0xa01fc0990005 0x214001404181fe) (w 0x11603080028087 0xa023c0910005 0x1cc001404981f2 0x1361e880028097)) (q (w 0xf2001c0210005 0x10436740218012 0x114361804a807b 0x80a020c00b006e) (w 0x7c0958047017a 0x9400b803d04c2 0x44009802d012a 0x2c06e80390082))) (q (q (w 0x24018400b8056 0xa2005c00b0023 0x2006c00d003a 0x157c0138009000a) (w 0x2c01f800f0af6 0x132000c03b00de 0xc01b806900c6 0xc4c060808a8007)) (q (w 0x163218007001a 0x8c07e80c30809 0x6c3b38049000a 0x20bc30b802f009a) (w 0x82000c00105ee 0xc2002c0150006 0xc00480050002 0x10c01a4001802a)))))) (q (q (w 0x185c41580328007 0x210c08140058002 0x642fe804d0036 0x1c2003c103020a) (w 0x41400c80010006 0x6a000c0070206 0x6430b882b1086 0x608281030002)) (w 0x6400240038022 0x40018103020a 0x2a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h80 h91 h95 h97 h109 h111 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u123 (R u91 Z1387 91) 123),(R (R Z2906 u119 119) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z401 u80 80),(R u34 (R Z1729 u2 2) 34),Z3895,(R Z401 u80 80)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2054,(R Z4028 u115 115),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1113 82),(R u63 Z2399 63),(R Z4157 u115 115),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1472 u157 157),(R u63 Z3125 63),(R u65 Z129 65)⟩,⟨Z498,(R u98 Z1836 98),Z3918,Z498⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z4064,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1529,(R (R Z3224 u125 125) u128 128),(R u65 Z238 65)⟩,⟨(R Z614 u80 80),(R u98 Z1932 98),Z3945,(R Z614 u80 80)⟩,⟨(R u91 Z951 91),(R (R Z2273 u107 107) u124 124),(R Z4108 u115 115),(R u91 Z951 91)⟩,⟨Z1222,(R Z2726 u181 181),Z1222,Z1222⟩⟩,⟨⟨Z336,Z1552,(R u63 Z3265 63),Z336⟩,⟨(R u79 Z658 79),(R (R Z2009 u111 111) u119 119),(R Z3996 u107 107),(R u79 Z658 79)⟩,⟨Z1051,(R u109 Z2359 109),Z4136,Z1051⟩,⟨(R u82 Z1319 82),Z2802,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1421 91),(R (R Z2933 u59 59) u185 185),(R u65 Z28 65)⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),Z3902,(R u1 Z421 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2059,(R Z4032 u124 124),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R Z2459 u176 176),Z4161,(R u82 Z1120 82)⟩⟩,⟨⟨Z175,Z1490,(R u63 Z3137 63),Z175⟩,⟨(R u79 Z539 79),(R u98 Z1840 98),Z3925,(R u79 Z539 79)⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),Z4072,(R u82 Z902 82)⟩,⟨Z1190,(R (R Z2616 u59 59) u179 179),Z1190,Z1190⟩⟩,⟨⟨(R Z296 u66 66),Z1534,(R Z3229 u128 128),(R Z296 u66 66)⟩,⟨Z618,(R u98 Z1942 98),Z3952,Z618⟩,⟨(R u82 Z997 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4112 u124 124),(R u82 Z997 82)⟩,⟨Z1226,(R Z2749 u119 119),Z1226,Z1226⟩⟩,⟨⟨(R u79 Z343 79),Z1606,(R u63 Z3269 63),(R u79 Z343 79)⟩,⟨(R u109 Z664 109),Z2020,Z4008,(R u109 Z664 109)⟩,⟨Z1058,(R u109 Z2364 109),Z4140,Z1058⟩,⟨(R u82 Z1328 82),(R u63 Z2811 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1428 91),Z2966,(R u1 Z99 1)⟩,⟨(R u65 Z441 65),Z1746,Z3909,(R u65 Z441 65)⟩,⟨Z791,(R Z2089 u45 45),(R Z4054 u107 107),Z791⟩,⟨(R Z1154 u151 151),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z4165 u121 121) u124 124),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1499 u95 95) u125 125),Z3194,(R u65 Z221 65)⟩,⟨(R u91 Z546 91),Z1881,Z3933,(R u91 Z546 91)⟩,⟨(R u82 Z909 82),(R (R Z2195 u59 59) u171 171),(R Z4076 u121 121),(R u82 Z909 82)⟩,⟨Z1210,Z2652,Z1210,Z1210⟩⟩,⟨⟨(R u79 Z328 79),Z1539,(R u63 Z3236 63),(R u79 Z328 79)⟩,⟨(R u109 (R u79 Z648 79) 109),Z1958,Z3957,(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z1008 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4118 u107 107) u115 115),(R u82 Z1008 82)⟩,⟨Z1231,Z2755,Z1231,Z1231⟩⟩,⟨⟨Z349,(R Z1630 u160 160),(R u63 Z3273 63),Z349⟩,⟨Z716,Z2040,(R Z4014 u124 124),Z716⟩,⟨Z1069,Z2369,Z4146,Z1069⟩,⟨(R u82 Z1334 82),(R u63 Z2820 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1456,(R Z3017 u124 124),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),Z1799,Z3914,(R u65 Z449 65)⟩,⟨Z795,(R u98 Z2145 98),Z4060,Z795⟩,⟨Z1161,Z2499,Z1161,Z1161⟩⟩,⟨⟨(R u65 Z231 65),Z1510,(R Z3201 u190 190),(R u65 Z231 65)⟩,⟨Z595,(R u109 Z1893 109),(R Z3937 u121 121),Z595⟩,⟨(R u82 (R Z916 u66 66) 82),Z2233,(R Z4097 u121 121),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,Z2700,Z1215,Z1215⟩⟩,⟨⟨Z332,Z1545,(R u63 Z3244 63),Z332⟩,⟨(R u109 Z653 109),Z1988,Z3982,(R u109 Z653 109)⟩,⟨(R u82 Z1012 82),Z2345,(R (R Z4122 u107 107) u124 124),(R u82 Z1012 82)⟩,⟨(R u91 Z1264 91),Z2787,(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨Z385,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3633,Z385⟩,⟨(R Z720 u80 80),Z2046,Z4022,(R Z720 u80 80)⟩,⟨Z1074,Z2375,(R Z4153 u115 115),Z1074⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u63 Z2826 63),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u91 Z1388 91) u95 95),(R (R Z2907 u119 119) u128 128),(R u65 Z24 65)⟩,⟨(R Z403 u80 80),(R u98 Z1735 98),Z3896,(R Z403 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2055,Z4029,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2435,Z4158,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1478,(R u63 Z3126 63),(R u65 Z130 65)⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z3921,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z4067,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1530,(R (R Z3225 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z615,(R u98 Z1936 98),Z3946,Z615⟩,⟨(R u91 Z960 91),(R u109 Z2307 109),Z4109,(R u91 Z960 91)⟩,⟨Z1223,Z2736,Z1223,Z1223⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1557 63),(R u63 Z3266 63),(R u79 Z340 79)⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z2010 u111 111) u119 119),Z4000,(R u109 (R u79 Z659 79) 109)⟩,⟨Z1052,(R u109 Z2361 109),Z4137,Z1052⟩,⟨(R u82 Z1322 82),Z2804,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1423 91),(R (R Z2934 u59 59) u185 185),(R u65 Z29 65)⟩,⟨(R u65 Z434 65),(R u98 Z1740 98),Z3903,(R u65 Z434 65)⟩,⟨Z788,Z2060,Z4033,Z788⟩,⟨Z1129,(R Z2460 u176 176),(R Z4162 u121 121),Z1129⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1495 u95 95) u125 125),(R u63 Z3139 63),(R Z190 u66 66)⟩,⟨(R u91 Z541 91),(R u98 Z1841 98),Z3928,(R u91 Z541 91)⟩,⟨(R u82 Z903 82),(R u98 Z2163 98),(R Z4073 u115 115),(R u82 Z903 82)⟩,⟨Z1191,(R (R Z2619 u59 59) u179 179),Z1191,Z1191⟩⟩,⟨⟨(R Z298 u66 66),Z1535,(R u63 Z3232 63),(R Z298 u66 66)⟩,⟨(R u79 Z645 79),(R u98 Z1943 98),Z3954,(R u79 Z645 79)⟩,⟨(R u82 Z998 82),(R (R u109 Z2324 109) u111 111),Z4113,(R u82 Z998 82)⟩,⟨Z1227,(R (R Z2750 u119 119) u125 125),Z1227,Z1227⟩⟩,⟨⟨(R u79 Z344 79),Z1607,(R u63 Z3270 63),(R u79 Z344 79)⟩,⟨Z703,Z2021,Z4010,Z703⟩,⟨Z1063,(R u109 Z2365 109),(R Z4141 u115 115),Z1063⟩,⟨(R u82 Z1329 82),(R u63 Z2814 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1432,Z3010,(R u65 Z115 65)⟩,⟨(R u65 Z443 65),Z1763,Z3911,(R u65 Z443 65)⟩,⟨Z792,(R u109 Z2097 109),Z4056,Z792⟩,⟨(R Z1155 u151 151),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4166 u121 121),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R Z3198 u190 190),(R u65 Z225 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u109 Z1886 109),(R Z3934 u115 115),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u82 Z910 82),Z2223,(R Z4077 u124 124),(R u82 Z910 82)⟩,⟨Z1212,Z2670,Z1212,Z1212⟩⟩,⟨⟨Z329,Z1540,(R u63 Z3238 63),Z329⟩,⟨Z650,(R Z1979 u167 167),(R Z3958 u121 121),Z650⟩,⟨(R u82 Z1009 82),Z2329,(R Z4119 u107 107),(R u82 Z1009 82)⟩,⟨Z1234,Z2781,Z1234,Z1234⟩⟩,⟨⟨Z353,(R Z1631 u160 160),(R u63 Z3274 63),Z353⟩,⟨Z717,Z2042,Z4016,Z717⟩,⟨Z1070,Z2370,(R Z4148 u121 121),Z1070⟩,⟨(R u91 Z1370 91),(R u63 Z2821 63),(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1457,(R (R Z3092 u59 59) u188 188),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),(R Z3915 u121 121),(R u65 Z450 65)⟩,⟨Z796,(R u98 Z2148 98),Z4061,Z796⟩,⟨Z1167,(R (R (R Z2538 u97 97) u115 115) u121 121),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z232 65),Z1516,Z3221,(R u65 Z232 65)⟩,⟨Z600,Z1894,(R Z3938 u124 124),Z600⟩,⟨Z917,Z2242,(R Z4103 u107 107),Z917⟩,⟨Z1216,(R Z2721 u181 181),Z1216,Z1216⟩⟩,⟨⟨Z333,Z1546,(R u63 Z3245 63),Z333⟩,⟨(R u109 Z654 109),(R (R Z2005 u111 111) u119 119),Z3986,(R u109 Z654 109)⟩,⟨Z1021,(R u109 Z2356 109),(R Z4123 u107 107),Z1021⟩,⟨(R u91 Z1273 91),Z2788,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z386,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3706,Z386⟩,⟨(R Z721 u80 80),Z2047,(R Z4023 u107 107),(R Z721 u80 80)⟩,⟨(R u82 Z1103 82),Z2381,(R Z4154 u115 115),(R u82 Z1103 82)⟩,⟨(R u91 Z1381 91),Z2859,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R (R Z2909 u119 119) u128 128),(R u65 Z25 65)⟩,⟨(R Z404 u80 80),(R u98 Z1736 98),Z3899,(R Z404 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2057,Z4030,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R Z2456 u176 176),(R Z4159 u121 121),(R u82 Z1115 82)⟩⟩,⟨⟨Z139,Z1479,(R u63 Z3128 63),Z139⟩,⟨(R Z510 u66 66),(R u98 Z1838 98),Z3922,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),(R Z4068 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1532,(R (R Z3226 u125 125) u128 128),Z244⟩,⟨(R Z616 u80 80),(R u98 Z1937 98),Z3949,(R Z616 u80 80)⟩,⟨(R Z966 u115 115),(R u109 Z2311 109),Z4110,(R Z966 u115 115)⟩,⟨Z1224,(R (R Z2747 u119 119) u125 125),Z1224,Z1224⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1562 63),(R u63 Z3267 63),(R u79 Z341 79)⟩,⟨(R u109 (R u79 Z660 79) 109),Z2011,Z4004,(R u109 (R u79 Z660 79) 109)⟩,⟨Z1053,(R u109 Z2362 109),(R Z4138 u121 121),Z1053⟩,⟨(R u82 Z1323 82),Z2805,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1425 91),(R (R Z2938 u59 59) u185 185),(R u65 Z31 65)⟩,⟨(R u65 Z437 65),(R u98 Z1742 98),Z3906,(R u65 Z437 65)⟩,⟨Z789,Z2063,Z4050,Z789⟩,⟨Z1140,Z2472,(R Z4163 u124 124),Z1140⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1496 u95 95) u125 125),Z3177,(R Z191 u66 66)⟩,⟨(R u79 Z543 79),Z1852,(R Z3929 u107 107),(R u79 Z543 79)⟩,⟨(R u82 Z906 82),Z2181,Z4074,(R u82 Z906 82)⟩,⟨Z1192,(R (R Z2620 u59 59) u179 179),Z1192,Z1192⟩⟩,⟨⟨Z300,Z1536,(R u63 Z3234 63),Z300⟩,⟨(R u79 Z646 79),(R u98 Z1944 98),(R Z3955 u115 115),(R u79 Z646 79)⟩,⟨(R u82 Z1000 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4115 u107 107),(R u82 Z1000 82)⟩,⟨Z1228,(R (R Z2752 u119 119) u125 125),Z1228,Z1228⟩⟩,⟨⟨Z345,(R Z1628 u160 160),(R u63 Z3271 63),Z345⟩,⟨Z704,Z2031,(R Z4011 u121 121),Z704⟩,⟨Z1064,Z2367,(R Z4142 u115 115),Z1064⟩,⟨(R u82 Z1331 82),(R u63 Z2815 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1437,(R (R Z3013 u121 121) u124 124),(R u65 Z117 65)⟩,⟨(R u65 Z446 65),Z1779,(R Z3912 u115 115),(R u65 Z446 65)⟩,⟨Z793,(R (R (R Z2114 u97 97) u107 107) u121 121),Z4058,Z793⟩,⟨Z1156,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4167 u124 124),Z1156⟩⟩,⟨⟨(R u65 Z226 65),Z1503,(R Z3199 u190 190),(R u65 Z226 65)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u109 Z1887 109),Z3935,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u82 Z912 82),Z2229,Z4078,(R u82 Z912 82)⟩,⟨Z1213,Z2692,Z1213,Z1213⟩⟩,⟨⟨Z330,Z1541,(R u63 Z3239 63),Z330⟩,⟨(R u109 Z651 109),(R Z1982 u167 167),(R Z3959 u124 124),(R u109 Z651 109)⟩,⟨(R u82 Z1010 82),Z2341,(R Z4120 u107 107),(R u82 Z1010 82)⟩,⟨Z1235,Z2782,Z1235,Z1235⟩⟩,⟨⟨(R Z378 u136 136),Z1643,Z3327,(R Z378 u136 136)⟩,⟨(R Z718 u80 80),Z2043,Z4018,(R Z718 u80 80)⟩,⟨Z1071,Z2371,(R Z4150 u124 124),Z1071⟩,⟨(R u91 Z1375 91),(R u63 Z2823 63),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1470 u157 157),(R (R Z3094 u59 59) u188 188),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),(R Z3916 u124 124),(R u65 Z452 65)⟩,⟨Z797,(R u98 Z2151 98),(R Z4062 u121 121),Z797⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1527,Z3222,(R u65 Z233 65)⟩,⟨(R Z612 u80 80),(R u109 Z1898 109),Z3942,(R Z612 u80 80)⟩,⟨(R u91 Z948 91),Z2262,Z4105,(R u91 Z948 91)⟩,⟨Z1217,(R Z2722 u181 181),Z1217,Z1217⟩⟩,⟨⟨(R u79 Z334 79),Z1547,(R u63 Z3246 63),(R u79 Z334 79)⟩,⟨(R u79 Z656 79),(R Z2006 u111 111),Z3988,(R u79 Z656 79)⟩,⟨Z1023,(R u109 Z2357 109),Z4134,Z1023⟩,⟨(R Z1286 u121 121),Z2793,(R Z1286 u121 121),(R Z1286 u121 121)⟩⟩,⟨⟨Z395,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3794,Z395⟩,⟨(R u79 Z761 79),Z2051,Z4025,(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),(R u63 Z2388 63),(R (R Z4155 u115 115) u121 121),(R u82 Z1107 82)⟩,⟨(R u123 (R u91 Z1382 91) 123),Z2862,(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1413,(R (R Z2910 u119 119) u128 128),(R u65 Z26 65)⟩,⟨(R Z405 u80 80),(R u98 Z1737 98),Z3900,(R Z405 u80 80)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2058,(R Z4031 u121 121),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),(R Z2458 u176 176),(R Z4160 u124 124),(R u82 Z1119 82)⟩⟩,⟨⟨Z173,Z1481,(R u63 Z3135 63),Z173⟩,⟨Z512,(R u98 Z1839 98),Z3924,Z512⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z4070,(R u82 Z901 82)⟩,⟨Z1182,(R (R Z2615 u59 59) u179 179),Z1182,Z1182⟩⟩,⟨⟨Z275,Z1533,(R (R Z3227 u125 125) u128 128),Z275⟩,⟨(R Z617 u80 80),(R u98 Z1938 98),(R Z3950 u107 107),(R Z617 u80 80)⟩,⟨(R u18 Z985 18),(R u109 Z2320 109),(R Z4111 u121 121),(R u18 Z985 18)⟩,⟨Z1225,(R (R Z2748 u119 119) u125 125),Z1225,Z1225⟩⟩,⟨⟨Z342,(R u63 Z1568 63),(R u63 Z3268 63),Z342⟩,⟨(R u109 Z663 109),Z2019,(R Z4006 u115 115),(R u109 Z663 109)⟩,⟨Z1057,(R u109 Z2363 109),(R Z4139 u124 124),Z1057⟩,⟨(R u82 Z1325 82),(R u63 Z2808 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u91 Z1426 91),Z2965,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z440 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3907 u107 107),(R u65 Z440 65)⟩,⟨Z790,Z2064,Z4053,Z790⟩,⟨(R Z1153 u151 151),(R (R Z2482 u111 111) u128 128),Z4164,(R Z1153 u151 151)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),Z3184,(R u1 Z207 1)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u109 Z1880 109),Z3931,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u82 Z907 82),(R (R Z2191 u59 59) u171 171),Z4075,(R u82 Z907 82)⟩,⟨Z1202,Z2647,Z1202,Z1202⟩⟩,⟨⟨Z310,Z1538,(R u63 Z3235 63),Z310⟩,⟨(R u79 Z647 79),(R u98 Z1948 98),Z3956,(R u79 Z647 79)⟩,⟨(R u82 Z1007 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4117 u107 107),(R u82 Z1007 82)⟩,⟨Z1229,Z2753,Z1229,Z1229⟩⟩,⟨⟨(R u79 Z346 79),(R Z1629 u160 160),(R u63 Z3272 63),(R u79 Z346 79)⟩,⟨Z705,Z2039,(R Z4012 u121 121),Z705⟩,⟨Z1065,Z2368,Z4144,Z1065⟩,⟨(R u82 Z1332 82),(R u63 Z2817 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1447,(R (R Z3015 u121 121) u124 124),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3913,(R u65 Z447 65)⟩,⟨Z794,Z2117,(R Z4059 u115 115),Z794⟩,⟨Z1158,Z2488,Z1158,Z1158⟩⟩,⟨⟨(R u65 Z227 65),Z1504,(R Z3200 u190 190),(R u65 Z227 65)⟩,⟨Z585,(R u109 Z1892 109),Z3936,Z585⟩,⟨(R u82 Z914 82),Z2230,(R Z4091 u115 115),(R u82 Z914 82)⟩,⟨Z1214,(R (R Z2697 u115 115) u124 124),Z1214,Z1214⟩⟩,⟨⟨(R u79 Z331 79),Z1542,(R u63 Z3240 63),(R u79 Z331 79)⟩,⟨Z652,(R Z1983 u167 167),Z3960,Z652⟩,⟨(R u82 Z1011 82),Z2343,(R (R Z4121 u107 107) u121 121),(R u82 Z1011 82)⟩,⟨(R u91 Z1262 91),Z2783,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z382,(R (R Z1654 u95 95) u128 128),Z3613,Z382⟩,⟨(R Z719 u80 80),Z2045,Z4019,(R Z719 u80 80)⟩,⟨Z1072,Z2374,Z4152,Z1072⟩,⟨(R u123 (R u91 Z1376 91) 123),(R u63 Z2824 63),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1471 u157 157),(R (R Z3096 u59 59) u188 188),(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1828 98),Z3917,Z455⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),(R Z4063 u124 124),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1528,Z3223,(R u65 Z237 65)⟩,⟨(R Z613 u80 80),(R Z1901 u97 97),Z3943,(R Z613 u80 80)⟩,⟨Z949,Z2267,Z4107,Z949⟩,⟨Z1218,(R Z2724 u181 181),Z1218,Z1218⟩⟩,⟨⟨(R u79 Z335 79),Z1551,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u79 Z335 79)⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R Z2008 u111 111) u119 119),Z3994,(R u109 (R u79 Z657 79) 109)⟩,⟨Z1038,(R u109 Z2358 109),(R Z4135 u115 115),Z1038⟩,⟨(R u82 Z1316 82),Z2794,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z400 u80 80),(R u34 (R u1 Z1668 1) 34),Z3868,(R Z400 u80 80)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2052,Z4027,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1109 82),(R u63 Z2390 63),(R (R Z4156 u115 115) u124 124),(R u82 Z1109 82)⟩,⟨(R u123 (R u91 Z1383 91) 123),Z2901,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
