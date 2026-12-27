import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 548875) (lf 65424633258023) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 14026940559) (lf 696397) (lf 68727060930605) (lf 3506557)) (node (lf 50031738707979) (lf 61028331806795) (lf 2039929) (lf 95668115193886)) (node (lf 126455515504774) (lf 118761685827734) (lf 3482023) (lf 15435874371))) (node (node (lf 11208417415) (lf 66524279021593) (lf 128108608643271) (lf 3359079)) (node (lf 14161436819) (lf 118211393151111) (lf 7449927727) (lf 9664225296)) (node (lf 8043618171440365453450) (lf 62128917192783) (lf 136904768684216) (lf 1753123)) (node (lf 129204361715851) (lf 1117012018828214424) (lf 3326251) (lf 1753184))) (node (node (lf 11476787339) (lf 11584834534455804051498) (lf 66528037642281) (lf 3162479)) (node (lf 87421443301511) (lf 14564270217) (lf 65428794531939) (lf 100065759117336)) (node (lf 87421577519247) (lf 63228026200147) (lf 14020102025498824900668) (lf 131953073193006)) (node (lf 11745452175) (lf 68725987057755) (lf 3359035) (lf 827488))) (node (node (lf 113809185431691) (lf 16980091037) (lf 13355938164705535475754) (lf 3309941)) (node (lf 1253401) (lf 1679437) (lf 68727597867123) (lf 95667980976156)) (node (lf 6509764625) (lf 14564368595) (lf 14093888997944969642046) (lf 12482797626)) (node (lf 102816619585683) (lf 1135028616763637916) (lf 3211591) (lf 138554169589866)))) (node (node (node (lf 1204363) (lf 93696104730988573316399126) (lf 16242262243) (lf 3318163)) (node (lf 1812127763) (lf 1745101) (lf 139104396091597) (lf 3408255)) (node (lf 120407194837147) (lf 100949364644900102929432590) (lf 66528306077753) (lf 113260301500446)) (node (lf 7046766631) (lf 53332287332377) (lf 3162391) (lf 16643981379))) (node (node (lf 110511187435657) (lf 16711622839) (lf 127558852821190) (lf 3539303)) (node (lf 10537345173) (lf 1035945575462789254) (lf 62129856946281) (lf 9664462864)) (node (lf 846763051944411276) (lf 62127843418129) (lf 2072795) (lf 16241279011)) (node (lf 4094009387) (lf 12765570287955625000986) (lf 3440943) (lf 16107880560))) (node (node (lf 13624500363) (lf 12685107379) (lf 136905372803303) (lf 3408241)) (node (lf 118207768879239) (lf 58829979623499) (lf 65428660183123) (lf 14362542104)) (node (lf 10671571086) (lf 120410953392339) (lf 16980484285) (lf 102266795671606)) (node (lf 1974447) (lf 68725987057741) (lf 3506491) (lf 16241279072))) (node (node (lf 113810124972175) (lf 4228341791) (lf 15772442827) (lf 3408249)) (node (lf 972878684850667668) (lf 14027432139) (lf 13724918087124272316500) (lf 113260167282716)) (node (lf 811043) (lf 14832836821) (lf 8658034801) (lf 12483035194)) (node (lf 1548467) (lf 6376087631) (lf 3293515) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 958565) (lf 3473761)) (node (lf 5570453523) (lf 43435608825863) (lf 7584211051) (lf 3539327)) (node (lf 120407060603019) (lf 114363102478534) (lf 113643749955258445145505848) (lf 10604027934)) (node (lf 58827831877675) (lf 136903762043093) (lf 3178789) (lf 13825212494))) (node (node (lf 1812062219) (lf 1515673) (lf 127008761233574) (lf 3359083)) (node (lf 30238650343447) (lf 7047094345) (lf 111225898279995991999184976) (lf 131951059927056)) (node (lf 990895282651824268) (lf 114912858316945) (lf 1990843) (lf 11677491246)) (node (lf 1433647) (lf 121510733373595) (lf 3162419) (lf 14630518874))) (node (node (lf 112159850864778) (lf 68723570860077) (lf 131957033582792) (lf 3506545)) (node (lf 118209782145171) (lf 99740291179273090748661770) (lf 13651122103080490516530) (lf 126454038577176)) (node (lf 2080612369) (lf 120410953375891) (lf 1056863) (lf 119858981978166)) (node (lf 32439284424723) (lf 139103053766861) (lf 3350935) (lf 16912449637))) (node (node (lf 113811198697611) (lf 1548473) (lf 1062978719843958954) (lf 3539321)) (node (lf 32437673631771) (lf 14832771277) (lf 16980582645) (lf 10469810204)) (node (lf 56628003282983) (lf 9003002018649834406036) (lf 3187075) (lf 133053390143546)) (node (lf 1515669) (lf 53332555800657) (lf 3457359) (lf 1515669)))) (node (node (node (lf 11208302727) (lf 100617260679318) (lf 108203214782563847118798918) (lf 3162467)) (node (lf 12013723795) (lf 118211393167559) (lf 7449960551) (lf 9663963152)) (node (lf 102815008776331) (lf 113813011087502) (lf 136905574121688) (lf 133051511095326)) (node (lf 90067113590792198824411146) (lf 136903762043033) (lf 3326245) (lf 133054732320846))) (node (node (lf 9597722763) (lf 1531963) (lf 62129454243881) (lf 3539307)) (node (lf 10256524826167014998022) (lf 15638012103) (lf 16175177937) (lf 85772107743256)) (node (lf 4228112411) (lf 132505178579089) (lf 1135040162709586106) (lf 11677728814)) (node (lf 11142328850567594852366) (lf 990912328639266970) (lf 3473719) (lf 131956025983066))) (node (node (lf 25840603750411) (lf 12685107357) (lf 59930565173323) (lf 3424627)) (node (lf 118209782145159) (lf 129207314800843) (lf 16309313747) (lf 136349643374616)) (node (lf 6509813777) (lf 1744981) (lf 974911) (lf 131953610063926)) (node (lf 11289920815357025861650) (lf 139103053652125) (lf 3227973) (lf 136354877866086))) (node (node (lf 113811198828687) (lf 680003) (lf 62129722712109) (lf 3391869)) (node (lf 32437673615379) (lf 14832738445) (lf 8121147447) (lf 133051376877596)) (node (lf 100617059360903) (lf 118211661586583) (lf 3293443) (lf 1753155)) (node (lf 2007189) (lf 106390194929471084095537232) (lf 3293523) (lf 2007189))))) (node (node (node (node (lf 9518817198302440800262) (lf 93696104730989123407855654) (lf 133606435250403) (lf 3473755)) (node (lf 9731940489) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 87421711769747) (lf 100949364644900102929465414) (lf 66528440393833) (lf 100066161770526)) (node (lf 126456052375686) (lf 118211594469526) (lf 3514795) (lf 15704342595))) (node (node (lf 13355901063) (lf 1405154423445192728) (lf 128108608643239) (lf 3408231)) (node (lf 7748434236364146507923) (lf 127007486173319) (lf 7449731119) (lf 113259361976336)) (node (lf 8043618172539877081226) (lf 53331750412305) (lf 1121530463204868280) (lf 14630469667)) (node (lf 102266259726474) (lf 1794139) (lf 3375405) (lf 1753189))) (node (node (lf 13624270987) (lf 11584834534455804051482) (lf 62129453998121) (lf 3211631)) (node (lf 100615985504407) (lf 15638012041) (lf 65428794531923) (lf 102264782405656)) (node (lf 87421510402190) (lf 63228026183699) (lf 14020102025498824769596) (lf 133052584837166)) (node (lf 11745419407) (lf 53332555816989) (lf 3391803) (lf 15435874400))) (node (node (lf 87420906365063) (lf 16980091037) (lf 13355938164705535279146) (lf 3342709)) (node (lf 5972893719) (lf 6241755211) (lf 66528306159701) (lf 100066027552796)) (node (lf 319523) (lf 14832804051) (lf 8658067577) (lf 113262180548666)) (node (lf 133602945163411) (lf 6510338139) (lf 3342663) (lf 133057014022256)))) (node (node (node (lf 9799024774) (lf 101717107957911) (lf 827491) (lf 3375457)) (node (lf 5570224147) (lf 14228750536) (lf 131957302051020) (lf 3441023)) (node (lf 102814874558611) (lf 100949364644899552838074382) (lf 113643749955258445950943320) (lf 14362591262)) (node (lf 7046897705) (lf 66526963769417) (lf 3408159) (lf 16912449603))) (node (node (lf 109960827576454) (lf 12416639129) (lf 127558852821158) (lf 3178857)) (node (lf 117108525703317) (lf 1646665) (lf 62129856946257) (lf 9664503824)) (node (lf 990878240020267148) (lf 62128917192777) (lf 2072763) (lf 16643981347)) (node (lf 7315234859) (lf 12765570287955624935450) (lf 3457327) (lf 16242098290))) (node (node (lf 86321394720907) (lf 12550758555) (lf 132506789404873) (lf 3441009)) (node (lf 118209782161559) (lf 58829979639883) (lf 65428660052019) (lf 119856968712216)) (node (lf 10671538318) (lf 133605092925651) (lf 1139544861982818492) (lf 12214362166)) (node (lf 1974417) (lf 68725987057693) (lf 3522875) (lf 16643981408))) (node (node (lf 113811198713999) (lf 4228309039) (lf 15772442795) (lf 3424633)) (node (lf 972878684850667656) (lf 14832738507) (lf 13724936103172250566740) (lf 14362574876)) (node (lf 1315106069726691362) (lf 16443449557) (lf 8658034785) (lf 126456320278586)) (node (lf 1466517) (lf 6376087583) (lf 3342667) (lf 138554706460786)))) (node (node (node (lf 4765048839) (lf 101167352135846) (lf 1892455) (lf 3490145)) (node (lf 10403094675) (lf 56630151012359) (lf 7584211047) (lf 83572547584016)) (node (lf 120409073885339) (lf 936862535504150670) (lf 136905641238745) (lf 126454441230366)) (node (lf 32438747488267) (lf 119311441764505) (lf 3195173) (lf 126457662455886))) (node (node (lf 5033287691) (lf 2039993) (lf 1908841) (lf 3391851)) (node (lf 30238247673863) (lf 99135754527527676485877768) (lf 13577380161132323242088) (lf 133050571571216)) (node (lf 1302559) (lf 132505178595529) (lf 1925339) (lf 113261375242286)) (node (lf 25841409253391) (lf 14698569931) (lf 3359031) (lf 14630559834))) (node (node (lf 1171471) (lf 68723570860061) (lf 136355080093896) (lf 3539313)) (node (lf 100615985488007) (lf 120410416455883) (lf 13651122102529593851954) (lf 128653061865496)) (node (lf 6509813789) (lf 133605092909203) (lf 1056831) (lf 12214599734)) (node (lf 63225878470707) (lf 121510733389981) (lf 3547567) (lf 128658296356966))) (node (node (lf 96217938911367) (lf 1540280) (lf 1941613) (lf 3187075)) (node (lf 50029859676187) (lf 15906513101) (lf 1135043461982863572) (lf 126454307012636)) (node (lf 30239724199943) (lf 119311441748167) (lf 3195139) (lf 136351925076026)) (node (lf 2007225) (lf 6510321753) (lf 3490127) (lf 2007225)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 108203214782563847118798886) (lf 3195235)) (node (lf 14161207443) (lf 127007486189767) (lf 7449960527) (lf 95667175669776)) (node (lf 120407194820747) (lf 1712209) (lf 136905574121656) (lf 136350046027806)) (node (lf 90068884478223274941366282) (lf 136903762026649) (lf 3162411) (lf 136353267253326))) (node (node (lf 10403029131) (lf 33539064487963) (lf 66527500755017) (lf 3178861)) (node (lf 87421443301523) (lf 14564335817) (lf 16175145169) (lf 86871619387416)) (node (lf 2080563215) (lf 941365585509941392) (lf 2072701) (lf 11677769774)) (node (lf 11142328850567594819598) (lf 1810525) (lf 3506487) (lf 133055537627226))) (node (node (lf 25840603750407) (lf 139100906021021) (lf 59930565173291) (lf 3506547)) (node (lf 6715326495144419672198) (lf 120410416439435) (lf 16309182643) (lf 138548666662936)) (node (lf 1946361873) (lf 5973385299) (lf 909407) (lf 133053121708086)) (node (lf 12282388627) (lf 1135028616763703500) (lf 3260741) (lf 138553901154406))) (node (node (lf 7600842263877932630150) (lf 811075) (lf 68726792478797) (lf 3416479)) (node (lf 50029859659795) (lf 15906480269) (lf 7986896999) (lf 136349911810076)) (node (lf 127005875364007) (lf 118761685926086) (lf 3326211) (lf 14630469699)) (node (lf 1098981675520901268) (lf 1859683) (lf 3342675) (lf 1098981675520901268))))) (node (node (node (node (lf 1138823) (lf 93696104730989123407855638) (lf 15705358563) (lf 3490139)) (node (lf 14026940557) (lf 1679561) (lf 110016824881924623227781164) (lf 3359103)) (node (lf 87421711769739) (lf 100948774286038799349235726) (lf 66528440393817) (lf 102265185058846)) (node (lf 1035927981531652230) (lf 1777753) (lf 3547567) (lf 16107044931))) (node (node (lf 13356032135) (lf 1515703) (lf 128108608413863) (lf 3424615)) (node (lf 86321931657363) (lf 127008023044231) (lf 110620845065368920025317422) (lf 14362476560)) (node (lf 1286173) (lf 62127843434513) (lf 2072819) (lf 786467)) (node (lf 128654538793098) (lf 50033349713947) (lf 3359023) (lf 15436791910))) (node (node (lf 11476885643) (lf 11584834534455803985946) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 118208171548823) (lf 1663051) (lf 64329148555347) (lf 10201096216)) (node (lf 87421510402190) (lf 12470404363979179180050) (lf 14020102025498287898684) (lf 136351119769646)) (node (lf 96218677297294) (lf 68725718605853) (lf 3440955) (lf 15704342624))) (node (node (lf 113809185431687) (lf 4228341815) (lf 13355938164155175485482) (lf 3252619)) (node (lf 101715094462613) (lf 7315497035) (lf 68727329415253) (lf 102265050841116)) (node (lf 352291) (lf 16443416787) (lf 8658067569) (lf 14362820666)) (node (lf 1089973376620322962) (lf 6510338127) (lf 3424585) (lf 136355548954736)))) (node (node (node (lf 2617368583) (lf 101717107859607) (lf 860261) (lf 3408225)) (node (lf 3422773267) (lf 1630279) (lf 138554371817676) (lf 3473791)) (node (lf 120407060603027) (lf 114912858300615) (lf 113643749955258445950943288) (lf 119857371365406)) (node (lf 1400875) (lf 53332287234073) (lf 3490079) (lf 14362984526))) (node (node (lf 109961364447366) (lf 16711622839) (lf 1044962122311188646) (lf 3211625)) (node (lf 1237015) (lf 5436416071) (lf 62129856913489) (lf 126453501706256)) (node (lf 990895282651873428) (lf 62128917192721) (lf 1990891) (lf 100067235512366)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3506479) (lf 16644751480))) (node (node (lf 112710479126669) (lf 846779546229620890) (lf 136904835915977) (lf 3457393)) (node (lf 100615985488019) (lf 50033081278475) (lf 13651122103080490647634) (lf 10201333784)) (node (lf 87421510402190) (lf 118211795902611) (lf 1056887) (lf 113261912113206)) (node (lf 16107552912) (lf 139103053766869) (lf 3244349) (lf 16912449632))) (node (node (lf 96217938911371) (lf 4228309023) (lf 129207851638955) (lf 3449251)) (node (lf 972878684850651272) (lf 15906480331) (lf 16712114419) (lf 119857237147676)) (node (lf 1368103) (lf 14564368533) (lf 8657969249) (lf 128655343566906)) (node (lf 2007219) (lf 6375989279) (lf 3359055) (lf 138555109113976)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 61029942616163) (lf 3514795)) (node (lf 14161191059) (lf 12027628456416746422278) (lf 7584211023) (lf 85771570872336)) (node (lf 102815008776339) (lf 114363102478478) (lf 136905641238713) (lf 128653464518686)) (node (lf 58827831894059) (lf 136903762043081) (lf 3227941) (lf 128656685744206))) (node (node (lf 2885902347) (lf 16711622809) (lf 66528037642343) (lf 3441003)) (node (lf 30238650327059) (lf 14027399367) (lf 13577380161132323242064) (lf 136349106503696)) (node (lf 2080595991) (lf 114912858284177) (lf 1925307) (lf 14362722350)) (node (lf 61026049810471) (lf 14698569883) (lf 3408183) (lf 126458467762266))) (node (node (lf 25840603766799) (lf 1423171021246398492) (lf 136355549880520) (lf 3359091)) (node (lf 118208171532423) (lf 129206509478091) (lf 16443662547) (lf 131951596797976)) (node (lf 2080579601) (lf 981902380739747986) (lf 974959) (lf 126456051843126)) (node (lf 63225610002451) (lf 139103053766813) (lf 3178821) (lf 131956831289446))) (node (node (lf 113810124955783) (lf 581699) (lf 68727060930667) (lf 3219847)) (node (lf 32437539397651) (lf 14027432077) (lf 8121147507) (lf 128653330300956)) (node (lf 56628540203047) (lf 119311441748119) (lf 3227907) (lf 138550948364346)) (node (lf 1548437) (lf 6510321745) (lf 3162451) (lf 1548437)))) (node (node (node (lf 11208351879) (lf 66524279136297) (lf 108203214782563847118569510) (lf 3309923)) (node (lf 12013756563) (lf 127008023060679) (lf 7449960495) (lf 100065222246416)) (node (lf 120409073901723) (lf 53331750412365) (lf 136905573990584) (lf 138549069316126)) (node (lf 102816082649227) (lf 136903761928345) (lf 3244331) (lf 138552290541646))) (node (node (lf 13624254603) (lf 33539064422427) (lf 66527500754985) (lf 3244397)) (node (lf 100615582834835) (lf 15638077641) (lf 132506990739664) (lf 10200834072)) (node (lf 17044242358287) (lf 1080978823225868432) (lf 68727329366077) (lf 126455514972206)) (node (lf 91277957943849737030778894) (lf 53332555817045) (lf 3522871) (lf 136354072559706))) (node (node (lf 43433863667727) (lf 1548445) (lf 59930564976683) (lf 3539315)) (node (lf 7896026202252887867526) (lf 129206509461643) (lf 1099011914909499570) (lf 86871887822876)) (node (lf 6509797401) (lf 7852433491) (lf 909375) (lf 136351656640566)) (node (lf 16308953267) (lf 995415378645057692) (lf 3293509) (lf 131957099724906))) (node (node (lf 9731956877) (lf 630857) (lf 68726792478765) (lf 3441021)) (node (lf 32437673615371) (lf 8707854109071898132620) (lf 7986896951) (lf 138548935098396)) (node (lf 127005875298439) (lf 972895731106496662) (lf 3350935) (lf 786499)) (node (lf 1499191) (lf 63229100089443) (lf 3359067) (lf 1499191))))) (node (node (node (node (lf 1204359) (lf 93696104730989123407757334) (lf 16242229475) (lf 3539291)) (node (lf 936828446616682632) (lf 1745097) (lf 132507057873101) (lf 3383707)) (node (lf 102815008792731) (lf 100949364644900102929465358) (lf 66528306077785) (lf 10603749406)) (node (lf 3825541159) (lf 66526963769429) (lf 3383707) (lf 16241279043))) (node (node (lf 40133852209159) (lf 12416639129) (lf 127008828350631) (lf 3457383)) (node (lf 10537312403) (lf 1035941177416278150) (lf 1974385) (lf 119856431841296)) (node (lf 86322065875085) (lf 62128917192781) (lf 2072811) (lf 15435874339)) (node (lf 128655344099466) (lf 12765570287955625001034) (lf 3408175) (lf 15705227370))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 100615582834823) (lf 50033081294923) (lf 64329148424243) (lf 113259898847256)) (node (lf 10671571094) (lf 12470512450370236071954) (lf 16980484317) (lf 138550143057966)) (node (lf 1433745) (lf 68725987057749) (lf 3473723) (lf 16107044960))) (node (node (lf 96217938927759) (lf 4228341807) (lf 15906726091) (lf 3375481)) (node (lf 828746454143238280) (lf 6241755149) (lf 68727597867093) (lf 10469531676)) (node (lf 417827) (lf 14295916693) (lf 8658067553) (lf 119859250413626)) (node (lf 1515699) (lf 6510338079) (lf 3244363) (lf 138554572243056)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 893029) (lf 3440993)) (node (lf 5570256915) (lf 56630151028807) (lf 138554573168844) (lf 3506559)) (node (lf 102814874558603) (lf 113813078204559) (lf 113643749955258445950812216) (lf 10603986974)) (node (lf 32438747504683) (lf 66526963769369) (lf 3522847) (lf 119860592590926))) (node (node (lf 1138699) (lf 136901614297241) (lf 127558852591782) (lf 3342697)) (node (lf 30238247673875) (lf 5973286983) (lf 62129722695761) (lf 128652524994576)) (node (lf 990895282651873420) (lf 132505178595533) (lf 1990875) (lf 102266258800686)) (node (lf 11068532865973856059404) (lf 14832853203) (lf 3522863) (lf 16913186940))) (node (node (lf 85771571798154) (lf 1548349) (lf 136905372803273) (lf 3482023)) (node (lf 118208171532435) (lf 99739700883462732043010058) (lf 13651122103080490647602) (lf 10201374744)) (node (lf 2080612377) (lf 133605361377491) (lf 1056879) (lf 14362787894)) (node (lf 1466419) (lf 121510733455517) (lf 3326269) (lf 16643981413))) (node (node (lf 113810124955787) (lf 4228243487) (lf 15772246187) (lf 3473785)) (node (lf 1269787) (lf 13758980237) (lf 139104933028053) (lf 10469769244)) (node (lf 30239724216359) (lf 16443482325) (lf 3162371) (lf 131953878499386)) (node (lf 1548473) (lf 53332690018385) (lf 3408207) (lf 1548473)))) (node (node (node (lf 10134560903) (lf 101167352037526) (lf 57731273482279) (lf 3539297)) (node (lf 10403111059) (lf 12027736542807803314182) (lf 7584210991) (lf 86871082516496)) (node (lf 120407194820755) (lf 114363102445710) (lf 136904835801273) (lf 131951999451166)) (node (lf 58827831861259) (lf 119311441666201) (lf 3309861) (lf 131955220676686))) (node (node (lf 5033517067) (lf 16711622809) (lf 62129454243913) (lf 3457387)) (node (lf 30238650327047) (lf 14564270279) (lf 13577380161132323209296) (lf 138548129792016)) (node (lf 2080595983) (lf 132505178595473) (lf 1794235) (lf 119858445107246)) (node (lf 11142328850567594852390) (lf 14698504347) (lf 3424567) (lf 128657491050586))) (node (node (lf 43433863553039) (lf 1548475) (lf 1925227) (lf 3391859)) (node (lf 118209782210711) (lf 113813212455051) (lf 134706483585203) (lf 133051108442136)) (node (lf 6509813785) (lf 1089990970819895442) (lf 974943) (lf 128655075131446)) (node (lf 63225878437907) (lf 139103053717661) (lf 3195205) (lf 133056342933606))) (node (node (lf 113811198697607) (lf 614467) (lf 62129722712141) (lf 3375485)) (node (lf 50031738724379) (lf 15906611405) (lf 8121147495) (lf 131951865233436)) (node (lf 56628540137479) (lf 119311441649815) (lf 3260675) (lf 13825065027)) (node (lf 2007229) (lf 6510288977) (lf 3277139) (lf 2007229)))) (node (node (node (lf 13355835527) (lf 66524279136281) (lf 108203214782563297027211302) (lf 3342691)) (node (lf 14161240211) (lf 127008023109831) (lf 7449927759) (lf 102264245534736)) (node (lf 120409073868947) (lf 53331750412361) (lf 1121530463204868280) (lf 11677319203)) (node (lf 129205167055019) (lf 977398781112287384) (lf 3309867) (lf 14631485530))) (node (node (lf 10403045515) (lf 32439015923739) (lf 66528037642313) (lf 3342701)) (node (lf 118207768879251) (lf 15638143177) (lf 1990771) (lf 95667712540696)) (node (lf 86441664369572064459407374) (lf 1728595) (lf 14020102025498824900700) (lf 128654538260526)) (node (lf 11745452199) (lf 53332555817037) (lf 3309881) (lf 138553095848026))) (node (node (lf 87420906365067) (lf 2072765) (lf 13355938164705535475786) (lf 3178869)) (node (lf 7896026205551422750854) (lf 1053962173263995018) (lf 2007157) (lf 10469269532)) (node (lf 6509797393) (lf 7852466261) (lf 778303) (lf 138550679928886)) (node (lf 12550824083) (lf 1135028616763703452) (lf 3342661) (lf 136355146301546))) (node (node (lf 9731956873) (lf 696393) (lf 68727060930637) (lf 3473789)) (node (lf 50031738740763) (lf 1695823) (lf 7986798647) (lf 10603487262)) (node (lf 100067236438150) (lf 118761685926038) (lf 3449251) (lf 827459)) (node (lf 30239992635415) (lf 106993846205060452603936802) (lf 3391835) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a3f7c34f06f5 0x1fc6190849507ca 0x1e4e24984950f25 0x1fce0b181690835) (w 0x10623fac2bb0515 0x125c39e47f789ee 0x12843a047f98faa 0x6e23fcc7f90926)) (q (w 0x1a1c31047fb80aa 0x1ffe33685a88ffb 0x10d43e548018c4a 0xcc418a48038f86) (w 0x19b4335480580d6 0x19ac336864a900f 0x10a2404c4b70c97 0xe5c145480b8806))) (q (q (w 0x169634385a4901b 0x203e21a84f70a15 0x20462c386850ac1 0x182a409c6870ccd) (w 0x1a1c34248158d0e 0x10643fe8666902f 0x13dc2498435101e 0x170634385c09033)) (q (w 0x1a5a40dc0c50295 0x189a40ec717065a 0x205c333481f8b02 0x124c410c561102f) (w 0x16ca411c4f7101e 0x86c10a48139026 0x209e00d8316904b 0xc5c414c2e90fe9)))) (q (q (q (w 0x20b634386469057 0xcd4145482f8d0a 0xb5c14548318662 0x163e2c2858e9067) (w 0x6da0cfc19f0389 0x2024407483582ea 0x20de2d286469013 0x20e63dc83c30ded)) (q (w 0x52a347c68f0ac1 0x3241c0483b8182 0x20fe27b87a4907b 0x210624884990fa9) (w 0x1eb2421c3e30f3d 0x210c3d0483f907e 0x1eb427c874e9087 0x20ae4158318908b))) (q (q (w 0x211e27b84f90ea9 0x211c3ae84ff0fb1 0xf8c1f3870c908f 0x1ec41f5870e9093) (w 0x6540dc48499092 0x213638087051097 0x5322d8c6730b61 0x1094229484f81ae)) (q (w 0xb5c18848518572 0x12ca42ac32f10a7 0x6401648578882 0x18864168620805b) (w 0x10d4288864b0965 0x13dc24c856308ea 0x216e197828a90b3 0x20a242ec261025d))))) (q (q (q (q (w 0x3140a3485f86c2 0x218e380873510c3 0x2a432c0790291 0x21a6396886780da) (w 0x19da435c8670e8d 0x98438e45878b0e 0x21be30a861290db 0x17ca2f8c64f0be1)) (q (w 0x21c62d685f38c2a 0x1c12439c57f0b6d 0x1a1c2fe487584ca 0x21e62c185c890ef) (w 0x162c43dc67b0b85 0x21e643c86048b17 0x2a43ec8770ced 0x177a43fc103020a))) (q (q (w 0x22062cc82830afa 0x1582441c29f0621 0xe4c406468b8d16 0x1cdc03c878e901b) (w 0x2c037878e910b 0x22262c085aa910f 0x222e005806f0f21 0x22363c6806f0015)) (q (w 0x2234447c3e50f41 0x5240a380bb018a 0x224610d8206911b 0x224e3c680790e69) (w 0x194a2d9c6870b65 0x1d3244ac4b70b0a 0x37a44bc79b09f2 0x193c34640df812e)))) (q (q (q (w 0x6ec2b085ab1133 0x226e2c285ae8b57 0x19e21e8c3d10515 0x160c2c6489d8cf6) (w 0x22861cc851c913f 0x1d22451c0790299 0x1bc0a448a584ae 0x6ec2c185ac914f)) (q (w 0x175414145838b1a 0x1c0c27c871a8b1b 0x125c25084449153 0x5ac2be85989157) (w 0x166603681488afb 0x454456c0bb028d 0x22c6276851c915f 0x22ce08c81150015))) (q (q (w 0x22d63a984f90f95 0x824121887b0b69 0x1afc03c86c6916f 0x22ee08b81469173) (w 0x182c45ec6870bd9 0x17fe33d85fe917f 0x23063d484490f49 0x230e2b385630f95)) (q (w 0x23162b4856d0f95 0x231e3a9856b0eb9 0x232639e84490e81 0x14722dbc7ff0b6d) (w 0x7a410947ff83ee 0x1c04134872e9197 0x9bc1338704919b 0x5ec46548cd919a)))))) (q (q (q (q (q (w 0x1c2c1f5879e9197 0x1c5c2488714919f 0x234e0bd81c491a3 0x1c2a46ac4350839) (w 0x1c4a46bc7a107ce 0x1c5246cc7c307ce 0x237638c88db87fa 0xf9c3e483fd0f89)) (q (w 0x15ac3ec48df91ba 0xd341bf48e18f86 0x124c3ee48e38726 0x13ec3d548e58932) (w 0x1f1c2b587e491cf 0x160432648c5918a 0x1f7424e87408b03 0x125c248873e8c9b))) (q (q (w 0x12743e2464d8c9a 0xf143d848e98e72 0x123a475c6ef0f9a 0xa2419e48ed85e6) (w 0x1a1c318433d850e 0x1442477c6670c63 0xa8c18b48f18c96 0x94c0ca824491e7)) (q (w 0x23de41b84b291eb 0x195232cc66d0cb1 0x1040a448f98d0e 0x23f603a800a91f7) (w 0x19da47fc0cf028d 0x23e432349018c62 0x195c33d85b49207 0x150c2c38654920b)))) (q (q (q (w 0x15440e98253099e 0x195633385108b0f 0x19ac2a1857f0cf9 0x19ae067800a8aff) (w 0x2274334490781aa 0x22ee06788ba9213 0x6540de85b70405 0x242e2af855b03a6)) (q (w 0x24363c883e90f61 0x1644487c6730add 0x1aa2488c16b0006 0xe3c287491382a2) (w 0x245e270871a922b 0x81248cc67b0cad 0x246e2af84cf120a 0x188a48ec0cd028d))) (q (q (w 0x39a32bc6570cf6 0xb04015491f80fe 0x245e48b871c8583 0x2234490c1610d91) (w 0x2c08b80690d4a 0xa446c06f00ea 0xaa22b7c5710ade 0x4240a44571856a)) (q (w 0x249644e86489247 0x2a493c023062d 0x204c2884929822e 0x15c418a492b840e) (w 0x19ec2d345718632 0x6543a245c38b86 0xf943cc492d8ee6 0xf943a6492f8f92))))) (q (q (q (q (w 0xf943e649318ea6 0xf943c749338f3a 0x244a486c90d07c6 0x1b3249ac7c7066e) (w 0x57436e4937829e 0x24ee146837c9273 0x6f249ec3330515 0x16142e5493f82ea)) (q (w 0x172e06a814a8b0b 0x51a48ac21f1229 0x170433b49418136 0x251603a814a9287) (w 0x1e324a3c2d90631 0x2526447884305b2 0x156c2a8832d096d 0x17b641685ec9297))) (q (q (w 0x20b61f283e70e11 0x20b43c883ed0e1d 0x20b642482d907db 0x1b32478c8f1096d) (w 0x148a4a6c6bb07ce 0xf9c38142c38586 0x74c26945238ea6 0x23ee02288fa929f)) (q (w 0x1e321e6c3cd07a1 0x23dc0dc43d1911e 0x157c2ad85510e72 0x157c2ad893e91ef) (w 0x25460a786ee927f 0xdf640680bf06f9 0x254e36e815f0d2d 0x16424aac1c90e2d)))) (q (q (q (w 0x255e0b585f50ce6 0x1c3c4acc1550d51 0x1ce41f3870092b7 0x1f141f3871492bb) (w 0x2586327863692bf 0x74c12149638b8e 0x259e0ca846292cb 0x16d4319c67b0c65)) (q (w 0x9144b184608b6b 0x25a62c2824092c7 0x23f241bc8370371 0xf8c443496b80de) (w 0x243417f80751116 0x1d9c1f18768910f 0x12f24b6c117022a 0xf8c3da496f88e6))) (q (q (w 0x3bc0a349718f86 0x17d633985f492e7 0x13843ce49758baa 0x25e603a883a92ef) (w 0x12d24bdc4750a89 0x19b4312497d88ea 0x25fe06b81468c4b 0xa2a4c0c29f0631)) (q (w 0x1e418a498386d2 0x261e14c8310930b 0xe024c4c1170299 0x114c25e485f90be) (w 0x263615083829317 0x8624c7c5b7036d 0xd8c1454991839e 0x14640f985209327))))))) (q (q (q (q (q (q (w 0x265e04f8146932b 0x266610c809d028d 0x258e2af855b12c5 0x14824cdc11b0291) (w 0x114428c499d8866 0x26860238148933f 0x6840e249a38632 0x269e03c8318934b)) (q (w 0x8622d7c8950b5d 0x175244ac09d0302 0x17561418003121e 0x79c487c1e904e5) (w 0x26ae0e889109353 0x258a4d6c05f0291 0x25c0a549af832a 0x5aa4d9c1491363))) (q (q (w 0x1ffc13948819102 0x1e7c07b86ea8fff 0x157c4c78208936b 0x263e0ba85570ab6) (w 0xf824dbc3c50a89 0x19421efc3df0512 0xd3c1bf43e18c2a 0x20f6406883c9373)) (q (w 0x101a48ac4f91229 0x76c10a49bb884e 0x158440b850e83b7 0x26f627a84e1102f) (w 0xe9c4dfc5ff0d11 0x159c1e089c18ac2 0xb342ea49c387c6 0xad421749c5858e)))) (q (q (q (w 0xbdc24642b5857a 0x119411f84d285ef 0xc1c45f83f8938f 0x117a45fc4950642) (w 0xeaa4e4c49108ea 0x12f24e5c2cb01e6 0x193c30142f785ee 0x11941d386378c6e)) (q (w 0xa7c1c1464f8596 0x273e1e083aa939b 0x2746023803f0629 0x181426686150cb5) (w 0x15ec2e885ea93a7 0xc5a4eac00305a2 0x1a40a549d780d2 0xf861f0861293b3))) (q (q (w 0x184e21b832b0961 0x1a6a4edc05f0285 0x41437049dd82b2 0x277e0ab815d0e02) (w 0x1b824f0c3210e81 0x98413949e382a6 0x279e344856093cb 0xf0c3a3825b0dc1)) (q (w 0x964139425b8782 0x19e433d868893d3 0x14fc4f6c56113d7 0x177e2ef828293df) (w 0x1c024f8c26d0e59 0x27d635f89f382ae 0x189a4fbc0d70295 0x10d43fb85611132))))) (q (q (q (q (w 0x12c2313c7410ff2 0x27ca44cc64707ee 0x20541fc49f381ae 0x188420c48158d0a) (w 0x27ac2a246218962 0x161434849eb8ac2 0x27ee2b0824713f3 0x10d4407864b0961)) (q (w 0x16f62e985bc8c97 0x174e2b082050d22 0x27f61bd802306fd 0x27fe18a801f0621) (w 0xa84500c01b0631 0x94c1214a03931a 0x12c41f083f8940b 0x281e011831887c3))) (q (q (w 0xc843f885ed0961 0x282e2de82089413 0x28364fe82a706f5 0x203a4eec9dd0e01) (w 0x840c048219042 0x1c02507c213042a 0x4b43704a1182b2 0x20be41785609427)) (q (w 0x17f42b081390751 0x19dc33d86870d12 0x10d43fb41398cf2 0x19e60e5869a8bfb) (w 0x26c10a467b82b2 0x17662ec82828d13 0x14fa50ac29f0e69 0x10a250bc4b1124a)))) (q (q (q (w 0x112428c4a1988aa 0x241c05f89f49437 0x57435f4a1d8016 0x288611b87fe943f) (w 0xe140ab8a238d7e 0x1a14343860b07f2 0x1d1a342c3c10ac2 0x3fc1d546878a4a)) (q (w 0xe0c06583a0944b 0x17741414a2786f6 0xdfc05f86be8bbb 0x1582514c385071e) (w 0x25d41414815902a 0x181630a860492eb 0x106230ac9f90ac1 0x1fe441049f98866))) (q (q (w 0x13dc31348218e82 0x13dc41046278e7a 0x99439748218e7a 0x185630a82429457) (w 0xea24f8c9f10e01 0x142a4dfc561137e 0xa7c1bd4a2d8866 0x28c60b6841a945f)) (q (w 0x1472519c03f0295 0x221c4244a35845a 0x66e0b2819a910f 0x1112407c569101d) (w 0x9d414b4445881a 0xb4613b82d0852f 0x111a167c277059d 0x10442754447881a)))))) (q (q (q (q (q (w 0x13a620884e889d7 0x12120ecc16703b1 0x103c2414485881e 0xd1613c83448907) (w 0x6621a3c279068d 0x9d414a419982ca 0x10060b48400852b 0x235a1ffc16907fd)) (q (w 0x103445548939126 0x238e05f88e29157 0x273a48ac56b1229 0x15a442b49cf87c6) (w 0x20662b4881890af 0x246a465c2711195 0x15b445f491b89fa 0x28262b68a08917f))) (q (q (w 0x21324eac27713a9 0x99445b484d919a 0x242e27e890a916f 0x27122c3c4fd0b0d) (w 0x15b41f049c584ee 0x1886249862087c3 0xa2bcc5790005 0x15cc001457b8af6)) (q (w 0x15d62ba80028ae7 0x5aa001c5770005 0x164c0b545778b22 0x164e2ca816a8b23) (w 0x6ba0b5c59702d5 0x175c14141af8b46 0xa0e2ed82828b2b 0x1292159c5e50565)))) (q (q (q (w 0x190425245978c86 0x168e3488560894b 0xaca2b0c68d0ac1 0x19cc30c42b38cda) (w 0x162633985888baf 0x12922cdc6730b35 0x19d430d44a58ce6 0x15ce33a85728bb7)) (q (w 0x16522c8c6750b21 0x19942ba45958cea 0x164e33285928aeb 0xa2ecc6650bb1) (w 0x191414140038c8a 0x179630485e88507 0x15e22f4c6090bf1 0x18242ee45798c12))) (q (q (w 0x16862e885a08bbb 0x15ea2e7c5d10b9d 0x9ec200457b8ba2 0xffe13d83fe8803) (w 0xffa200c40b0801 0x223c44943ff8816 0x17e624b88568ba3 0x22fa304c26711e9)) (q (w 0x1254504461987ca 0x190600e814a8c37 0x17ba321c28d0621 0x8b439646458bfe) (w 0x2812336c2650ccb 0x35c396467381ee 0x20bc25a467584ca 0x1a4611e84628d1b))))) (q (q (q (q (w 0x52242bc2df140d 0xb7a447c05301de 0xc5c18888938086 0x23d624684bc917f) (w 0x2724502c9610ac1 0x282639f87410c9a 0x52451bc0390255 0xf144e54a39820a)) (q (w 0x28ee04d83549397 0x4ba51ec3fb1391 0x151251fc12b03ea 0x258451e4a41849e) (w 0x24964928540947b 0xb1416588830e65 0x29162bd85fa9487 0x27aa523c23104e5))) (q (q (w 0x1cfc3a0864d08ea 0x78c066821493d7 0x292e22482f69493 0x1cda346c4750d19) (w 0x3640054a4d8a5e 0xa941c14a4f81a2 0x294e11586be94a3 0x9ca52ac3431389)) (q (w 0x19d44664a578436 0x296629a872e8ceb 0x1c0233ac6750e5d 0x19b43974a5b81ae) (w 0x19cc26383a88cdb 0x21ec2ff84c78a86 0x94c40889e70cee 0x3340054a5d81ee)))) (q (q (q (w 0x41c3974a5f81a6 0x15fe2bf850e94c3 0x1644531c62d0889 0x2996021800a8b23) (w 0x2722533c0630295 0x13841fe880f11de 0x29a604b800a91df 0x2a535c37f13fa)) (q (w 0xde406a8319008e 0x29b64b581490296 0x2202537c25d04e5 0x9ca538c48108fe) (w 0x46c4944a73849e 0x29d6077812c9253 0x12c253bc82f0961 0x3dc2634a7988ea))) (q (q (w 0x274c1d344c7878a 0x29ee00f838293a7 0x142c53ec4330979 0xd1a53fc601100e) (w 0x178c2fd829704fe 0x3c018808f0af6 0x17ee3f883a70756 0xa34540c33f06f5)) (q (w 0x2a163f88a83874e 0x1212543c8bd10ee 0x6ae232845f0356 0x2702242c975068d) (w 0xa5a4bac49b0596 0xc1c3f88297801e 0x20524e0c321092a 0x111240ac4950642)))))))) (q (q (q (q (q (q (q (w 0x205c2858a898316 0x1a2c40383fd098a 0x18b431e81ab09ea 0x25d41a085950bb2) (w 0x13d44f386330596 0x18b619186788357 0x15ec2f14a8b87f2 0x27041a18031001e)) (q (w 0xe9c1d587f1060e 0x3141bf4a8d8642 0xf5c1ec828a951f 0x2a4e21a84b69523) (w 0x4dc3804a958642 0xeac1838a8f152f 0x25d42ff85f3067e 0x2a6616589e70d1e))) (q (q (w 0xe0a54dc4f50d1d 0x271c1d64a9d867e 0xd041a185d4938f 0x119423b8197138e) (w 0x10d41fe828f0962 0xa340078a190e7a 0x1d0419087f1060e 0x13d438f87310e76)) (q (w 0x2a7e165849b0e8a 0xcfc1b38a750759 0x2a2c1c786be94eb 0xeac07780ff10c6) (w 0x21bc4f385ff0596 0x2a8624d84f50d1e 0xdec146862d0605 0x29d61308a749547)))) (q (q (q (w 0x3fc1ab89410e01 0xcfc1d680ef14ea 0x279c2ff82cb1546 0x126c27a868f0be6) (w 0x2a841e186e10776 0x160454f87370e86 0x18cc34785f30ac2 0x17fc39a84090cb2)) (q (w 0x1d1427a868b13ce 0x1cbc293873f0936 0x1cdc29287430a56 0x3bc07b8a129283) (w 0x131452b88169427 0xa2c1b68a13075a 0x15242a3848908be 0x1cbc293873f08e6))) (q (q (w 0x279c31985ff0a56 0xe14292874309ea 0xc7c18e81aa9427 0x152a0d5c49b07f2) (w 0x2a861b58a7584c2 0x4c421982f50979 0x152c26f81f90a16 0x2a841458261070a)) (q (w 0x6ac1dd83c30dc2 0x129c4a083851426 0x17cc4378581153e 0x196440385ff0c66) (w 0x1a2c4f3868f0ac2 0x1cbc27a849b0596 0x14ac3a1873f0812 0x1cec3a385250a4e))))) (q (q (q (q (w 0x1ccc3a287390e62 0x110425b49418e6e 0x120423f85dd02d6 0x16041c583870a7e) (w 0x279c2b08815113a 0xc8424a84f509c2 0x2a7e23a853e9427 0x2502509c3c11425)) (q (w 0x1d1450983a305fe 0x250639d87310e3e 0xffc14e8a810999 0x12dc21a85070e7a) (w 0x1cc439d85dd0c3a 0x2a861c282ab09ea 0x125455082c71509 0x1cd41c383850642))) (q (q (w 0x2a545464aa18e8a 0x18142f98aa10596 0x1cc438f868b0cb2 0x205454d89410556) (w 0x13d424a85610b02 0x149c39f4a958e8a 0x284c551c7471543 0x1cec398871f0e8a)) (q (w 0xc8454989c09427 0x13d424a85610b02 0x16542f08a130596 0xaac54a83bf077a) (w 0x125454d85f31282 0x25063a287310e76 0xe041bd809b06ad 0x1d1a509c29d1383)))) (q (q (q (w 0x93c5234a958a4e 0x2a542708aa58a86 0x1afc27a89e7113a 0x120a553c745071e) (w 0x120e29f8543035a 0x218a553caa70e7d 0x3bc1658307026e 0xa7422584289553)) (q (w 0xeac1fb8aa88897 0xe3c35f8aa70596 0x1d1454d86050be6 0x14fc219896e954f) (w 0x201c54a84e10a16 0x13d44f3889d0d16 0x2a6c43783f90636 0x62c23e816a9553))) (q (q (w 0x26f42ee850b0a7e 0x25d40d5834109c2 0xc7c18e8aa90e7e 0x201c44e8aa707f2) (w 0x2a6c34589e710de 0x13d438f87310e76 0x6ae4a087410e8a 0x2a6e0d5849b1545)) (q (w 0x2a8e547867b0e01 0xc12553c4cd067e 0xdec380828d026e 0x273c1d3833f151e) (w 0xffc30e85dd058e 0x17cc398873b154e 0x138433b88f90c0a 0xb1e2708aa509ea)))))) (q (q (q (q (q (w 0x138416386811549 0x2a6c1fb849f0936 0xe2c1c289410e82 0x1afc0d58735070e) (w 0x5fa163c745071e 0x2a9601083058196 0x1afc553c1610cf1 0x62c2ca8a629553)) (q (w 0xe9c285850f0682 0x19dc33e8877100e 0xd041d34a6389ea 0x11cc31e8a7f0bb2) (w 0xc74531853f0906 0x13d418d8301063e 0xc06270849b093e 0x18fc222827d0905))) (q (q (w 0x6b40c5857d0c5e 0x14fc2a1850b0a1e 0x1834307889d100e 0x2a6c270830107f2) (w 0x13d438f87310e76 0x127c4a087410e8a 0x6ae16381ab0936 0x1d1c163c261148d)) (q (w 0xf041e186e11552 0x6ae4a087410356 0x1cfa180c0cb0701 0x17dc1a344458a5a) (w 0xeac141870101f6 0xcfc2ff831d151e 0xb2c4ba89e71532 0x3ee398873b0936)))) (q (q (q (w 0x111218ec08f068d 0xe1c1c786bf01f6 0x1cd43a183850716 0x187207dc7450356) (w 0x23c20083470bd2 0x18c44e783a708be 0x18f629f867710ee 0xc764e7831d074d)) (q (w 0xa5e18382970605 0x180c2f8863f87ee 0xa0c2f085f7063a 0x1cec31e847b0b2a) (w 0x1a1c18ec2cb0e62 0x13dc282852d0e7e 0xe1c1c580fb0aaa 0x3ee3a281ab0e86))) (q (q (w 0x1cfc16585fb0c31 0x182c45e88770a5a 0xc8440a83f909ee 0x1d0c3a2871f0e62) (w 0x1d0a282c0fb0356 0x2a2a2fdc1ab0a5a 0x126c31ec68f10de 0x1d0407d85fb0e7e)) (q (w 0x9fc14b45fb8a0a 0x15cc2fb85e1068e 0xc4007808f0006 0xc0c18383ab074e) (w 0xfe430588bd10ee 0x1cfc165862d04ff 0x17ec2aa84f70a5a 0x1cc407d85050e82))))) (q (q (q (q (w 0x6ac3a187450e3e 0x3ec1e0868681f7 0x143a07dc1ab0e86 0xd120d5c50b1512) (w 0x141626784cd0122 0x1cdc24d85330e7d 0x29ba2fdc0fb0ae7 0x1d0a316c9bd0436)) (q (w 0x1d1431689418a5e 0x1b842fd80fb0e6e 0x3244fa45fb8796 0x1d1a316ca1d01aa) (w 0x1cdc2fd89f58a52 0x36452845fb81f6 0x250627a8940943b 0x6aa2fdc3f30bf5))) (q (q (w 0x18ba0d5c48304fa 0x15cc31e427d8afa 0x3ec2fd88150e82 0x3ec39b87451282) (w 0x18f629987368ae7 0x17d428284590c7d 0x11ec2ca858d0bc2 0x196444e85f30a7e)) (q (w 0x126c34589e70d1e 0x1cec209863d0e7e 0x13841c3838b0e62 0x291c35f44598e86) (w 0x13842a1824f071e 0x1cf424f89e7113a 0x17ec297874308b2 0x1d142b980fb0e6e)))) (q (q (q (w 0x14140488a4488b3 0x141c0bb84cd099e 0x1cb43fb841f005e 0x27f4065828d0016) (w 0x1cc4514837f06f6 0x1afc1c383850e3e 0xbc2b74091871e 0x3ec29487368bf7)) (q (w 0x2a7a22cc4590e8e 0x32c4dc463f89c2 0x13e427a872d0e86 0x1cd41c786bf08b2) (w 0x3ec39b8573070a 0xae421540fb8e8a 0x29f420c44598862 0x1fde15283808ae7))) (q (q (w 0x250606480bf0015 0x13441d4823b0a85 0x279c32c85ff113a 0xafc47a49b98d16) (w 0x1a4634883aa9453 0x1ce2509c2871425 0xf3c14540fb81f6 0x57c33c43d387a6)) (q (w 0x294606a87f6948b 0x1a6a50eca1d1251 0x1afc02f8a6382c2 0x51c43181490c5a) (w 0x424431c7350e02 0x291453fc6e114fb 0x2a2638083210e82 0xa340a480530611))))))) (q (q (q (q (q (q (w 0x112437084290212 0x14c0a44a8b948a 0xa3401283091252 0x12c4219842b0852) (w 0x1604545874108ea 0x2872545c49b0be2 0x1cd4431872d076a 0x3ec545856109fa)) (q (w 0x1c0250ec49b0e02 0x94c4f54a7d94fa 0x29f437083cb148a 0x2a2450e873d09f6) (w 0x1d0c3a385370e5e 0x1cfc20487390e6e 0x940bf4a1d8c7a 0x85a012c42b0852))) (q (q (w 0x5f4522c21903ce 0x14a450e4a7d81a6 0x8dc35f4a1d8e6e 0x1afc1cc87349513) (w 0xe441454a8b82ae 0x18b41c04a99872a 0x1fde06c87f69537 0xe6e1ce839b0515)) (q (w 0x1fd61b482f10fe9 0x9ca54fc44f1329 0x8dc2904aab846e 0x2abe2248994955b) (w 0x12c435f84331559 0x2ac6408864702ae 0xe04559c425042d 0x8bc55ac0cb0a42)))) (q (q (q (w 0x1cb455bc1570d7e 0x2ac439a8ab989fa 0x3ec55787410642 0x2abc3a084750e86) (w 0x2ac607d87470936 0x1cfc5588a8b01f5 0x18b42fd858c9563 0xa2c27281d705c2)) (q (w 0xcfc1a484cd09a6 0xa3c39a837b0702 0x10cc20c828d0526 0x14dc54f872f132a) (w 0x3ec38f87310e76 0x196431283fd0e8e 0x2ac439e84fb0d16 0x1cfc24d87430e72))) (q (q (w 0x1d04190897c83af 0x126c27d88110c8e 0x2a2c0eb45fb8e7e 0x1d1c558873d0bf6) (w 0x1ce439b874301f6 0x1cdc294863d143a 0x17ee114851a83af 0xaf44ca463d89e2)) (q (w 0x15dc2cd8198943b 0x1a2c32c84cc8b37 0xea419f8a6a9517 0x1b8443180ef020a) (w 0xf043478a5d0c0a 0x2a52ec7010e6a 0x218c0a5809f007e 0x1cb43fb80d706fe))))) (q (q (q (q (w 0x1d0c3808a5d09fa 0x1a123fbc73503ae 0x125419087f71572 0x3ec39a8aaf0e82) (w 0x1ce40eb87470e86 0x29723fbc5350e5e 0x1cf43a1849f09f6 0x283252ec1d70e8e)) (q (w 0xc8419f8741153e 0x297407f86850752 0x127c34786050e6a 0x1cbc3fb873d09f6) (w 0xbfc3a383c10a6a 0x1ce43a181d701f6 0x125446446858a4e 0x131450b47f7893e))) (q (q (w 0x1d04504832108ea 0xf044ba82cb0936 0x131639f874303ae 0xa3c01a847b0ba9) (w 0x1064232845f0526 0x1314224873d07fa 0x18143128633139e 0x1a2c4f383410686)) (q (w 0x1cc439d89750d1e 0x126c3a180fb0e3e 0x75c1e0873f0596 0x18c44e440358866) (w 0x12c450b86470982 0x11243a0832108ea 0x10cc01a84fb0e7a 0xb2c24d874301f6)))) (q (q (q (w 0xd60eb83c10e7e 0x1d1c01a899501f5 0x2702260c6850e72 0x1cd4131854b09de) (w 0xe8c1dd83c30dc2 0xabc54644c5851a 0x12c423984c5102a 0x11243a083210fe2)) (q (w 0x3ec38f87310826 0x10cc26087390596 0x18142f988110c8e 0x1a1439f849b0d1e) (w 0x15ea262c74303ae 0x1cbc4e381970686 0xefc1de852b0bbe 0x119438f87310e76))) (q (q (w 0x1c0407f81988bab 0x175454089748333 0xa34149828f0e6a 0x131439e83fd0832) (w 0x181431286590c66 0x1d0c347868b13ce 0x1a1439f82cb0936 0x10cc260873903ae)) (q (w 0x2704144848a898b 0xe8c239861b051a 0x1d0439a873f0596 0x271e0f682129193) (w 0x13bc28a89c1084a 0x1b8413188c90a96 0x10cc1d183bb0786 0x112427e872d0e6a)))))) (q (q (q (q (q (w 0x13be3a184fb0e7a 0xabc45e88771519 0x186c25883e10c8e 0x232619082cb0936) (w 0xcfc55b8a5b06fd 0x28262f785ff074e 0x17842ca83591381 0x18341fc82af052e)) (q (w 0x1fc41468a850bfe 0x13bc46484771412 0x1cb422487410642 0x13ec27e87350e7a) (w 0x1cc439d8433098a 0x126c3a183a30e3e 0x75c342873f0596 0xa5e07d84c10e72))) (q (q (w 0x3ec26084f10a31 0xd0452a4297852e 0x12f419c8a628983 0xe645544339890e) (w 0x3ec40a87410e6a 0x75c1e08297070a 0xe0c06b8a96898b 0xe0a277c33f051a)) (q (w 0xcfc4f986859566 0x1a1405083568fe3 0x3fc38080d7042a 0x1fc41d485350e5e) (w 0xfe430588770746 0xd422487410642 0x75c1e083850a2e 0x1afc1c884fd0e5a)))) (q (q (q (w 0x1d0c26287350732 0xe9a01ac29701f6 0xc0c18389cf09de 0xfe430588bd10ee) (w 0x1cb439a85550782 0x19e43a044ef89fa 0x1a1619086798646 0x13be1c284ef0e85)) (q (w 0x9c14884430565 0x16742ba85d90b26 0x14fc12384810336 0xd041a184cb074a) (w 0x1c7c398873b0986 0x1c02013c2cd0596 0xea407780ff12fe 0xb8427e872d004e))) (q (q (w 0x1cd41cc86bf1532 0x161430780fb0e86 0x227430588770c2e 0x75c1e083f90c1a) (w 0x1d02013c297070a 0x14d439780270672 0x1a1427782cb0e7e 0x2a641cc86bf006a)) (q (w 0xa5c07d84c50e6a 0x35c0cc402783ae 0x15e41c184650b3e 0xc419f83430992) (w 0xeac1d3828d001e 0x22f443b86310606 0xf841fc84790c16 0x155438f87310c32))))) (q (q (q (q (w 0xc8427e872d0e6a 0x14c043869a8063 0x22f4016830702c2 0x12c414686470862) (w 0x11cc17d82f30c36 0xf0c37082630a96 0x1cfc20480310776 0x11243a083210a4e)) (q (w 0xe140eb84330a26 0x155439c80270e8e 0xe6435f83951532 0xa5c07d87430e6a) (w 0xc60138a94805b 0xb427e863d0e59 0x1d0c39c80270e8e 0xb2c550402d81f6))) (q (q (w 0x9c3a381d7005a 0x29d4370402d8e72 0x12c41dd83c308e6 0x1d043238321102a) (w 0x144c3fb84491022 0xa5c1c281d70866 0xd607d80270e8e 0x9c3a3863d01f5)) (q (w 0xc42048025006a 0x9e39c802d006a 0xf0440a867907f1 0x182c39c8297070a) (w 0x13ec0eb849f1022 0xb63a180270e7a 0xc640a8aa70e81 0x1ce201ac02d1529)))) (q (q (q (w 0x1cd41cc86bf0062 0xe14013873d09f6 0xc607d82970e86 0x13ec149828f0ba9) (w 0x6661fe82cb093e 0x107c18f800d0ba9 0xc40cc83030616 0xb2c1fe802d0e8e)) (q (w 0x196431980350e7e 0x279c2f986050c4a 0x13ec24f868f0d16 0x75c39c80270e7a) (w 0x9e296800d8e86 0x2782016c4ed1469 0x1cc439e827f0892 0x1372018c5550e3e))) (q (q (w 0xdd410a403583ba 0x1014396803509b6 0x12fc018841309fe 0x144c28b82cb001a) (w 0x3ec39f83850782 0x1a1413f40318e6a 0x3425f871f0e62 0x17ec07d40358aaa)) (q (w 0x75e298872e8333 0x1cb400684ed0331 0xf0407d803509fe 0xc439f82cb070a) (w 0xc601387390e8e 0xc40ccc5250019 0x9fe51a80fa8063 0x11d42588a870c8d))))))))) (q (q (q (q (q (q (q (q (w 0xa461e082cb0642 0x85410980d90301 0x9fc28a8a0d09ae 0x113c39e84ff0e5a) (w 0xbfc14887410892 0x1cfc2aa80fb001a 0xb2c01a427f8866 0xd63a383c10e7e)) (q (w 0x12fc1c683890639 0xd454483c1001a 0x146426f85210aaa 0x3ec39f874704fe) (w 0xd427f8664806b 0x1d1c13f80fb0a42 0x1ce401881990e6a 0x14bc0064031804e))) (q (q (w 0x218a018c0310e6e 0x18140ab89cf01de 0x1cfc24d82cb0d1e 0x3ec1cc86bf0a5a) (w 0x1cd40188739001a 0x29e201ac00d149a 0xd43a341998642 0x25ba01ac00d0a4a)) (q (w 0x19dc1fc853f0636 0x111213fc3c10c16 0x9fc40882918936 0x1d042248a1b09be) (w 0xc400680fb102a 0xa5e39c83c1006a 0x1d0432381990889 0x10cc3fb84491022)))) (q (q (q (w 0x1ce4018800d01f6 0xc7c15783028567 0x273c1ad808f090a 0x1cfc165897508f6) (w 0x146426f853f0a5a 0x1a3c33b85f30c0a 0x12fc398873b1022 0xd401880fb001a)) (q (w 0xacc14b87390782 0x2832148c00d0522 0xa5e39f8975067e 0x1d040cc80270e7d) (w 0x127c40886470e72 0x1d1c01882910e7a 0x14b414b40278866 0x3417f8027089e))) (q (q (w 0x1ce41e0803501f6 0xc43a382910e6a 0x9c2768518804f 0x293401a80fb001a) (w 0x360068525001a 0x14d423880410345 0xc5420387f9090e 0x131a013c2d51106)) (q (w 0x1a40a4403184a6 0x854050800a806b 0x10c4527817d139a 0x1cf4396829f10a6) (w 0x1c0207dc4fb09fa 0x6660ab815d14fe 0x52a148c29f0851 0x1a6c4ef80690c5a))))) (q (q (q (q (w 0x55c0b0870110c6 0xe64159c6bf052f 0xb3600687330e6a 0x1a6c18ec1090069) (w 0x5740b087010dc2 0xb3439c431f82ae 0xa442938408859b 0xce63a184fb0e7a)) (q (w 0xc4418c80610679 0x834218840905ba 0xd94527851d1436 0x28bc14f89c10702) (w 0x13f439a873d0e5a 0x288a1a1c74309f6 0xd6e0068733052e 0xe2615088270701))) (q (q (w 0xc620bbc1770e59 0xb341ad438d80c2 0x2a9421842cd8e72 0x2a1adc29f0702) (w 0x1cd21d2c06500c2 0x7542bd42cd859a 0x178c269872d005e 0xa5419f80cb0c5a)) (q (w 0xabc009837b0702 0x1cc420c841b051a 0xc5a0eac7350e3e 0xa7c441838914ca) (w 0x110e40682b2855f 0x34399888305aa 0x11ee39c8735088b 0xa7c157809b0701)))) (q (q (q (w 0x11ec39a82af945e 0x14fa23dc00d0e66 0x13d4270850b0952 0x22744038a95090b) (w 0x182c306860f1022 0x1d1427a838507f2 0x12a618d87410e86 0xd341d284690631)) (q (w 0x284c4e08a19067a 0x12a439a8a2f053e 0x1ce4006873308f6 0x93c52b434d859a) (w 0x13842a1850d08f7 0x1a2c40385270e8e 0x1d0c27a89e7113a 0xd3439e87f9086a))) (q (q (w 0xd3616687450e82 0x2a5427a84e10355 0x201c252862b0c76 0x18343078811113a) (w 0x111418d83f90c16 0x115c27a800d070a 0x120a0d5c413094e 0x196433e853f05ca)) (q (w 0x176c1ff84cd13a6 0x26e425285970c76 0x149c397874709c2 0x115c27a800d0a6a) (w 0x104c0d58a2f067e 0x1d0c39b800d0e66 0x28b413f41ab894e 0x1a2c408880704ff)))))) (q (q (q (q (q (w 0x120e013844285cb 0x86c26781cf03f5 0x142c287824f082a 0x23e444e88070a86) (w 0x1834307836b06da 0xcbc1fc828b0c16 0xb94241831b0576 0x13d4293874709c2)) (q (w 0xe143a1800d0e66 0xdb619784428577 0xaee39e82bb0e89 0xe3c19f8aa30d7d) (w 0x1cbc27a82e51372 0x149c3a384e10a6a 0xa1c14c89c085cb 0x1c04471896a882b))) (q (q (w 0xc5414b867b0d7e 0x9c4c5828b08ce 0xaec172800d0e66 0x2a3a013c7430e8a) (w 0x1afc38088e314da 0x1a6c145829702b2 0x1ccc0138337065e 0xaec20a82bb001a)) (q (w 0x3439987450356 0x199c13f40278e6e 0xd3401387348357 0x1212013c2cd0e72) (w 0x183c408889d100e 0x9fe1fc860b0c1a 0xaba013c533004d 0xaee0068733088a)))) (q (q (q (w 0x1afa13fc4f504fd 0xe141c783811282 0x201c412851085cb 0xcfc05083a70c02) (w 0x5fc1448a4f144e 0x10c00e82df0016 0xc5c5218385057e 0x1d1427a82af1106)) (q (w 0x10cc3a1873f059a 0x1024148829f0862 0x1cdc0068733004e 0xa7c25d8a18869b) (w 0xa441a682bd059a 0x3439980270812 0x1afc0028304869b 0xe141c782e50702))) (q (q (w 0xd2406889cc85cb 0x74145800b02fe 0xc5c15f82d305b6 0xc1614f82af1106) (w 0x201c28584e113e9 0xc1418d83f90c1e 0x10c421982e5069a 0x13d439c829f0522)) (q (w 0x10243a182cd0e8a 0xb960068733004e 0x1cd2182c4e10a85 0xaf450c42e585ca) (w 0x4c2f08294869b 0xc9c271841b0b2a 0x189c41084350656 0x34398873b0e82))))) (q (q (q (q (w 0x13d434586250e7a 0xe9c3168a9c8027 0xc4418b82c50086 0x111612e86e0882b) (w 0x1a6c0af8467948e 0xb14380831500d2 0x262c239845f0cf6 0x1cf424c84150532)) (q (w 0x4c241c2970d7e 0xff4006873307f2 0x1a3c30288110c16 0x1cf424c89e70c66) (w 0x752242c74509ea 0xff40068741086a 0x126434586590c4a 0xe143a184f50e7a))) (q (q (w 0x1214241838f0d7e 0xff400687330e6e 0x279c319868f0c0a 0x1d1427a873d0932) (w 0x203454d44838e86 0x1afc18882d305b6 0x24a443141998332 0x664150867b0e02)) (q (w 0x3439983f90026 0x1264408860b07fa 0x4e3a284f50e7a 0xcfc266850703a9) (w 0xe141c780910d7e 0x3424183a30026 0x1a2c32c862507fa 0x1d1427a873d0932)))) (q (q (q (w 0x2a3c50840138e86 0x133419b833f0d36 0x75421a85070e82 0xfe41c2838f0d7e) (w 0x3439980130636 0x1894408860b07fa 0x1cf424c868b0cb2 0x1cd43a1874509ea)) (q (w 0x16542f040138e7e 0x9c17280128123 0x1b82009c2cd0e72 0x2424285402782be) (w 0x9fc25584ad0a7e 0x5fa0ccc4f509c2 0x198427441d5803a 0x8dc458427f8bba))) (q (q (w 0xa5c35f8399059b 0x1d1400687330e6a 0x85c150818085cb 0xe6411780cb0702) (w 0x1ce2241c2970d7e 0x290a172c01305ca 0x140c34883e10636 0x204444e853f0a8a)) (q (w 0x182c30688770c62 0x28f450c43e188ea 0x290c20a83970c06 0xa5c18d86bf055e) (w 0x1ccc14f83e107f2 0xf862808741001a 0x10d440886470965 0x1cd41f0873d09ee))))))) (q (q (q (q (q (q (w 0x1cdc39f864d08ea 0x14c4297852d0e5e 0xd3415d43e18e82 0x1ccc14f84031016) (w 0xf843a342bb801a 0xd3639c801305ca 0xd361a685250025 0x28bc26c835b0565)) (q (w 0x3439983850e6a 0x1afc11788b08567 0x13fc3968735052e 0x9fa1adc00d0e66) (w 0x14fc348835f0592 0x19dc30286330c26 0x204434789e70c8e 0x1cfc23a835b13d6))) (q (q (w 0x14bc296872f0e6e 0x12fc398873b0a62 0x1d1c3a283850e82 0x9fe15987f90e7a) (w 0xd32159c2dd0629 0x149439c801304fe 0xa7c180427f8026 0x13dc27c873d0e5a)) (q (w 0x191c28384b08593 0x11d409c88110a7e 0x1d0415d873f0c9a 0xc6c517833f0592) (w 0x1c043f78737055e 0x1ccc14f8381018a 0xe3c35f8385001a 0x4e634385010e6a)))) (q (q (q (w 0x226215dc52d0025 0xaec39f84751022 0xe3c35f82c90e8e 0x3439983850e6a) (w 0x4e439e84350ff2 0x1d0439c8013069a 0x4e6009852504fe 0x14b440884990e7d)) (q (w 0xaee1b0839e84ff 0x261a164c32f1279 0xd4c1bf43018666 0x2c00e84308667) (w 0x25044e6835309b2 0xa2414f882b10aa 0x291c33b8a40869b 0x262c27b847304fe))) (q (q (w 0xa241d0834d0e7a 0x343998139050a 0x9fe00982e50a02 0xa7c4418893062d) (w 0x1ce413f844285cb 0x277213fc00d0e66 0x1d1a1a6c96b074a 0x4e439c836d04fe)) (q (w 0x9fe39a800d0e66 0x218c547809f14d9 0xa5c35f867b0e02 0xd7e176848c86b7) (w 0xd6e006835b0e65 0x262a1b6c1f704e5 0xb1418c435f86be 0x9fc1ad873487c3))))) (q (q (q (q (w 0x4c29281390e72 0x4e617589928027 0x1afc0af82c70dc1 0x10cc47a427f954e) (w 0xc5414682d30832 0x1fc015435b862e 0x105615183188807 0x10242a582f301f5)) (q (w 0x145c289852704c6 0x1d141a183391532 0xd5a07dc74309ea 0x6c4e682f386c2) (w 0xabc18b80430016 0x28ba19cc29f1106 0xd0e14f83810136 0x110e04f80971399))) (q (q (w 0x121621482bf1431 0x291a246c6670a15 0xf2c23344a584ba 0xf0439b831f0d7e) (w 0x3439987390026 0xce439a431f8e8e 0x119e50a83168673 0x55c254c2310d7d)) (q (w 0x12ae034870114de 0x40c096446788ce 0x1afc38080a504c2 0x119c34d816102b2) (w 0x1b8418f83bb0672 0x1ce439b80130786 0x1cd219cc00d0e66 0x12c09140fb81f6)))) (q (q (q (w 0x2ac130812d0262 0x2ae09981570d7e 0x41400582df0829 0xd340558701006a) (w 0xc621a6c52b0a4e 0x2416f8081142a 0xcc419a828b069a 0xb1c35f40818a4e)) (q (w 0xeec040869b02c2 0x1cdc1e186e10672 0x1ccc39c831f0026 0x40c0a24081801a) (w 0x17542418176828b 0x107c3a284370e6a 0xb1414686270832 0x18143a08315062e))) (q (q (w 0x1a2c32c86250d1e 0xff43fc89e70c66 0x4c39e85270e7e 0x343998739063e) (w 0x41442b800a82ef 0x2ac38080350296 0xa5c47186be806b 0x2416f83190552)) (q (w 0xcd41458035000e 0x14ac25581770662 0x1b8407d87430a4e 0xc7c39c87370786) (w 0x3439980130776 0x12c42e40358102 0x2a4c3a240ab93a2 0x1afc1308273046e)))))) (q (q (q (q (q (w 0x191c01a869b02c2 0x20439e87f91022 0xeec006873301f6 0xf0c370831f07ea) (w 0x1d0439c80130e6e 0xd4292831e806b 0x152c0fc8130806b 0xb7c24482ef04c6)) (q (w 0x149c25583150156 0xf0c3708035066e 0x4c1dd831f0e6e 0x1a6c39c800d0e66) (w 0xc7c39c803504fe 0x912006c31f0a52 0x73c109401390f2 0x2062d881d8806b))) (q (q (w 0x145c055c25f04e5 0x8cc13940fb897a 0x3ec0ecc54902ef 0x15ac3a285670e8e) (w 0x147207dc56d0e82 0x1d1407d823309e2 0x3ee2b387470ad6 0x1fd412f84f10a95)) (q (w 0x12ec4ca41d983b2 0x15ac3a280fb03b2 0x159c3a3856d0e82 0x912006c00d0e72) (w 0x16f410340fb8b0a 0x7e62bc866083b3 0x114131c4710a71 0x123c26e811b008e)))) (q (q (q (w 0x17c14483610292 0x334061800b073e 0x854211817d0cea 0x2334132872d0426) (w 0x73412b81e90e5e 0x145c15f827308a2 0x115213fc00d0a26 0x9fe13f8297857e)) (q (w 0x9cc154c1f70a35 0x9fe119827f058f 0xbbe39680c30295 0x1ccc35f826500d2) (w 0xc840ae872f119a 0x1a0443783f904ae 0xf2c0af85430d36 0x1d0c270825d0dc2))) (q (q (w 0x14b4127800d0aa6 0x10d4404431f870a 0xa8c4e88a688673 0x1a418b81490296) (w 0x1cf4399869b0e02 0xc6c190832d02a6 0x160425984b5086a 0x1b841e585450cfe)) (q (w 0xc7c39f847504ba 0x93c006855d0aa6 0x1d043a2873904e6 0x9b4112872c863f) (w 0x99452c434d801a 0x105600682250e5a 0x1a6c1a6831d0e01 0xcb439b86e10e66))))) (q (q (q (q (w 0x12d41e083cb0642 0x22742ae84750c7e 0x143c33785810cd2 0x342ac855309c2) (w 0x105439f431d8436 0x1cba18ec385063a 0x100429884610322 0x16342ef85d70afa)) (q (w 0x110421f832709ce 0x201c25984b50a1e 0x184430786310b02 0x1c7c398873b0c16) (w 0x11d42ae85590aa6 0x75a20ac74310b2 0x34112872d04ca 0x15fa0ebc31d0e86))) (q (q (w 0xc762ac855309c2 0x9fc3a281d7063d 0x75e39c87470e82 0x1afa13fc4e714e1) (w 0x87403482ef85de 0x29c4399869b0442 0x1444190832b065a 0x1cc439d84b70966)) (q (w 0x15742ac85530e3e 0x294c396431f8882 0x2332233c26d02ae 0x120e006827304ae) (w 0x154c195843f096d 0xc7c13f44ab8aba 0x14743a284e70956 0x150c2a284df0906)))) (q (q (q (w 0x183c2c0889d100e 0x1cc439d86110c1a 0x9cc12785530e3e 0x574177431f801a) (w 0x2334370826500d2 0x1a6c12b825d0e5e 0xfe4190832d0e66 0x341398553063e)) (q (w 0xc7e1e5844485df 0x1c04466825913c5 0x732222c00d04e6 0x314075814b00fe) (w 0x1d1439a838f0d7e 0xc7c17784450ffe 0xea203fc74104e6 0x1fc3a342ef81ee))) (q (q (w 0x3203fc1d70e72 0x105439f41d788ce 0x143c27087430a5a 0x15642a9860f100e) (w 0x29843704415801a 0x1afc396815d04ca 0x1a40a48231044a 0xc8419687330d36)) (q (w 0x75c380841507f2 0x342a982330e8a 0x1f40e641d78436 0x1c040848923025e) (w 0xc7c39b86e1069a 0x75c1dd83c10796 0xe3c254407d8e82 0x1fc03e82330e8a)))))))) (q (q (q (q (q (q (q (w 0x2a03ec7390e8e 0x4be010807f8136 0xfc0ebc1030015 0xd3600d8146863f) (w 0x1b8a20ac0c50d81 0xe3c20a444582be 0x151220ac75d0e9e 0xd84415446784a6)) (q (w 0x120e4c682a10702 0x12a621f844114e1 0x2042255c49112f9 0x138426644ad89f6) (w 0x740e1817e8987 0x131e1a989cc898b 0x1326144852f117d 0x2a265c1cb0d39))) (q (q (w 0x14bc20444d79076 0x13a6038831889cf 0x712277c36106a9 0x58436045038306) (w 0x144e0d381c48a23 0xb7a28bc3611475 0x141c29f454985d2 0x52c00f83808a0f)) (q (w 0x15d60ad869c8a7f 0x25722bdc0f70c11 0xed4501457f838a 0xa7c18c803f0016) (w 0x21241f688d70886 0x165e0af86dc8b2b 0x148a2cec9910a45 0x5d42ce459f8432)))) (q (q (q (w 0x226c47c81bb09a6 0x156c2af86530c8e 0x23bc46c45b18aae 0xe1454c871b1432) (w 0xfb4162830d06f6 0x235c14583490e2e 0x1c644af85290e3a 0x2124299852f0812)) (q (w 0x165432588d88bab 0x2a641dc871b122e 0x156c2a883850fea 0x176618d884911ae) (w 0xf2c2c3822d0a45 0x25c00581110dba 0x148426f836f0772 0x10cc21a871b133e))) (q (q (w 0xa3446c88df0c42 0x17641bd837f145e 0x1c6423a85d51406 0x14bc38e870512be) (w 0xd2429485370a66 0xcd419b828b0e2e 0x155c2a8831b0662 0x1c3c42483ed11ae)) (q (w 0x161e53483b88663 0x267c18a836f00c2 0x27f41f688831092 0x18821b7c8d706fe) (w 0xff448b881907de 0x1c6c21a85570aa2 0x1756297871887df 0x176629d847507de))))) (q (q (q (q (w 0x21242ec853312bd 0xfb444188d90e1e 0xa3438b88d70662 0xcc446b837b06de) (w 0xa2c42485290e3a 0x257c32185d886df 0x1c3c1b78a990a66 0xcc41f6888311b2)) (q (w 0x14a438e871711ae 0x94c36e436f9092 0x6540058963021a 0x274438288df08ea) (w 0x14bc4af80ef13fe 0x212429983b90a6e 0x235c1f6888311b2 0x25ec48084608bb3))) (q (q (w 0x237c1298475032a 0x14cc297870512be 0x21242ad85510a6e 0x178612989ae8bb7) (w 0x94c304894312f5 0xf4c2ed86dc8bc7 0x20144ae85d90776 0x2124294871d06de)) (q (w 0xcc438b888311b2 0x235c4c388d707da 0xc521b7c33107da 0x176619883ed00c2) (w 0x176e15080650625 0x1064314889b0371 0x257c46f8433032a 0x14dc29982f70e0a)))) (q (q (q (w 0x156c2af852f0772 0xa3444188d90aae 0xc44294831500a6 0x17ee42488d707da) (w 0x171c239881f0ae5 0x257c46f86090bc2 0x155c2ad85330a5e 0x1c1436e85739092)) (q (w 0x17ec077811f021a 0x1ac294895d0e3a 0xdbc1888315051a 0x220c46c884906a2) (w 0x47e46b833107da 0x176c08f85d90015 0x47e19883ed11ae 0xdbe1508065062d))) (q (q (w 0x60c0c681950afd 0xdfc31980d108ca 0xd6c38283910c46 0x237c294853706be) (w 0xa6446c828b0a5e 0x155c2ad8317053e 0x20b44af82d3058a 0xcc41b7800b06a2)) (q (w 0x21241f6811f05b6 0x5b4218418391ae 0x14dc382835f1216 0xa2c26487190812) (w 0x20b44af8a2905a6 0x87c035895d00a6 0x25341bd8a990e36 0x34429182d306fa)))))) (q (q (q (q (q (w 0xd440c1830f0706 0x235c198836f0016 0xfb4424811f05b6 0x235a0c1c8490a52) (w 0x14a4424435b949e 0x14dc0d3850286fb 0x107c291817512ba 0x18d41bf862506b6)) (q (w 0x237c1f789c90722 0xa2c1a8852f0e32 0xa6418788d90016 0x156c146829f0542) (w 0xb1438788d70aae 0xfb442482db05a6 0x1c5c1be871d08ea 0x47c416895f0306))) (q (q (w 0x1c6c47785d4861f 0xd441bd83851532 0xfbc1b7800a87df 0xb4c162833111ae) (w 0x257c1f6884905b6 0x60c38b811f105a 0xfbe187837d0e3a 0xd0c54c84e70909)) (q (w 0xfb446b836f0016 0xfbc46c44c99092 0xb6c0c1830f0992 0xcc408f882d05a6) (w 0x253208fc84907da 0xdec406818382c2 0x1c3c08f869711ae 0x235c5018586861f)))) (q (q (q (w 0xee2198c84907da 0xc4418c87f5007e 0x1fd419843ef85b6 0xb4c18883ef0663) (w 0x235c1bd8383061e 0x254a187c84907da 0x1c3c42483b9021a 0xfb4150800b023e)) (q (w 0x165a264c8d7061e 0x2124264857f87a6 0xa6408f86970e1e 0x13261f688d7061e) (w 0xfb418782990afd 0x1a5c387884911ae 0x4442cb457f823e 0x2124264857f0772))) (q (q (w 0x132608f86970e1e 0xb4c14588e30305 0x132416d800b0532 0x235c18782a11092) (w 0x1c3c08f869707da 0xc3e0e984ce8307 0x12c2264c4511329 0x245c21a84cd1206)) (q (w 0x155c2ad85510e36 0x73c0e9859e8aff 0x23e420d84d302da 0x154425886470ffa) (w 0x2202258c5570ab6 0x1184266819109ca 0x155c2ad863111f2 0x1c403b800a89cb))))) (q (q (q (q (w 0x139432384aa8b0f 0xdd42588439086e 0x154414582e10992 0x104c38887070dfe) (w 0x15fc29b87050692 0xcb44af871d08ea 0x1c5c387811f0d2e 0x21241a7871911be)) (q (w 0x13960c1833f11ae 0xa641ca8a1d0621 0xcb423a857f09ca 0x1a5c38783ed0e2e) (w 0xcfc4af871d023e 0x235c1a788df0e32 0x13960c188490766 0x156c31c889b1099))) (q (q (w 0x15fc23984608aff 0xe44ae82fd032a 0x27fc029800b00e2 0xc04145832f062a) (w 0xebc1d9870509ca 0x257c1f6855b0a6e 0xd3c46f834906a2 0x60e46b88490306)) (q (w 0x2122272c4df0a3d 0x14cc0c1457f8a66 0x164c2f341839092 0x5c423b8479059e) (w 0x18c40db846108ca 0x157c32986471136 0x241410341718ab6 0x148426f821b099a)))) (q (q (q (w 0x14a40c144778a32 0x112c24241839092 0xb4c2048a990516 0x60c389829f105a) (w 0x235c1a4834f07da 0x4bc1c0444b9092 0x87c0ec44cd86f6 0xd6c28585230ce2)) (q (w 0x1c6c48b894d015a 0x112c54c880d139a 0x10cc0b684cd070a 0x1c6420484290862) (w 0xa7c2ab855f0aa2 0xdf446b81830e26 0x212416d82d3105a 0x766424852f07da))) (q (q (w 0x1fd400583510771 0x220c42484cd003a 0xfb446b829f0632 0x60c38981d90b2a) (w 0x10c4299840886fb 0xfb414f837d0897 0x21240c187130a5e 0x14bc225437d91ae)) (q (w 0x1c4c46b829f1092 0x1c5a2cac3ed0306 0xa2c32388551296 0x6f421982bd0b4a) (w 0x257c20481950852 0x157c29b85330e0a 0x220c08f86970ab6 0x2124387852f00a6))))))) (q (q (q (w 0xc641be807112ba 0x1c4c46b829f03b2 0x16540b683ed0306 0xd241f78a2e823f) (w 0x1c4c14f837d023e 0x21241f688d70306 0x10cc0b6892a823f 0x87c27384290862)) (q (w 0xe4c1c8894d0f96 0x14cc2ab855f0aa2 0xd6c2918385015a 0xf9c14f8a2f07de) (w 0x235c4e68849023e 0x14bc424418387da 0xb4c198888283b3 0x102421482bf0516))) (q (q (w 0x14cc1f7818303b2 0x235c14f89cd145e 0xc420c1c84907da 0xdec1f783830662) (w 0xcc61f6884911ae 0xdf60e985370ed1 0x2b42ab855f040a 0x148c54c87cb043e)) (w 0x25341c183ef06b6 0xfb419882d3101a 0xdec08f83e71092 0x4e791ae))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(6,95663820357678),(9,12802319643320634392602),(18,1044962122311057582),(19,783712103579369489),(22,136905506881719),(24,517286693199637728055689100903967705489437),(26,101167352037427),(62,1135039059170410542),(63,116008611299462),(64,1751962931102638098),(72,12064621030353373036610),(85,2072760),(111,7896026205551691227270),(125,15975159623998677270554),(143,10603978782),(151,116009685147786),(156,121510196502728),(162,716158662482223246),(181,1819509227992186914),(184,33707141648705634412370996704965608285866188619786),(187,2039996),(193,127007687163999),(204,174245343505410955010899697949711190917182),(205,10994736874783114616842),(207,1058448728514674830),(213,560825386275537559229907736984035290472536),(215,15200603538484795621388),(234,100067236438159),(235,716158662817693830),(236,16308748383),(237,101167351906451),(252,13761568335255637671942),(301,57128644842754463595454510),(305,623994928519799479781247369386),(318,1625854444015255586),(319,20771641895413477735266988153133924386),(321,14794739153262386675778),(328,1044962122311327951),(330,1468216364308684806),(331,136355549880537),(340,136904768463032),(343,1040450275608494287),(345,1058460275534053515),(346,127007620407462),(349,977398781045178520),(352,119306676412550),(353,9187577545777181294729),(355,16712007864),(356,132505379938511),(358,136905506881689),(359,12175256455500821782538),(360,12175328513094859710474),(370,70730683825120790760251596),(375,104575551798932480008347677),(377,1089990971155439762),(379,9298244509318241820880),(384,1085485721589465289),(386,114852675792889122835365948),(391,111829992268435379385229367),(398,309521584070553927758970847288),(399,716158662817734790),(408,945866985711059039),(409,1094493471136465043),(412,316949224343254285245271965776),(414,131955691233424),(417,1040450275608486035),(418,1522266157712302098),(419,1522279351851835410),(422,87421510344839),(429,824245603361964127),(431,623996742093032377856596467912),(438,2007224),(439,968388282986668167),(446,986351546755637299),(452,972895730972352647),(454,932356186828841099),(461,136903761952921),(466,113809252556943),(486,139103053766856),(488,14362984543),(489,121510733349021),(495,138553297944732),(496,113812742193227),(502,13825720415),(503,8080651300866537078923),(511,194620672491619),(512,194621209362531),(513,109960760467590),(522,74960116147105199498666038),(545,1040449725315375251),(546,819740900598398993),(547,13282196222757367775272),(549,1089998118115131558),(556,127008761258150),(563,114852675792881974466011165),(571,338959789446425135168100725812565580759062),(573,499769),(577,968387729405624455),(578,9150666051479267909830),(582,124524082331790108523298904),(594,1286297),(596,2535600816102142132274216959492130),(597,13577380167729594327120),(598,124826313759667769133744190),(600,1761963059214016410379262437476616067533635643),(608,2332724719933924086383570313297926),(609,111830250545372059864416338),(610,12215181455),(611,8966158069548157419667),(612,1121528264047395016),(613,132503365402640),(614,972895730300936330),(619,716156463190491274),(626,1121523865061097589),(627,11437927190483925098591),(628,932356186829086859),(629,1675407239156768852),(631,981904030141407378),(641,8486322025257252274310),(642,916177787656892921771339759700),(643,940873120095347690419899826265),(648,819738701575143441),(649,8633913992245169733770),(651,981904030141407383),(657,100066162106422),(671,972895727683551367),(676,1053962173599539338),(688,15643415500136571977790),(695,14351864145614343323654),(696,8486466158039661658246),(697,328066764844605320111518944335301055848474),(698,819734300642746393),(699,1747451633954258978),(700,14942159955973048975366),(701,94905289007702009469853725),(702,1842027226129039394),(703,15771877471),(704,3481969),(705,10588926528356308271118),(706,3547451),(707,113811198722191),(708,3186967),(709,2580767),(710,14315123807345938333762),(711,3547423),(712,277330306866276256178097160226),(713,1787984030600593442),(716,96217939001483),(717,247605538978759103909925765130),(718,6125030683682443542579),(720,3350827),(721,15938563405315924803646),(722,3383599),(725,316948317427443050603918704654),(727,11179303431550081499216),(728,502284358261209843225471000236694866092046),(729,3383607),(730,2974007),(731,2548015),(734,3547447),(736,3383611),(737,2580783),(741,118208171458695),(743,3350845),(744,117657341517870),(745,2596440616365613470552250971996182),(747,3187043),(750,14942313105852063088706),(751,15052993570294320398402),(752,2535568627847326109536965464662042),(753,2596457948433337581042625440620570),(754,3318091),(756,3318099),(758,3023183),(760,3481935),(761,3514703),(762,3187027),(764,13577348635934796931113),(766,108203325476542386793103430),(767,3416411),(770,3514715),(778,2596440616365613470554450263687194),(780,34155733486843123370377230),(786,3449191),(793,3416427),(795,2974043),(800,91819892457607),(802,2842959),(806,131957100232815),(807,2231330005192241800838497230774314),(810,124524082331790107717861432),(811,3039591),(812,3449203),(821,968361341193633926),(822,9187316319954550644782),(825,94905288935628472513347613),(836,950360688727310483),(837,15495841547546895564862),(838,2596457949944716297580981149892670),(839,15790989452726248390718),(969,126457662546031),(1017,13208400242012188368931),(1018,14832836817),(1020,131956831797359),(1021,91277957943849737030721553),(1022,3383655),(1023,16711876792),(1024,2941231),(1025,1117019159009239136),(1026,932357836364963985),(1027,3449209),(1030,119311441690777),(1031,13872496542763753201752),(1032,15237587130514961842238),(1033,3088695),(1034,2596440617272418659862646610321470),(1035,2596448046424512694996076985827384),(1036,36574286196931022469922886),(1037,118208171548814),(1038,8855148803293056737310),(1039,3481959),(1041,316949224343254281396377288766),(1044,119311240405195),(1045,977397681265098894),(1047,13614273652028521300030),(1048,116562259992721),(1049,954876934080757899),(1050,91277958128505568962666538),(1051,13614192556444674768910),(1052,8855419025868775497821),(1054,968386083359498375),(1055,136354878636151),(1056,131956831281259),(1057,14631485535),(1058,136353804632183),(1059,136354878374007),(1060,14631026783),(1061,91277958146519967740583950),(1063,968374535870169230),(1064,136355079839911),(1069,1085484072456282312),(1070,1139531662541144204),(1071,7933050326129072193686),(1072,118208171557017),(1074,113811198828698),(1075,788217355763310726),(1076,55011991514685236757053486),(1077,76168193357941247314985006),(1078,851267201528725534),(1079,3514721),(1080,2744623),(1081,3449143),(1082,837756396337815582),(1083,3383643),(1085,3416379),(1086,3121499),(1087,87421711769734),(1089,1040449725382910154),(1090,8043496567099238236206),(1091,119856566493279),(1092,3481903),(1093,5866722219609308266574),(1094,66196584762697038640717919),(1095,10670530575),(1096,93698576846899878155304982),(1098,69519986919883712622649478),(1099,1117005969500332110),(1101,3547439),(1102,3416445),(1103,3514655),(1104,1121530462063755417),(1105,932341340804694166),(1106,103916063113270),(1107,113810125045899),(1108,1116992773750186014),(1109,13282155690358707970088),(1110,87421510426771),(1111,102815008759955),(1113,102815008776326),(1114,136351656632416),(1115,292171985335607490481387421718),(1116,5866749241203313983512),(1117,120410952949907),(1118,3383631),(1119,8634058125577939419334),(1120,1121524414682103910),(1121,16644055165),(1122,16644964481),(1123,136351656714294),(1125,127006278082735),(1126,102266259619903),(1127,119861130018911),(1128,1080992564033478686),(1129,1040432130981970062),(1130,886401642488316187993707167782),(1131,14362591327),(1132,126454441230431),(1133,8633787858466026315806),(1134,8929278060856559296542),(1135,8929278060856559296607),(1136,136354877939814),(1137,118211795427475),(1138,131957099716711),(1139,133055269232743),(1140,128654538301536),(1141,1135026963334561885),(1142,138554573168849),(1144,2596448046424402014537132286804024),(1145,1040445877024571527),(1146,9298244509318241714380),(1147,430837289810681596004524179470),(1148,3383667),(1149,11476918411),(1150,932332543839166602),(1151,118208171557011),(1153,3039601),(1155,118208171532426),(1158,14631419999),(1159,1507507),(1160,247607956756593337525648572422),(1161,79171279904797),(1162,13872496542762679066649),(1163,9298275992726473170974),(1164,3416435),(1165,287236849347511855567058911254),(1166,100615985512595),(1167,6789090952341408063631),(1168,117657945514001),(1169,120407194837134),(1170,13614273655877214765116),(1171,936862532081139847),(1172,120407194820742),(1174,9150422825756194070571),(1175,133054732320863),(1176,113261912252470),(1177,138552290541663),(1178,7711671329512552128541),(1179,83569326415901),(1180,711654509541310489),(1181,972895731106103367),(1183,91277699838055891182370830),(1185,3121467),(1186,113810125013127),(1187,1058466322848465038),(1188,129206979223647),(1190,86871619919896),(1191,111829992263922432835280951),(1192,85768349671449),(1193,711654512695975966),(1194,96217871548446),(1195,1526775252213104674),(1196,79171279904793),(1197,86871083057177),(1198,95668115595310),(1199,128653464518751),(1200,3481963),(1202,94904919870141509616984090),(1203,109411845445267745006903343),(1204,15975159623998677336106),(1205,113810124980367),(1206,716157562768842810),(1208,126458467762271),(1209,10671538203),(1210,2596440615458919240968511177744446),(1211,9298086821201158496334),(1212,113810125037703),(1213,114852675792884724251983932),(1216,1040449725315760270),(1217,121510599164104),(1218,936862535503962271),(1220,986375739636080782),(1221,9150670557827942711496),(1222,968389382498336903),(1223,31133344984176176514023446),(1226,16712007896),(1227,116009148268691),(1228,824250001945444499),(1229,120407194714251),(1230,136903694680169),(1231,9187577558973267247304),(1232,111611101692043),(1233,932353985188315275),(1234,1058442130840731787),(1235,932356186829086879),(1236,179),(1237,16616688732438838669006218255830958086),(1238,87421510361227),(1240,87421577486478),(1241,10671513742),(1242,981902376980406299),(1243,114852675792881974398910493),(1245,133056142303399),(1246,2596457950851484449261100640747576),(1247,2596440616365613605679483058634778),(1248,8929206035155875692742),(1249,309520677191744295698673778750),(1250,2028466290842674116885172300431366),(1251,134702523932838),(1252,13356005721448725102666),(1253,856692290065372727563801321501),(1254,1040449725517127830),(1255,12765709902292852490266),(1256,114363102093451),(1258,262466865186225991416331452422),(1259,936862535235395729),(1260,113810125013137),(1261,716157013214765195),(1266,16980050077),(1267,15348267594957219151934),(1268,12550865053),(1270,14056995509797550538814),(1271,2596457949944826978045973163114558),(1272,819750800296763438),(1275,118209782210702),(1276,108207457569732895869517894),(1277,2596440616365613470553899903827994),(1280,932356186828890247),(1282,13392912723144006680638),(1283,932356183674699911),(1285,130870573684138420438614038),(1286,8486475169637500305608),(1287,1035929081647349934),(1289,8929264583050610270409),(1292,9150666051479267770566),(1295,783709904556113949),(1296,16711876761),(1298,104575551798932479471476767),(1301,837765192430837806),(1303,1040450275608510671),(1304,108205022599515166275854434),(1305,87421577511051),(1306,136905573990583),(1307,8117274542246028501131),(1308,990879339733221515),(1311,120956816408716),(1314,12282282134),(1315,1540249),(1316,1094475876803010707),(1317,76171514199766513923891408),(1319,118209782145162),(1320,1040450275608092807),(1323,1540153),(1327,100615985488010),(1331,87421241925767),(1335,1507485),(1336,2535581007852255610590876081127458),(1337,1507389),(1339,2596440617272898338265555314278462),(1341,968389378673074311),(1342,127005875232903),(1345,856719797112265680849350508615),(1349,2596440618179777179421165010698302),(1352,139103053611165),(1356,136903762043084),(1365,16711647385),(1366,136904768684185),(1370,75264155639668449299849369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c27085290f99 0x155c2a885b30cce 0xe1408f83e71092 0x2a643e5821f09ce) (w 0xe0c1f7835b0a46 0xcc4169880d129a 0x47c1f387c906f6 0x14bc46b83ed1092)) (q (w 0x4344a843319092 0xc36186835e87df 0x1f1c18683ef0771 0xda43e584e11032) (w 0xa341bf83851532 0x237c14487c90532 0x25340c188d903b2 0xcc4150800b11c6))) (q (q (w 0x14a43e688d707da 0xc3608f83e71092 0xd7e270821f1235 0x16e428c881f13f1) (w 0x157c48d820509be 0x133a1f7c5570ab6 0x10cc26f84190cae 0xfbc10d85210a3a)) (q (w 0x148c0e9835f0f96 0xc34056837706b6 0x14a429b87cd0ed2 0x156c00588e3129a) (w 0xa8414688490aae 0x1f241f688d70662 0x76446f811f07ce 0x1bba186c18311b2)))) (q (q (q (w 0xeec1e7854304a6 0x274425d845086b7 0x1f342a8835b0772 0xa6418682db0a52) (w 0xf9c42488d707da 0x1064311889d023e 0xa340ec88df0866 0x23642ab855b0662)) (q (w 0x137c28e435f8306 0x235c1c8852106be 0xee41e786ee86bf 0x9121f7c0ef01e2) (w 0x156c2af84610a7a 0x188c31986290b0a 0x1c425d831489cf 0x267c273819512ba))) (q (q (w 0x155c2ad84330832 0xfb442482db11b2 0x160425544e789be 0x154423a85410cfe) (w 0x1bbc18d893504a6 0x148e1dc811113a2 0x14f646b83911329 0x22741ad81f106e1)) (q (w 0x145427384190c46 0xd7c1f7853d0866 0xa342ab855b0aa2 0x23640ec88df12be) (w 0xb6c29487cd0306 0xfb41988299061a 0xe4408f83e71092 0x10f44ab435f91ae))))) (q (q (q (q (w 0x91420c85050322 0x94c2c287fd11f2 0xd6c37786830cee 0x156c2af8551079e) (w 0x1f0442483a30aae 0xd6408f83e70e4a 0x1f2c270852309c2 0x14dc3b483ef06be)) (q (w 0xc3416d85290f9a 0x2364424895f11be 0xfb4198828d0306 0x47c1f381d90f92) (w 0x244a186c8490a66 0xa2c1698359900a 0x235c1988299061a 0x47c1f383ed1092))) (q (q (w 0x444086800a86b7 0xb4c15083d30772 0xcc414c830d0516 0xd7e42483ed11ae) (w 0x11d42f0835b12b9 0x14cc46f895f0f8e 0x3c40c188d903b2 0x14dc3b4835f0dde)) (q (w 0xf9c42485290f9a 0xd644ae41d9823e 0x3c40ec832f0ae6 0x14dc3b4835f0dde) (w 0xa2c16985290f9a 0xcc41468299061a 0xf9c42483ed11ae 0x60e0c188d9023e)))) (q (q (q (w 0x157c2a885af0375 0x1c44ae41d98ab6 0xb4c188831b03b2 0x5b400e8a990016) (w 0x10a421884850866 0xd441f6882b00a6 0x235c1b988490692 0x20aa0ecc4a70306)) (q (w 0xd241a883ed0b0e 0x60c46b83731092 0x12ac0ca8170861b 0x14dc18d87cd0ed2) (w 0xbc16d83110a52 0xe8c1f682ff0aa2 0x25741b987250f82 0x236446f895f061a))) (q (q (w 0x47c1f3840903b2 0x235c4248183069e 0x16c425541718afe 0xcfc2a885290f9a) (w 0x257c4ae83750f92 0x10240ec88d911be 0x235c4248183069e 0x47c1f3830d0afe)) (q (w 0x20340aa894c83b3 0x76418d831105a6 0x2c00e80650d52 0xdcc1a883ed02e2) (w 0x21240c1811f07ce 0xfb4415805311ae 0x235c1b988490692 0xdbc4ac40658306)))))) (q (q (q (q (q (w 0xd4416d800b1052 0xfb4169880d129a 0x60c08f83e70692 0x216a0b8c8d71092) (w 0x1f1c0b883110602 0xf9c1f6837300ca 0x235c0c18349023e 0x65441b40659092)) (q (w 0x1f343b481718956 0x14a44ae895f0a6e 0x6c00580710afe 0x15441c0831900a6) (w 0x60c1a8855b0abe 0xc6c03288d71092 0xf9c1f6832f0f8e 0x11d425841d9823e))) (q (q (w 0x13243e687691006 0x1f2419f85290a6e 0x235c4248183069e 0x236408f83e70f8e) (w 0x5460a886ee861b 0x15fc4af88df0619 0x76414f837911b2 0xd3c1f6831b065e)) (q (w 0x60c1a4828b00ca 0x16720ecc84911ae 0x6f449f84d302da 0x18e431a889b0cb2) (w 0x11cc3b4819508c2 0xbf44af88df0a6e 0x1c401c857f12ba 0x2c1bc88d900a6)))) (q (q (q (w 0xe241888883062a 0x156c2af828b03b2 0xd4419f83ed0aae 0x60c1a787c90692) (w 0x47c1f388d71092 0x65447b41d980ca 0x1f343b4880308ea 0x14a429b89950522)) (q (w 0x15fc4ae895f0812 0x6c15e800b00e2 0xc6418887c700a6 0x76414c83010702) (w 0xd4408f83e707da 0x212446b8183069e 0xcd44ac41d980ca 0xd44005883d129a))) (q (q (w 0xd24169828b0532 0x235c08f83e70306 0xfb442481d905b6 0x76416d800b0712) (w 0x60c1a883ed00ca 0x60c1d788d71092 0x22ec48640659092 0x1cc03c85d10016)) (q (w 0x47e03281b100da 0x2a0c1c0cf1311 0x60c08d81d98b96 0x19408f890d07a2) (w 0x1bbc129893285a7 0xc3648683d3079a 0x19408f82d30291 0x47c0a4806485a7))))) (q (q (q (q (w 0xbce17983808663 0x46442180d50015 0x52c0a4811d12da 0x2a19ac76900ca) (w 0x47c19a40998132 0x1944cd800a86b3 0x2524289435b823e 0x3540118021134e)) (q (w 0x1e821afc065000a 0xd7c1ad8371819e 0x8e4169811f00ca 0x47c032814b06b2) (w 0xdce2a4831686b7 0xc5a1d7c0450a25 0x26344d383cd90be 0x52c03242a18542))) (q (q (w 0xa7c28143cf823e 0x5240238045134e 0xf4e06b80cf0016 0xd6c42183cf06be) (w 0x47c16983590472 0x46c005411f80ca 0xd660a5814901aa 0xf4448680650306)) (q (w 0xa9e15b82a68307 0xd6e486892900c9 0x52a1f3c17b042d 0x46c08b800b06be) (w 0xb4c03c8331023a 0x354150411d80ca 0xf4c1e742a180f2 0x1e408e879f0542)))) (q (q (q (w 0x19408f83e305a6 0x47e03789a2823b 0x52c0a38443110d 0xa7c032811f120e) (w 0x10c2169c843121a 0x1d444a417f82fe 0x35c0a58147110e 0x210c486811d00ca)) (q (w 0x57c376433185a6 0x241c35381470206 0x194037888700d2 0xd7e3d88843121a) (w 0x11c429384b911d9 0x6dc0ca87b7079f 0xfec3b3855b0abe 0x274408f828d083e))) (q (q (w 0x81c2dc8889103e 0x155c2ad855f0436 0x52c056873702ea 0xf4e0a48047008a) (w 0x6540db85c30489 0x1eec29687b707db 0x9cc12788b703a6 0x3bc459876707a6)) (q (w 0x52405680d5120e 0x1d440ba835f0296 0x1cdc16989710662 0x1942ab855b0abe) (w 0xd7e421890d023a 0x1f2429683ed0f89 0x9cc12788b703a6 0x1ce42ab855b0abe))))))) (q (q (q (q (q (q (w 0xd7c1f18335023a 0xf4e032814901de 0x14b44e88407079d 0x6da1f6c047008a) (w 0xfb43e283ef832a 0x86c10385b91112 0x2c0a4833507a6 0x157c06a80cf1116)) (q (w 0xbfc42185570ab6 0x5d42098065121a 0x4741af83e30e72 0x157c44481ba866b) (w 0xf4e08e87390ab6 0x9141f6c1950f89 0x9cc3e4824f0a5a 0x81c104821b03a6))) (q (q (w 0x25b41e985b90b8e 0x51c029888701de 0x155c2af83350296 0xf8c39c817500ca) (w 0x1f1219ac11d06be 0x65421ec7c90a5a 0x157c121824503a6 0x1f22258c11d0e72)) (q (w 0x86c292820303a6 0x93c12982730f9a 0xf4c2dc85c70962 0x3bc4b681030dde) (w 0x52c0a38053110e 0x157c0ba8335015a 0xd7c1f187390aae 0xcc43a98065023a)))) (q (q (q (w 0xd7c1f182d312e2 0x14cc1f6876885a7 0xc341dc43318a6e 0x21ec1bc829d0482) (w 0x6e43e185a702fe 0x1ce42ad855f131e 0x24c406a80ad023a 0x10241e8806501ae)) (q (w 0x14dc3b485330662 0x10c297892f06fa 0x35406789310016 0x1ce4169814701ae) (w 0x60c02983d1023a 0xed41c1411d80ca 0x5061ad8141003e 0xb4c1e88183023a))) (q (q (w 0x8c18c811d80ca 0x52c16981491252 0xb4c0a483b700ca 0xdc40a3418380ca) (w 0x1bc00582d31252 0x19408e818300ea 0x60e0b086a2823b 0x31400586c700be)) (q (w 0xc3614f8430853b 0x45c1db8a070015 0x22340a4814b0236 0xb4c08e806507a2) (w 0xcd614f817e8663 0xb4c19888bb12d5 0x504032435b80ca 0x5061ad833105a6))))) (q (q (q (q (w 0x5040a3801b0539 0x22ec08e83e506b6 0xd6403282d30662 0x19416983311176) (w 0x4760c08a4480cb 0x12ca0a0c3cb0bc5 0x147421984df124a 0x24414a429d8a42)) (q (w 0x226c0db409184ea 0xb4e0e98202852b 0xa7c4c083cd1399 0x9ec20589108663) (w 0xd6e14f842e86b3 0xd7e15f82b90701 0xe0c1bf801f054d 0x47400e8a44854f))) (q (q (w 0x7400f8430823b 0x1400480dc86e3 0x9040b6803481bb 0xd644d8585036e) (w 0x85c10980d30131 0xed60ba87c286fb 0x6021dbc16d036d 0xee610a821301a6)) (q (w 0x23ca1e6c46905bd 0x11d42a043d180ea 0xf8e1fe84ce87a7 0x1c0a1f6c325096d) (w 0x1d4a234c26f04d6 0x25a42d143b5876a 0x12e60e386b28963 0x132606080730295)))) (q (q (q (w 0x28aa273c8750e05 0x9a43a4450584d6 0x57c34f451584da 0x11a623489f08a43) (w 0x148e34f815f0dc9 0x86229ec51509cd 0x5322a4c179018e 0x6022a8c0bb022a)) (q (w 0x7122abc01d00f2 0xcb43cb43af875e 0xf0c37e45738646 0x22cc3b4457f8782) (w 0x165e1a781208b2b 0x167639c82670b29 0x1b822abc9cd0aad 0x574372459f943e))) (q (q (w 0x167c13385af8d86 0x5ec11881030b3a 0x8644fb8557054e 0x35c005809f013a) (w 0x1bec1c786b8854f 0x35c51982a68aaf 0x1da2153c0d7028e 0x35c522459d82c2)) (q (w 0xa9e15380d70c82 0x1b922d8c07310cd 0x1b8a2e1c7690786 0x1a740a3831f02b6) (w 0x1746010814a863f 0x21fc0e385750dc5 0x1b040a5814901aa 0xa9c133872d0462)))))) (q (q (q (q (q (w 0x33c18f457584ca 0x15d4039886900ce 0x99c39682310d82 0x100218fc265054e) (w 0xc0a2bac57d0c3e 0x40c47f45d58596 0x8c42ce86c28bb3 0x71c34f459d863e)) (q (w 0xc7c3a485050b3a 0x464005431f854e 0x52406780d50a0b 0x23fa2cec31f0296) (w 0x16c42ce45db822a 0x8622cec31f0bb6 0x79c12645e182f2 0xe3c12d831c8bf7))) (q (q (w 0x1d1c39b87430e72 0x8c410d87450d7e 0x18c005425b849e 0x14c41ab406380be) (w 0x7c1c1838106c2 0x14dc2ed80d50296 0x1cdc13587508c03 0x1ce413587528c13)) (q (w 0x1bb41e587be8c1b 0x1384359457f8afe 0x14ac18f460f8d6e 0xc761e2831c8c23) (w 0x1b843a387450e86 0x1806300831e8c27 0x1d743af831d0eb5 0xc76309826b0dc6)))) (q (q (q (w 0x96a306c4150c19 0x96418e860d04d6 0x8cc308821b049e 0x35c29b86090a62) (w 0x18040058119028e 0x17ec2ce831f0bb6 0x2c08c81490082 0x96e18f85db0c02)) (q (w 0x96c3a7826b0e69 0x95c139431d88d2 0x1b2218ec31d0b3b 0x17ee264814b01aa) (w 0x17ea300c15f0d25 0x7122fdc31d00e6 0x2294139424b8496 0x182611c86c10462))) (q (q (w 0x9b435d82310b39 0x17ee2fd86098c12 0x183600581190291 0x16c418e45518aa2) (w 0x15462a888af0c23 0x932309c5db0d91 0x7060e0825703be 0xc7403686130015)) (q (w 0x15462fd86090aa2 0x1822309c1150291 0x184c2a885fb0c1a 0x1422a8c6090aa2) (w 0xbe6094812d05f2 0x5222fdc5b10291 0x8412546098c22 0xc7403986090296))))) (q (q (q (q (w 0x92e30481190016 0x15fc47546098c26 0xc740e086088aff 0x1a720e0c24b022a) (w 0x154418e81c702aa 0x584387424b84da 0xc740e386970aa2 0x101a0e0c24b0382)) (q (w 0x114218ec4710a5a 0x101e28d851d057e 0xcea238c497096d 0x10d4259433b8512) (w 0x18260b086ba8aa3 0xeaa306c9390d75 0x11d453b46118596 0x65423046138aca))) (q (q (w 0x18861e0870c8c37 0x230c3e6856b0fd9 0x189e11880e88c47 0xe143a7831f0ffd) (w 0xc7e13282390a7a 0x1d4a314c2bd08a9 0x1b0418f875d071e 0x70c10b431f84ca)) (q (w 0xa9e06b82a70296 0x1eb2315c22d0ffd 0x1b22316c71b054e 0x1aea318c7a1071e) (w 0xa9c3878633871e 0xe14315862d0c62 0xa9e18f82690472 0x1eb2316c0cd1331)))) (q (q (q (w 0x7b410a46318c62 0x18e604f837e8c6b 0x18ee1bd82b91419 0x18d231ec06d0295) (w 0x1cd43368a3501ae 0x1afc39c838f0e8a 0xe1418f82a7119a 0x9ca153c2670472)) (q (w 0x1cb4061862703ea 0xaa18fc231070a 0x189c07684150586 0xe143a981f503ee) (w 0x7d431342c38462 0x71c26482c30186 0x99c1c2831f04e6 0xb0e153823104ca))) (q (q (w 0x7d431380cb0e15 0xa9c1c2823104e6 0x8e4161826909ce 0xb0e459884e854f) (w 0x3b218fc5a10bd5 0x127442544158152 0xe6c11a84148993 0x2ec060800a8737)) (q (w 0x145e1ba851689cf 0x2892125c24b0a29 0x159425543eb87d6 0xc162b183048957) (w 0x299a28ac56512f5 0x16c429e45a18182 0x36606c85e08bd7 0x1f22f0c3e91395)))))))) (q (q (q (q (q (q (q (w 0x5a41ac407d80ca 0xd6624a83ec82d3 0x5021f6c5650bc5 0x15a441141418ada) (w 0x189e2b189bc8bc7 0x205231fc3e90c9d 0x103c53846418ada 0x12a620684a88c87)) (q (w 0x184a13fc40f04fd 0x12740b8440f8922 0x6662ad819882e3 0xd214ec5650539) (w 0x13f423b403584ce 0x156e24e861a88ef 0x1902309c49b0c7d 0xfa44ba43e587ca))) (q (q (w 0x5c62b281708c37 0xb7a0ccc54f0331 0x1bf231fc0470762 0x29ea320c7cd02a6) (w 0x974222464b8036 0x71c34e823104e6 0x144413282670e5a 0x99c39681c70d3a)) (q (w 0x996132875304ca 0x974053810305f1 0xff420d40a78012 0x111606681da85f3) (w 0x85a288c1e90429 0x40c48e464f8036 0x195e0bd84068ca7 0x116422a4661842e)))) (q (q (q (w 0x4140a446658856 0x1802336c06d0cd3 0x156446a460182ba 0x9f4223466f8aba) (w 0x111e112827284fb 0x99403e867184be 0x9a33ac4a704ce 0x72c34d827304ba)) (q (w 0x19d43a08265044a 0x29ba013c2670e72 0x34c0054267844a 0x5240a580470ceb) (w 0xdf40bc800a8cf3 0x228c10681c48cf7 0x19f64c289d10092 0x1e413284450cf1))) (q (q (w 0x9c0e386970d46 0x297c0a5467984d2 0x261433c867d0cff 0x71c34b86a300f2) (w 0x994134832d0642 0x18b233cc31b004e 0x16c633f85b10386 0x1e8233ec02704ca)) (q (w 0xc943c889d1109e 0x19f403681c70d52 0x19e418d802704ca 0x1aa419287908cff) (w 0x1a16033814a8d03 0x1c3a343c077124d 0x19e613486790cfe 0x1b7233fc6350a35))))) (q (q (q (q (w 0x154c1fc83c314de 0x9a411282a70abe 0x32c304469184ca 0x9a401381c70d2e) (w 0x146c38d469b84ca 0x1c3237fc433086a 0x106c34888dd0a66 0x191c32887fd10de)) (q (w 0x7b40b686ff096e 0x85410b871303ba 0x15742ac855307ce 0x9a401382250cf2) (w 0x9a4385869b04ca 0x1a6e12983048d23 0x89437fc8cb04e5 0x9a4348870e8e03))) (q (q (w 0x15742a983388d23 0x23c219cc679054e 0xa9c2ae85590aa6 0x89413242a78cf2) (w 0xb1c37f84508e3f 0x99401384a70e3e 0x9cc15f82a8858f 0x1c7c13282c70c56)) (q (w 0x1a4413280d70f5a 0xafc4878214857f 0x9a15fc71f04ca 0x9942d886910c7a) (w 0x26da163c0270d22 0x1ebc3cf828f04fe 0x93c12f811b0f1a 0x9cc0a4811f0dd6)))) (q (q (q (w 0x2274337828d14de 0x191c32482210ffa 0xce421a84b7054e 0x1b2439087790f4a) (w 0x70c0bd820d0016 0x19e42ae855302da 0x34c06680c3057e 0x1a4413282c701ae)) (q (w 0x13843d7411b804e 0x84a13fc7ab0443 0x46c153c225121e 0xbec47a411b84ca) (w 0x96c10a42bf897a 0x9c31e867c858f 0xce406b87a88673 0x46c01382650392))) (q (q (w 0x9a4013811b12aa 0x46e12b8446804f 0x9960e48469119a 0x1f8a134c0cb0429) (w 0x1ef219cc7e709c2 0x12ca234c6fb078a 0xff421a84cf1206 0x16c62ae85590aa6)) (q (w 0x17362c985cd04a9 0x46c29ec1c10a79 0x9ca315c0270e0a 0xadc4c1463d845a) (w 0x1c7215bc37f0706 0x7432746498a56 0x193e0bc81c4803b 0x84a337c0d10429)))))) (q (q (q (q (q (w 0x27b4182467982f6 0x1a4627a867d8ac6 0x1bfe38c852d0e29 0x146a38fc1d30409) (w 0x70436147378466 0x14b436b473b804e 0x125445c473d8da6 0x12743e9473f892e)) (q (w 0x9c39747418942 0x3c43764747801a 0x1fc622480248fdf 0x1ec23fbc89b0991) (w 0x1d22402c7910596 0x1fba404c02704d6 0x16d410147ef81fe 0x13f41fe81750ab6))) (q (q (w 0xfba2dac1d304d6 0x80c2dc88890942 0x9ac27f817503a6 0x202e11980aa87df) (w 0x1f6240ac1f30a95 0x894012875d07de 0x10243f487730fbe 0x231c50243ef8436)) (q (w 0xff403285b50ab6 0x56c11886cc8b6b 0x1b9240cc6a90dde 0x1be437a86f30b6a) (w 0x20243a088470c02 0x20641188225004a 0x1943a3821b0812 0x4b401d80508b6b)))) (q (q (q (w 0x20660f8803b8262 0x11cc0e581c90b6a 0xb4e01382d28b6b 0x208607b80ff0db9) (w 0x16d22eac49b0ba9 0x149c40588150912 0xfe2244c5250a56 0xb4a2dac38f0ad6)) (q (w 0x1b5c36086d102ea 0x16f443785b50d86 0xfbc2b585a30d1e 0x1943a388090e82) (w 0xb4a1f7c8470436 0x6540ba81b70b6e 0x1d4c3b487c50f86 0x1ce43a088090f92))) (q (q (w 0x94423823107de 0x12f40e4831b044a 0x9c424483bb0a8e 0x1024295880b0436) (w 0xc1a012c5250a4e 0x283a1f7c1b910e2 0x940554489921e 0x12f65398034804b)) (q (w 0x168a14ac2950b45 0x15942b045478fee 0x9c30a45b7804e 0x10440c3816a8c2b) (w 0x1fde11682128823 0x18aa40ac16f0375 0x105c169426f84de 0x168c33385bd0a1a))))) (q (q (q (q (w 0x1eaa20bc0271022 0x12743ca482389fa 0x11d42ad48258946 0x9c0e08762904f) (w 0x1594192868c9053 0x4e00983aa905b 0x177a2eec3c70bb9 0x177241bc3c9078e)) (q (w 0x187420043c98792 0x141e28383f88bbb 0x1e7a41dc21d0af9 0xc3a41ec3c10a66) (w 0x1182187c7ab04fe 0x1244346446192c2 0x210e08289ac8d1b 0xc52424c2db025d))) (q (q (w 0x3f42b742db85b6 0x2136224851a9097 0x124423a84610b6d 0x3ee07d85a288c3) (w 0x1e7c46780ff0c29 0x3bc451484f8e16 0x51605d814490a7 0x11762a2845d0755)) (q (w 0x147242ac52d0f4d 0x216627688578466 0x216e07f852f0f3d 0x3a407380190581) (w 0x174a00cc1ef03ea 0x13aa11dc0270476 0x149c3d3485f86ba 0x40608089fa90c7)))) (q (q (q (w 0x1baa433c02712c9 0x1294490486982be 0x1a943d088690d4a 0x902438c1c710d3) (w 0x80601381b70402 0x21522d2c5a50b82 0xe2c4554875893a 0x23e4333850f0a1a)) (q (w 0x187c31783ff061e 0x159c39087a30afa 0x944250849d0aaa 0x1a92287c27f0f5e) (w 0x1ea43d081cb02b2 0x21c439a870b092e 0x8740b782028c5f 0x216e42d824490f3))) (q (q (w 0x1e9c0ca8881804e 0x9c2b38546910f 0x65401381b69117 0x3e40e889fa911b) (w 0x5bc4464893804e 0x16402d856f0aee 0x221c12888931116 0x1de429687a7032a)) (q (w 0x1cd43a787210f46 0x168c2c2889b10e2 0x1ebc3d08567108a 0x221e3b2802700ca) (w 0x6f60de813d0411 0x6f40b9816f02d1 0x27ec12080fd04a2 0x16142de889b1126))))))) (q (q (q (q (q (q (w 0x213a445c0270b46 0x2dc0b4484f8a66 0x105c104821d016a 0x9c2d185bd02ea) (w 0x5bc169416983a6 0xffc30f883b0afa 0x1c843d1845702d2 0x64c01385a30b7a)) (q (w 0x1c2c0e9888b031e 0x5a40ca87a682d3 0x9fc18781d31116 0x1a2c32c88870f56) (w 0x1d3c01387ad108a 0x1c2c3b288710e6a 0x1ebc3d0856700ca 0x7fc09f41698c5e))) (q (q (w 0x15bc07e805913f6 0x6dc0b9816f0aee 0x226c2c2888104a2 0x1a3c2d18893113e) (w 0x9c39087a30ef2 0x1d9443887350e9e 0x216a0ffc7af0ace 0x9c42dc5a710f6)) (q (w 0xb3a440c0270372 0xf04200861d0bca 0x15142ad846305ce 0x19dc2b3847d035e) (w 0x12cc195827c835f 0x72c3d484750956 0x6bc2b387210f46 0x8040b785c712c2)))) (q (q (q (w 0x12fc2808027036e 0x216c2d2864709fe 0x16402e80550d4a 0x9c29687a71102) (w 0x1d943d788710e6a 0x212a0d7c74f03fe 0x2aac36441ff81f2 0x6be0d7824f02ae)) (q (w 0x2dc2b788150aed 0x1de409f80b5816a 0x215205bc7210f46 0x1d940d78201832a) (w 0x1e8403288710e6a 0x5bc0ff8576835f 0x9040de825102e6 0x16142de889b13f6))) (q (q (w 0x1e9a0dec0270b46 0x74c0de8195109e 0x1e8c390870b0ace 0x295c16941ff8ef2) (w 0x8f405b81b305cf 0x64c0c781ff049e 0x227c44d85bd037a 0x208c0e9868f0b46)) (q (w 0x18bc0b481af0f56 0x1de403287a10ace 0x1d3c01387210f46 0x1d943d788710e6a) (w 0x5bc4d540b78e16 0x5a60c7819302e6 0x6be43a80270371 0x5bc4e780331355))))) (q (q (q (q (w 0x248c0db879f02e6 0x91412982510dd6 0x6bc029888f048e 0x181439087a30ef2) (w 0x226c4f3887b0d1e 0x159c03288750b46 0x1d92019c0270f42 0xcc43887350402)) (q (w 0x1d9443887350e9e 0x2114019c7af016e 0x2454409871e835f 0x2c05d86c9043e) (w 0x524056801b00de 0x143a0ffc027028e 0x20f418282511076 0x21e418783ff0c3e))) (q (q (w 0x170443986590cee 0x9c39087a30b8a 0x12843d581d30f5e 0x6aa182c49d0f4e) (w 0x1e7c11885b30c62 0x1bac10d810905a6 0x93c12981b504e6 0x3bc1828867048e)) (q (w 0x128c3d4878d03fe 0x159c0328027092e 0x9fc3d581d30f42 0x2e20d5c7af0f5a) (w 0x16240db85d302e6 0x94413985770436 0x279c43d8241049e 0x2e601385a31136)))) (q (q (q (w 0x8f43d3883d0d21 0x1e8c04780b9032a 0x16f443c81330e42 0x1e842b380650b46) (w 0xffa047c02703a6 0x15dc10d85d7082e 0x6540c7824f04e6 0x245404789fb10ce)) (q (w 0x199c18784d110f2 0x204443d89190b7a 0x74c0d589e70b46 0x21140d787ab04fe) (w 0x9c39087a30f5a 0x1d9443887350e9e 0x1e842b38065016e 0x9740bb408f8f5e))) (q (q (w 0x14bc0d5c9b50173 0x6d61278176835f 0x6be04781af0ec9 0x6de26f88c10e6d) (w 0x6e20ffc5430a2a 0x1e7c375892300a6 0x1e9c0ff83c10796 0x170444486770a5a)) (q (w 0x159c01382450b8e 0x1d3c27f873510ea 0x6bc0da87350402 0x1ebc43887650066) (w 0xce04787a1016e 0x9c24e81950961 0x125c25081b6816f 0x21ec33b89e70a86)))))) (q (q (q (q (q (w 0x14cc0d541af8b82 0x1eac0e980b70f4e 0x1943d085671046 0x1e7c1e081ae8357) (w 0x1e9c0d588670a66 0x159c0328027016e 0x1eac0e988230f42 0x1d940478033036a)) (q (w 0x1ebc43887350e9e 0x134a047c5250067 0x218a0d5c4cf10be 0x64c08041af893a) (w 0x138c04583450af2 0x279c48c84cf09a6 0x1c2a080c5e9004e 0x3bc056813d0286))) (q (q (w 0x6bc39a414380a6 0x6ea0d7c03310e2 0x9c0e982090286 0x6de10d89e4836b) (w 0x3d404486eb0ba6 0x6d40b9816b0af2 0x90443c8193031e 0x14943d581d310ce)) (q (w 0x168c43d889b0b7a 0x1e8c3bc81af13ce 0x1d3c3b280270e42 0x19401988710e6a) (w 0x1e843d6856b108a 0x15e207ac0331016 0xb9a02cc05b00b2 0x1eb42b585a30b7a)))) (q (q (q (w 0x202c0dac24f004e 0x12840ba808f0f56 0x1cd43a7876509fe 0x1e84032803310e2) (w 0x14943d5408f81ea 0x3d442281af036a 0x1d943a780650f42 0x50c0dc41b58066)) (q (w 0x74c4fd85a31136 0x8ea0a1c56b004e 0x74c4fd814308f6 0x50e3d5856b004e) (w 0x4041ff857d0c3d 0x295c2e9410182d6 0x50c0ca818f0202 0x5bc29287ab03a6))) (q (q (w 0x15ac0d781b502e6 0x1e8c3bc87ad108a 0x1d3c3b280270e42 0x19401988710e6a) (w 0x23c07a824f0f42 0x283a019c0331016 0x7b4203408f83ba 0x40627a87aa81eb)) (q (w 0x50e21a882f08e1 0x84a0b5c0530295 0x259a0d7c1e903de 0x8420dac4a30596) (w 0xca00cc1e90032 0x80653781ff844a 0x8b422481c9141d 0x7fe0ff80aa8423))))) (q (q (q (q (w 0x8ee42088e50fa5 0x9fe3f683c10f79 0x1ee2173c0770389 0x12443cb43058922) (w 0xc84358430f8936 0x1f1a195c5730d46 0x8d428e44018aca 0x5d42d5423589e2)) (q (w 0x168a20bc4ff0942 0x125c3cb446389ea 0xf04353447d8946 0x188438e44ab8d6e) (w 0x1b8c27c86fa8963 0xae01580ec89a3 0x9a2271c92d0fbd 0x2a113c22703ba))) (q (q (w 0x11c2085c10f0216 0x74c30a44f18952 0x4043d6450f89fa 0xeac26083a88203) (w 0x1e5423a87968983 0x156e47387a48a8b 0x16422b9c10513b5 0x6d438a416f82de)) (q (w 0x1646276851a8b13 0x1c642d2c4fd0e05 0x13f427d87548b57 0x17060ba82f88b67) (w 0x1c122e2c05d0f29 0x1f7a2ebc6e502a6 0x1bd22f2c7e11016 0x1d422f4c71502a6)))) (q (q (q (w 0x1a5230fc7bd09f2 0x1f9a310c15302b2 0x1c72317c56d0ace 0x13e43f646418c82) (w 0x97c52346a58ebe 0x1d3e31089528e43 0x1e8e0e088090e8d 0x1d3c38789130ddd)) (q (w 0x1eb60a986ea8f4b 0x20263ac84f90fc9 0x204e36084ff0da1 0x20560ab81530d71) (w 0x58434a460d8c1a 0x1a7a300c6010d72 0x564304469582c2 0x1a5c0ab86928c13))) (q (q (w 0x15ec3d346098c12 0x15c353457b8dd6 0x15143ce482f8f1e 0x1ebc2bd8764907b) (w 0x574374457b8f3e 0xf0436d479f8d8e 0x210625581610d96 0x21bc1fc83210f51)) (q (w 0x15fc296857b0b92 0x1b540ae86f68b93 0x60e0c186c69097 0x142a427c0270ec9) (w 0x1a2c40389ef095e 0x8b41b6884c900f 0x146c21184dc90ab 0x217e26d89cc90b7))))))))) (q (q (q (q (q (q (q (q (w 0xe82431c4850701 0x3c41f648678512 0x1844c048718796 0x13d427b87d690e7) (w 0x21e627d87e890eb 0x1aca33fc22d0cfd 0x218a43dc7990646 0x6543f04863853e)) (q (w 0xb741c648818eea 0x284c4248882871b 0x121450c8629145e 0x1216332829f0522) (w 0x18a643a88790fb1 0x912424c29f0701 0x1dcc27186fb01e2 0x1956408865490eb))) (q (q (w 0xa7c4154879886a 0x170e2e18766910f 0x222e07082670c19 0x1a3c437880707f1) (w 0x9cc12e860c900f 0x18862528620911b 0x223425282270dd5 0x7dc31e489382a6)) (q (w 0x7a413486ea912b 0x22340a9863d094a 0x22340e586209133 0x13841e08806911b) (w 0x1b5c365849709ea 0x228e36d86d90daa 0x1bdc37c84970d21 0x1294320857f0df6)))) (q (q (q (w 0x228c0a98273049e 0x9bc2998899111a 0x10aa44cc8931116 0x226c2858433076e) (w 0x13d440885a30cce 0x65442a86d909c2 0x1b6c36b86d3093a 0xede204826f0d86)) (q (w 0x21560ca84f50529 0xedc0e584a50e9d 0xede44c88931116 0x1b4c4388a6f0d71) (w 0x228e36186db0daa 0x93c14e83990dd5 0x9cc37b86f508ea 0x193425281530c82))) (q (q (w 0x22641db88a30362 0xfd4346429d9116 0x1be4127869109ea 0x9cc37b86fb0dea) (w 0xa7425281530c82 0x22641db864d1146 0x224c445826f0362 0xf242df8222853b)) (q (w 0x199c285843f0882 0x13843138811100e 0x1b5c36c849709ea 0x1b3c36286db0daa) (w 0x2f605e81da8447 0xfdc24b84f10969 0xe1c27a88110c8e 0x14b436b87ff0db2))))) (q (q (q (q (w 0x1af414e838504de 0x1b5424b86db0d8a 0x1eb20edc88b111a 0x129413981e904d2) (w 0x9a40f580e8876f 0xedc0ed43c98196 0x1ebc438876483b7 0xf243d387a90dd6)) (q (w 0x22340ed88a3094a 0x76e445829d070a 0xa7621a832d08e1 0x23a0a1c4f70285) (w 0x6c4244408f8362 0x11d42a841db83b6 0x1adc196c6af0d62 0x1f4c27083d2876f))) (q (q (w 0xf263ea87db0fae 0x76c44584a50d75 0x32c42f826887a7 0x4c165870b0e12) (w 0x1c54297870d1042 0x1b741e582530a5a 0x14b438a819507a6 0x1c7444586bb04de)) (q (w 0x2ad2065c1db0e0a 0x1d3a220c70b0732 0x1a4424b87170396 0xf2c12984410e36) (w 0x32c38c8a6f0dba 0x1c7444586bb04de 0x23c065c1db0e0a 0x1d3c0e58450811f)))) (q (q (q (w 0x137c51a851b073a 0x94c34885430e36 0x19dc1e986dd0796 0x12840478719095a) (w 0x1c1438e80cb0e26 0x222c13781db0d76 0x8944f2808f844a 0x222c40a86ba8197)) (q (w 0x2ac04740cb8196 0x27a4047c0cb0456 0x1672065c815044a 0x23c06581db8456) (w 0x32c0ed86ba8197 0x1802047c88b011e 0xb7400540cb94de 0xe7634a86c283b7))) (q (q (w 0x68a1e9c105114d 0x7400541a391f6 0x51c0a581050883 0x16fe32980d709e3) (w 0x210c524867509e1 0xd84226839e89e3 0x774016851b10b6 0x185c2c2857a805b)) (q (w 0x4844e8831b07f2 0x17243cf80690292 0x16ba1b0c57f0c62 0x14bc1b0457b804e) (w 0x85429680d7005a 0x7740d781f70772 0x29240d882730396 0xb604780cb09e2)))))) (q (q (q (q (q (w 0x26821b0c05f1335 0x34c53345af80be 0x8062df82008b93 0x23a2dfc4e10bc5) (w 0x16bc13142018402 0xa24005848f06c2 0x35c2268423073e 0x14441dc851d0a36)) (q (w 0x68c0f481af03ee 0x11142e4863d0396 0x1be433e86fa8347 0x212c0ae84970dfa) (w 0x15fc31881010446 0x35c0058361109e 0x9cc12781cb0a22 0x68c22285c903fa))) (q (q (w 0x23c065802d0402 0x18c4fb402d8362 0x212c1f2879e8197 0x30c00c82728203) (w 0xfc222800a8347 0x68c2d081470296 0xb6047802d0186 0xfc03d84430015)) (q (w 0x1ee06b81470296 0x47606b811d0295 0x1e6a016c2250059 0x5320d1c6b500ae) (w 0xbac31f420180de 0x98e06b82c68447 0x90a0b1c1630821 0x9c1224243804e)))) (q (q (q (w 0x91e0138246848b 0x19ca120c0270481 0x9c26442c7804e 0xb4e27e82d285d7) (w 0x12b21cfc3e90ba9 0x13f438f43b9804e 0x108e2b485508823 0x144214ec5690539)) (q (w 0x103413e444d83de 0x5960b2859a84fb 0x4a0b8c02702e1 0x7bc00c4013804e) (w 0x59e0b381688033 0x27ea0b4c26b082d 0x15740cc440d804e 0xfbe25183ee8333))) (q (q (w 0xc207dc02701f5 0x126c4164031804e 0xede47283b6882f 0x1e8a247c56b0a0d) (w 0x124c2fe44ad8abe 0x104601384108993 0x1842211c4930845 0x1594346450787d2)) (q (w 0xfa61f484c08a23 0xb219dc2870675 0x7c179402d8236 0x2ac01642f38c96) (w 0x111422044c1844a 0x51c0a58441807e 0x149c3e2444581ae 0x157e421800a8aa3))))) (q (q (q (q (w 0x1e822cdc0310f61 0xf1434845c98982 0x1d9c1e286e48bab 0x17f629a864c8bc7) (w 0x1f243e6857f0d21 0x53c37b46118f96 0x9740a846178e2e 0x9cc0e5870f0d52)) (q (w 0x84428d41518456 0x84611681e903ee 0x15d231fc4750845 0x11d441385f90816) (w 0x15d619281708817 0x1f243e385bf0f85 0x127c3cb45bf8f9a 0x1da224fc7930faa))) (q (q (w 0x1d1a2fcc0270a46 0x57436c465384ae 0x18042df46738df6 0x18043e545bf8bf2) (w 0x16fe31881c70b7e 0x9cc00c80c30f49 0x71c38085bf0456 0x172403e811b04ce)) (q (w 0x72432984468033 0x662e480190187 0x21e2223c1550e2d 0x14b411d45bf8926) (w 0x64298884e8bf3 0x19f60e386008ceb 0x1f1440184750965 0x1a3641f88110c8e)))) (q (q (q (w 0x1d1c34682670cf9 0x13c437e467d8b92 0x57410d86b70e3a 0x1b6c2df816102ae) (w 0x19f43f687cd0fb6 0x64298883f0a5a 0x1ac2278c6310cea 0x1b543e38161038e)) (q (w 0x64298874709e2 0x14bc23444f18b92 0xa1c015446988ce 0x1374297835509de) (w 0x7740fa80bd0a92 0x8ac0e3827303ee 0x1c042fc840509e2 0x172429887470a5a))) (q (q (w 0x7243a3402b8032 0x6401585c90a62 0x1ff451882128033 0x1b52015c647039e) (w 0x1b416140bd8c2e 0x78410b867b02f2 0x5e606b826304b6 0x108a0f0c1570db1)) (q (w 0x10d423a85b10056 0x1db43b584e107fa 0x9c3ba87710ede 0xb6c005402b8476) (w 0xd6425b85450636 0x1f8212dc4350846 0x96c20d87eb07fa 0xedc29c80bd086a))))))) (q (q (q (q (q (q (w 0x364337816d0386 0x7a412e81af0792 0x18942228273049e 0x204434586470cee) (w 0x71c314823b0056 0xae00c811b0912 0x14e42f383a3059d 0x6440cb84390b26)) (q (w 0x2584259845f0652 0x144420b84610c8e 0xee401385b708ea 0x1dcc3ef86b507fa) (w 0x1f3c3f687e50fb2 0x71c01587e90e56 0x46c24486290476 0x9a40f48a468057))) (q (q (w 0xae11280190056 0x1d8a05ec4451199 0x3cc2f083ab07c2 0x29bc3b386e50bc6) (w 0x21dc3fe841d051a 0x10d40e184230c8e 0x98c315816d08ea 0x8ec0ee852f0426)) (q (w 0x9c3ba876d0056 0x84e00c811b017a 0x96e3ba88810979 0x96c31f84c10f89) (w 0x8ec40886470b46 0x35c0aa871c84b7 0x89c35b82150db6 0x1c52131c1c703ba)))) (q (q (q (w 0x85436980d702aa 0x71c0ee8227065a 0x34131863f0476 0x84c408864704b6) (w 0xac08d823b0032 0x102c12880348427 0x554389425b832a 0x1ab410a86d101ae)) (q (w 0x340e381dd044e 0x9c39384bf04b6 0x16dc2d1858112c2 0x1f6c3b587d3004e) (w 0x46c11d80190426 0x14bc3da41558056 0xd2109c467078a 0x29bc3794035832a))) (q (q (w 0x13dc3b5821304b7 0x56c368421388ea 0x340e382270d5a 0x1a0c12d8253006a) (w 0x1f4c3b585590426 0x55427b87db09ee 0xac08d823b0032 0x1b5406b844682ab)) (q (w 0x77411386b1042a 0x29cc01a41dd838e 0x168c3ee81dd0e8e 0x1f5427b876f004e) (w 0x46c00c81550476 0x155c37741558056 0x556112815483bb 0x1b62109c4690df5))))) (q (q (q (q (w 0x71c11386b502b6 0x9c222871b10ea 0x1a0c2c286fb04a6 0x1f943ef84750426) (w 0x84e00c87ed0ee6 0x84c11586730f95 0x46c015815504ce 0x5560a786c28057)) (q (w 0x9cc38281e904d2 0x46c00c86e5088a 0x1f242cd86ee8427 0x161433b85ff0c02) (w 0x9c2d1881113ce 0x23b418a42278a66 0x89c24f81db063a 0x3640e381c3037e))) (q (q (w 0x7a4134866f141e 0xac00c8273035e 0xac29682130c52 0x9a40a786da8057) (w 0x1114139871d03d2 0x89400c802b0dfa 0x218a015c22514de 0x14bc2bf40d9890a)) (q (w 0x1c3c3e280f107da 0x90a0dfc6ef0ed2 0x18420e1c25301e2 0x1f413784c10a6e) (w 0x93c00c84450bfa 0x215438c421384e6 0x1b92113c7050e2a 0x17140dd415582aa)))) (q (q (q (w 0x1be201ac89b006a 0x13d4115c6d7029e 0x89c0aa80350b46 0x1d1c204864d01b2) (w 0x76c4398a4e806b 0x1b742ea870c83b7 0x1e3a113c71d0e32 0x1743ce86e90062)) (q (w 0x161433b85ff0376 0x168c40889e71136 0x89c0aa822b09ea 0xd429981db08fa) (w 0x7a422682690cde 0x2f40d7816d02fa 0x93c10981cd0e8e 0xac00c844504e6))) (q (q (w 0x6fc3e34031844a 0x14b422280358f9a 0x192a05ec7470982 0x55601f80070b2e) (w 0xe0c21381f309b9 0x2c1a9862d03c6 0x51c0a5803f02aa 0x130405e803501ae)) (q (w 0xc429685310e8e 0xac380802b0032 0x29f403d403184ce 0x1d1426087ca806b) (w 0xae01587010062 0x53c018c2670ddd 0x130438781510d9a 0x1d1c00c811d0056)))))) (q (q (q (q (q (w 0xf1434d407b8236 0xd60e58034817b 0xd408ec1cb0f49 0x99c015801900f6) (w 0x66338802b0392 0x1c12015c2cb07dd 0x1b5201ac6c302ae 0x184159407b82c2)) (q (w 0x3a416080e6829f 0xa6014808682a3 0xc4414282ed1315 0xab420e4155917e) (w 0x2860508688837f 0x1c520edc2c90621 0x15c20f1c7130932 0x53a109c047007e))) (q (q (w 0x1c179414f866e 0x89e0218316844b 0x15d2115c3430015 0x354533425b80ae) (w 0x99e062868484c7 0x9ca156c0cf0665 0x140a159c1f703e6 0x35429f419d833a)) (q (w 0xb0e27c87568583 0x1efc44080570055 0x1943f086b70f3a 0xc3c24a87dc8057) (w 0x7c00d8380859f 0x136c4288218803f 0xea210cc37f0702 0x86216dc06501fe)))) (q (q (q (w 0x60c3c8421981ae 0x26a415984dc8307 0xace1bd863b0842 0x15c0d184f90d39) (w 0xe9c303889b05d6 0x19401382cb0c36 0xbb60b086d28347 0x151a179c7c50d5e)) (q (w 0xbcc0d1861f105e 0x19441280270306 0x864159833f094a 0xf7c29683bb0c46) (w 0x135442b41838a4a 0x1d1c0c18a4b0c76 0x149417b85310392 0x60e0e580650a5a))) (q (q (w 0xd8c421866b06fd 0x60c17883db0676 0x60e29283df0582 0x22f443b8a83073d) (w 0x1b320d1c0650596 0x129410cc60912b6 0x14940c183df0567 0x14c0b841838396)) (q (w 0x1664334832b0e8e 0x1e5c00581051086 0xbc603287910f2a 0xbce3a380530ae9) (w 0x210c2cc86690d52 0x1f1c3e2800b020a 0x157c19542f780ca 0xab416082f08623))))) (q (q (q (q (w 0x1b1a178c5310a5a 0xbc43848157094a 0x31403d42f18f22 0x41442181470d62) (w 0x191c25a407b8016 0xbcc353431d88ea 0x41442186690b32 0xb0418e81a30016)) (q (w 0x31417642f380ca 0x41442181470d5e 0xc4403d82f30016 0xab416082f70ace) (w 0x1ee29682cf0a62 0x6d434081c70e8d 0x180c43b8961063a 0x1c3c2b2847507d6))) (q (q (w 0x1f1c3d887c5100a 0x1b520dac065059e 0xbb638b8157094a 0x68e19081a30639) (w 0x1b2a176c56705da 0xbb43868157094a 0x55c25286d285db 0x1ec0da82ed0e2a)) (q (w 0x14b41dd82f1059e 0x1ee29283df0a62 0x210c334802b10d5 0x149415682c10016) (w 0x1b6a015c5310a5a 0xac38e8157094a 0x1f343ce87e70642 0xf7c013818300f6)))) (q (q (q (w 0x12941ce402b8a4a 0xac3b483df0396 0x1dba03dc5310a4a 0x159c24d807b0346) (w 0x1d9c3b1876d0eea 0x14941dd802b0ed2 0x4a015c5310a5a 0xb2c03280f704a6)) (q (w 0x1ee0e582b28027 0x60e25280b90741 0xf7a0d1c2c30fbd 0x14941ed82850306) (w 0x4a015c02b06d2 0xb40614013832a 0x72c356402d80ca 0xb601684cb09fe))) (q (q (w 0x30e18782cf0f29 0x141a0c1c22f04d1 0x1a720dac51510fa 0x6445a422f89fe) (w 0x126c3e2426980ca 0xc8438b42c18f22 0x65430942c38e12 0x1e442b5879a85db)) (q (w 0x138c2b587c485e3 0x19411c8747032a 0x1ef42b587b085e7 0x1bbc49b870e85ef) (w 0x71c10c430f8c1a 0xc760e582188623 0x1e72194c04b0349 0x1f72196c7910ace)))))))) (q (q (q (q (q (q (q (w 0xc2c18482cb0642 0x10043e6433380ca 0x1944df433b8c5e 0x13e427e87e88687) (w 0x1d6c27a875c86ab 0x250c163436986aa 0x19409f40bd817a 0xb1e03283aa827f)) (q (w 0xe9a1bdc0650751 0x1941fc437f80ca 0xe7e03283ac873b 0xc22183c065060d) (w 0x194181430980ca 0xc2e032830a8607 0x174a1d0c0650c4d 0x19440843a780ca))) (q (q (w 0xeae03288168753 0x1a2a1d6c0650b45 0x1944f343b780ca 0xf26032868e8773) (w 0x10321f5c0650ac1 0x19400643f980ca 0xbbe03282ee801b 0x2a2a200c065081d)) (q (w 0x1941f7440b80ca 0x103603289ee87df 0x1a42207c0650e8d 0x19430a441780ca) (w 0x108603285b48837 0x2da211c06508b9 0x19428840b780ca 0x6f603281bc884f)))) (q (q (q (w 0xa52222c065091d 0x194231429580ca 0x5a60328168888f 0x143a07dc06501f5) (w 0x194260445d80ca 0x23e032808e88c3 0x194a231c0650b7d 0x19432a446780ca)) (q (w 0x66032801888d3 0x193a032c0650285 0x18141e441438036 0x89600d822488eb) (w 0x2882242c01f0455 0x12261aa88230732 0x123e36b81570f91 0x127e0fe85ab0912))) (q (q (w 0x12f633489070295 0xfbe165819507dd 0x1f240ae80b90df1 0xd5624486d706aa) (w 0x8a611489c70a39 0x60a244c05d0611 0x60e1aa875b03da 0xd543ad822d0c69)) (q (w 0x60c0ab86d683db 0xd543ad8a350f92 0x156c0bd82288307 0x118400681830453) (w 0x1d6c2ac87c90a9a 0x232c31e418386aa 0x1f242a68461001a 0x13061aa875b0ab2))))) (q (q (q (q (w 0x13042ad8399091d 0x146c0f680d70e32 0x13042ad839508a2 0xd543ad822d094e) (w 0x35c0c18718872b 0xd543ad8a3503da 0x1534230800d0452 0xd543ad85590f92)) (q (w 0x153400c4183872a 0x60e0c183550eb6 0x340c181c90fc5 0x1d6c2ac854d08c2) (w 0x11420c1c7c906aa 0x62c13e41ed86be 0x16840eb81468453 0x3143d541d78ae6))) (q (q (w 0xf24437839c84fb 0x9f613e86d686ab 0xd7e42186b302c2 0x1acc03184bd0f55) (w 0xd7c27386d702c2 0xd7c06787aa86bf 0x1be40ae827c86bf 0x65414a427d86be)) (q (w 0x17dc1a3828113aa 0x5d410481d10006 0x16c3cc89810fae 0x16f409f82c700ba) (w 0xf241d6889f0c0a 0x125c3ad80df0686 0x60c3948787011e 0x9c0778719015a)))) (q (q (q (w 0xeec09840038ada 0x72c3f1800304ba 0x12e43a186d70152 0x44402387710f76) (w 0xbc025803f021e 0x3b2001c6b3000a 0x21c09887f50462 0x1674091402f8152)) (q (w 0x2794279405b8746 0x44c0f281fb06d6 0xe6c076805b0f76 0x49c026825d0462) (w 0x5c12e802f0df2 0xc005801b018e 0x1be435986d7012e 0x105440687aa8007))) (q (q (w 0x1be402682310106 0x2a412e8128802f 0xc37c8017005f 0x5640a986d70d66) (w 0xe13e871902ae 0xbc054808301cd 0x54c35986f90462 0xc0a3871902b2)) (q (w 0x54c25286f8802f 0x159c1e08354805f 0x279407587eb070a 0x21ec25182310306) (w 0x5401387430f32 0x1dc43dd807300ea 0x41c08481d70016 0x1360a5803f0206)))))) (q (q (q (q (q (w 0x3a43f1838507c9 0x9c1e182310396 0x24c08b87710f76 0x1a40318799022a) (w 0x13437c815f0d66 0x5c01787190296 0x52a00bc0030306 0x1be40a3810300c6)) (q (w 0x5840ae87190d66 0xc00b86d702ae 0x5e04281308007 0xbe09f858f0759) (w 0xfe2001c0030f91 0x125c3fd404d832a 0xdfa02dc13304de 0x191418340638782))) (q (q (w 0x21e1b983188107 0xfaa047c2bf0261 0xc7c0cd40c78b02 0x6a401b82e305a2) (w 0x91c12182db073e 0x197432d85850c0a 0x3201bc0ff09a6 0x9c0198461038e)) (q (w 0x7fc3d785650eca 0xce3d081cb0f52 0x4a412685350651 0x1c2c08381f103ce) (w 0x1e840ae81570dd6 0x71c13982310d92 0xce434803304ae 0x164206fc1ef0551)))) (q (q (q (w 0x25841f540eb8466 0x446262831681db 0x1d22089c4a11069 0xca091c0270382) (w 0x66e0a5812781aa 0x172a0ebc0270751 0x138420641e580e6 0x7ee3fb801883cf)) (q (w 0x11920ffc8950cad 0x282c1d640ed81da 0x13f40e983f88487 0x1a4c10f86b4848f) (w 0x9f612b863c84df 0x70c078858b027d 0x9ec22f87828387 0x13ec0c1428184ee))) (q (q (w 0x9b6136862a8553 0x1b4215fc05d0615 0xb4638987c302ae 0xb8e3dd83e30f6d) (w 0x59218fc0d70065 0xd941ab416588f2 0xd1e258870e8653 0x82e124820b04e5)) (q (w 0xc344c082dd0811 0xd562cf87388493 0x1bba1afc9510d99 0x1f143e687910026) (w 0x4e2bf87690f62 0x138c179856b0ed1 0xbc4405832c85e7 0xcb62b3871c85e3))))) (q (q (q (q (w 0x8a2192c3250611 0x9b401742298562 0x2604019402f8266 0x8c00580450a06) (w 0x7f4432814b012e 0x25e31589a700f2 0x2512158c1fd0381 0xd9616e800b0042)) (q (w 0x52c02380210015 0x20621b5c07910ca 0x21940908a6f04ba 0x1240d382d905aa) (w 0x71c03c836b038a 0x1e44d88864834f 0x1e44d981a685b3 0x10d405c8772834f))) (q (q (w 0x12dc219842d0ed6 0x160401186870636 0x714301814b08da 0x4840058365058e) (w 0xec402382230ece 0xeec16c886501de 0x154c0e4876f034e 0x9c16280790aba)) (q (w 0x20a431580970562 0x704397409783fa 0x9c0fe826b012e 0x297c4b5814a812f) (w 0x1cbc3968119022a 0x1cd20d3c62b004e 0x69c0a3872d01ae 0x69e04b862b0e66)))) (q (q (q (w 0x640a5822d0881 0x34c2ca42238aa6 0x2a111c0270446 0x33413e8763114e) (w 0x154c00c802701a6 0x118411181470446 0x18ac0d381230aa6 0x25c09140cd812e)) (q (w 0x1144698212812f 0x34c06b8a5f10ca 0x18ac03c814b00f2 0x1e32069c097019a) (w 0x25c069876302f2 0x25e013862b019a 0x7ea066c20d0b39 0x33610580cd0aa6))) (q (q (w 0x64069c1af0c79 0x7fa0bcc55301af 0x6413281a7845a 0x3340bc88cd0aa6) (w 0x4cc29e80970266 0x92c04b40cd812e 0x5e42a9801882f3 0x19820d7c17904fa)) (q (w 0x233400c822d0c6a 0x9940668179035e 0x25e2a980970266 0x6406981a70031) (w 0xc641748316819b 0x20ac1c887a081a7 0x8b451a851b084a 0x118400c863d03ee))))))) (q (q (q (w 0x5e6010800d0302 0x2c068c0d10f41 0x184010800d08c2 0x35e06b8179039a) (w 0x8b410a81e90c79 0x11843c880d70032 0x33604b80cd001a 0x33406bc6710675)) (q (w 0x5e6108863c819b 0x5e400cc6230031 0x15ac35a40cd819a 0x19c406641818d52) (w 0x69e2128450819b 0x8b43fb820b042d 0x7a617f82ce835f 0x9a20fdc4fd093d))) (q (w 0x128c24441ff8a9a 0x44e13581128417 0xc92106c4a3057d 0x124c46a4211892a) (w 0x88e27b84628427 0xfba0f4c1e90665 0x12642e04265804e 0x70e01381c284d3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(6,11677450286),(9,623992510003987374281532899375),(11,8117508748118953459857),(12,16913465527),(14,101167351849095),(15,118761685377159),(18,16980517096),(19,516155),(20,7674750842310646415500),(21,1094496220117393614),(22,76171219002263457036509200),(23,316948317427267393174611607566),(24,12281708572),(25,214),(26,837756402310848570),(27,160632386989300444661250819980686965194783),(29,8117486230120816607376),(38,316948317427501595750008479770),(44,122406174417886809864421391),(45,11142342353119804121105),(49,12765709902292852555850),(50,316949224232560306154298130479),(61,16174530717),(62,138554572652590),(63,116008611299462),(64,1751962931102638098),(65,12802535827099206893582),(67,8634058125027579117706),(71,5111763977949877227739496502763668),(72,30226244894692669781499910),(75,639039),(76,98416425255046),(80,116010826260627),(83,87421711704208),(85,2072760),(90,27587070081730625922353529660552942241622184280074),(91,38689980141187678482087983),(92,2039965),(94,37783396492986988307562525),(97,131957100494959),(99,1661898639163637822),(101,968374535870103697),(102,1499214),(104,100615448584288),(105,113813212414094),(107,16107626625),(108,74962330121229603585056975),(110,963870386017198219),(111,16712007869),(117,16712098024),(118,316948317427501617192095957034),(122,1121528264047132851),(125,38689980154698477364133914),(128,4868288383326301785067632783458366),(133,102814874558598),(136,936862535235584167),(137,1360143716006092842),(141,1532087),(142,16174530716),(143,113812742332555),(145,12214329398),(147,10671546503),(151,116009685147786),(156,121510196502728),(159,10551816850382935736334),(160,309519165923789295375412863002),(161,824254950485975175),(162,716158662683549838),(167,1085496716705276043),(168,6789090952341408055430),(170,614091105900292572028834799814),(177,1819518574713471015),(178,2292182188483658255546109779050506),(179,247607957310063223079140941863),(180,576517380843626510),(181,10671538191),(183,18611321846567199462334625549256024098),(184,37783101309046964621795342),(187,2039996),(188,16712081591),(191,8523413684433464967302),(192,136349106577424),(193,16241320050),(204,309521584070648515997811310680),(205,10671472775),(206,69520134529876093897367686),(207,1058448728514674830),(209,1117021362663121002),(211,1080992017096958119),(213,921139219441970304837766365234),(215,136901748514982),(218,309519165923766794971609792538),(219,16979828793),(222,11693407055853687609605208276125465695437935886367),(223,886400735498763035596059910182),(224,12550848575),(225,37781108803954885181751310),(234,100067236438159),(235,1860057022767939643),(236,968361340858122378),(237,1085484072322023622),(238,1116978479696125980),(240,1116976278525452319),(241,1053968767246000158),(242,118209245339783),(243,2596457950851595152252338470355006),(244,827016490425324027076103684110),(246,1080992019110355094),(252,13761568335255637671942),(253,133051511136311),(255,16643973216),(256,932332544376094859),(261,12322785372643577421855),(262,12322780866295170981919),(264,12322933991431280402446),(265,108203325499062034197168166),(268,10604445840),(272,1135024761962668147),(273,38690090848697359949873208),(274,1089990971020664967),(275,936862535571259531),(276,36271648864106050285305890),(277,8523368657784717525126),(279,819734305005428752),(282,139104932790425),(285,131957100691567),(288,1414163272303001642),(289,316948317427298931567753478166),(290,1414163272302936090),(291,38689869474233485082574874),(292,73148535450834849361936523),(293,12214329375),(301,37783101309046414865981457),(305,118208171483271),(306,32342123342444150420529166),(307,968370137823649937),(308,886400735683243987683269599279),(310,10603716663),(311,9150269686871960772624),(319,9298276025712023183453),(320,1630431715351429187),(321,14794739153262386675778),(328,1044962122311327951),(330,38689980154699576070455334),(331,136355549880537),(334,111225640025575111036100625),(336,968387731083485319),(339,1499302),(340,16241320039),(342,1094493471136538771),(343,1040450275608494287),(344,12549873719),(345,10604486800),(346,127007620407462),(347,995413729243398294),(349,977398781045178520),(352,128656685785184),(353,8855364983771751915550),(355,1558296054712582170),(356,132505379938511),(358,136905506881689),(360,126454441640038),(361,11437499272096421175334),(364,113811198828691),(365,12765561280206010277919),(369,7505090787060335940274012853846066),(370,70730683825120790760251596),(371,932341341542989959),(373,1360145915297783822),(374,264948790484262719457119920175),(375,12765561280206010277917),(376,13825482830),(377,9150639005139001679915),(379,136354072633434),(380,886400735683257500131486654502),(384,1085485721589465289),(385,12322920481182758551622),(386,1080983764786307162),(387,12322920481182758551566),(388,12322920481182758518798),(389,12322920480632667160590),(390,1040455773166624934),(391,10604478616),(392,11745345688),(398,16174530712),(399,12282224791),(404,1103514964244193426),(405,1080977169931051089),(406,1134993976173797406),(408,1040449725315334286),(410,69823804979453883109982342),(412,9298249016208954138736),(413,16913399937),(414,131955691233424),(417,316948317427434059349931573274),(418,1522266157712302098),(419,1135026963468754974),(422,87421510344839),(426,95667981844526),(428,13577380161131920351249),(429,1044962121573064870),(431,85772108300319),(432,120407194738827),(436,136355683680375),(438,2007224),(439,968388282986668167),(440,127008760782983),(445,1558296054712647706),(446,828762947891486858),(447,1558296054712647754),(452,972895730972352647),(454,1058459725174284427),(462,12987084341976316444752),(463,1558295504352788506),(464,37783396492997435614281784),(466,113809252556943),(467,316948317427298932117844934678),(468,1860057022767939646),(469,316949224417054772337985437752),(470,1945625415687979070),(471,8633913992245169840270),(474,1035927976296177703),(475,1891582220159533118),(476,1873567821650051134),(484,1927611017178497086),(486,1022436975872401546),(487,1058470171273412778),(488,1040445877024710791),(489,113810125070475),(495,138553297944732),(496,113812742193227),(498,35667481079691966308540478),(499,1040432681274695830),(500,57491443542417847953778846112267059206),(501,1909596618669015102),(502,309519165923766777377276010522),(511,194620672491619),(512,37783285803524145908678718),(513,109960760467590),(515,1121530463741853880),(517,316948317648898581472310083646),(519,12483674158),(520,11437499272096421175318),(523,37783396492997435882717244),(525,38689980154698477364199450),(528,12987052816778924785689),(529,63145347830456800377835441619514777626),(531,4612217505313005895742),(542,7651278944),(545,1040449725315375251),(546,7708187196958688130282974519984208),(547,15938563406965527920702),(549,1089998118115131558),(550,12685074582),(556,127008761258150),(558,38689869474234035106930714),(560,100613904670767),(563,12685000750),(564,316949224417027747441686331448),(568,13577380161131920359471),(570,1562819447361486910),(571,41376927422658410936198717563786805270),(573,499769),(574,131955220668463),(577,968387729405624455),(578,8523368657784717566090),(582,124524082331790108523298904),(594,1286297),(596,309521583996843522005056110626),(597,9298140877039728304144),(598,12215238719),(600,9298140884736309698590),(606,118208171581582),(609,111830250545372059864416338),(610,12215181455),(611,8966158069548157419667),(612,13208413754460270772294),(614,972895730300936330),(616,1116992773615968284),(619,716156463190491274),(626,1121523865061097589),(627,87421443301514),(628,932356186829086859),(629,1675407239156768852),(631,981904030141407378),(641,8486322025257252274310),(642,842260551895761030),(643,12765628834750780792858),(649,8633913992245169733770),(650,14020088508102268911676),(651,119861331779735),(656,837748702038147101),(657,837755302262349882),(670,12215107647),(680,16979411040),(683,9150287705671201398812),(687,716158662213771398),(695,14351864145614343323654),(699,1747451633954258978),(700,14942159955973048975366),(701,837755302799220799),(702,1842027226129039394),(703,138553096110173),(704,3481969),(705,10588926528356308271118),(706,3547451),(707,113811198722191),(708,7342811680216845032806332179537950),(710,14315123807345938333762),(714,716157561896435770),(716,96217939001483),(718,1532088),(720,87421443252359),(722,819742001586921502),(725,1089971175985963038),(727,111611101716619),(729,126456051982451),(734,3547447),(737,981886983817895994),(742,30225396254375692260884508),(743,3350845),(744,91819892392071),(747,837756402579284026),(748,118208171581587),(749,118210050646163),(750,222109000056931),(751,15052993570294320398402),(754,128651182932074),(756,1053929184693141601),(757,6863008546769201127487),(758,3023183),(760,3481935),(761,3514703),(762,3187027),(765,96217939001490),(767,3416411),(768,85772108693601),(770,3514715),(774,86871888822369),(775,9298248963432396005392),(780,34155733486843123370377230),(783,1117012566570098778),(784,84122303995935),(785,16913465473),(786,3449191),(793,5829855740962542395422),(795,2974043),(796,972895727415115923),(798,16711647415),(800,138549069578364),(801,309519165997517732023195992098),(804,102814941413406),(805,118211594018951),(806,131957100232815),(812,3449203),(818,1117024664487215270),(820,87421711663243),(821,968361341193633926),(822,96217939026059),(824,2072759),(828,1040432681274720431),(831,136904768413846),(834,96217938968721),(850,1135043457754038391),(895,86869069873182),(912,2072729),(923,16712106216),(925,100065759191064),(926,83570534989848),(927,5866749241205663326232),(928,128658296397871),(935,86871888756833),(975,927827295346630734),(978,10604478608),(1015,981870484633411611),(1016,9187564043226314096814),(1017,13208400242012188368931),(1018,14832836817),(1019,136901480038566),(1020,131956831797359),(1024,2941231),(1028,1117024661198004336),(1029,2072825),(1031,13872496542763753201752),(1033,1035927980054863896),(1037,118208171548814),(1038,8855148803293056737310),(1039,3481959),(1040,711654509138894875),(1043,109412398870107956040917039),(1045,977397681265098894),(1048,116562259992721),(1049,954876934080757899),(1051,123315045737123898500644930),(1052,8855419025868775497821),(1053,123617129618052973334986786),(1054,9298240005716868702286),(1056,9298140881440928964701),(1057,87421711687819),(1058,136353804632183),(1059,136354878374007),(1060,1040450275608486038),(1061,1080949682677350497),(1062,1121530463808970936),(1065,932341340804661275),(1068,16712098008),(1070,1139531662541144204),(1072,118208171557017),(1074,113811198828698),(1075,1117012018358452376),(1078,851267201528725534),(1079,3514721),(1087,87421711769734),(1088,9298212957725321977899),(1089,1040449725382910154),(1090,8043496567099238236206),(1091,8523373161384681005198),(1092,3481903),(1095,10670530575),(1096,93698576846899878155304982),(1098,16712114359),(1099,1117005969500332110),(1101,3547439),(1102,3416445),(1103,3514655),(1104,1121530462063755417),(1108,1116992773750186014),(1110,87421510426771),(1113,102815008776326),(1114,136351656632416),(1117,120410952949907),(1119,8634058125577939419334),(1122,16644964481),(1123,136351656714294),(1128,1080992564033478686),(1133,8633787858466026315806),(1136,136354877939814),(1140,128654538301536),(1150,932332543839166602),(1155,118208171532426),(1162,13872496542762679066649),(1163,9298275992726473170974),(1164,3416435),(1167,6789090952341408063631),(1169,120407194837134),(1172,120407194820742),(1181,972895731106103367),(1186,113810125013127),(1187,1058466322848465038),(1191,111829992263922432835280951),(1200,3481963),(1209,10671538203),(1211,9298086821201158496334),(1212,113810125037703),(1216,1040449725315760270),(1218,936862535503962271),(1227,116009148268691),(1230,136903694680169),(1234,1058442130840731787),(1235,932356186829086879),(1236,179),(1238,87421510361227),(1245,133056142303399),(1248,8929206035155875692742),(1249,309520677191744295698673778750),(1250,2028466290842674116885172300431366),(1252,13356005721448725102666),(1254,1040449725517127830),(1255,12765709902292852490266),(1256,114363102093451),(1259,936862535235395729),(1260,113810125013137),(1266,16980050077),(1280,932356186828890247),(1287,1035929081647349934),(1289,8929264583050610270409),(1303,1040450275608510671),(1307,8117274542246028501131),(1308,990879339733221515),(1311,120956816408716),(1320,1040450275608092807),(1323,1540153),(1335,1507485),(1337,1507389),(1352,139103053611165),(1356,136903762043084),(1366,136904768684185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1920f3c4f503cd 0x153401640658ad2 0x84e27b8212805b 0x9a2111c5690445) (w 0x158c0f3426989fe 0x19624b806483cf 0xb213ec2a905c5 0x221c266402d9016)) (q (w 0xc341b8829f000a 0x3dc37742a9866a 0x663388018857f 0x4fa041c083058d) (w 0xae40d342cf8b06 0x10c42358512834f 0xe0c3d041438286 0x8b407a8a0e85c7))) (q (q (w 0x70c01840f58032 0x1da4056870f00ba 0x6bc10b837d039e 0x6411680cd0fee) (w 0x35c03e84610f9a 0x69c17140318ce2 0x1f4230820f0cfe 0x8b4050867101ae)) (q (w 0x34410a40a18032 0xc40be800b0142 0x8b403e846101ea 0xc633880d70032) (w 0x26400e80230285 0x5ec33c83e7035e 0x101a00ec019045a 0x7404cc22d112a)))) (q (q (q (w 0x6200ec0310032 0x5ec0e640318132 0xb3a04cc031054e 0x9c251805d01e2) (w 0x1c3c06587a08143 0x18f422680ad0142 0x740048a6f0dde 0x11843b48099045a)) (q (w 0xc40bd807d01ae 0x334153816d0ce2 0x6200ec11b0032 0xd7a00cc01d02f2) (w 0x1834387401d8c1a 0x1f600c853c8063 0x26627c821f0755 0x1c3a050c22f0d59))) (q (q (w 0x78438d40cb865a 0x28e05f80a2819b 0x12dc25983211079 0x34625287a4817f) (w 0xe2c32140d78432 0x127402640f5870e 0x30400a814a809b 0x30654c8032802b)) (q (w 0xa6416482270601 0x9340f581288237 0x5e623a85068287 0x1b920bdc2cb060d) (w 0x1fbc3b380f31042 0x5f60ca80fa81e7 0x7020d3c2e10505 0x10c11541af8032))))) (q (q (q (q (w 0x10e1c48883062e 0x76a0e0c2330b39 0x274410041c385aa 0x78614789c4839f) (w 0x3ee20d816701f5 0x8ac14f82dd09d1 0x4241a6892283d7 0x83e07f839e8403)) (q (w 0x31e24b80c708e1 0x552042c0850251 0xc3401941558592 0x15ac2b385e4842b) (w 0x14038819c842f 0x1bcc0f586e8833b 0x124424984950dea 0xe7425781e683d7))) (q (q (w 0x89e27a83a90c16 0x15f42ce82510dc9 0x1b7c37884af0a82 0x12d20c5c18b0436) (w 0x10fc41b818b0952 0x1b9c36f86f10a16 0x199c32383c709c2 0x13d42b483a90cee)) (q (w 0x6441d86e28317 0x20dc25a84810457 0x191c0c5838b07e2 0x1b9c36f86f10752) (w 0x8aa0c5c4f50ad2 0x1b7c37886e504a2 0x124429986f48457 0xe820c5c18b045b)))) (q (q (q (w 0x62c1f986fb045a 0x1bbc37d853b0afe 0x15a4254850c8317 0x952116c4e109ea) (w 0x173c116822b0472 0x79c240847f0bbe 0x1b9c36f86f1082e 0x212406481ea8457)) (q (w 0x124c37086e90de6 0x8aa0f5c497092a 0x1bac0f583a90cce 0xe140ee83870716) (w 0x1bbc37d84f50ad2 0x89c24641dd8316 0x62c0ee81990752 0x138427a85690dde))) (q (q (w 0x1642ee418b8df6 0x209c0ca82eb0226 0x1c74200871680b3 0x13f429781828333) (w 0x13f4296818283bb 0x13440ae88b483d7 0x241c36c866903fa 0x13e4019814b018a)) (q (w 0x13f429281828457 0x241c263800a845b 0x192a117c07500de 0x60c115837109b2) (w 0x7f4423803309fa 0x1b64077886084a3 0x9fc19181610106 0xb2c0298555116a)))))) (q (q (q (q (q (w 0x211c115822f0f36 0x1f7c01984fd0306 0x77430f84f903d6 0x273a12ac22d03fa) (w 0xc2c2f785ff12e6 0x2c1a98383051a 0x1ad402f88b5120e 0x14c2aa825104aa)) (q (w 0x8ac117879b0596 0xcc27e8183108e 0x187c27c81eb0fbe 0x7f411686a503ba) (w 0x7ae27c871b03bb 0x3aa115c0b90c01 0x60c0ee822d8892 0x8b40c141dd89fa))) (q (q (w 0x56445a422d89fa 0x1c6c0e586b503fa 0x7760ee84f9045a 0xa4418684bb0221) (w 0x842414111853e 0x756186833503aa 0x1bca069c0d30515 0x584016422d8172)) (q (w 0xb60fe88471026 0x60a128c1590f85 0x7f442384fd10b2 0xb212ac1dd0307) (w 0x13fc3e182550732 0x7f401981dd108e 0x1f0c0ae822c805b 0x211c1cc881309fe)))) (q (q (q (w 0x60e0c181fd0066 0x4841a9809d09b9 0x2760a3814b007e 0x34a090c22f110d) (w 0x28bc1a580d3853e 0x8b600c84ac83bb 0x4942bd82670a41 0x6bc116802700fa)) (q (w 0x4140ec422f8066 0x1b942ec85fb0bd6 0x9c1178033035e 0x1f6116801900fa) (w 0x1da2116c5ed06b1 0x1f6013807d035e 0x1f143c882c102f1 0x6be0f8812882f3))) (q (q (w 0x3ec117c47b074d 0x226c0dc81bb02ce 0x12404340fb875a 0x26ec1e740498632) (w 0x8420b3c9a7130a 0x14b40014211845a 0x9562978002845b 0x1b6a133c253082d)) (q (w 0xa1c08d427f8a56 0x7c31c800a8237 0xa6629880028507 0xa7e1de83bf0b19) (w 0x210c13185d90015 0xb061ea885c854f 0x6f624e81950379 0x25840e981d100b1))))) (q (q (q (q (w 0xeb41f581bd1136 0x202c36c4059893a 0x12a422241d18ad6 0x14341fb83f3070e) (w 0x199c30584e10742 0xb3e2b383a90cee 0x6f4170c1c70d7d 0x7ec36186d303a6)) (q (w 0x14bc29b85330006 0x1aec29486db0ace 0x1b3c36286bd054e 0x6f600c86c10d9a) (w 0x5d4146844b0da1 0x17cc104830902da 0xeb41e481d30b7a 0x14dc2b384fd0d86))) (q (q (w 0xc8c25186db0006 0x2b435f82c10a5e 0x51c2cc80390d8e 0x424005805300de) (w 0x1a4c10088bb1246 0x1b0436681bd0432 0x2a037c0190e76 0x6f61b082631176)) (q (w 0x1b34037860d0c02 0x159c0e886da80df 0x1b5401683b883a3 0x6d628381b50bfe) (w 0x260435f881302f9 0x94c0da86c7038e 0x14b429286d30db6 0x5f602f80190d82)))) (q (q (q (w 0x13f40e9822f08b9 0x1cec360817d0006 0x125c35f417d8032 0x6d60e581c70daa) (w 0x1b1c369814f0da9 0xb84251849d092e 0x46405686c302fa 0x16bc0a4814b01de)) (q (w 0xf0c0e8800b00be 0x53e13186cd0d96 0x14b430c82cb0da5 0x13f401680030daa) (w 0x8060e5810082fb 0x1b04141838502fa 0x1ae41e180190e76 0x51c03486c700a6))) (q (q (w 0x53c00480cf0296 0x1b2c36686b90c1a 0x14b40fd400980de 0x82a0a7c0190d82) (w 0x17cc1c280ad1276 0xf241f2802f067e 0xb2c369814f0686 0x1b0402e83210106)) (q (w 0x20e35d81d10032 0x2b44e681690da1 0x267436c414f805e 0xe74109841d070a) (w 0xc5418c831b051a 0x5d4103821b03a2 0x14c09d89810da2 0x181416382c5029e))))))) (q (q (q (q (q (q (w 0x16f4312833f0c16 0xedc1a183a90792 0x6439d86c1075a 0x1b2c07f86cd03a2) (w 0x1b3404186c700de 0x1b2c07f80190e76 0x1b52041c6bb00de 0x744366414f8396)) (q (w 0x1ad40ac87ca82fb 0x202c17941d18e36 0x82e292800283f7 0x2202109c2170f89) (w 0x6c40fd87690ace 0x188a0fdc213032a 0x7ee0fd81c10a56 0x85e3e185670fb5))) (q (q (w 0x8be3e885670f81 0xa0e089880104d1 0x643a985670ebd 0x1da42b387748583) (w 0x135415d851c85c3 0x171c44481128577 0x272089c1d30482 0x113c29782bb0a2e)) (q (w 0x97406f885909ba 0x44c001827103ee 0xb0431189a903f6 0xb842098405049e) (w 0x145c4cb409d84ae 0x1374450852f09de 0x44c00181f710b2 0x95c170809d046e)))) (q (q (q (w 0x26a40fd8413080a 0x27612782c10c46 0x27410b844901bd 0x5dc311409d8c46) (w 0x1bba04ec0d7013a 0x272089c6fd0ace 0x754019409d8396 0xa1c15c815483ab)) (q (w 0x9420481d508a6 0x6c400c85290a4a 0x55604e880b05e2 0x60602b81cb0301) (w 0x10c40bf84c50335 0xb2c185828d01ae 0x642a7852905ee 0x149420481cb0426))) (q (q (w 0x10cc01240d79016 0x6c406b88e10506 0x17cc00c88c70426 0x7ec2a981b90b5a) (w 0x60429280030a9e 0x9604e880b02aa 0xcec012880b1189 0x159c3d84025804a)) (q (w 0x8cc1b6409d8f7e 0xfa20aac73701af 0x2e4089857f01ee 0x2741178293051e) (w 0x74c10485bb0c0a 0xb040ba85530a9a 0x5fc0e182f082ff 0x207c20e87f3051a))))) (q (q (q (q (w 0xb840e982090b72 0x153c2a685330a6a 0x213410b81750aa6 0x8cc0aa84330582) (w 0x8b401280d71016 0x940198a990722 0x1fcc1a081e082ff 0x189417782c7083a)) (q (w 0x6ec2d385a90bfe 0x154c2a7854d02d6 0x3dc1608175045e 0x73c02782fc82d7) (w 0x5ac17882d5065e 0x15fc29a82e10396 0x32c05c811307be 0x5f405880b3015e))) (q (q (w 0x14cc04e80331142 0x94243852d0006 0x8cc42682170582 0x554405843301ae) (w 0x1474060817f015a 0xcea027c0d70466 0x13e012804f0a4e 0x13c01285270c45)) (q (w 0x340e488c4804b 0x97c0bb8553004a 0x940e4800c809f 0x96027833b0aa6) (w 0x7bc09882f50075 0x206c019403b83e2 0x74c0d98242809f 0x94135824709fa)))) (q (q (q (w 0x1e4405c879e813b 0xcc11984ed1142 0x1bb2060c019112e 0xf2c1e0852f0172) (w 0x57405c86fc8197 0x8cc45080cb0db6 0x21bc1ce803309da 0x155419080bf0ca2)) (q (w 0x216429683850866 0x212a05fc02501d6 0x2fc05c80331142 0x2fe27682330182) (w 0x640e584490141 0x28429280be8143 0x2fe060805701d6 0x1a9437181410e91))) (q (q (w 0x68c404887f1166 0x72c13180ef0a4a 0x22a434e81490a5a 0x6405f884503d6) (w 0x30402e805700a6 0x95c4948012817f 0x2e40a4827304c6 0x14b429282330e1e)) (q (w 0x3ac05081cd0066 0x14c0d880bf03fe 0x4e060805d00ae 0x1b8c360815d0ea5) (w 0x16ac537881b0143 0xcc3a6805d0466 0x4c001836909fa 0x1c6a009c0530032)))))) (q (q (q (q (q (w 0xd3c00140bf8c66 0x32e27680028183 0x102206bc4dd0005 0x136400140eb897e) (w 0x50625f83568227 0x14320aac0250a15 0xd2c001416b804a 0x5f61a9800282ef)) (q (w 0x12d20bfc4d50005 0x942594181804a 0x68e012839c8337 0xe9a0d9c0250a85) (w 0x12fc4e041c3804a 0x73e01283a8839b 0xeda0eac0250759 0x941dc41e1804a))) (q (q (w 0x7ee01283c883df 0x284a109c02507d5 0x942054217897e 0x90e25f860e845f) (w 0x108a138c4bf0671 0x9405b4283804a 0xa1e0128294816f 0x5a2147c025088d)) (q (w 0x9422e4169804a 0x36625f80d88527 0x89214ac02508d1 0xac0014225897e) (w 0xae601283428057 0xa156c2ad0005 0x9412342bb90b2 0x3b601280ec848f)))) (q (q (q (w 0xba0ebc02503ad 0x12fc13e402f804a 0x92625f824884fb 0x132160c4bf0651) (w 0x9404c404d804a 0x48609080028133 0x89a0bcc02502f1 0x940634227804a)) (q (w 0x7760ee8002818f 0x59a07dc02501f5 0x941084167897e 0x9601280588423) (w 0x2a001c2cd0005 0x1660f285990bb6 0x16408a81e50a09 0x94c141824480b3))) (q (q (w 0x140a07bc0f7078a 0x1b6002806d0342 0x4562ae849d0019 0x1eda0d0c3810065) (w 0x1c8436541e5860a 0x1d440e981c3043e 0x149c0f287bd09ea 0x14ac3b380270416)) (q (w 0x91605680190a52 0x13241c2828d0341 0x19943da83fd0446 0x207c3dc87b701d6) (w 0x82c3de84f50426 0x1d9c013852703ca 0x86c12285290a56 0x91621a82f88343))))) (q (q (q (q (w 0xb4c141c0190ea1 0x16f410d81a102da 0x79410587bd051e 0x14ac3b380270a4e) (w 0x13d412241a18a52 0x6860d080aa848b 0x14c09e814d0e19 0xbac09ec0ef015a)) (q (w 0x9c0ea889b009a 0x19c10886a6858f 0x1c320a6c14d110a 0x3bc09e814d026a) (w 0x9c006828d015a 0x14a43dc852b0ece 0x22c0fc84ea827b 0x65c26784d306ba))) (q (q (w 0x66c09e824708b6 0x10ac2188433058e 0xb4c102816d0022 0x1c8c3bd80eb0a76) (w 0x68428087b90f6e 0x16040ea85bd03a6 0x13f40f789190426 0x9c29381e50416)) (q (w 0x46294852b0ece 0x4f60c082290335 0x53632f85f50689 0x134c0d5835d0116) (w 0x64409e845b099e 0x84c2c081d3048e 0x9c27e81ef1232 0x6ac1ae814c8303)))) (q (q (q (w 0x4f422d84cf09a6 0x16040e9819109fa 0x13f40f789190426 0x2260c08089004e) (w 0x22409eca730481 0x14043db87230a76 0x13f40ea858503a6 0x104c2958767004e)) (q (w 0x14a4293820b0436 0x6ac22d813c8113 0x66c23c857d0cc6 0x5b40c3842b0866) (w 0x4410d80890412 0x1ecc39180eb0a76 0x68428087b90f6e 0x7542c285bd03a6))) (q (q (w 0x7bc48c82130b02 0x149c0f2820b09fa 0x14a42958767004e 0x137c20381a08023) (w 0x74c00887b504fa 0x79427e81ef1232 0x14ac3b380270a4e 0xca044c20b0a52)) (q (w 0xca09ec0ad03da 0x2b419f828d0706 0x2a640d385f6829b 0x106421b8033068a) (w 0x22c09e8519029a 0xd74044821b040a 0xff413e84d309be 0x207c48c80110f6a)))))))) (q (q (q (q (q (q (q (w 0x75410981ef0b7a 0x1dec10584fd03a6 0x7943dc87b70f66 0x14ac3b380270a4e) (w 0x14a414181a10a52 0x226131855e8023 0x132045c1d30385 0x98c005404d83a6)) (q (w 0x1c0c153869c827b 0x536019815702c2 0x219a0c0c15d0dc5 0x6043a94187850a) (w 0x6461e582668303 0x6020aac22702a9 0x294401941819522 0x2163fa808510fe))) (q (q (w 0xf943a6829b13ad 0x1d5404282a7108a 0x7c43ae838f0446 0x72c10d87590172) (w 0x1a7437189e504c2 0x55c0b0815d0e06 0x1d4c0c083bb0246 0x57c3a940858d82)) (q (w 0x21639080848247 0x2820c0c0c50065 0xbec24540a18e42 0x7c42a581310a4e) (w 0x9844f281cb03e6 0x1b02042c0a1010a 0x27943a981610462 0x1b8a050c0850d3a)))) (q (q (q (w 0x21434e80a10246 0x24c118891e810b 0x139c00581470296 0x1a740ae86c10b42) (w 0x1d4c0a9870302be 0x17c02740938dc6 0x1a740a987030126 0x1d4c0ae86c102be)) (q (w 0x28625280938dc6 0x1b043a9814d0125 0x1540b440938142 0x48e15f87b08143) (w 0x13203dc07b0239 0x129436986c301fe 0x1884188411d89fa 0x9b408e800d038e))) (q (q (w 0x4760ab8019010a 0xcc269833f056d 0x2b422c871307fa 0x196410181c302da) (w 0x78414581d30b7a 0x2344382871503aa 0x3ac27e821b023a 0x82c293801104e6)) (q (w 0x214136807b0a56 0x9841ec83d70032 0x4760f882728023 0xbe24b809d005d) (w 0x1f1c07f8311001a 0xf5403d87b10ed2 0x7207fc13309fa 0x14ac07f414d8266))))) (q (q (q (q (w 0x92c04280b102ae 0x1b0a07fc14d0032 0x1b5424b852b0106 0x13f403d83bb01fe) (w 0x92c188800d010a 0x1ee01981330032 0x5040ec864b0015 0xcc1ea83d70bb2)) (q (w 0x3fe01c81ae8107 0x279404181050cd2 0x44387408384c2 0x70a008c07b0106) (w 0x212c1aa821b092e 0x97c0e581c704e6 0x802041c019010a 0xd5425180fb01c6))) (q (q (w 0x1e7c077805300ce 0x27640a3814b004e 0x13f42ed80cf0dca 0x38e0ae86e70de2) (w 0x1b9401381d30105 0x5240a58119015a 0x98c071800b00be 0x57400c808509fa)) (q (w 0x4401883bb0066 0x149c0bc408380f6 0x51c0778595004e 0x1ec4131890713b2) (w 0x1342a840e3837a 0x6404284fd06aa 0x3bc2ca81c7009b 0x98c071805f0292)))) (q (q (q (w 0x13f41dd80830066 0x440188019010a 0x24019403180f6 0x1bba018c0110062) (w 0x180435486cd02b6 0x1ec2008c0110062 0xba018c6ed02a6 0x4ec05a402f89fa)) (q (w 0x8f40dc405f892e 0xffc0b184ce80f7 0x1ec12080b7031e 0x5d40b985790c3a) (w 0x82407e813701f2 0x226c0e9802f0386 0x19640ea85850b7a 0xbe27e849703c2))) (q (q (w 0x91c0c7819300bd 0x75444d802f026a 0x16ca017c4fd092e 0xc84063405f8552) (w 0x119c06f884b0866 0x8cc13981c70396 0x20e32c81e080f7 0x6ca042c5ff03dd)) (q (w 0x22740f740b58cee 0x84a06fc4910a2a 0x20cc0ed40e38be2 0x20c418940f98236) (w 0xad40ee40fb80c2 0x11c18c40fd8492 0xf4023812a8233 0x1ab413486ae8237)))))) (q (q (q (q (q (w 0xfc51b41358d3a 0x1e9400582dd0632 0xd9c04d82190192 0xde411681cd06c6) (w 0x2a09dc03306ea 0x50604d80330192 0x1d9c3ba80630ed1 0x18142de820903a6)) (q (w 0xb440ba81fb03aa 0xb9c186800d0ff2 0x25c29a83cd08de 0x53616284fd05fe) (w 0xc6200bc259002d 0xdbc19b801b029a 0x4ec293814101b6 0x4bc00c80930136))) (q (q (w 0xdd41bc81cd0512 0x2b419f8033045a 0xcc1bc813b071a 0x6c005413b8a66) (w 0xcc1bc83190136 0x1c6c21984768283 0xa7406383fd02ea 0x1c3c38b881d0e26)) (q (w 0x31e38187150d2e 0x10cc11784e50d69 0x1abc09a83fd048a 0x5d40f086250142) (w 0x1ac40ac87c6826b 0x5d44488134829b 0x1ab209ac1d50b7a 0x4d4049416384a2)))) (q (q (q (w 0x191c063814d02c6 0x193419a805f039e 0x1407d84e9001a 0xbfc04b81db0282) (w 0xdd400c833f015a 0x304075834906f2 0x17e1d9813b0066 0x26c005801b010d)) (q (w 0x4ec019805f06f2 0x30602481c4810f 0x12c4063c3e106fd 0x1c3c1bc833f0416) (w 0x13fc0fd86050e1a 0x17c00c87030e26 0xbfc04b813b03c6 0x5a400641358066))) (q (q (w 0xbfc04b805300e2 0x86c28f871a8283 0x81c122843302e7 0x674006817504d2) (w 0x236c26981d30e0a 0x21c0a081350582 0x26c19f80ad0e2e 0x7542de871506ea)) (q (w 0x13fc0f086590c4a 0x78c00c87030e26 0x25c09d803300be 0x270c324413585fe) (w 0x10cc28481728283 0x340ba8269040e 0x50416283190b0e 0x8bc26981d30e0a))))) (q (q (q (q (w 0x1c5419f82c111b6 0x18940ea85bd0e1a 0x25c27f81e10cb2 0xe24005414185fe) (w 0x5040bb80f90592 0x2b40f18713026a 0xcc1bc83750136 0x64381805f0276)) (q (w 0xad406941358e1e 0xdd4021812f090a 0x8fc040412f86f2 0xdfc104808d053e) (w 0x3b430285bd073e 0x7aa040c1fb03aa 0xa441fd8081155a 0x5b416282ab057a))) (q (q (w 0x25c07e898101a6 0x1c1c388833f05fe 0x2060bb870d0e1e 0x2042c381130669) (w 0x2344097800501b6 0x26c05681770592 0x1c5400c870300be 0xde41ba80430276)) (q (w 0x662040c033026a 0xbfc04b80d9046a 0x444075831b0e2a 0x10a4010843301b6) (w 0x20407585a5061a 0x6404d81350086 0x4ec019837906ea 0x20607581108087)))) (q (q (q (w 0x61403880490a05 0x612024c4cd0102 0x12419e81c7066a 0x3ac00c8021117e) (w 0xde40e682890276 0x8602f803306ea 0xc62024c0710181 0x206095811b0072)) (q (w 0x4fc1bd809d0b85 0x24c04080f30062 0x462046c2ff012e 0x227c302808d007e) (w 0x124006874103f6 0xcfc05682ff012e 0x7341b183670086 0x16cc02f837506f2))) (q (q (w 0x3ac0198021061a 0x2a024c0190276 0x73414482df1402 0x4ec019837506f2) (w 0x12602f809b0092 0xc4c10c80170039 0xb7c005801b0192 0xd9c144809b0086)) (q (w 0xdd41bc81cd06c6 0x12409d803300be 0x6e0878080802f 0xc42bf8061018d) (w 0x1814295801b0f4a 0x1d0417f809703f6 0x12400b819d001a 0xd8c010830d0b66))))))) (q (q (q (q (q (q (w 0x25c0e680eb06ce 0xdd400c833f05fe 0x4ec019805f06f2 0xa409c40178086) (w 0x20c403080fb0096 0x1f9c440805a8037 0x1abc01286b6803b 0x1a7c35086ab0d32)) (q (w 0x1f140b887688043 0x840ac8055003a 0x760ea889b029a 0xc627480a90235) (w 0xc4006864d0039 0xc6c41887a50416 0x10c09d82ff012e 0xde400b817701f2))) (q (q (w 0x26c00280db0066 0x8200ec0190126 0x5d40508207036e 0xc40068163029a) (w 0x8ec0ea85bd0f4a 0xa2a010c2ff012e 0x3ec16b803d0052 0xabc010802980c2)) (q (w 0x4ec1ba80ad003a 0x5c0bb80f90086 0x1406d803306f2 0x7600c80930136) (w 0x3ec00d82d707b9 0x4a407282728037 0xf402383db04c2 0x1a9a010c7a505ae)))) (q (q (q (w 0x1da2018c69f05b6 0x56402a87c505d6 0x754302889b0062 0x13a4006864d03f6) (w 0x741dd801b0042 0x17c19f82ff012e 0x5dc07c80430276 0x36c0198379002e)) (q (w 0x6e04d8019000a 0x147200ec8310051 0x13e40e8823702fe 0x24c00e82990036) (w 0x6404d800501b6 0x5c0bb837906ea 0x47a002c0870066 0xc7c002401786f2))) (q (q (w 0x7648380328037 0x86002812700fd 0x8400d801701b9 0x160028181000a) (w 0x5e1bb83931055 0x6e116840501ad 0x860f8803b011d 0x1ec405b81d304a9)) (q (w 0x1d4c01680f704a6 0x12ec21740298032 0x52c00583d10046 0xc60e58669014e) (w 0x1f3410580eb0429 0x1e4401886ef0052 0xed40dc805300ae 0x19dc44d858502da))))) (q (q (q (q (w 0x73c0ea82870c0a 0x23a4354819503f6 0x1f140e481cb001a 0x643a9802d004e) (w 0x9ec26140298ed2 0x6543b0829904f2 0x9dc0f080ed0cb2 0x45427c826b04f6)) (q (w 0x72439840318362 0xc6295878b0062 0xa6407581c90fe1 0xc43c4845703fa) (w 0x4540ca80ec8063 0x9c13d8277081e 0x14424403b8ec2 0x72401d403d945e))) (q (q (w 0x1b12018c031005a 0x9ec4a7404382ae 0x38c106404984f2 0x9dc10740558946) (w 0x9d402a405784f2 0x8b43c1405584ee 0x1df202fc03100b7 0x1dec1bf80618782)) (q (w 0x181429385330f16 0x9e413b80490cb6 0x17c27e80310f06 0x1fe29a876080bf) (w 0xc6018878300be 0x17e13c827700c5 0x15c1cf88530e0d 0x84a031c27904ee)))) (q (q (q (w 0x2060ba841f103e 0x9d40e487310942 0xc43c084ff04f6 0x21c013807e810f) (w 0x1cc41358080810f 0x21c3c184990392 0x9d4018878109fe 0x14ac3c5403184f6)) (q (w 0x84c4b080819392 0x9dc14c84fd010f 0x1e1424b826b04f6 0x14d43c1408d8062) (w 0xe7a046c731011a 0x1814383830b111e 0x84c0fd80550be2 0x1dec13c827704ea))) (q (q (w 0x1841764055892e 0x9543c587830ef6 0x9e413d820b045a 0x1cc404684fd0ec2) (w 0x9ac12a805480c3 0x18401887850e62 0x20e041804880ab 0x125c135806100aa)) (q (w 0x1d8401887850e62 0x9ac0414055811a 0xc43c28731092e 0x1dea030c08d0ec2) (w 0x82c299878b1386 0x125c135827904ee 0x18401887850e62 0x1df4046803b0f06)))))) (q (q (q (q (q (w 0xf41c88120811f 0x60c27e81eb0ef2 0x1543bb8133011e 0xe64021877c811f) (w 0x13e43c48779007a 0x1c1c02a87770306 0x18402d4043811e 0xee04680430076)) (q (w 0x9543bd808500ad 0x1e0424982990ec2 0xbfc04b80310f0a 0x18c036866a8087) (w 0x7ec07686050f06 0x1d840c682550ef6 0x1e402c82a10a06 0x9ec13b80430e0e))) (q (q (w 0x1e04249803b03fa 0xbfc04b80310f0a 0x59407640438ef2 0x10e429a87830502) (w 0x84c31289610832 0x9dc13a823903c2 0x6c4000877f04f6 0xc43c284930076)) (q (w 0x1d82000c2ff012e 0x25c02180010106 0x1e143c0849305fe 0x9c04140018062) (w 0x12bc11682808087 0x17c44b084190606 0x9d40f082130c4a 0x43bb827b04ee)))) (q (q (q (w 0x1e042498043004e 0x1563b080310f0a 0x14c257819f0501 0x107c185830302da) (w 0x18942f889610832 0x9dc13a81e10426 0x1e04249803b04f6 0x43bb80310f0a)) (q (w 0xec02c826d00aa 0x1d82000c77900aa 0x8b2013c0270562 0x12443c1865b0092) (w 0xc43c2802703f6 0x7ec248878300fe 0x12601380310f0a 0x14d43c18491010d))) (q (q (w 0xc43c2827b04ee 0x26043bc4055804e 0xec000807105ba 0x1c1c06a877880af) (w 0x251c3bd803700c6 0x9e413d80770546 0xde3c182ff0362 0x1e0c01b80570015)) (q (w 0x1d8402181d30922 0xec018878500aa 0xde02486050002 0x1b143be81570e0d) (w 0xf41988017019e 0x1df2000c0010ef2 0x1ac38386a102b2 0xdc01d800100f2))))) (q (q (q (q (w 0x9ec04087828003 0x1d84013821312c2 0x43bb84950086 0x14d413b80310f0a) (w 0x1ddc24a80430ec2 0x601887850002 0x82c3c54017845a 0x124410989611392)) (q (w 0x9dc00080170f06 0x9c018878504f6 0x272431b805e8003 0x9543c1878b0ef6) (w 0x9ec13b822d0416 0x427e80310f0a 0x643a540018efa 0x245438140018002))) (q (q (w 0x199c0088019122e 0x1c6c35d84f5039e 0x25dc1e9813c802f 0x9c412183e50bb2) (w 0xe3c27a80990442 0x9c00c8092804f 0x3d40aa402782c2 0x6404982cf043a)) (q (w 0x1af436a84e103ce 0x73c33380270db6 0xca013c00109ea 0x1b640b086b5054e) (w 0x55c3e64027804e 0x55c3e340318e3a 0x1f1a01bc7170daa 0xee37b871702a6)))) (q (q (q (w 0x1f1a021c117021a 0x29401d40499096 0x26a402180370146 0x1ea201bc7a906a2) (w 0xab201bc0371176 0x4cc0f584fd0732 0xdc41c87c68087 0x1ac202ac8ad0206)) (q (w 0x1f1c37b815f13b2 0x15e45681030176 0x7a202cc22d0185 0x8b40fd828d0be6) (w 0x27c3dc80590706 0x16603e8797006e 0x141c3f385270fb9 0x7ec149860504a6))) (q (q (w 0x57c358405b80fa 0x16c23e800d0d0a 0x14c3d4804300b2 0x3bc05d87b90296) (w 0xdc00388b30ede 0x1d6445681030dee 0x1e5c3e380550032 0x1ea2003c07d00ae)) (q (w 0x1e00380490bb2 0x81a01bc07d0375 0x1f41d0404380fa 0x15603e81c28093) (w 0xf9202bc07d039d 0x1f40ea405980fa 0x17e03e81e080b7 0x84a030c07d03f5))))))))) (q (q (q (q (q (q (q (w 0x42b7406380fa 0x3603e800c80d7 0x109a036c07d082d 0x1f4147407180fa) (w 0x1fe03e822280ef 0x402040c07d0529 0x1f4032408380fa 0x21603e82b880cb)) (q (w 0x262043c07d03cd 0x1f40c5408d80fa 0x403e8024811f 0x403e82ce804b) (w 0x1ee03e807a812f 0x22a04cc07d0321 0x1f406f408b80fa 0x403e802e8137))) (q (q (w 0x5e03e80168003 0x5ea013c07d004d 0xc6c038402f8936 0x13dc21d81be80e3) (w 0x128c0e4800c80fb 0x1ae0358576813b 0x68c19181cb0d25 0x1b5404e806110de)) (q (w 0x24c36c84f900b2 0x16636d86cb0782 0x27e03380790d45 0xb641e985d10015) (w 0x1ac2050c09f0d46 0x284051c4950392 0x71c0b080e10c02 0x8c23789a68143)))) (q (q (q (w 0x2c0a58107075e 0x71416c83d310ca 0x18040b0809f0d46 0x28c07080a1038e) (w 0x3841888161038e 0x2860e587168047 0x3424b80e10432 0x2764093800a8147)) (q (w 0x72c3cb800707a6 0x1e00684970946 0x38400381cb1095 0x8c051800d092e) (w 0x740a5400782ae 0x76070860107a6 0x29600585d90065 0x1a8c1e9801d00ea))) (q (q (w 0x128c05180070c02 0x5840ab8023001a 0xf4c052400781c2 0x740938944803b) (w 0x340e486d4803b 0x8e36384a3092a 0x8c0a2866909ad 0x1b1c04e86d48047)) (q (w 0x7401184a50e7e 0x1a9a00ec2b3000e 0x8e0e980bd0a66 0x1d600e82310c01) (w 0x1ba44bc818102a1 0x1ad204ec6010e9e 0x1abc426822d0046 0x2740af86ad0d6e))))) (q (q (q (q (w 0x95c0fb81f50a46 0x45425184a104be 0x1d40e48273001a 0x8e00e80190126) (w 0x1144d281670459 0xb64432800b008e 0x1abc351809f12f2 0x125c2488495001a)) (q (w 0x743a786010d62 0x1e402740458046 0x125c24a800d0dd2 0x8c022815f0dee) (w 0x7600e874f0c02 0x1c32011c3c1010d 0x14a429384730b12 0x137c295854b006a))) (q (q (w 0x1c031808d12c2 0x44188800d02ae 0x1c024803110da 0x24c10f860d02ae) (w 0x2fc10580318032 0x24c0ab81eb019a 0x72c16140458032 0x182c12a83470842)) (q (w 0x864003804500ae 0x1c2406680bf0062 0x64049815703d6 0x1160e586008063) (w 0x9740e5802104e5 0xe3c0404021845a 0x10cc15386b504de 0x58400380450042)))) (q (q (q (w 0x64049815703d6 0x20a010c02b0062 0xcaa022c5570afe 0x11e2ec81a30112) (w 0x13e2ec80890955 0x11c1c782a70d69 0x5840108045009e 0x15c305803102ba)) (q (w 0x24c0ab81eb000e 0x8610582550032 0xbec02881cb0915 0x28e4098854b0a4e) (w 0x279413081f103e6 0xe3c04640118022 0x4415386b50486 0x58400380190126))) (q (q (w 0x1aa022c0210062 0xa4c12381a90326 0x51c03380ef001a 0x2cc05781890296) (w 0x1b9420882d3015a 0x20437e85bd0a56 0x1bec10f804900b6 0x18042ab86df0de2)) (q (w 0x1c0188021008a 0x24c0ab81eb02ba 0x5d402140218032 0x260402d86f30b7a) (w 0x2c0e385af001a 0x276410f80ad019e 0x180437d806904c6 0x7ac0ae8007061e)))))) (q (q (q (q (q (w 0x8400c809302ae 0x2c48389448063 0x4b2022c5d907a6 0x254024801710da) (w 0xb444e6844302fa 0x1c0e5871700fe 0x87c0ab80bf0432 0x840188045019a)) (q (w 0x28200bc0190126 0xcc4389804780fe 0x2fc10c8017074a 0x114066821f02ae) (w 0x6404980210062 0x10c0b6835a802f 0x11c2de843305a2 0x5c056805b0102))) (q (q (w 0x2fc10c81eb000e 0x114066821f02ae 0x6404980210062 0x8605c860c802f) (w 0xe444434031802e 0x6e06582bb0036 0x74c149847b00a9 0x3bc4d4801b09fa)) (q (w 0x27640a480ad000a 0x114300400580d2 0x22cc43f86e48037 0x1a413180050292) (w 0x6404980310036 0x1600b815d000e 0x57405c81c10dc9 0x13f40454007802e)))) (q (q (q (w 0xc605c80168037 0x143cf807b002d 0x4c13240478062 0x1bd419081c7001a) (w 0x13f4016822d0dee 0x1e7c0de86ed008e 0x6404980070062 0x5c115800502ba)) (q (w 0x24a002c0170042 0x212000c0190002 0x24409b880f06ba 0xfd41908327001e) (w 0x10740b4807d07ee 0x199c0ba843500ca 0x13e402f862500ae 0x1c41724007892e))) (q (q (w 0x1b4c10581870db6 0x3e36a822d007a 0x174190802f0e79 0x1c368800f0d8e) (w 0x1b2c36780610be6 0x1b540e3800d092e 0x24c36c84f9063a 0x8403786bb0032)) (q (w 0x1732003c0050432 0x1b4011821d0902 0x279436d83c1012e 0x13e409286bd0d9e) (w 0x8640e3800d092e 0x24c306831d0daa 0x1b5400680010032 0x1af4367831d038e))))) (q (q (q (q (w 0x32007c6bb0432 0x1af43678001038e 0x1435d80070432 0x60028219029e) (w 0x1b540da809704fd 0x86c00080350396 0x1b6427c8007001e 0x6404982190042)) (q (w 0x1403786cb0d7a 0x1e00486008003 0x5ba004c4a7004d 0x341c5803702d2) (w 0x86c0e4804902d6 0x6b400486d504e6 0x13840368023049e 0x1b6400886db1082))) (q (q (w 0x199c36586bd0d9e 0x7402d889b00ae 0x2e400c809309fa 0xa9c25e805300de) (w 0x260008005000e 0x1a007c3d311f9 0x28fa008c0050172 0x7c0058039007e)) (q (w 0x441058059070a 0x2400786c70056 0x400385d9097a 0x600c800500de) (w 0x51c0a480ff120d 0x82a002c26113ca 0x96c3e34007844a 0x263b487c50052)))) (q (q (q (w 0x1f3400482250459 0x764039800d000e 0x41c08481050016 0x1e4415386a90bb2) (w 0x1f2a003c001008a 0x8b400d821f0172 0x6404987690012 0x2b415386a90d9a)) (q (w 0x3425180050f9a 0x1c0a389070cda 0x1600080450f22 0xe400282590285) (w 0x51c0a489070082 0x26b40054005800e 0x98c11c85db0b2a 0xa4c1f6843c800f))) (q (q (w 0x1ec43778253078a 0x2624b87690246 0x243e6804d0415 0x1da409180190126) (w 0x56c35481cb0f8e 0x3400086cd0dde 0x1bbc0ad86a9038e 0x1c0de80010d9a)) (q (w 0x14377815b0d52 0xc44002c0010d9a 0x12c08e8128800f 0x694126400984ba) (w 0x2400581df0a6a 0x1152004c25d0216 0xa942178297042e 0x16f4021816d076a))))))) (q (q (q (q (w 0x1f2c3e3849700ee 0x1c3c05880190a6e 0x1b343e5821f03fe 0x72c0e080090532) (w 0x943e64009801a 0x1f0439287c50416 0x7fc11687690f8e 0x1da452b801b0172)) (q (w 0x2c424b825d0012 0x24c0e5870f0f8e 0x1400086cd0032 0x141878007001a) (w 0x1294000c0050432 0x1e2f487c4800b 0x1c1f682550afd 0x1e32087c70dde))) (q (q (w 0x1344012822d0bd1 0x7dc32088a1011e 0x8c400c809304be 0x340e5803b0002) (w 0x1bc436f85d7038e 0x8c4139800502a6 0x1c8400040098002 0xa4c11680068017)) (q (w 0x3c4005864104a6 0x24c00486ef0ed2 0x72c01d84970032 0x1e0e3800d000a) (w 0x1c6c04d80990dfd 0xf2c129849703d6 0x13f40eb80b48013 0xe64450800309be)))) (q (q (w 0x24c12983cb0012 0x125c00082310032 0x2ac32040038e1e 0x1c36e87050006) (w 0x411881c7001a 0x167400281cb0076 0x406880010462 0xe5c00a84028007)) (q (w 0x9cc0fa80e901ce 0x8c400180c51036 0x330002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h88 h90 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1356,Z2512,Z3737⟩,⟨(R u88 Z389 88),(R u34 Z1723 34),Z2768,Z3878⟩,⟨Z638,Z1961,Z3071,Z3963⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2221 u111 111) u123 123),Z3335,Z4091⟩⟩,⟨⟨(R u65 Z128 65),Z1414,Z2623,Z3784⟩,⟨(R u65 Z452 65),Z1790,(R u63 Z2824 63),Z3904⟩,⟨Z669,Z2019,(R (R Z3122 u123 123) u128 128),(R Z3995 u43 43)⟩,⟨Z1065,(R Z2275 u112 112),Z3525,(R (R Z4115 u43 43) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1469 u61 61),Z2665,Z3818⟩,⟨Z543,(R u98 Z1840 98),Z2914,Z3923⟩,⟨Z761,Z2070,(R Z3199 u61 61),Z4030⟩,⟨(R u88 Z1158 88),Z2332,Z3589,(R Z4133 u112 112)⟩⟩,⟨⟨Z330,(R u96 Z1542 96),(R Z2722 u61 61),Z3848⟩,⟨Z565,Z1905,Z2966,Z3943⟩,⟨(R u16 Z795 16),(R u98 Z2145 98),(R u63 (R Z3247 u61 61) 63),Z4051⟩,⟨Z1273,(R Z2379 u112 112),Z3644,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1367,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u1 Z417 1),(R u98 Z1739 98),Z2793,Z3882⟩,⟨Z648,Z1983,Z3086,Z3969⟩,⟨(R u18 Z974 18),Z2236,Z3422,Z4099⟩⟩,⟨⟨Z185,(R u90 Z1424 90),(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨(R u90 Z497 90),(R Z1796 u97 97),Z2860,(R Z3909 u112 112)⟩,⟨(R Z718 u80 80),Z2027,(R u127 (R u125 Z3153 125) 127),Z4011⟩,⟨(R u18 Z1081 18),(R Z2299 u61 61),Z3539,(R Z4120 u43 43)⟩⟩,⟨⟨(R u65 Z239 65),(R u125 Z1480 125),Z2678,Z3827⟩,⟨Z547,Z1860,Z2926,(R Z3929 u43 43)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2091,(R u125 Z3212 125),Z4034⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2343,Z3595,(R Z4138 u112 112)⟩⟩,⟨⟨Z335,(R u63 Z1569 63),(R u125 Z2743 125),Z3859⟩,⟨(R Z614 u80 80),(R u98 Z1932 98),(R Z2989 u26 26),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),(R u63 Z3269 63),(R Z4056 u112 112)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u63 Z2396 63),Z3668,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨(R u1 Z426 1),Z1753,(R u63 Z2808 63),Z3886⟩,⟨Z653,(R (R Z2005 u111 111) u119 119),Z3096,Z3973⟩,⟨Z1032,Z2252,Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u90 Z1432 90) 96),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z518,(R u34 Z1811 34),Z2880,Z3914⟩,⟨(R Z723 u80 80),Z2041,(R u127 (R u125 Z3163 125) 127),Z4020⟩,⟨Z1129,Z2311,Z3553,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1509,(R (R Z2696 u84 84) u114 114),Z3831⟩,⟨Z554,Z1875,(R Z2935 u61 61),Z3934⟩,⟨(R u16 Z779 16),Z2103,(R u63 Z3235 63),Z4040⟩,⟨Z1247,Z2363,Z3613,Z4151⟩⟩,⟨⟨Z342,(R u96 (R u88 Z1643 88) 96),(R Z2749 u119 119),Z3864⟩,⟨Z621,(R u98 Z1942 98),(R u90 Z3004 90),Z3953⟩,⟨Z924,Z2166,Z3318,Z4062⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2446,Z3684,(R u90 (R u82 Z1328 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1393 u95 95) u123 123),Z2615,Z3765⟩,⟨(R u65 Z446 65),Z1777,(R u63 Z2817 63),Z3898⟩,⟨Z658,(R (R Z2010 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z3978⟩,⟨Z1044,Z2259,Z3496,Z4111⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z2654,Z3809⟩,⟨(R Z534 u43 43),(R u98 Z1828 98),(R u88 Z2901 88),Z3918⟩,⟨(R u16 Z727 16),Z2053,(R u125 Z3175 125),(R Z4025 u112 112)⟩,⟨(R Z1153 u24 24),(R Z2324 u111 111),Z3577,Z4129⟩⟩,⟨⟨Z314,(R u96 Z1529 96),Z2706,Z3837⟩,⟨Z558,Z1892,(R u125 Z2955 125),Z3938⟩,⟨(R u16 Z786 16),Z2117,(R u63 Z3243 63),Z4046⟩,⟨(R Z1260 u26 26),Z2375,Z3635,Z4156⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1668 1) 34),Z2757,Z3874⟩,⟨Z630,(R u98 Z1949 98),(R u63 Z3025 63),Z3958⟩,⟨Z960,Z2211,Z3325,(R Z4081 u43 43)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2456,Z3704,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1363,Z2525,Z3738⟩,⟨(R u88 Z391 88),(R u34 (R Z1729 u2 2) 34),Z2776,Z3879⟩,⟨Z645,Z1979,Z3073,Z3964⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2222 u111 111) u123 123),Z3337,Z4093⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1415 u26 26) u32 32),Z2624,Z3786⟩,⟨Z455,Z1791,(R u63 Z2826 63),Z3906⟩,⟨Z670,Z2020,(R Z3123 u128 128),Z3997⟩,⟨(R (R Z1070 u81 81) u86 86),Z2276,Z3527,(R Z4116 u43 43)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1470 u61 61),Z2666,Z3820⟩,⟨Z544,(R u98 Z1841 98),Z2915,Z3924⟩,⟨(R (R Z771 u80 80) u95 95),Z2083,(R Z3200 u61 61),Z4031⟩,⟨(R u88 Z1161 88),Z2333,Z3591,(R Z4135 u112 112)⟩⟩,⟨⟨Z331,(R u90 Z1545 90),(R Z2724 u61 61),Z3849⟩,⟨(R u16 Z572 16),(R u34 Z1910 34),Z2968,Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),(R u63 Z3265 63),Z4053⟩,⟨Z1277,(R u63 Z2385 63),Z3651,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1370,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u1 Z421 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2802 u86 86) u114 114),Z3883⟩,⟨Z650,Z1984,Z3092,(R Z3970 u43 43)⟩,⟨(R u18 Z985 18),Z2240,Z3462,Z4101⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u96 Z1426 96),(R (R Z2642 u119 119) u123 123),Z3793⟩,⟨Z498,Z1799,Z2862,Z3910⟩,⟨(R Z719 u80 80),Z2028,(R u127 (R u125 Z3154 125) 127),Z4013⟩,⟨(R u18 Z1083 18),(R Z2300 u61 61),Z3540,(R Z4121 u43 43)⟩⟩,⟨⟨Z275,(R u125 Z1493 125),Z2679,Z3828⟩,⟨Z548,Z1866,Z2928,Z3930⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2093,(R Z3229 u128 128),Z4036⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2345,Z3596,(R Z4139 u112 112)⟩⟩,⟨⟨Z336,(R u63 Z1571 63),(R u125 Z2744 125),Z3860⟩,⟨(R Z616 u80 80),(R u98 Z1936 98),(R Z2991 u26 26),(R Z3950 u43 43)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2157 98),(R u63 Z3270 63),Z4059⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u63 Z2398 63),Z3670,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),Z2594,Z3762⟩,⟨(R u65 Z437 65),Z1765,(R u63 Z2811 63),Z3895⟩,⟨Z654,(R Z2006 u111 111),Z3111,Z3975⟩,⟨Z1037,Z2253,Z3489,Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u90 Z1433 90) 96),Z2647,Z3803⟩,⟨Z520,Z1824,(R Z2881 u24 24),Z3915⟩,⟨Z724,Z2043,(R u127 (R u125 Z3164 125) 127),Z4022⟩,⟨Z1141,(R u125 Z2319 125),Z3572,Z4125⟩⟩,⟨⟨Z300,Z1510,(R (R Z2697 u84 84) u114 114),Z3832⟩,⟨Z555,Z1880,(R Z2938 u61 61),Z3935⟩,⟨(R u16 Z781 16),Z2106,(R u63 Z3236 63),(R Z4041 u112 112)⟩,⟨Z1248,Z2364,Z3620,Z4153⟩⟩,⟨⟨Z343,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2753,Z3866⟩,⟨Z622,(R u98 Z1943 98),(R Z3012 u114 114),Z3955⟩,⟨Z934,Z2198,Z3319,Z4063⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u16 Z2448 16),Z3686,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,Z2616,Z3767⟩,⟨(R u65 Z447 65),Z1778,(R u63 Z2820 63),Z3900⟩,⟨Z659,Z2011,(R (R Z3119 u123 123) u128 128),Z3979⟩,⟨Z1046,Z2265,Z3517,Z4112⟩⟩,⟨⟨(R u65 Z225 65),Z1453,Z2655,Z3810⟩,⟨Z539,(R u98 Z1836 98),(R u88 Z2904 88),Z3919⟩,⟨(R u16 Z729 16),(R Z2059 u112 112),Z3177,Z4026⟩,⟨(R Z1154 u24 24),Z2329,Z3578,Z4130⟩⟩,⟨⟨Z317,Z1536,Z2707,Z3840⟩,⟨Z559,Z1893,(R u125 Z2957 125),Z3939⟩,⟨(R u16 Z788 16),(R u34 Z2119 34),(R u63 Z3244 63),Z4047⟩,⟨(R u90 Z1264 90),(R Z2376 u112 112),Z3637,Z4157⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1669 1) 34),Z2761,Z3875⟩,⟨Z631,(R u98 Z1950 98),(R u63 Z3029 63),Z3959⟩,⟨Z961,(R (R Z2217 u111 111) u123 123),Z3327,Z4083⟩,⟨(R u90 Z1337 90),Z2488,Z3706,(R u90 Z1337 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1364,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u88 Z395 88),(R u98 Z1735 98),Z2779,Z3880⟩,⟨Z646,Z1980,Z3074,Z3965⟩,⟨(R Z969 u81 81),Z2223,Z3339,Z4095⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u90 Z1421 90) 96),Z2630,Z3787⟩,⟨Z486,Z1792,Z2829,(R Z3907 u43 43)⟩,⟨Z671,Z2021,(R u127 (R u125 Z3151 125) 127),(R Z3999 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2294,Z3536,(R Z4118 u43 43)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1471 u61 61),Z2670,Z3823⟩,⟨Z545,Z1852,Z2920,Z3926⟩,⟨(R (R Z772 u80 80) u111 111),(R Z2086 u43 43),(R Z3201 u61 61),Z4032⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3593,(R Z4136 u112 112)⟩⟩,⟨⟨Z333,(R u63 Z1566 63),(R Z2726 u61 61),Z3854⟩,⟨Z594,(R u34 Z1911 34),Z2971,Z3945⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),(R u63 Z3266 63),(R Z4054 u43 43)⟩,⟨(R Z1287 u81 81),(R u63 Z2390 63),Z3654,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1375,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u1 Z423 1),Z1746,(R (R Z2804 u86 86) u114 114),Z3884⟩,⟨Z651,Z1985,Z3093,Z3971⟩,⟨Z1023,Z2241,Z3465,(R Z4103 u43 43)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u96 Z1427 96),(R Z2643 u119 119),Z3794⟩,⟨Z512,(R u34 Z1800 34),Z2865,Z3912⟩,⟨(R Z720 u80 80),Z2031,(R u127 (R u125 Z3161 125) 127),Z4017⟩,⟨(R u18 Z1094 18),(R Z2302 u61 61),Z3542,(R Z4122 u43 43)⟩⟩,⟨⟨Z288,(R Z1494 u95 95),Z2681,Z3829⟩,⟨Z550,Z1867,(R Z2933 u61 61),(R Z3931 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z2094,(R u63 Z3233 63),Z4038⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z2361,Z3601,(R Z4140 u112 112)⟩⟩,⟨⟨Z340,(R u63 Z1572 63),Z2745,Z3861⟩,⟨(R Z617 u80 80),(R u98 Z1937 98),(R u90 Z2995 90),Z3951⟩,⟨Z917,(R u98 Z2158 98),(R u63 Z3272 63),Z4060⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z2402 63),Z3680,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),Z2595,Z3763⟩,⟨(R u65 Z441 65),(R Z1768 u43 43),(R u63 Z2814 63),Z3896⟩,⟨Z656,(R (R Z2008 u111 111) u119 119),Z3112,Z3976⟩,⟨Z1038,Z2257,Z3491,Z4109⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1436 90),Z2652,Z3805⟩,⟨Z524,(R u98 Z1826 98),(R Z2883 u24 24),Z3916⟩,⟨(R u16 Z725 16),Z2044,(R u127 (R u125 Z3165 125) 127),(R Z4023 u43 43)⟩,⟨Z1142,(R u125 Z2321 125),Z3574,Z4127⟩⟩,⟨⟨Z308,(R (R Z1521 u26 26) u32 32),(R (R Z2699 u84 84) u114 114),Z3833⟩,⟨Z556,Z1881,(R u125 Z2944 125),Z3936⟩,⟨(R u16 Z782 16),(R Z2112 u97 97),(R u63 Z3241 63),Z4044⟩,⟨Z1251,Z2365,Z3632,Z4154⟩⟩,⟨⟨Z344,(R u34 (R u1 Z1663 1) 34),Z2755,Z3868⟩,⟨Z624,(R u98 Z1944 98),(R u63 Z3019 63),Z3956⟩,⟨Z935,Z2200,Z3321,Z4064⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u16 Z2450 16),Z3697,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1403,Z2619,Z3773⟩,⟨(R u65 Z449 65),Z1780,(R u63 Z2821 63),Z3901⟩,⟨Z660,Z2013,(R (R Z3120 u123 123) u128 128),Z3980⟩,⟨Z1063,Z2269,Z3521,Z4113⟩⟩,⟨⟨(R u65 Z227 65),Z1455,Z2656,Z3813⟩,⟨Z541,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3920⟩,⟨Z735,(R Z2063 u112 112),Z3195,Z4028⟩,⟨Z1155,Z2330,Z3579,Z4131⟩⟩,⟨⟨Z320,(R u96 (R u90 Z1538 90) 96),Z2710,Z3841⟩,⟨Z562,Z1894,(R Z2962 u123 123),Z3940⟩,⟨(R u16 Z790 16),(R u34 Z2125 34),(R u63 Z3245 63),Z4048⟩,⟨(R u90 Z1265 90),(R Z2377 u112 112),Z3639,Z4158⟩⟩,⟨⟨(R u88 Z382 88),(R u34 Z1719 34),Z2762,Z3876⟩,⟨Z632,Z1955,(R u63 Z3031 63),Z3960⟩,⟨Z963,(R Z2218 u111 111),Z3328,(R Z4085 u112 112)⟩,⟨Z1341,Z2499,Z3733,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1366,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨(R Z401 u80 80),(R u98 Z1736 98),Z2782,Z3881⟩,⟨Z647,Z1982,Z3085,Z3967⟩,⟨(R u18 Z972 18),Z2235,Z3341,Z4097⟩⟩,⟨⟨Z150,(R u90 Z1423 90),Z2636,Z3789⟩,⟨(R u90 Z491 90),(R Z1795 u97 97),Z2859,Z3908⟩,⟨Z702,Z2025,(R u127 (R u125 Z3152 125) 127),Z4005⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2297 u61 61),Z3538,(R Z4119 u43 43)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),Z2671,Z3826⟩,⟨Z546,Z1854,Z2922,Z3928⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2088 u43 43),(R u125 Z3211 125),Z4033⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2341,Z3594,(R Z4137 u112 112)⟩⟩,⟨⟨Z334,(R u63 Z1568 63),(R u125 Z2734 125),Z3858⟩,⟨(R Z612 u80 80),(R u34 Z1923 34),Z2977,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2152 98),(R u63 Z3267 63),Z4055⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z2392 63),Z3665,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u1 Z424 1),Z1752,(R (R Z2805 u86 86) u114 114),Z3885⟩,⟨Z652,Z1997,Z3094,(R Z3972 u112 112)⟩,⟨Z1025,Z2242,Z3467,Z4104⟩⟩,⟨⟨Z194,Z1430,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨Z515,(R u34 Z1801 34),Z2871,Z3913⟩,⟨(R Z721 u80 80),Z2040,(R u127 (R u125 Z3162 125) 127),Z4018⟩,⟨(R Z1100 u24 24),(R u125 Z2308 125),Z3543,(R Z4123 u43 43)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1500,Z2690,Z3830⟩,⟨Z551,Z1874,(R Z2934 u61 61),Z3932⟩,⟨(R u16 Z778 16),Z2102,(R u63 Z3234 63),(R Z4039 u43 43)⟩,⟨Z1235,Z2362,Z3604,Z4149⟩⟩,⟨⟨Z341,(R u63 Z1573 63),(R u125 Z2746 125),Z3862⟩,⟨Z618,(R u98 Z1938 98),Z3003,(R Z3952 u112 112)⟩,⟨Z922,(R u98 Z2160 98),Z3317,Z4061⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2440,Z3682,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1392 u95 95) u123 123),Z2598,Z3764⟩,⟨(R u65 Z443 65),(R Z1770 u43 43),(R u63 Z2815 63),Z3897⟩,⟨Z657,(R (R Z2009 u111 111) u119 119),Z3117,Z3977⟩,⟨Z1043,Z2258,Z3495,Z4110⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1439 96),Z2653,Z3806⟩,⟨Z529,(R u98 Z1827 98),(R Z2884 u24 24),Z3917⟩,⟨(R u16 Z726 16),Z2047,(R u127 (R u125 Z3166 125) 127),Z4024⟩,⟨(R Z1151 u24 24),(R u125 Z2322 125),Z3575,Z4128⟩⟩,⟨⟨Z310,(R u96 (R u90 Z1527 90) 96),Z2700,Z3835⟩,⟨Z557,Z1882,Z2948,Z3937⟩,⟨(R u16 Z784 16),(R Z2115 u97 97),(R u63 Z3242 63),Z4045⟩,⟨Z1254,Z2374,Z3633,Z4155⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1666 1) 34),Z2756,Z3873⟩,⟨Z628,(R u98 Z1948 98),(R u63 Z3023 63),Z3957⟩,⟨Z937,Z2205,Z3323,Z4079⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u16 Z2453 16),Z3703,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1404,Z2620,Z3774⟩,⟨(R u65 Z450 65),Z1789,(R u63 Z2823 63),Z3902⟩,⟨Z663,Z2016,(R Z3121 u123 123),Z3981⟩,⟨Z1064,(R Z2271 u112 112),Z3524,(R Z4114 u43 43)⟩⟩,⟨⟨(R u65 Z231 65),Z1464,Z2664,Z3817⟩,⟨Z542,(R u98 Z1839 98),Z2912,Z3922⟩,⟨Z750,Z2064,(R Z3198 u61 61),Z4029⟩,⟨(R u88 Z1156 88),Z2331,Z3586,Z4132⟩⟩,⟨⟨Z328,(R u96 (R u90 Z1539 90) 96),(R Z2721 u61 61),Z3842⟩,⟨Z564,(R Z1903 u97 97),Z2965,Z3941⟩,⟨(R u16 Z792 16),(R u34 Z2131 34),(R u63 Z3246 63),Z4049⟩,⟨(R u90 Z1267 90),(R Z2378 u112 112),Z3641,Z4160⟩⟩,⟨⟨(R u88 Z385 88),(R u34 Z1720 34),Z2767,Z3877⟩,⟨Z634,Z1958,(R u63 Z3036 63),Z3961⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2219 u111 111) u123 123),Z3333,Z4087⟩,⟨Z1355,Z2511,Z3735,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
