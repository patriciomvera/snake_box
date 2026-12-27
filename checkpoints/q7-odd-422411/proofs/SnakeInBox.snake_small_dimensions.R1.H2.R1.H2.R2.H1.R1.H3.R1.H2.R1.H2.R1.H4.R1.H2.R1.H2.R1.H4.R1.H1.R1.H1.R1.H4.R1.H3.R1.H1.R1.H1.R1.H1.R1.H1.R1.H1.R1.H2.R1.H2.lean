import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573844 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1071952929991475342) (lf 981902380739747986) (lf 136905574121688)) (node (lf 96216999387271) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3350935)) (node (lf 119309428007049) (lf 16980123829) (lf 14967038159) (lf 100065222246416)) (node (lf 96218610196615) (lf 14832738507) (lf 16175194287) (lf 117660629778496))) (node (node (lf 11208417415) (lf 132504104607919) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 936845489248256140) (lf 66524279136281) (lf 999919527894007962) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 1884387) (lf 105563317338136)) (node (lf 7046897705) (lf 131405666967751) (lf 1085498367919390896) (lf 136353267253326))) (node (node (lf 5033385995) (lf 32439284441139) (lf 999917878962176198) (lf 3350935)) (node (lf 117108257235091) (lf 136901614280857) (lf 139103053766869) (lf 3342691)) (node (lf 14832345237) (lf 127008023044231) (lf 1071984270166999206) (lf 119857237147676)) (node (lf 102816082665643) (lf 101553901350691461164236816) (lf 134156727763122) (lf 126458870415456))) (node (node (lf 112710479093899) (lf 1089973376486105234) (lf 123709622509781) (lf 3162411)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3187075)) (node (lf 4362313753) (lf 15638012041) (lf 132506789159081) (lf 126456051843126)) (node (lf 1417357) (lf 132506252353681) (lf 139104933028021) (lf 136355548954736)))) (node (node (node (lf 9799024774) (lf 35737416622097) (lf 1744981) (lf 2072701)) (node (lf 113811198697607) (lf 101717107859607) (lf 50033349713947) (lf 3178821)) (node (lf 7969822186296669536392) (lf 16980025501) (lf 123710025212121) (lf 117657408552976)) (node (lf 127004935774343) (lf 14027432077) (lf 1080995317645164718) (lf 1572928))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 12617996333166656897046) (lf 8658034801)) (node (lf 3422773267) (lf 66524279021593) (lf 68725718605909) (lf 3539287)) (node (lf 120407060603019) (lf 47834058006599) (lf 57731273482311) (lf 123155503644696)) (node (lf 15637749927) (lf 8191291231262545068174) (lf 64329148424243) (lf 126458199326806))) (node (node (lf 11476770955) (lf 63225610002451) (lf 999917328870719638) (lf 3547567)) (node (lf 954862087519248530) (lf 136901614182553) (lf 139103053766813) (lf 3457393)) (node (lf 221199) (lf 1035945575462789254) (lf 1908841) (lf 131951865233436)) (node (lf 102266259734699) (lf 123709085573321) (lf 68727597867123) (lf 136354475212896))) (node (node (lf 112711552868493) (lf 1482931) (lf 136904298930391) (lf 3522863)) (node (lf 963870386017198226) (lf 102816351084699) (lf 794719) (lf 3416479)) (node (lf 6510092313) (lf 50033081278475) (lf 1117020816129196200) (lf 138550679928886)) (node (lf 26941189316623) (lf 8855446076609772716176) (lf 1135043461982617780) (lf 26941189316623)))) (node (node (node (lf 4765048839) (lf 62126769446929) (lf 14832804051) (lf 1711438235534458972)) (node (lf 927837190347636870) (lf 101167352135830) (lf 12765570287405265141786) (lf 3293509)) (node (lf 3959660571) (lf 1135012671294636188) (lf 1013431976714764496) (lf 1179664)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 13577380161132188794928) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 119311441748119) (lf 8657969217)) (node (lf 10403111059) (lf 106115288719529) (lf 68725987057693) (lf 3490139)) (node (lf 981886983818403986) (lf 12027736550504451858438) (lf 128108608643271) (lf 133051108442136)) (node (lf 12416524425) (lf 8781650092016033906830) (lf 1666395641519685682) (lf 136353804124246))) (node (node (lf 13624270987) (lf 133602945179827) (lf 48934106603545) (lf 3440927)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 123709890863261) (lf 3391859)) (node (lf 532509) (lf 14027399367) (lf 136905372803303) (lf 105564793733166)) (node (lf 7315267629) (lf 123709085573265) (lf 68727597867061) (lf 133056342933606))) (node (node (lf 1171471) (lf 12416622741) (lf 136903762043033) (lf 3473719)) (node (lf 5972893719) (lf 12953542813) (lf 6376054863) (lf 3408255)) (node (lf 1482925) (lf 120410416439435) (lf 139104396091597) (lf 119859250413626)) (node (lf 1360113478899384334) (lf 50033618214931) (lf 13872528070710125199448) (lf 1360113478899384334)))) (node (node (node (lf 13355786375) (lf 106114751783081) (lf 16443449557) (lf 139104597410012)) (node (lf 114910844559497) (lf 31339772813337) (lf 999920078253867210) (lf 3440975)) (node (lf 6107127827) (lf 12953526449) (lf 123709958062288) (lf 138548129792016)) (node (lf 1035927981128999046) (lf 12322848423588720623630) (lf 132507057660081) (lf 126457662455886))) (node (node (lf 900803498022609030) (lf 8855301943827497320592) (lf 122609976631495) (lf 3227907)) (node (lf 14161240211) (lf 136901614297257) (lf 123709890978005) (lf 3375457)) (node (lf 10537361549) (lf 127008023060679) (lf 128108608413863) (lf 102265050841116)) (node (lf 1400875) (lf 62127843434513) (lf 134706483585203) (lf 1785946))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 48934106505241) (lf 3178789)) (node (lf 100615582834835) (lf 32439015923739) (lf 9298167940976811344076) (lf 3375481)) (node (lf 794649) (lf 15638077641) (lf 136904835915945) (lf 113261912113206)) (node (lf 15906218155) (lf 132505178579089) (lf 136905641320629) (lf 1982578))) (node (node (lf 5301723143) (lf 16443154581) (lf 136904298930377) (lf 3391803)) (node (lf 101715094462601) (lf 12550774941) (lf 15101321431) (lf 3539327)) (node (lf 30239724199943) (lf 1679437) (lf 131957301805228) (lf 131953878499386)) (node (lf 792729753094504590) (lf 133604958691475) (lf 136905641238745) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 1089988771796639890) (lf 136905574121656)) (node (lf 113809185431687) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3375425)) (node (lf 828746454143238280) (lf 12953428125) (lf 1008928926708973774) (lf 102264245534736)) (node (lf 127005338443943) (lf 13758980237) (lf 16040911055) (lf 119859653066816))) (node (node (lf 13355901063) (lf 132503030849681) (lf 1761367) (lf 8658067569)) (node (lf 936845489248256136) (lf 66524279119897) (lf 1810525) (lf 3424599)) (node (lf 102814874558611) (lf 1745101) (lf 16242229475) (lf 113259898847256)) (node (lf 11879653543) (lf 113813078204559) (lf 1085498367650955440) (lf 138552290541646))) (node (node (lf 5033517067) (lf 63225878454323) (lf 999917878962176150) (lf 3449251)) (node (lf 99516339658901) (lf 106115288604825) (lf 121510733455517) (lf 3424615)) (node (lf 14832345229) (lf 1035945575865450695) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 96218878664843) (lf 123709085573325) (lf 1099011914909499570) (lf 1835104))) (node (node (lf 112711552835723) (lf 1482805) (lf 136903762043093) (lf 3440943)) (node (lf 118209782145159) (lf 12550824107) (lf 1826911) (lf 3219847)) (node (lf 6509797401) (lf 8560262142083443769480) (lf 136904835670185) (lf 1490998)) (node (lf 1941677) (lf 8855378520966094717072) (lf 136905641074869) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 62126769446959) (lf 6241820755) (lf 14020102025498824900700)) (node (lf 927820697673220230) (lf 100617327796375) (lf 12765570287955625001034) (lf 3195205)) (node (lf 972878684850667656) (lf 16979959965) (lf 123710025212113) (lf 119856431841296)) (node (lf 100617059360903) (lf 15906611405) (lf 1974385) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 106114751733905) (lf 12617996333166656798742) (lf 8658034785)) (node (lf 5570256915) (lf 106115288719541) (lf 68725718605901) (lf 3359067)) (node (lf 120409073885339) (lf 56630687948871) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 12416589993) (lf 8781587041621250719886) (lf 63228563054643) (lf 1753174))) (node (node (lf 13624254603) (lf 11289668611578937106450) (lf 1777753) (lf 3383707)) (node (lf 1237015) (lf 7084382990303170461848) (lf 139103322218709) (lf 3482023)) (node (lf 1288081172219478030) (lf 1646665) (lf 66528037642343) (lf 133051376877596)) (node (lf 95669055742090) (lf 132505178595529) (lf 68727329415253) (lf 138553498501216))) (node (node (lf 112711552966797) (lf 12148170901) (lf 123709622509721) (lf 3309875)) (node (lf 963870386017198214) (lf 102816283967642) (lf 6376087639) (lf 3441021)) (node (lf 160532187676712) (lf 120410416455883) (lf 1117024664621220008) (lf 105565599039546)) (node (lf 25841409253391) (lf 1728595) (lf 2039929) (lf 25841409253391)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 16443416787) (lf 16980549869)) (node (lf 114908697059465) (lf 101167352037526) (lf 122610379350227) (lf 3342661)) (node (lf 6107144219) (lf 1581121) (lf 1013431976714764496) (lf 131951059927056)) (node (lf 819750800968704134) (lf 1695823) (lf 13577380161131920359472) (lf 117661569302606))) (node (node (lf 110511187435657) (lf 7084346957107568115856) (lf 122610110881991) (lf 8657838145)) (node (lf 12013723795) (lf 106115288719513) (lf 68725718556701) (lf 3539291)) (node (lf 981886983818403978) (lf 118211393167559) (lf 128108608643239) (lf 136349643374616)) (node (lf 15637881001) (lf 1712209) (lf 1666395090623021106) (lf 138552827412566))) (node (node (lf 11476885643) (lf 102816619585683) (lf 66526963769431) (lf 3473695)) (node (lf 5838659603) (lf 9150449853405433495704) (lf 139103322218653) (lf 3424627)) (node (lf 794653) (lf 14564270279) (lf 132506789404873) (lf 1425454)) (node (lf 11879686315) (lf 132505178595473) (lf 13724936101522781667380) (lf 136354877866086))) (node (node (lf 3154255887) (lf 16443187381) (lf 136904298930389) (lf 3506487)) (node (lf 5973155865) (lf 16980123835) (lf 778327) (lf 3441023)) (node (lf 12081004712) (lf 113263389532298) (lf 139104396091565) (lf 123157785346106)) (node (lf 1360112928808026126) (lf 120410953392339) (lf 13872528070710125199416) (lf 1360112928808026126)))) (node (node (node (lf 10134610055) (lf 97318524493969) (lf 16443482325) (lf 25636634718)) (node (lf 792713258540826760) (lf 66524279136309) (lf 8191345281055680184474) (lf 3457359)) (node (lf 3959644171) (lf 12953518256) (lf 123709823844560) (lf 85772107743256)) (node (lf 1035927981531652230) (lf 12322848423588720590862) (lf 132506789224625) (lf 1687630))) (node (node (lf 900812294115631238) (lf 8855301943827497287824) (lf 122609976631447) (lf 3285391)) (node (lf 14161436819) (lf 136901614297241) (lf 123709890977997) (lf 3490145)) (node (lf 14832345243) (lf 118210990497927) (lf 131407143526599) (lf 105563585773596)) (node (lf 32438747504683) (lf 62127843418129) (lf 133605898215603) (lf 131956025983066))) (node (node (lf 86321394720907) (lf 837769598330101906) (lf 66526426882073) (lf 3309861)) (node (lf 118207768879251) (lf 172627285393450) (lf 8265136760400524181660) (lf 3408249)) (node (lf 532497) (lf 14027399305) (lf 128108608430249) (lf 117659958689846)) (node (lf 1450157) (lf 132506252353737) (lf 139104664576213) (lf 2031736))) (node (node (lf 5301985295) (lf 1499191) (lf 123709622395033) (lf 3440955)) (node (lf 119307280507017) (lf 16980074669) (lf 15101321423) (lf 83572547584016)) (node (lf 56628540203047) (lf 6241755211) (lf 138554371571884) (lf 136351925076026)) (node (lf 1071953480082866342) (lf 133605361377491) (lf 136905641238713) (lf 1071953480082866342))))) (node (node (node (node (lf 1204359) (lf 62125695688749) (lf 1089990970819895442) (lf 136905573990584)) (node (lf 113811198713999) (lf 101717107957927) (lf 9150593986187708924056) (lf 3522881)) (node (lf 972861642219094152) (lf 16980123821) (lf 1843297) (lf 105562780467216)) (node (lf 100616656707719) (lf 14832771277) (lf 16040911023) (lf 123158187999296))) (node (node (lf 13356032135) (lf 106114751766673) (lf 48934106587207) (lf 8658067553)) (node (lf 936845489248239752) (lf 66524816023593) (lf 68725987057755) (lf 3473751)) (node (lf 120407060603027) (lf 14228750536) (lf 1982691) (lf 117657945423896)) (node (lf 12416524455) (lf 131405532684431) (lf 1085497268139327664) (lf 119861129461846))) (node (node (lf 9597722763) (lf 32439284424723) (lf 972895731106496662) (lf 3482023)) (node (lf 117108525703317) (lf 136902151184553) (lf 139103053766861) (lf 3457383)) (node (lf 990878240020267148) (lf 963883583378350214) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 102815948431499) (lf 132505178595533) (lf 133605831098546) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 7852204085) (lf 119311441764505) (lf 3457327)) (node (lf 819738705199775878) (lf 12550824091) (lf 6510338139) (lf 3375485)) (node (lf 4362313745) (lf 1663051) (lf 1117024664621465768) (lf 131953610063926)) (node (lf 1433647) (lf 8855446076609906966672) (lf 1117027414004367540) (lf 136355683172466)))) (node (node (node (lf 4764852231) (lf 62125695688721) (lf 7852466261) (lf 1711438235534524524)) (node (lf 927837190414786698) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3227973)) (node (lf 972878684850651272) (lf 1135012671697354924) (lf 123710025179345) (lf 123154966773776)) (node (lf 127005875364007) (lf 14832738445) (lf 13577380161132188991568) (lf 133053792796736))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 12617996332616565440534) (lf 8658034753)) (node (lf 10134659219) (lf 101717107974297) (lf 68725718605853) (lf 3391835)) (node (lf 120409073868939) (lf 47834057990151) (lf 1612345848116068390) (lf 1245208)) (node (lf 11879653513) (lf 8781650092566125297806) (lf 1666395641519816786) (lf 131955757547606))) (node (node (lf 10403045515) (lf 102816619602099) (lf 53332287348821) (lf 3244315)) (node (lf 3691192343) (lf 9150449853405433594024) (lf 123709890928797) (lf 3539313)) (node (lf 237593) (lf 5973286983) (lf 66528037642313) (lf 136349911810076)) (node (lf 102266125508746) (lf 114912858284177) (lf 68727329415221) (lf 1884262))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 136903762043081) (lf 3408183)) (node (lf 963870385950048390) (lf 12953542837) (lf 6376087631) (lf 3359103)) (node (lf 1417385) (lf 113813212455051) (lf 68727060930637) (lf 113262180548666)) (node (lf 1360113478899417126) (lf 50033618231379) (lf 66528306077753) (lf 1360113478899417126)))) (node (node (node (lf 10134560903) (lf 97318524526737) (lf 14295916693) (lf 16980549853)) (node (lf 114908697043081) (lf 100617260679318) (lf 121510733439179) (lf 3211591)) (node (lf 50031738724379) (lf 4362543153) (lf 123709958095064) (lf 133050571571216)) (node (lf 1035927981531660455) (lf 43435743043599) (lf 132507192074449) (lf 119860592590926))) (node (node (lf 110512261177481) (lf 8855301943827497320616) (lf 122610110881943) (lf 3162371)) (node (lf 14161207443) (lf 136902151184567) (lf 68725718491165) (lf 3244381)) (node (lf 981886983751221386) (lf 127007486189767) (lf 131407277777095) (lf 138548666662936)) (node (lf 15637749897) (lf 62128917192783) (lf 134706483716307) (lf 123159932829786))) (node (node (lf 13624369291) (lf 133603213631667) (lf 53332287348761) (lf 3490079)) (node (lf 5838659591) (lf 9150449853405299277976) (lf 139103053717661) (lf 3277173)) (node (lf 204817) (lf 15638012103) (lf 132506789404841) (lf 131953073193006)) (node (lf 1417387) (lf 132506252353741) (lf 139104933028083) (lf 138553901154406))) (node (node (lf 5301739535) (lf 1482901) (lf 123709622493337) (lf 3522871)) (node (lf 101715094462613) (lf 12550840477) (lf 778319) (lf 3473791)) (node (lf 1368103) (lf 119860459298954) (lf 132507057627309) (lf 126456320278586)) (node (lf 97318524477583) (lf 133605092925651) (lf 13872528070710125068344) (lf 97318524477583)))) (node (node (node (lf 11208351879) (lf 132503030849705) (lf 14832803989) (lf 1958111)) (node (lf 936828446616682632) (lf 35737953558553) (lf 999920078253867162) (lf 3490127)) (node (lf 6107127819) (lf 178126521466952) (lf 1859683) (lf 100065759117336)) (node (lf 1384489) (lf 12322848423038629232654) (lf 1085498367919587536) (lf 131955220676686))) (node (node (lf 900812294652502150) (lf 8855301943827363070096) (lf 118211661586583) (lf 3293443)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 139103322218715) (lf 3514795)) (node (lf 10537312397) (lf 127008023109831) (lf 131407143526567) (lf 113260167282716)) (node (lf 32438747488267) (lf 62127843385361) (lf 134156727894226) (lf 136354072559706))) (node (node (lf 95117487743115) (lf 1089973376620331187) (lf 66526963769429) (lf 3326245)) (node (lf 100615582834823) (lf 172627285393434) (lf 9298167940976811344028) (lf 3424633)) (node (lf 794641) (lf 15638143177) (lf 136905372803273) (lf 119858981978166)) (node (lf 11879686285) (lf 123709085524113) (lf 139104664576181) (lf 2064508))) (node (node (lf 96216999387275) (lf 1396146674501828646) (lf 136904298930329) (lf 3473723)) (node (lf 119309428007063) (lf 16980074653) (lf 14967070935) (lf 85771570872336)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 16175194343) (lf 138550948364346)) (node (lf 1071953480082866318) (lf 133605092909203) (lf 136905641107641) (lf 1071953480082866318))))) (node (node (node (node (lf 1204363) (lf 62125695688745) (lf 1089990970954113170) (lf 136904768684216)) (node (lf 113811198697611) (lf 101717107957911) (lf 1794139) (lf 3547567)) (node (lf 972878684850667668) (lf 16980123805) (lf 106390194929471084095537232) (lf 113259361976336)) (node (lf 127005875314855) (lf 15906513101) (lf 16040714415) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 132504104607917) (lf 12617996333166656897094) (lf 8658067521)) (node (lf 3422740499) (lf 66524816023577) (lf 53332555816989) (lf 3490135)) (node (lf 102814874558603) (lf 1630279) (lf 1892455) (lf 119856968712216)) (node (lf 11342766217) (lf 8781650092566125297862) (lf 1990771) (lf 123159664394326))) (node (node (lf 10403029131) (lf 63225878470707) (lf 999917878962077846) (lf 3514795)) (node (lf 954862087250813074) (lf 136902151184537) (lf 121510733389981) (lf 3375473)) (node (lf 221207) (lf 1035941177416278150) (lf 1071983720075411622) (lf 1277980)) (node (lf 102816082649227) (lf 114912858316945) (lf 2007157) (lf 133055940280416))) (node (node (lf 112710479126669) (lf 12416622771) (lf 123709622509769) (lf 3506479)) (node (lf 963853893275631750) (lf 12550758555) (lf 6510338127) (lf 3391869)) (node (lf 4362280977) (lf 50033081294923) (lf 1080992019110232232) (lf 136351656640566)) (node (lf 26941189349415) (lf 8855446076609906933904) (lf 1135041812513849524) (lf 138555109113976)))) (node (node (node (lf 4764917767) (lf 62126769446953) (lf 14564368595) (lf 1711438235534524508)) (node (lf 927837190414786694) (lf 101167352135846) (lf 12765570287955624935450) (lf 3260741)) (node (lf 1269787) (lf 1135009372759752860) (lf 123709890961617) (lf 126453501706256)) (node (lf 127005338427527) (lf 15906480269) (lf 13577380161132188991536) (lf 136352327729216))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 122610110882003) (lf 8657969249)) (node (lf 12013707411) (lf 136901614297269) (lf 68725987057749) (lf 3440987)) (node (lf 981870491076804746) (lf 12027736546106405347334) (lf 131407277777123) (lf 131951596797976)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 1666395641519816754) (lf 133055269191766))) (node (node (lf 11476787339) (lf 100617462112403) (lf 66526426882133) (lf 3408159)) (node (lf 5838675991) (lf 9150449853405433594008) (lf 139103322218701) (lf 3359091)) (node (lf 237585) (lf 7047028807) (lf 66528037642281) (lf 138548935098396)) (node (lf 1417261) (lf 132506252353743) (lf 68727597867093) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 1515701) (lf 119311441666201) (lf 3424567)) (node (lf 1253401) (lf 12953542829) (lf 778331) (lf 3383707)) (node (lf 1482921) (lf 120410282221707) (lf 68727060930605) (lf 117660227125306)) (node (lf 1360113478899417102) (lf 63228026216531) (lf 66528305946681) (lf 1360113478899417102)))) (node (node (node (lf 11208302727) (lf 132503030849709) (lf 14832836821) (lf 16980484317)) (node (lf 114910844559501) (lf 1515577) (lf 120410684874907) (lf 3342663)) (node (lf 3959644179) (lf 1441222253865271344) (lf 123709958095056) (lf 136349106503696)) (node (lf 1035923583082487942) (lf 12322848423588720623686) (lf 132507057856721) (lf 123159127523406))) (node (node (lf 110512261243017) (lf 8855234388183685070992) (lf 119311441649815) (lf 3187075)) (node (lf 12013756563) (lf 101717107875993) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 10537361557) (lf 113812943986823) (lf 131407277777063) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 134706483716275) (lf 126458467762266))) (node (node (lf 13624500363) (lf 133602945163411) (lf 66526426882121) (lf 3522847)) (node (lf 5838921751) (lf 1531963) (lf 139103053652125) (lf 3252619)) (node (lf 532505) (lf 14564335817) (lf 136904835915977) (lf 105565330604086)) (node (lf 11611234445) (lf 123709085556881) (lf 136905641320661) (lf 1966192))) (node (node (lf 43433863553039) (lf 2007221) (lf 136903762026649) (lf 3359035)) (node (lf 119307280507029) (lf 16980074677) (lf 15101321435) (lf 3506559)) (node (lf 30239724216359) (lf 119860593516682) (lf 138554573168812) (lf 1523770)) (node (lf 131403519221927) (lf 133605361361107) (lf 13872528070709319761976) (lf 131403519221927)))) (node (node (node (lf 13355835527) (lf 106114751783057) (lf 16443416725) (lf 1949918)) (node (lf 7674638247921714299016) (lf 66524816023607) (lf 999920078253801626) (lf 3178833)) (node (lf 6107389979) (lf 1679561) (lf 23757373539) (lf 102264782405656)) (node (lf 3825541159) (lf 131405666967755) (lf 1085498367919587504) (lf 133054732320846))) (node (node (lf 2885902347) (lf 1466419) (lf 122609976533143) (lf 3326211)) (node (lf 86321931657363) (lf 136902151184565) (lf 123709890977949) (lf 3309923)) (node (lf 121506572181645) (lf 118211393151111) (lf 1071984270166999238) (lf 117658213859356)) (node (lf 1342097980676988938) (lf 62128917192721) (lf 134156727894194) (lf 138553095848026))) (node (node (lf 112709673787531) (lf 1089971177462849682) (lf 66526963769369) (lf 3309863)) (node (lf 118207768879239) (lf 172627285327898) (lf 9298167940976811278492) (lf 3449251)) (node (lf 794689) (lf 14564270217) (lf 136905372803241) (lf 123157516910646)) (node (lf 15906250925) (lf 132505178546321) (lf 139104933028053) (lf 133057014022256))) (node (node (lf 113809185431691) (lf 1396146674501828630) (lf 136903761928345) (lf 3522875)) (node (lf 119307280490633) (lf 12953493661) (lf 14967070927) (lf 95667175669776)) (node (lf 100617059377319) (lf 14027432139) (lf 16175194319) (lf 113262583201856)) (node (lf 1071953480082833550) (lf 1089990970954121427) (lf 136904835801273) (lf 1071953480082833550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4610682110ea1 0x1d4437f820b0e09 0x1d461ab83248dff 0x1fa61d883510759) (w 0x1f223f5c6df0cc5 0x1a123f6c7c10a96 0x1b7c36e46858c92 0x1fbe23783248dbb)) (q (w 0x1dd23f8c54b0be1 0x186a3f9c7b7023e 0x1ae2325c64b0dda 0x1bbc37647f58dde) (w 0x19de37786768fef 0xa42362c6450d89 0x1b623fcc295034a 0x1fee30d87f78fee))) (q (q (w 0x15aa3fec3590ad5 0x6c1d747ff8352 0x200e1bf87509003 0x1bbc3634805875e) (w 0xf3419248078dda 0xe4419243c7878e 0x202e1b683249013 0x7b2406c6490cad)) (q (w 0x62c14941ed82f6 0x1bdc30d480f81ba 0x186c32486f89023 0x20141d846578cae) (w 0x57c0ad870c900b 0x205612c80089027 0x17a240bc3d1075d 0x5c01e481984e6)))) (q (q (q (w 0x2076133825a9037 0x145428b840f1005 0x207e27b849f093a 0xc7435a86d70d19) (w 0x19840df44b7896e 0x11c430341bf8c6e 0x1a362ea85c08cc3 0x18ee31d868f0639)) (q (w 0x1a3e3c882f10ef9 0x43235ac2bd02e5 0xbf43b5482188fa 0x1462347c68f060e) (w 0xb0c0864823879e 0xc0c1618172904b 0x1aee35e86ba904f 0xa0a34dc6cb0d35))) (q (q (w 0x8b418d42d985b2 0x20ae1ed85189053 0x199c34ec6bd0d39 0x20b618081728ccf) (w 0x20be18d81db045a 0x22321c6430cdd 0x1aaa091c123024e 0x1ba433c46ab8dde)) (q (w 0x20c635586e48cf3 0x6fe0b581bf0cb1 0x20ce18d81db061d 0x197418e86410d25) (w 0x19761e483248c83 0x145428c84cf0996 0x20d619e83a68d27 0x186a32ec4bb0cb9))))) (q (q (q (q (w 0xf0c28b46f38de6 0x11ec23a8325099e 0xc9241bc4fb0d26 0x1ad241cc4cf0996) (w 0x11943f746b58586 0x20ee0c681fa8fdf 0x199241ec3fb0881 0xa5c140483f8c8a)) (q (w 0x4cc00381309083 0x4ce1e183248263 0x145c421c47b08ea 0x8fc16e48458a2a) (w 0x19ce3238672908f 0x12f428b88030931 0x1b7c351484989ee 0x1a82425c6510d47))) (q (q (w 0x213636c86a18dde 0x186c33286cb0de9 0x19a2365c1f10ccb 0x1a8c34c46698c92) (w 0x213e0c682948d33 0x1d9a262c4c50649 0x21463af875b08a6 0x1952429c6e90dcd)) (q (w 0x11c430246478c8e 0x21560d781728cab 0x1ad242bc1a902e5 0x84c0b9485985de) (w 0x21762ea860490b7 0x215a42dc21910b5 0x215e30286070bb2 0x19b242fc2ed02e5)))) (q (q (q (w 0xa0c16e866d8cf2 0x218e129800890c3 0x1ab2432c4fb0c3d 0x18843c746ad8dd2) (w 0xb1c41048678c4e 0x1e8c1e787e29043 0x189431087c890d3 0x18a431787c890d7)) (q (w 0x1e14315878e90db 0x18cc31687c890df 0x15542a2486f90de 0xc140b948718306) (w 0x19be3f5866e90e7 0x1814303827710a9 0xaac43947eb83b6 0x20be41788758562))) (q (q (w 0xacc18d847d0fd5 0x10740a080c88fd7 0xe04192441d84ea 0xa3a43bc517074e) (w 0x216c0fb887984d2 0x21f61e1887690f7 0x216a20ec0ad0839 0x151243cc18d10f2)) (q (w 0x80243fc18d0b0a 0xfbc3db4881831a 0x152c29648838fa2 0x13a627487c2910b) (w 0x512135c26b0191 0xd642b44887898e 0x1bda444c5a10b3e 0x18ac3f046f78d7a)))))) (q (q (q (q (q (w 0xa42436c86d0f8a 0x168a445c0d904a6 0x1b22446c35706ba 0x12b43da46458c8a) (w 0xfa2364c7430f96 0xb3a1f4c3210646 0xb42167c2d302de 0x1b4a169c16d02e2)) (q (w 0xdfc1ba46d38dbe 0x124027809a911f 0x1b3e37786ce9123 0x168c2cf83870af5) (w 0x5b40b882cc8ddf 0x2256137830e9127 0x5ca44bc6d90bed 0x8040e088998356))) (q (q (w 0x19bc0f9489b83fe 0xbac0ea81ca8cdf 0x1b863708634913b 0x227e0b580010cb2) (w 0x1b42450c45f0be9 0xd7c01d46d18dd2 0x1f6c14f87889147 0x18dc31a8000914b)) (q (w 0x18de1a883488c6b 0x16c2453c023075d 0x18dc1d648a98b92 0x74c0e646378762) (w 0x1cca455c20103fe 0xc92456c29d053e 0x192433f48af8796 0x19fe15088a08c93)))) (q (q (q (w 0x1312336c66d04f9 0x9dc30c44c18982 0x7540ed81fc898b 0x22c60d181fc9143) (w 0x22ce30c82770bc9 0x1d4a45ac24705b9 0x16642bc48b783fa 0x22e62e487a28b33)) (q (w 0x146432ec4b90cb9 0xf3c28848bb8a2a 0x22fe1af80a4917b 0x8263aa82090e25) (w 0x8223aac1e50416 0xa843c742098dfe 0x161c2c1819a9183 0x1b0e36f86c29187))) (q (q (w 0x1b7e2c1833d0761 0xc9241ac5831069 0x105c19248c58976 0x232619983a6918f) (w 0xc92465c37f06e5 0xc92466c41906be 0xc92467c46108ce 0x5b416a48d188f2)) (q (w 0x2356208832491a7 0x180430382730bcd 0x236625c88c491af 0x15e246dc45b0be9) (w 0x237e30c88dd83c6 0x8e611d816d0471 0x180430281b30acd 0x23860d786068477))))) (q (q (q (q (w 0xf2409948e38356 0xa440d281968267 0x239e137831a91cb 0xc7400086e10d11) (w 0x1b86134825a8d13 0x227a474c5850a41 0x17a2475c241048a 0x23be30a88ed84ee)) (q (w 0x1452478c8e90b7d 0xc92479c4430822 0x95414a48f587b6 0x14641c2851491ef) (w 0xc7c191848311f3 0x10642bc861891f7 0x6c00448fd864a 0x240612a82ea91ff))) (q (q (w 0xc6a320c64102d5 0x15f4290490383b6 0x145c1ab8514920b 0x24262b18600920f) (w 0xd1201ac0350649 0xc8c26f490b86a6 0x106c2de44dd89ba 0x18040d9860489bf)) (q (w 0x243e12a85c4921b 0x145a127c24f0521 0x1fdc2fa491187ae 0x244e2e487f78c36) (w 0x1a2248ac6ad0de1 0x151248bc36706d2 0x110a48cc35906a2 0x78c30c491b88d2)))) (q (q (q (w 0x126402a8372923b 0x16e42f24373893a 0xe2c2bd449d84da 0x24862a885a2923f) (w 0x248e1f883ed0d11 0x249623d84750649 0x23d2468c47311a1 0x70c0b948f587aa)) (q (w 0x63c0c18009124f 0x1bec0a7871a9253 0x284009803c9257 0x22c4100492d814a) (w 0x19cc35348b18b0e 0x186c37b86a68ce7 0x186a497c42b0def 0xadc14949318de2))) (q (q (w 0x1ba43784933830a 0x182c373c61b0dce 0x165e2cb86008c17 0x1ba637687f50a0d) (w 0x24ba353c6bd0d4d 0x192437c46ed81ae 0xb8630d82e10de3 0x1be433ac6870ce9)) (q (w 0xa84343c61b04fe 0x8c22147f581a2 0x7c1d3492f8882 0xa5c18d4935875a) (w 0x24e60d9831a926f 0x110249dc6750505 0xd2249ec92f068e 0x8ea49ac3a7126a))))))) (q (q (q (q (q (q (w 0x840cb493f88d2 0x186a4a0c28f0522 0x6ac1494807900e 0x2516158828e9287) (w 0x181a4a3c0b50521 0x25262ac8541034a 0x252e2ec82510b7d 0x14fc2a080250689)) (q (w 0x14fc3ff8546929b 0x253e2a886008fff 0x159a4a8c5d50c31 0x9442e049538352) (w 0x31c0a249558bb2 0x256608f848e92af 0x17a2348c6910639 0x256e2de85c504da))) (q (q (w 0x186a4aec4691279 0x1af435846e98dd2 0x1af609684a08d63 0x9fa378c6f10c35) (w 0x118449e495f81ae 0x1bc637882dc92c3 0x176c4b1c4cb0c31 0x186c48a848c92cb)) (q (w 0x145c20b8518922b 0x25a641c861892cf 0x110245ec4fb1179 0x15442ce496b867a) (w 0xa44010828e92db 0x25c615a860492df 0x9aa40dc1a71035 0x140441a426b815e)))) (q (q (q (w 0x8261898208906b 0x1fc2477c41b11dd 0x18ac33f47f18c52 0x24ce06e89328cff) (w 0x21e2349c4fb0d25 0x133428a48798632 0x21de27d887692e7 0x243ec31f10f9)) (q (w 0x18fc000463d8c7a 0x631c80008c7f 0x5aa31cc65902d5 0x1a2c18e416b8cb6) (w 0x196637c861a863b 0xc7230dc6f50c35 0x1b5c000431d8dc6 0x18f635b863c8003))) (q (q (w 0x18fa32dc6b70d21 0x104c24e463f8d02 0x16661c38598893b 0x21ea340c627062d) (w 0x13cc376468b8632 0x115c227865a8d23 0x1b5e08a82dc8d6f 0x65a371c2871039)) (q (w 0xe2c2d046ed802e 0x1c05c889c8deb 0x137e20884de8df3 0x21ee2df84130b89) (w 0xdd24bac57d0c3d 0x25de1d783a700a2 0x16742d181df0af5 0x237646e89628af7))))) (q (q (q (q (w 0x253a4b1c3270ffd 0x1ab449849798bae 0x25f605d840092f7 0x1b024bfc5e90b81) (w 0x134448849818c7e 0x261611381729307 0x8fc4c3c3eb0b81 0x21560ed88549313)) (q (w 0x180c4c5c533051d 0x263e0d1828e931b 0x12324c8c47312f1 0x1b9430749939062) (w 0xafc1628172932b 0x24de1018936932f 0x264e08a89930c1d 0x183c36b85a90919))) (q (q (w 0x266e00e80089333 0x245a4cec22d02e5 0x2686196899f8652 0x147a4d1c2b102e5) (w 0x37400449819302 0x269e27b8372934b 0x5ca4c9c4ad1325 0x8ac0ed89a985fe)) (q (w 0x15bc2b686409357 0xc6c10185928adf 0x8da2f6c2970bda 0x17da320c31b03b6) (w 0x17c436386d90bda 0x177c30c45ed8db2 0x26be2a8894c935b 0x266625681151331)))) (q (q (q (w 0x26c608984ad0919 0x5ca4d9c6d30d5d 0xed437449b583b6 0x135426b83248dd3) (w 0x110405a8404936f 0x154c29f49b9888e 0x14fa4ddc3390afa 0xfd42de49bd8672)) (q (w 0x61c14949bf8bb6 0xc7c2a9857a9383 0x9440b945538afa 0x270e05a80088af7) (w 0x2724e2c22b02e5 0xce422043838706 0x5f632f817c938f 0x197e2a383550a81))) (q (q (w 0x97a0bec63d02f9 0x5ca4e4c2eb04d2 0x36c00449cb834a 0x2e420149cd81be) (w 0x23d428b49cf893e 0x274e195842693a3 0xc5a37cc0bb0df1 0x173c2b782a5041e)) (q (w 0xa96308860f0ba2 0x1076085841d0219 0x13e44e884610a29 0xc841a889b893ab) (w 0xc8419c89b893af 0x272e13789ca93b3 0x3224edc255051d 0x2776085810d015a)))))) (q (q (q (q (q (w 0x130e26384c30649 0x64a4efc2310635 0x27862a0853f004a 0xa54149826704c1) (w 0x27962ae832493c7 0x118e23684630649 0xc924dec5571379 0xc6a23fc47f08ee)) (q (w 0xb1c18d49ab9356 0x253c20d88d693cf 0xe143a8494f8aa2 0x273c24c4751882e) (w 0x27a61378172939f 0x64a4f5c2c70c0d 0x150c01081a50512 0xabc30149ed888e))) (q (q (w 0xd6446b49ef8bc2 0x1b4c2d649f18642 0xabc30249f38de6 0x27de13b85e693eb) (w 0x181a4fcc2b902e5 0x27f62ac89fb8572 0x42a4ffc1ab0c0d 0x5bc2f34a018062)) (q (w 0x10cc29f4a038ace 0x274e1f789d2940b 0x17644fa46f78dee 0x28261c28324940f) (w 0x282e192857112a1 0x25f62de897d0b7d 0x159a506c2551281 0xcf429f4a0f835e)))) (q (q (q (w 0xd4c49a4a118b06 0x178c3024935874e 0xcfc40084469427 0x285603f80089003) (w 0x26b41924a178106 0x28662e4860e935b 0x20b218ec31d0d29 0xc8426d4695860a)) (q (w 0x28761c088c69437 0x22ba50fc5d70b79 0xf2c46443c5878a 0x22be29084de8797) (w 0x25aa464c38111a9 0xcf42808447016a 0x14fc1ae87fe91ab 0xc8c2b888b29443))) (q (q (w 0x156416486069447 0x289e0d18192944b 0x10a2514c30302e5 0xfbc2134a2b87de) (w 0x28be1a98976945b 0x20e2518c57f063e 0x28ce28c851708f2 0xb7a4cec2271339)) (q (w 0xe2c2ce4a358c92 0xf0c4684a37864a 0x28ee16286069473 0x167251ec5890c3d) (w 0x28fe2b886190bf2 0x2906302841b13ed 0x180c521c4190bcd 0x17442e7856e948b))))) (q (q (q (q (w 0x29260e981ca948f 0x1842525c1150919 0x265a526c60f148e 0x844e14a4f85de) (w 0x294619f84469387 0x7fa529c2a70ecd 0x153c2b74a55843e 0xbd40b94a578a9a)) (q (w 0x46c31f4a5985f2 0x13341924a5b822e 0x9a41754a5d89a2 0x740fa8a2694bf) (w 0x106420785bc83eb 0x298604081fe944f 0xec2531c21703f9 0x103c2004a65810e))) (q (q (w 0x22c40cc820094cf 0x231620b88c494d3 0x145a535c1830a81 0xb0c18d4a6d87a2) (w 0x26a2538c22b14df 0x8940b94a738606 0x29de4c1892494eb 0x2940da83611259)) (q (w 0x29ee0d4819894f3 0x217a53ec18303f5 0x76c2d04a7f85de 0x185e30b891e9503) (w 0x1b60a281e100d9 0xcfe19f80830751 0x8ea541c17503e1 0x111a501c8d71406)))) (q (q (q (w 0x2222542c4411386 0xc42543c16d042e 0xbaa188c1db04d2 0x2cc0044a898516) (w 0x127c2088a089517 0x9b412d44a18942 0xeba504c5c50b7a 0x62c455488f911e)) (q (w 0x2a3e0c68292951b 0x14fc2a381a90325 0x19b633682dc9523 0x151a549c35d0a89) (w 0xcf45484a95867a 0x2a661068702952f 0x16c254dc2470b61 0x91c13e4a9d8da2))) (q (q (w 0xd741aa844684fb 0x2a862ad8172953f 0x151a4fbc61513ed 0x127a551c01d003e) (w 0x2a9635e84030822 0x227e0dd81bd113d 0x1f02553c57f0c3d 0x13340994aa982f6)) (q (w 0x2ab628a8aab8a32 0x2a4a557ca1d0a2d 0x291a19ac583066a 0xdd41d84ab188ae) (w 0x2ad651c85169567 0x149255bc38106e9 0xd4c1a44ab98b4e 0x2aee2ae859c8693)))))))) (q (q (q (q (q (q (q (w 0x2af603d80730e0d 0x164a1a1c343004d 0x2aa43af4abf8772 0x2b0606b84289553) (w 0x2b0e3c2815d0e09 0x2b0a562c1ab0c05 0x18c43f148139026 0x2b1e1da83989587)) (q (w 0x1e743e7832b0739 0x2b2e03d877e9593 0x2b360fd81d50399 0x7f40fd804d1335) (w 0x2b3e17781729337 0x2b460c580dd0529 0x2b4e2df887b1031 0x41256ac58103f5))) (q (q (w 0x7541754ad78076 0x99c14282cc95b3 0x197c1a24adb834a 0x1e1c195878095bb) (w 0x264e1f7899295bf 0x2b860d581a503f5 0x2a1a571c4110801 0x14942a14a878b02)) (q (w 0x2b9e164817295cb 0x2ba60d581a503f1 0xede1db83bf0f39 0xefe25284a70e9d) (w 0x1ce2575c8f50b45 0x5ca576c773094e 0xaac0b94aef857e 0x1efa579c2b115e3)))) (q (q (q (w 0xefe1df87410962 0x1f62258c8b90f3d 0x172438a479f8b92 0x23e427048b98e32) (w 0x74c0b94af58a2a 0x2be6195875895ef 0x26c051838900dd 0xda41b3892295f7)) (q (w 0x2bfe225851895fb 0x13824c3c5c7130d 0x1b22580c31f0642 0x2c0448343bf877e) (w 0x2c0e162831a8d93 0x2c16251844b0a29 0x2c1e27b84f90801 0x2c26221892f01c9))) (q (q (w 0x2c2e551818f03fd 0x5cc0c0c18114c1 0x2c360e081c70012 0x204587c07d0011) (w 0x7e2586cb0d03fa 0xf741924b118102 0x840ff4b1387ae 0x2c5e30e8b158036)) (q (w 0x2c66149828f1516 0x254a58dc21702e5 0x2c76301860506ba 0x106419089530c0d) (w 0xf9a58fcb1d0bce 0x7ea1f2c3e5063e 0xf9e30e81d903be 0x2c860ff804f0399))))) (q (q (q (q (w 0x6ac0d2816d15c2 0x15442be859e9647 0x16942be8568964b 0xf7c1924b278b42) (w 0x2cae47a8a029653 0xd1a4aec4f912b9 0x2cb620289b9000a 0x6cc597c35d0ad5)) (q (w 0x199c0f84b318bfe 0x2cce2ab83248ccf 0x187a59ac0550269 0x2141d64b378b06) (w 0xeaa59cc4fb07a2 0x25da1d4c3a90c3a 0x18ac3f343ab8702 0x1c7a435c86b0f96))) (q (q (w 0x1c7259dc77b08b6 0x215259ec76708b6 0x2156303831b04ee 0x1ca259fc2b50c0d) (w 0x1f225a0c45308b6 0x2d065a0873308aa 0x2d0e3d3845f0e49 0x8645a2c2b10635)) (q (w 0x16e405d8260968f 0xc8c1f14b4984da 0x2d362888b4b8642 0x2d065a08b430f61) (w 0x126a440c5851101 0x24f25a1c4bb06de 0x1cb25a7c44106aa 0x7ea22ac7c308aa)))) (q (q (q (w 0x2cc130404f809e 0x22225a8c293051e 0x7540f181fb031a 0xd6c01d4b5382da) (w 0x164652b859096ab 0x2d5e01680df0215 0x20aa027c04f03fd 0x2af25acc31f124a)) (q (w 0x7fa5adc3cf07c2 0x1bba5aec1af0352 0x60c0b94b5f8abe 0x161430f4b618a42) (w 0x1fee3fd87f096c7 0x207a4e2c2251389 0x11840994b65897e 0x233c28c4b678a2e))) (q (q (w 0x16462c8859296d3 0x23125b5c0c30219 0x77c2cc4b6d88ce 0x27de20d89f68b33) (w 0x25b241ec4fd1079 0x140436f496d8afa 0x2ce62c38b388dbf 0x25624b5c50112d5)) (q (w 0x15f4438495989de 0xf2e28083ca90e3 0x286219fc501067d 0x13cc5604a198c42) (w 0x28ae2758a2a9583 0x2d0a53ec58514f9 0x160c54a4b4389ee 0x26c627789b0952b)))))) (q (q (q (q (q (w 0x274a4ebc35713ad 0x140440049d389da 0x28c61ab8a309003 0x1bda43ec32310f9) (w 0x161c53444ed89da 0x29a62c18a968def 0x1fea54bc16d16bd 0x188448947fb8c52)) (q (w 0x1ba631786e89227 0x23a2f6c6290bd9 0x3aa046c08d0006 0xf2a047c0e9000a) (w 0x13ac51640e98afe 0xf2e2738ac681d7 0x1ba243ec4fb10f9 0x54c3a744e789ce))) (q (q (w 0x17a42df46e98f96 0x12b450c4a2d90f6 0xc6c10c8a72958f 0x2dc61f6891696df) (w 0x7325b9c27702e5 0x7660fd804f03b2 0x14b25bac8d112e1 0xc0c5794b778656)) (q (w 0x65a5bdc31b16f3 0x2d4a5bec261000a 0x6c1494b538b02 0x2e0659081fa96ff) (w 0x2c725c1c2af13f1 0x14c4cd4b85831a 0x150432f856a970f 0x1f542a587e68cbf)))) (q (q (q (w 0x145c46385189713 0xf8c28848c791f6 0x2e2e19083230822 0x16fa5c6c8750635) (w 0x128c4e84b8f8a7a 0x2e4e13b86029723 0x2e5638683b90f2d 0x1f463e8854b0fc9)) (q (w 0x2e5e3e6854b0fb5 0x1e9a56ecadd0a8d 0x2e663e387b51456 0x2e6e3d785c90f65) (w 0x225cec1d90b41 0x20c43074b9f809e 0x2e861b0803c9063 0x2b4a5d1c0e10521))) (q (q (w 0x61c2904ba584aa 0x9544ed8ba7945a 0x2eae26888ce9753 0x276a1dec3bd0add) (w 0x2bca506ca0d0346 0x2eb618d8af385de 0x5ca5d7c58710c9 0x12b43de4bb1849a)) (q (w 0x2cf43ad4bb38e9a 0x2ed62a585f2967b 0x225dbc3fb0b79 0x88c0fe4bb9901e) (w 0xbe45d84bbb8b02 0x86c5864bbd85d6 0x8941158bb0961b 0x276c0108290977f))))) (q (q (q (q (w 0x2c540044bc184aa 0x116c5154bc38166 0x23a41a08544978b 0x745bf4bc78a42) (w 0xd641ab860696ff 0x2f2e23e80e69793 0x9342f34bcd88d2 0x1344504bcf84aa)) (q (w 0x62c1004bd185d6 0x2f560ed804e97a7 0x2ec25ebc18702e5 0x2f661488293030e) (w 0x2f6e31086e71431 0x261e24689870c1d 0x204432586b10dca 0x29165228b3e97bb))) (q (q (w 0x13f430f4b3f8abe 0x2656325899497bf 0x29325f0c5010c3d 0x290c3034be38dca) (w 0xb142ac8be58c06 0x14540d6841c97cf 0x115c2f84be98636 0x2fae310856f14ae)) (q (w 0x180a432c58310c9 0x91c13f4bed858a 0x180c5f68aee97df 0x235646a800897db) (w 0x2c2a37cc6f90b81 0x5fc1494bf18c3a 0x4443a04bf3856e 0x27862a889e097eb)))) (q (q (q (w 0x180a5fbc1110e8d 0x47c5fa4bf98baa 0x2fee1168b0297eb 0x23d428d4bfd8d2a) (w 0x35c066872497ff 0x300614087628e4b 0x1c9438e80cf0eb5 0x5540ac870c8e4b)) (q (w 0x1d9c0bd87d28eb7 0x30162be85409807 0x301e1a883571079 0xa02604c6230c35) (w 0x9940b54c0b81ae 0xad41474c0d833e 0x304606f8008981f 0x2e62609c5591475))) (q (q (w 0xfbc54d4b998d4e 0xd6c049803a9537 0xe6c19587cc982b 0x1d5437f878a982f) (w 0x1d8c0bd87cc8dff 0x6ac11a475583e2 0x306e26889249833 0x28404e81ad0469)) (q (w 0x30760ab872a846b 0x1702573c2c115cd 0xcac1cd4c1f84aa 0x234e0b888d29843) (w 0x308e10a821b02e5 0x30960c880dd0525 0x7f25e8c1c717a1 0x2a8c56e4c27810e))))))) (q (q (q (q (q (q (w 0x18fc34b83309547 0x1a5e0c581fe8663 0x18d2614c3711385 0x15443014c2b8236) (w 0x30be23e8604985b 0x1962618c3e10b41 0xf4428c4a35946a 0x13ec53b8c3389f6)) (q (w 0x14542668b1294ef 0x249461bc519186b 0x13fc30f4c399306 0x8461088abe9877) (w 0x30f62e2887b0801 0x261a61fc99111e9 0xc6a4c3c8530d5a 0x160430f4827904e))) (q (q (w 0x209e17f88269883 0x7e2590cb2114f9 0xafc3024c4382ea 0x2c4c28c4c458bb2) (w 0xd841ad85a2988f 0x43405f80ec9893 0x5c4514c4b8216 0x9bc13a81070206)) (q (w 0x29ee00e8a7a9147 0x146a253c4a71495 0x15745754c4d87c2 0x3146589851a989f) (w 0x314e4e884730a29 0x145428b84751625 0x22341c5832498ab 0x29e42d2488d8b42)))) (q (q (q (w 0x30ae08b8c2a98af 0x23aa62cc4bb11a1 0x6ec0de817902ee 0x208e27d8822837b) (w 0x1462475c8d11055 0x1334268813311a2 0x146426888d098b7 0x80c0f84c5d8a2e)) (q (w 0x318605d825a98bf 0x2232631c3e10a2d 0x195c0a54c65882e 0x319e1e785a28caf) (w 0x145240fc4d3103d 0xb1c6174c699072 0x129408f898698d7 0x2792423c11f108e))) (q (q (w 0x261e2d085a30aea 0x261c4f2c3d91651 0x31b612889409653 0x2f0a493c92703f9) (w 0x634547828f009e 0x2c741368b1e9787 0x2c660278b18963b 0x283a58fc0d90011)) (q (w 0x283e42e8bf906ba 0x17842b3835d0c09 0x9bc14749ef93de 0x12fc28b4c6f84d2) (w 0x259c446851898e3 0x31ce4928510911b 0x20e263ac8d10a29 0xab45b54c7787ba))))) (q (q (q (q (w 0x228c1464c798132 0x2502146c26902de 0x228e15a85510442 0x151263dca2d0fb1) (w 0x19340904c7d864e 0x9543ec40018002 0x19360c68adc8243 0x7a463fc1ff0ea5)) (q (w 0x7a6101807102ea 0xcba640c0d70ec5 0x21c458431d863a 0x22c62e38994865f) (w 0x2c92641c07b0f35 0x2ca2592c1e303b6 0x2241004b298452 0x32162db85408113))) (q (q (w 0x1c42643c5d902e5 0x8b45af43b7876e 0x32261b0803a96bf 0x26c2645c85b0ea5) (w 0x15642a24c8d87de 0x324620d8bce991f 0x1f12649c9f70c09 0x12944ca4c958c46)) (q (w 0x70410a81fc894b 0x22b4529871c932b 0x22b4460872094a7 0x2306068872c915b) (w 0x325e10d817f03fd 0x1b2a64cc8070b25 0x107c13546cb82f6 0x18ce31987c29937)))) (q (q (q (w 0x199e0bd86671841 0x5ca64ec23f0de1 0x61c5a84c6d98da 0x32860d1859e993f) (w 0x5ca651c5510c0d 0x2ec44a042f785ee 0xc002812e994b 0xc0028134994f)) (q (w 0x32ae03381449953 0x432656c55f0c0d 0x6a45a84caf8076 0xa4a658c60710ba) (w 0xadc5004cb3834e 0xab41288ba29403 0x32de0af87c2996b 0xa0a4e0c2b71381))) (q (q (w 0x36461e466f8cde 0x16c04e4cb98522 0x32f65e786049977 0x18740d981a50a81) (w 0x330612386f0997f 0x32b2551c61d1545 0x17643024cad8592 0x82c3eb4cc38582)) (q (w 0x11dc0628106998b 0x1bb60d386ec998f 0x33262cf81e30ddd 0x332e18681e10289) (w 0x16f42df80bb1039 0x16f463085be999b 0x32ce659810a98c3 0x180a667ccb70f11)))))) (q (q (q (q (q (w 0x54c39d4cd18b6e 0x334e0f1859e8e77 0x1d1a66ac1530e71 0x2ff43ed4cd782a6) (w 0x189466cc7dd0fae 0x54c3a04cdb8c56 0x1f5c5da87da99bb 0x18ac3ed4bb58f9a)) (q (w 0x333c1838cd699bf 0x338e0ae871099c3 0xc6c0d781a30a81 0x1bf2672c61d0586) (w 0x3362673c15302ba 0x840824cd98c56 0x1f5c106871099d3 0x9a413b85be99d7))) (q (q (w 0x10ec217810699db 0x5cc17f8ce699df 0xc6c0ed822d0462 0xc0c66b4cf1999e) (w 0xb0c15e817319e7 0x1c0a678cccf19e2 0x18943f14cf582ba 0x15143aa4cf78c5e)) (q (w 0x1a6c3cd839b064e 0x187432c861b0cd2 0x2af40d181af0406 0x29cc11583b70456) (w 0x333c66b882719ee 0x209e6708cf10ea6 0x1f0a42cc8590635 0xacc4d54827904e)))) (q (q (q (w 0x33e603d876c99e3 0x333c4138cf119ad 0x19040d18292904f 0x2a643bc4cf18636) (w 0x209e4138ce29533 0x1f0a67dca7114fd 0x19244234827904e 0x1d0a67ec6591262)) (q (w 0x25bc58f4cff829e 0x29cc66b4b1f8522 0x1f5a680cccf0f86 0x5743854d038c5e) (w 0x338667087c29a0b 0x1c62683c2c31051 0x5743858d09894a 0x2c0c0d786030b8e))) (q (q (w 0x33dc53882c309fe 0x33f445c4d0b9a0e 0x57438c87171a12 0x33dc1788cf51a0a) (w 0x13fc6838d0b19ce 0x333c6808a71104e 0x1c82413c7c319c2 0x2522670c15f02b2)) (q (w 0x1c6a502c61d140a 0x1f3a67ec15902a6 0xbcc3bb4d018656 0x3426067872c9a0b) (w 0x7944138a7319f9 0x8ac18d4d0b8a0a 0x6bc4ed8a449a1b 0x343e158816f0346))))) (q (q (q (q (w 0x1cd4688c14d0e9d 0x5740ac86fa9a27 0x342c1588d0d1a2b 0x342e28281e5104e) (w 0x1d22414c2b11051 0x2d4268bc72f02c6 0x2e6c3074d1998de 0x1e225cdc7b30f62)) (q (w 0x6440734d0b9a16 0x346e4a0828f0522 0x23da68eca290e8d 0x14bc6684d1f8036) (w 0x206420c883c99a3 0xfec56985c10a76 0xc8c20d8372907b 0x148451648199032))) (q (q (w 0x1df408f87be9a43 0x349651084469a47 0x349e385811f0e05 0x2e9e0b78ba71289) (w 0x1f7a24dc1290935 0x3492694c7e31226 0x30a441a4d25867a 0x1ffc3fe896b13b2)) (q (w 0x197c19e8a111442 0x30a60b78c9e9443 0x327e15a82ef1949 0x1f82652cb310a85) (w 0x5bc59f4d299a52 0xcf42234b3f8562 0x225e32588969a57 0x34b60cb81a30635)))) (q (q (q (w 0x3292697c54b112d 0x2bb43b84ca5886e 0x8b42aa86ee95db 0x5643964d3182da) (w 0x8c21b890a9a67 0x29cc11587109a6b 0x54c0ae831b0e8e 0x1ce408987709a6f)) (q (w 0x93e06c824e9a73 0x110c083841504d5 0x2afa69dc0e11746 0x2502403c20d100e) (w 0x152c64c4d3d84d2 0x25045be8b509933 0x31b60f28c6c96fb 0x38465a8bd70525))) (q (q (w 0x34dc159872c97af 0x343c0b94d3782b2 0x28b2687c2ed05de 0x276c30f82ed0a7a) (w 0x68c5a8453d84aa 0x42c659803a9a7f 0x334e1138cd29967 0x26c050835b0079)) (q (w 0x1f944cc87bc807b 0x35063bd87e70e9a 0x350e38b80770f41 0x30525d0c1b51741) (w 0x138c4134c158026 0x1bfe0f286fe904f 0x842278c4f11841 0x13ec53642118c62))))))))) (q (q (q (q (q (q (q (q (w 0x129e27284a694db 0x2812044c5870111 0x5bc5f34a058ab2 0x2fa61618be897cf) (w 0x228a5e1c5851785 0x187458c48a38abe 0x2cfe5fe8b3e9633 0x1be25c5c40f1715)) (q (w 0x9bc14646f984b2 0x30861908c4e851b 0x305a627c2b91961 0x13ec62d44eb89d6) (w 0x129631284a4982f 0x3492522c2b51489 0x5bc5d44c5b8a02 0x2d7e5fe8b5e9753))) (q (q (w 0x1642510c5011441 0x139442345918c42 0xa9631882a4908f 0x27c246ec5db11b9) (w 0x15f44f049f186ae 0x313e0b78c4e93c3 0x211a252c4e50949 0x12c43f844e58c4a)) (q (w 0x1e6a258c79d0f32 0x30a40b948478736 0x2d161158b449963 0x3496182882902e5) (w 0x1d1a6a2cb4502e5 0x1f0a6a3c6f1022a 0x295c3064d499a6e 0x214c25985f11a97)))) (q (q (q (w 0x24c45ed82a30dba 0xa8e2e489130de6 0x17442e782a90779 0x17c42fb858f0b26) (w 0x17c429485ac8553 0x1a8436786dd01d6 0xef61f786e50dd6 0x1cb2259c9930e4d)) (q (w 0x2b1c3dc452988b6 0x1fc436d88530e8e 0xef450c458f8b92 0x163c3a487bb095a) (w 0xf8c46343bd8b92 0x2c14489458f91f6 0x2cec3b746a197b6 0x1b6e61486408d9f))) (q (q (w 0x116c59d84b30e35 0x12b45ed44b38b92 0x1ec43d28a730e7e 0x12b439c46eb8f66) (w 0x19142c849938ee2 0x25ec5254ac79812 0x1ef45d9877b07de 0x231a582c74d0fce)) (q (w 0x2cee28c85a506ba 0x1ca40678b991021 0x2e225ccc7a71682 0x1cca5c4c8971226) (w 0x1cd25d9c71702aa 0x5543884d4d82aa 0x5543934d4f8e5a 0x5343a54d518e16))))) (q (q (q (q (w 0x55437e4d538e62 0x2f6c256871b1aab 0x344c5d98d511aa6 0xbc41768d450e37) (w 0xefc5ed4d5785de 0xefe3e487c70f96 0xe6c3e683270a85 0x2af4292879b077a)) (q (w 0x112c30d869b1086 0x53c3a743bd8766 0x12b439f4d598e32 0x128c28b83bd0f4a) (w 0x1d2a1decd5917b6 0x1ef26adc715029e 0xef43d8874d191a 0x6bc0d18d591ab6))) (q (q (w 0xacc18d864117d2 0x7941df89310d5a 0x33ec69b8d5705e2 0x55438a43bd9aae) (w 0x1fc43eb47b18e62 0x172425185150896 0x1c446a687f197b6 0x1b640f286db0f9a)) (q (w 0x268c3d88c8d8c96 0x2ecc38d82ff0606 0x1c6e69b8b99077a 0x3c1a789170e79) (w 0x12b43788491014e 0x47c1f78a2b01d6 0x1eec2a6856e801f 0x14542418409001e)))) (q (q (q (w 0x128c4c9860d0342 0x2f6c2e483d10be2 0x98c46384b30d42 0x1b6418786c91a26) (w 0x1bcc351864b0dca 0x3e53989310d5a 0xc6c68982970d41 0x3e00782250606)) (q (w 0x1bac0078a731609 0x3c5398d52801f 0x2e641de871b168a 0x6745f5400f9a6e) (w 0x12a437881730486 0x2f6c08f82ff0c1a 0x1ed41df87730b92 0x1e9c3e387cb0f8a))) (q (q (w 0x192c37286d90f92 0x1f343f887dc814f 0x1b640f286db0fb6 0xc6c0ed80a70c96) (w 0x34dc1de800f0566 0x2f6c2518c548343 0x31542518a4a869f 0xfbc1a7877d0e9e)) (q (w 0xefc1a787be877f 0xd3e49886ad14e6 0x1bac1a78c391609 0x76c05381a1168a) (w 0xef400782b30636 0x1d22007c7d91a6e 0x1f342a580a7829a 0x112c2c785f1166e)))))) (q (q (q (q (q (w 0x128c36c8515120e 0x34442e48bdb0c96 0x35245d982f11256 0xd3e5a28a7e8343) (w 0xd3c3d841a18342 0x200c4e741a18342 0x11ec23a88c50a2e 0xbb40b9834f97d2)) (q (w 0x3c6a481a105de 0x53c17887428343 0x26a21decd370e1a 0xa5c3e083031852) (w 0xa8c48987fb0e86 0x1f145a087290b92 0xa8e69b87c90f96 0x6841518c8d1765))) (q (q (w 0x1a841818d12877f 0xa5c15584a99346 0x6841518bb3077e 0xca40a684b6877f) (w 0x1e74397807b0736 0x1eb21bec37d14ae 0x5cc131837d0b22 0x112c24185f10812)) (q (w 0x14544838a6d0766 0x2f6c30684a30a2e 0x1b9436c86c70b92 0x80c30d869b0c96) (w 0xbfc688426383b6 0x76c131873502e6 0xc6c14b84a884c7 0x121c69b826311ce)))) (q (q (q (w 0x2d140d082a3001e 0x29cc3a64263877e 0x2d141318733029a 0x268c6584263877e) (w 0x1f44151c2ff0606 0x12fc28b83b30bda 0x1f7c22d814d0e96 0x1f1c39887af0fca)) (q (w 0x192c0078d3704c6 0xd3c11b41a18342 0x8de159831b03b6 0x2c4c131c9250a31) (w 0xd3e62a84b90976 0x3c0f28d49046e 0x26a43a1400f8342 0xa5c18d814d03b6))) (q (q (w 0x1f2c5a087291226 0x68641487c90f8e 0x8de495814d1aa9 0x3c118882914e6) (w 0xefe1f0823686fb 0x268c18181e31676 0x6841be88e70636 0x33fa0d0c00f1a6e)) (q (w 0x20a4386817305fe 0xacc18d81db13be 0x121e23a89d086fb 0x2e445ed44a98a2a) (w 0x43423a8d591ab6 0x9d414680dd0076 0x217c5ac89df061e 0xdf4414831b03b6))))) (q (q (q (q (w 0x3c0d082b31a6e 0x12ce007882914e6 0x1c5c17f814f0e99 0x76c25984b782e6) (w 0x68415989df0636 0x2912007c00f1052 0xc3a0d0c16f035e 0x24404e44b394e6)) (q (w 0x2c4c488838d10fa 0x2e8468d800716ea 0x181423987eb0c06 0x14dc0c88539056a) (w 0x9dc63789410c06 0x352432084b304d2 0x68468781db03ca 0x12ce00782b50636))) (q (q (w 0x9a413b88a30c05 0x15445be44b9856a 0x68425984b9148a 0x3c15a831b1a1e) (w 0xcac3db400f83ca 0xc6a259c42b1456 0x3c17983011a7e 0x3c43a800f0d2a)) (q (w 0x146451788c6801f 0x16441dd865a8a6f 0x173c2a7854d02d6 0x116c46d88970ba2) (w 0x1f743d587110e5a 0x192c36c86c70fb6 0xee427843bb8fae 0x14de47d85368adf)))) (q (q (q (w 0xaa229ec53d1419 0x1cb436386d908b6 0x1f342a5864b0fba 0x1c443ed82030f56) (w 0x2f8c3ee42a9968a 0xd2c48384a30c96 0x6741548b370b1e 0x34dc3e18b450fb6)) (q (w 0x24941f58b428553 0x47c00484290f72 0x52c08787770f56 0x204403986a30c8e) (w 0x2fa4499844b0de6 0x1c443e187d70552 0x251414982570196 0x14f469b8b450346))) (q (q (w 0xaa60f2800f0632 0x9dc6378b8f0c3d 0x31b40b9853d84a2 0x76c18c82a90b23) (w 0x128c52642a9801e 0xecc496834b120e 0x173c44b8ac70a9e 0x1cb446d845b0ba2)) (q (w 0x192c37286d90f56 0x34dc1dd87db0f86 0x1f740f081cf052e 0xc6c15982b115e2) (w 0x18421ddc7d70552 0x153452b865b096a 0x17442e7889702d6 0x347439688db08b6))))))) (q (q (q (q (q (q (w 0x192c37286d90f56 0x81c10287db0fba 0xacc158829711ce 0xaa41dd87d70636) (w 0x146445f892c840b 0x5ac25a865a840f 0x289c26f851482d7 0x164400742a98a42)) (q (w 0x814414831b03b6 0x2cec15488f48777 0x20a40078af103c6 0xeec18c82b3040a) (w 0x1eaa154cd370f86 0x152444b84b58a52 0x15f40b98cd30fb6 0xa5c10288290552))) (q (q (w 0x8161dd82b30556 0x241c25e88ef12f9 0x1a4c47d8a27064a 0x7942908589106e) (w 0xeee68282048553 0x2122294cd470f71 0x16645a589690b72 0x12f428b8515120e)) (q (w 0xaa459b83bb0a52 0x1f0c1838b450c3e 0xc6c0d18945047e 0x34dc10282b1001e) (w 0x3e102830110e6 0x3a154c4bd0a2d 0x3e10283011a4a 0x81630f85850ea5)))) (q (q (q (w 0xeee0c685850cbd 0x14a63b784530ee5 0x164644b8b890fa1 0x16663d4845b0e55) (w 0x18363988a190e69 0x196e0078c410ea5 0x1a860b9817f1701 0x29fa36dcc490075)) (q (w 0x3c3a98bad0432 0x339c67f870c8dd7 0x1f6a38dc21f0e1b 0x1dbe5a08d290b22) (w 0x1dbc0c6858503f5 0xc3c14b82b303aa 0x1c6e38d88e70636 0x2dec10982191352))) (q (q (w 0x3c3a986eb0e36 0x1d4c10f82368e37 0x1d4c10c8a73001e 0x11ec50e476f801e) (w 0x12c428b8519126a 0x1b642f68abf0766 0x1fec32588b90d8e 0x53c38944b18a96)) (q (w 0x432258c4b10e92 0x1c3a2f6c51916aa 0x112c2588745029e 0xa3434580dd0bda) (w 0x864101830f04ea 0x29cc1598213043e 0x1d4c43c82190e36 0x12dc3b7800f0dd6))))) (q (q (q (q (w 0x1d4c10c821f0426 0x1644694428d801e 0x2e6c22d860c8963 0x112c28a84a30dce) (w 0xa5c38d87db0962 0x12de146831b0566 0xac425b85250775 0x3c3a9828d0636)) (q (w 0xeee4738172851b 0x12de41487530442 0x12dc1138b530ea5 0x28b2146c00f051a) (w 0x1d4c474859185da 0x187a2f6c61f04aa 0x322c128828f03ee 0x7de007828d0ea6))) (q (q (w 0x5ca306c4b51a5d 0x7dc18d46e783aa 0x1bae5a28a7283ef 0x5cc30881cf02d5) (w 0x17442e78745148e 0x17d4697854f0a9a 0xa5c15582b10bee 0x192c37286d903ee)) (q (w 0xa5c306859882d7 0x5ae3ed81f702d6 0x1f540fb82970c19 0x2dba0b5c16b0fce) (w 0x1d4c0b581cf96f2 0x1cba0b5c7d7001e 0x13c56640a7814e 0x7de43c818d0b0a)))) (q (q (q (w 0xc6c2a7c68b0c3d 0x1d4c0fb816b0566 0x5ae146800f0bda 0x2e942c08ba71281) (w 0xa36290861f04aa 0x1fea0b5c65b02d5 0x164c3cf83b315fe 0x1f340538d130a96)) (q (w 0x29e32586c70406 0x1666399814d0e99 0xbc469b87c3014e 0x173e3cf85f2814f) (w 0x1c5a053c0a71759 0x14842c845d182aa 0x29fa053c0a704aa 0x384149831b0346))) (q (q (w 0x29e0b580a70566 0x16465a881a316f9 0xc6c2c8816f1a79 0x153e18d80a70a9e) (w 0x1f7432586d90b9d 0x1f5c2a782970a96 0xc3a2a7c7db0f9a 0x145c0ed88cf09a2)) (q (w 0x80c2c983b30a32 0x31b22e7cd370f86 0xc6c0ed85cf02de 0x173e32586c70a96) (w 0x216c10f8cb51a9d 0x5ac2e787530636 0x1f5c3e6854f014e 0x1b5c11f85c28b9f)))))) (q (q (q (q (q (w 0xc0c270874707ea 0x2edc3dc88f90a2a 0x117c2f987c30b8e 0x34bc32486d90896) (w 0x1cb40b986590c96 0x29c290816b0eee 0xacc15582970a9e 0x1f342a585cf0562)) (q (w 0x6e416f40a78fae 0x29e05387da8a9f 0x2f6a2e1c3e30a31 0x262452545cf8946) (w 0x17b633b86ab05ba 0x119c3648c070a31 0x316c0d48a208beb 0x18362c18a11152a))) (q (q (w 0x29fa308c2b11851 0x112232dc255174e 0x206414385bd0a76 0xef2224c3fb107a) (w 0x170a1dec1730456 0x150c19c843711f2 0x19040c381af17b2 0xef46a2831b03b6)) (q (w 0x29c17685250c1a 0xef618d81db02d6 0x19643348c8303e1 0x5d43a985250c1a) (w 0xc6c10183bd1a32 0x2bcc1dec0a702d6 0x2c4c46788f28b87 0x2f6c3ec460d87ae)))) (q (q (q (w 0xa2465285150946 0x22540f082070c1a 0xac415982ab14ea 0x1f0c11b87dd0a4a) (w 0x5ac1de82b3014e 0x1cb2144c5c31a6e 0x14f418743bd829a 0x2f7a29ec31b03b6)) (q (w 0x1a6c42344498892 0x2fd40a545c38ca6 0x110419387770b86 0x1c458988cf07ea) (w 0x183406580e3007a 0x78410383b307ae 0xacc1558a75112a 0x8dc69b87c30562))) (q (q (w 0x14f41598b370892 0x29c0b582890cb6 0xbc4144c0a716c6 0xaac15180a68557) (w 0x25cc4ad42a38512 0x11262a18437087a 0x193c33c82dd0eed 0x1840a2810f0296)) (q (w 0x118446780c709a2 0x112429d85bb0882 0x2af4065823f0f86 0x38c30f8b370012) (w 0x6bc5eb829304ae 0xc0c17f8187128a 0x11263a9831b0c82 0x112229ec9c70649))))) (q (q (q (q (w 0x29c0b58d3716f2 0xa2415582a30dd6 0x29e3ed80a716c6 0xa26159846b1a75) (w 0x1ca40a68a730e85 0x29c4148d3706fa 0xf842e785168547 0x29c14487d9046e)) (q (w 0xa24689816b0546 0x29ca151c16b0546 0xa8e15180a71052 0x1f6a125c5cd0495) (w 0x80c54142a38546 0xdf626f895a8557 0xc6c59381e31129 0xa2411b823107c2))) (q (q (w 0xa344148d490bea 0x29cc0b582a3014e 0x29c4ba80a71052 0x16420b5c2f3014f) (w 0x5ac05383010632 0x25020b5c0a7171a 0x20e428b428d931e 0x26fc349813308ce)) (q (w 0x34dc29085890f86 0x5ac30f8753001e 0x6e416d416b814e 0x1126294877a8547) (w 0x5ca294c2190635 0x16ee1828591968e 0x170e18283010b21 0x5aa2e6c85b124d)))) (q (q (q (w 0x29a0b5c0a70b86 0x1a520b5c16b105e 0xa2411b45c3968a 0x170c6a48753001e) (w 0x5ac5b180a7060e 0x95447288f6801f 0x5ae17d82f6814f 0x40a144c15f0f11)) (q (w 0x161c1d842f7817e 0x17d60af873a8b9f 0xa2232dc15f0f0d 0xcc04e4677801e) (w 0x1aae03e8bba8d17 0x7ea36bc57f0761 0x1c6e2c0821d02fe 0x1dfa39dc0bb128d))) (q (q (w 0xd41b1476f95be 0xf141d3479f8ac2 0x15402686368f4f 0x2dc05c85c48c6f) (w 0x13ce27987aa8f53 0x1e6a3d6c8cf09d1 0x56c38844f589ea 0x1ec60ab87228f5f)) (q (w 0xeba277c4ef0f71 0x175c49f47c780a2 0x1f7e1fe85c48fa3 0x4b455247e584ae) (w 0x27c41f147eb800e 0xdbc096849e8fe3 0xd1e1aa834686df 0x145a3fdc0cd0e59)))))))) (q (q (q (q (q (q (q (w 0x1452401c4e909c6 0x138c40183c30f5a 0x1eb627984e909ea 0xf3c1e188dd0265) (w 0x13a45b687ac8787 0x138e27484e30a32 0x1eb427a865d09d1 0x1cb2271c4f309c6)) (q (w 0x138c27744e98542 0xc8c1fb837289c7 0xfde22d872286e7 0x1eaa277c1dd00dd) (w 0x8443b244f381a2 0x2a5a27ac7590e02 0x27842a88c050346 0x25e41fa895c8f5b))) (q (q (w 0xb4c44a480388d2 0x22b43ab48198636 0x18a431087e2905f 0x13a627487da8fc7) (w 0x1f8631086230fc1 0x20f60ad81510df9 0x1c403d8a550ea5 0xef61de8746908f)) (q (w 0x123243ac8f50a31 0x21d243cc4e3023e 0x25ec43c4875899a 0x34543ad87289147) (w 0x1f3403d86ca8eb7 0x1e0a45cc4e30ec6 0x55c39448bf82be 0xfac43c48c78f0a)))) (q (q (q (w 0x1cb40b0874691cb 0x5443a041618f12 0x23e60a8874691e7 0x2f72493c4e70fad) (w 0x1e22495c4e3193a 0x188449548f991f2 0x2bd249fc11f0fb6 0x2c0449f89419006)) (q (w 0x1f743dc84f90946 0x251c27c8874928f 0xc7c19084d890eb 0x128c08f892a928f) (w 0x5ec33281f292d3 0x22fc3da497389c6 0x1bd61c286f4917f 0x1f0a451c3eb1145))) (q (q (w 0x21d44bcc9690c4a 0x25ee11888e690eb 0x8c42d289e714f1 0x26261c6838b070a) (w 0x27ea43ac8750f71 0x21d43ee498f8abe 0x24ae08a892a90eb 0xf8c1a888e50881)) (q (w 0x133426885191626 0x24c4356892b0e8e 0x13e443a87e10946 0x13943e148e589c6) (w 0x1f8432c89310c92 0x1ee443a88e509c6 0x264e1fe825a91cb 0x13342688b330c01))))) (q (q (q (q (w 0x171c41888789347 0x2c044ae823b07d6 0xaec5d148318946 0x188c313878a92bb) (w 0x25a643a8969138f 0x106c26f852f0c01 0x2f242da89ec8a5f 0x192a2dac5570672)) (q (w 0x14bc57a49df89c6 0x14be47284f90c3e 0x268c29e85b50a31 0x14bc26684d114ba) (w 0x14be47284f916c6 0x28a2272c67909c9 0x14c42de45b58bb2 0x34cc3e145318c02))) (q (q (w 0x16d430282c71347 0x25a4609852f09ba 0x1ec3a9452f91ca 0x2f2418189968b6b) (w 0x25a44188a5d0a32 0x13e443a852f11ca 0xb144708b029063 0x8ec2ec8a2911c3)) (q (w 0x14bc41884dd128e 0x14be472896910ea 0x14bc418c6230fad 0x14c4220452f90ea) (w 0x106e27c84110836 0x14be3ee852f0f71 0x1f6a298c7e30fcd 0x24fc3dc48758c42)))) (q (q (q (w 0x239629784a308d2 0x864581493f999e 0x25e6472897892d3 0x8c459380310149) (w 0x139c3dd815d0e16 0x128c24289790f2a 0xe2c1c289470896 0x1f0c20b84d9071a)) (q (w 0x25e649f852f11ca 0x1e6c49389890eb5 0x105c26c844b0946 0x23944bc84710f86) (w 0x14a226cc93f0a5e 0x14be0b985298586 0x1f72472c2ff0606 0x292c3a344d989b2))) (q (q (w 0x138c49886ad09c6 0x1d040b2870a924f 0x14620b2c9270f06 0x56c383493f87ba) (w 0xfac0b249798efe 0x24fc28c83510882 0x136426988390946 0x262631687da82cb)) (q (w 0x5960b289e18f12 0x1f0a4f6cce10f85 0x28360b285f58bea 0x110c50480b30b89) (w 0x28661f5844301c2 0x21bc25188a30a79 0x135627184d509ae 0x1f0c43c8a1919c1)))))) (q (q (q (q (q (w 0x138c16b89310d5a 0x136425184d50a42 0x22fc506816510de 0x88c0ff416582ca) (w 0x135618481728447 0x1f404d82150436 0x36c06f800900b6 0x1ab443c83eb088a)) (q (w 0x209c2fa83391262 0x21bc3e18ce10066 0x14f627184f91026 0x228e05f80db0209) (w 0x2b6c19d8215173d 0x2804085844502e6 0x17744518a0901c2 0x21e41f585bd0b8a))) (q (q (w 0x14f429089310d5a 0x33844db88270066 0xb5c26c84a30f86 0x17d4409886f0c3a) (w 0x1ee4271816509f2 0xcee18f8a1a82cb 0x28ca29ec20b062d 0x1754300883906b2)) (q (w 0x177626c81650bea 0x2d3c2df83fd0dc5 0x26dc2ab8a9f0a42 0x180442e82d70bba) (w 0x177626c81650baa 0x27b2371c4f90be9 0x155c2908ccd0576 0x217416b86e3136e)))) (q (q (q (w 0x13640b285d50c02 0x1f0a0b2c5dd09f2 0xc0412d800f19b2 0x16fc2c586091072) (w 0x25d429085bd07fa 0x138c26c816505ae 0x1774415833a8bbb 0x170406d825a8bbb)) (q (w 0xc4412485d8886 0xff420880c90d2a 0x1f0c3868cfd10ba 0x21b4271800f05ae) (w 0x5942ee83011072 0x18a43eb482589b2 0x264c2de486f8fb6 0x2d8c30f852111e2))) (q (q (w 0x217405980e4917f 0x110e221892f0b82 0x1e545fa807b0cad 0x32c43784e3124e) (w 0x16fc2908339088e 0x110c1f583fd04b6 0xc0416b88bf0ea6 0xce4437800e8673)) (q (w 0x136425185dd104a 0x59418384e302ca 0x33743da433989b2 0xce647783388887) (w 0x5ca2eeccfd0f85 0x1c34180830514e2 0x13e426c81650bba 0x13640b283070672))))) (q (q (q (q (w 0x195e27c85dc8673 0xce42ea890d0d29 0x20e20b2c4d902ca 0x5942fa833988ce) (w 0x1fbc4f6482589b2 0x59426c84d309ae 0xce43e144d7904a 0x16f242ec4d902ca)) (q (w 0x1ab443c83eb0c2a 0x25d429084a31262 0x217466f84e309b2 0x209c1108c64917f) (w 0x121426b88bf0c3a 0x105c26d83850676 0xcee42e850502ca 0x54c39e84e70e91))) (q (q (w 0x59422584a30676 0x135c26c830710ba 0x11a43e1433b8f72 0x1d1c08a85ec890b) (w 0x345a26bc4e30d72 0x138c3cd8507076a 0x20945fe84d71a06 0x11c422584a3090a)) (q (w 0x59419d84d90baa 0x1c9c0b18740890b 0x11a424287b508e2 0x13644db81650676) (w 0x58e0b2833b08da 0x219c3f3862d0f21 0x13e4208896082cb 0x1d3c0a887908677)))) (q (q (q (w 0x12160b1877688db 0x1ab426bc9b10e8d 0x1f7426cc4e31262 0x2c9c49c85a48bdb) (w 0x18b411882368c5b 0xe141c58af508d6 0x2c044ba833b09c2 0x138626e84f911f2)) (q (w 0x1184220853b06f9 0x14c21bec4f90822 0x53439144618fc2 0x5343a345318e7a) (w 0x2bd423583bc8a77 0x137427c861f06fa 0x256c1f585ec86fb 0x11841be85210676))) (q (q (w 0x1ee426e8b0109c2 0x1e2431387dc8677 0x13864d8873c86fb 0x11a427c8b011281) (w 0x1f422f6c33b09ba 0x17b457a84690836 0xcec23484f91602 0x5ec380433b89ba)) (q (w 0x138c332441b8e1e 0x19960c78a608bdb 0x20aa35cc8151139 0xcec27c8a5d1756) (w 0xbc424247d1999e 0xa923e8c33b0fa2 0x24c432588530d06 0x1f743ed87890fae))))))) (q (q (q (q (q (q (w 0x5942518a5d0696 0x209c4f6416589c6 0x209621d88f68c97 0x1f4419d8165199d) (w 0x217610a881282cb 0x219e2c28183191d 0x151a45fc2f902e5 0x63e2c28341031e)) (q (w 0x1ae2478c1a50a89 0x331445c46b98246 0xbc40b248b98f12 0x59619d81630eee) (w 0x31741ac88b10c01 0x13e42348a5d0946 0xcec0b287dd09c6 0x271c561879082cb))) (q (q (w 0x1ddc17887d102ca 0xbc466781630676 0x58e19d81630eee 0x59620884171279) (w 0x1f2a19dcabd03dd 0x20523e8ccf7192a 0x57c3e448b1809e 0x23e42698cb6924f)) (q (w 0x121249cc78902c6 0x58e0b1893905e6 0xe6a242c4e31229 0x283a48ac4e300f6) (w 0x10bc34649398356 0x250617e88f88d1b 0x58c49e81651659 0x29745d589d882cb)))) (q (q (q (w 0x109e2718426927b 0x123a0a5c4e30295 0x138c246448f89c6 0x122e271848a891b) (w 0x10aa283c4e30a0d 0x138c216442b89c6 0x10a62718428885b 0xe62248c4e30921)) (q (w 0x138c1cd439989c6 0xe5e27183968737 0x244a1cec4e30739 0x138c343491389c6) (w 0x1fd627187f48d0f 0x19623fbc4e30fed 0x138c379465989c6 0x24c627189308de7))) (q (q (w 0x186a408c4e31021 0x138c170461b89c6 0x2586271899885c3 0x27ca4c9c4e31591) (w 0x138c305499989c6 0x26de2718bda8c17 0x3022378c4e30de1 0x138c36549c789c6)) (q (w 0x199e27186668d97 0x342a4ecc4e31469 0x138c66049f389c6 0x12c627184b09403) (w 0x201a506c4e31a5d 0x138c259480789c6 0x283e2718d408967 0x3a44bc4e3112d))))) (q (q (q (q (w 0x138c33b400f89c6 0x138e2718c988cef 0x5cc5d8826f0521 0x5fc57082929433) (w 0x5ca50dc61d1432 0x13a4facb7313ea 0x27d40bf89fb035e 0x6c5e949f58c3a)) (q (w 0x28be30e8bd49443 0x59251aca3f11a1 0x226c3a9416591b2 0x28ee2af8a3a947f) (w 0x10aa509c2bf1425 0x189c3c04a458d4e 0x2fb41be47b38f66 0x14844b685510aea))) (q (q (w 0x11e450588f511a2 0x292e27b89d0948f 0x29363b486270ead 0x295639086270e69) (w 0x295e3ea86270f0d 0x11a45238a4b12f9 0x292e0bd866e948f 0x1c84530c1550e09)) (q (w 0x5cc116822f14eb 0x8bc0b3871894f3 0x29e4313873502e6 0x2344575859d0aea) (w 0x27420b3c47d11ea 0x11e450581670c3a 0x59e52385f90bb2 0x25f24c3c227130d)))) (q (q (q (w 0x176444c4a0b990e 0x15740ef86010c0e 0x2ffa44ccc211576 0x189c3bf416782ce) (w 0xaec52a4a478f46 0x29e606b80cf149a 0x2a0e0b384730a35 0x5cc177852118c1)) (q (w 0x24344c88a1312e2 0x25c60b384730bae 0xaec52a815714c1 0x170413880af04b6) (w 0x9c62eb86050842 0x1c45ad817518fd 0x1a6c36284f10a5a 0x293252ac32b0766))) (q (q (w 0x9c411f8c1f12be 0x1a9421683eb0b82 0xcac53c8a550ce2 0x25c43d98a4714ae) (w 0x165c2ca859b12a2 0xa5c4018a8307c2 0x180430288bd0a92 0xc842eb899108e6)) (q (w 0x282a0b3c7d902ce 0x212c21642718a42 0x6ac48f85a48b2f 0x4c1b1467182da) (w 0x234444c46a5803e 0x25f448288f51072 0x175426584cf097a 0x18042ae88388f67)))))) (q (q (q (q (q (w 0x1ece2ea87b308d2 0x2c02401c4f71055 0x176451d88031452 0x1ecc1be855d0c02) (w 0x22ba401c7d902ce 0xc940b387d91322 0x28ec0b982270dea 0x1ecc1be8c451006)) (q (w 0x2bd237ac7d902ce 0x23640b18a0b0606 0x18742bf890509be 0xdf451d88030dea) (w 0x1bd63ec81670f66 0x17f4401c90302e5 0x24145fd897d0bb2 0x8b44b682709097))) (q (q (w 0x261c1928c650716 0x1f643d9837d1096 0x143c23c846908e6 0x11e446281670dea) (w 0x6620b3c1670dea 0x22c0ff4271803a 0x7f21c5c199009e 0x1382287cad514f6)) (q (w 0x1e4c3d1879507de 0x13ae27587aa89c3 0x13ac3db84f10f49 0x1446649851089d7) (w 0x1f7237ac3770721 0x16c0a247939062 0x20c625e89d68f67 0xb2a425c4bf1279)))) (q (q (q (w 0x6ac575489984e6 0x9cc5fe85df0596 0x28842928adc915f 0x16145478bc303a6) (w 0xbcc68741d3831a 0x14040718a50918b 0x247e2f18172920b 0x71c0968a8903f1)) (q (w 0x257e2c08a62927b 0x25c6001800701cd 0x2ae20580ab0d11 0x2a02205c57d1241) (w 0x77c20546898ae6 0x1404695440b92da 0x5143a8810c9243 0x50e0a180a492db))) (q (q (w 0x52c4c3c80d0cb1 0x288657e848e93af 0x24fa51dc6470295 0x1b941524a4788f6) (w 0x189c32c89df0d0a 0x293603f8cba8c4f 0x2e1a528c8531261 0x3fc0524a55800e)) (q (w 0x72a52bc067028a 0x249428d4a6183ae 0x29e6515878294c7 0x173a4cac07d1329) (w 0x213446d488f911e 0x274a426cbc50b92 0x151a278c4f10d32 0x7544e54699831a))))) (q (q (q (q (w 0x95447b89010522 0x274e4f987849397 0xa424f9c3ef0909 0x165c0a54a7b855a) (w 0x18ce31987888b2f 0x18742af8ac50b45 0x2a0e339842a9503 0x27ec30088af0c0d)) (q (w 0x143451a48af8abe 0x22be30e88af0a12 0x181251ac3ef0921 0x12322f0c5e104de) (w 0x7840524a219442 0x18c43eb4a8983b6 0x243254bc789151f 0x32b2540ca810a1a))) (q (q (w 0x27fa457c8af08fa 0x157c2ce859f0a1a 0x23442f0459f8c3a 0x15c43098a8102e6) (w 0x18cc3c4898903c6 0x1316262817293ff 0x131428485e102e5 0xf541ed89ac898b)) (q (w 0x167c26286890a16 0x18cc3c489890c3a 0x13e43d544c593fe 0x18c426287d68b3f) (w 0x41a262c37d0f12 0x243437346319936 0xdf2373c60504de 0x27824c4c4c51466)))) (q (q (q (w 0x18cc1ea863311a2 0x20be529882e935b 0x18cc4f089ad1311 0x19b6123866c9313) (w 0x26263c48989151d 0x31a24d6c2470505 0x26cc24649e19056 0x27fe03a87109367)) (q (w 0x294e67081570f09 0x262454b89e10c65 0x12321bec4c506fa 0xfbc21644c587de) (w 0x262603888a08c67 0x1e6a540c0031565 0x5fc58c4a8f89f6 0xd4429f4a978572))) (q (q (w 0x191430d494d929a 0x2a7e52e851a8c8b 0x19405280330202 0x24ae256892a954b) (w 0x197c5518b5d0a81 0x188c3d14ab38c3a 0x2b0e3d8877e9577 0x1cf2562c6a70859)) (q (w 0x13dc3dc4ac782a2 0x2a7654e89309593 0x2b3613b82690b81 0x1ab44d882ff0e8d) (w 0x13e43d583ef1262 0x2bae03d814a9363 0x2bc60a583950859 0x26c40b94af38922)))))))))) (q (q (q (q (q (q (w 0xfac56649b18fb2 0x14944a644d989b2 0x2bfe2688caa95eb 0x2c065ac8a5d0951) (w 0x2c162aa857d0b45 0xd12596c26f1725 0x209c2404b33803e 0x180444c86068903)) (q (w 0x7f413881fa9133 0x2cde05d825e84e3 0x2cee62a8a471071 0x24441b989070649) (w 0x1a74408437394da 0x30b45218ca29683 0x7d60fa83ae9687 0x168a5a9cbfb14fd))) (q (q (w 0x13d43ab4b5593ca 0x2fbc2f78a9a89eb 0x1acc33a80d71582 0xfbc35786d30d46) (w 0x1abe20789a68bdf 0x7c2359c8d90a29 0x29144084b6d99d6 0x5125b7c32b148b)) (q (w 0xd4c50e4b758712 0x5ca5bcc3ad075e 0x31742304b7b83c2 0xdf25bec51709a6) (w 0x11e428c4b879206 0x5443c54b8989f6 0x2e3e1be8930971b 0x27f64fe8d3510cd)))) (q (q (q (w 0x30ca479c8f30f05 0x161c1e8808516f2 0x13ec1e8851709f6 0x13ec23d8aae9723) (w 0x256439c447b87a2 0x2adc2894aaf8e82 0x11ee1e884fb08f6 0xdb455bc9251865)) (q (w 0x17b40f8447b88f6 0x11ec1b58ab68bdb 0x2ade0ba85ec88f7 0x2e4e3c781510e99) (w 0xd2253bca7711f1 0x2741d485830052 0x19a43aa4349875a 0x118400787530cb2))) (q (q (w 0x1c4432847d09f6 0x11ac492838d0692 0x29dc53682311866 0x13ec1018b9108f6) (w 0x1de21a4c83707a2 0x1e121d6c7bb023e 0x78c30b447b99c2 0x20de49d86588c2f)) (q (w 0x24ee0b685731111 0x1c5a53bc24705c1 0xc6a5c8c6fb0542 0x2fba5ccc2b51a1e) (w 0x116c068842b0ce6 0x294022806e8ce7 0xdfc1c1406f8146 0x11a461780e686ff))))) (q (q (q (q (w 0xe0c58788128707 0xa4c5218b470036 0x2b3a5cdcbe50352 0xbcc5cc4b9f91c2) (w 0xa1c1298b9a9747 0x14425cdc255049a 0x2a5c5cd8a031696 0x9545f281af0ac6)) (q (w 0xcbc03e8287049a 0x204a197c1c70e36 0x32f2288cba300fa 0x2f942b3832106ba) (w 0x2b525cdc24d04aa 0x1c6e126871b1636 0x18146488b4d179d 0x2e6c51781d308d2))) (q (q (w 0x1c6c126825502e6 0x74e14581c7050e 0x14440e989fd065d 0x12020e9c07d010e) (w 0x327a197c4351796 0x1bfc19d4481967e 0x1f040ac872a8677 0x27b45df831a8a23)) (q (w 0x2c6e14389fd8eb6 0xc6a59fc1590f85 0x31d2462c8c5050e 0x1cb25a6ca5d1306) (w 0x2eb63c48ba782ae 0x1e225d9c3ef0f71 0xcac3194bb78416 0x27e530809e8c67)))) (q (q (q (w 0x218c46280dd1759 0x1a4c51c8a32918b 0x1e3453c878094c3 0x23d44578a328f03) (w 0x22be1178bfd1026 0xe42b883d90b49 0x6dc1af80fb119a 0x263c3018419115e)) (q (w 0x93417d81730abe 0xa1c46280030516 0xd7e0e3871a8073 0xf66231847f01cd) (w 0x2d0c24082f90be9 0x157c0b98a430706 0x2314001828b06be 0x95401c8be504a6))) (q (q (w 0x2ef2231c24d050e 0xf8436d471b824e 0x17d428d810d0b2a 0xc44240855f02c2) (w 0x32445e7841f0e36 0x71400184630c0a 0x12045f2855f02e6 0x95412680391686)) (q (w 0xa2c462828706be 0x1c3c5b787088073 0x2dbc4418428838b 0x118e1be88108623) (w 0x2422240c4b30f29 0x5ac26086150862 0x1440e9849f0d7a 0x4b6462812d09fa)))))) (q (q (q (q (w 0x180c1ec89f706dd 0x76c0b981af0c0e 0x95427e812d127a 0x2314001824d04a6) (w 0x104c202412d850e 0xdbc5b18b4e86df 0x11a427c86050c0e 0xa1c12a812d1636)) (q (w 0x94c462800301ce 0x6bc5cd412d8ea6 0x2f940e9888103f2 0xa2c143824d04aa) (w 0x74e46281c70072 0x1d4c0e982fd0be9 0x27d428a41f99746 0x74c46282fb13ee))) (q (q (w 0x11f412a8c2f0ea6 0x4b6143812d03f2 0x177c30381b513b9 0x74e0b08c2f08fa) (w 0x151a0fcc4310d79 0x290c1c1436f887e 0x13065c687488967 0x1c6c26e81f90fd5)) (q (w 0x187c2c4855902d6 0x105c1ae8381065e 0x181430183d90706 0x17d20fcc00313ee) (w 0xbcc2fa432f9732 0x209c51e432f865e 0x2ef45f2855913fa 0xb94126832f05fa)))) (q (q (q (w 0xe409681e505c6 0xe62197c255050e 0x16434e836500f6 0x434049809508c6) (w 0x1fc454784f901ce 0x7e428d85150766 0x4b40f282e305ca 0x2f3c20f83230072)) (q (w 0xc19784b30c0a 0x954129824d118a 0x181201ccb99050e 0x74c0b540e78706) (w 0xcbc01c82f305fa 0x1eca01cc287049a 0x4b62fa8813024e 0x16c0da81af0135))) (q (q (w 0x17d44098127177a 0xedc5ca87c483f3 0x2f34648851485cb 0x17d2073c4fb01ce) (w 0x13ec53041d383a6 0xa1c12980e6865f 0x39e01c88c50006 0x39c409807f03f1)) (q (w 0xa1c126825517ca 0xe61718039118a 0xe417e81d302d5 0xe65d18287049a) (w 0x176001805d0079 0x73c95f02e5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(7,1117014766332076160),(26,954875282531164297),(28,1121499123834839191),(30,53198934853679317580349574),(39,1071953480082833547),(46,53199119393181497205833867),(54,66498447057536491931697290),(55,62871669684270893469147272),(68,932341341542989959),(70,113261375783055),(71,117659959230615),(79,515036255499018370953050669192),(83,73450729886136376067539078),(85,28110587807869520008265734),(115,8892141387679607881870),(116,1085485721589465289),(117,12618090910408166268998),(144,102816619585650),(145,102814874558598),(150,8265132242505567469707),(152,119859250954395),(153,123709286916303),(161,8154397726069675401352),(165,157231907782670),(176,12886179992),(177,1094496220117393614),(178,569520428339978032351050055880),(179,1121528813466951794),(190,30829305680793252013359110),(192,8781442908838773792903),(199,1040455773166362759),(208,76171514204247570341306537),(222,2176963526717933445159),(223,1918668573440794230794),(226,569517100915863111478911614992),(231,106115154436253),(236,8781717634463827353766),(244,130845172359183),(246,11142297321521979711530),(250,589326561757607511421084901543),(251,1040437629278412975),(258,15503966254),(259,557140120736047996190571241612),(260,1080959577744744497),(264,13577312602188029632529),(273,8892402596457726746766),(282,594274090083935937876026572940),(283,10470228112),(284,1080969475564880016),(285,9187577558973267247304),(293,757657087291571744494617780242),(295,828762948898070675),(305,1013431975909359769),(309,116560246309013),(312,71939572589096243238879400),(318,11437499272096421175334),(324,1572961),(326,8486331036855090684078),(337,172634801659954),(338,940931148534689195368192213057),(340,1139534415682822352),(341,1360184405452513294),(359,1116998273120780440),(361,1116994424628682904),(364,93693927983656080322551830),(368,576493191252230170),(370,1080987069696835665),(379,6789108968389319221384),(392,6937183316949163393809462680215574),(398,30830707804499984368852998),(407,139104932864207),(408,30830781564451929039388678),(410,1040450824827379878),(412,1139534415615697111),(413,91282754745906969293742122),(415,7933036814230610911367),(417,4665484109443757495728421985124487),(419,1049465170840576134),(420,1013423727491358865),(423,1013431976647139473),(431,72844680538322124993249419),(439,71939609680768615469858967),(441,8966131051799556874385),(446,1572993),(447,923349533773119624),(453,4827783000353563953551885137477766),(459,1504246261309063238),(460,1504246261309063182),(461,1504246261309030414),(462,1504245711217672206),(468,936862535504150670),(469,589326562237272402432670392518),(470,1080983769819512859),(477,106114684649640),(478,1278104),(479,1085491219281445016),(481,1139544311488717007),(482,132505379938511),(483,116562259992721),(485,12322934001327489499150),(498,1080987069898670224),(499,1067475718978773158),(500,1080987070167130256),(507,7600743172038122463310),(517,1121528813870252205),(525,8486322008206566809616),(526,995414277253963912),(531,1540279456911474758),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(545,123159933321306),(548,9150593984536695742522),(554,123155503587415),(560,138555110064257),(561,3506368),(566,138551351279740),(573,123158188458048),(575,136903761952921),(576,6937153602761000305435512970862614),(578,576511335945879578),(579,8892344075504718651545),(581,1558296054712647754),(582,1558296054712647706),(583,1558296054712582170),(584,1558295504352788506),(589,67103500542408132071235723),(590,136355885244595),(592,8191340771957957787802),(594,68727262158939),(595,12765583798204147130397),(596,1085491220154384537),(600,5111781311528574055189794104475704),(602,117657945710681),(603,1085473625350701102),(604,9187564022332707479729),(608,131954281513072),(609,121510733349021),(610,12765664863547799822362),(618,139099765014685),(619,1558331241366511698),(620,8965932857125894070363),(623,133605831188693),(624,856730677555863171585989828686),(625,4722911480553876881456),(626,15385679000909204119611),(627,508960090381549647),(628,136349642858551),(629,100953792421997814362005518),(630,38689869442725882091987023),(631,918831641232777354),(632,284757342233196325944519417870),(633,117651435364375),(634,911196412064140109638250856502),(643,12987084341976316444752),(647,596759038619039029267589882026),(648,126458870825062),(660,106114617516185),(663,869293695874465945),(664,113260167888974),(667,5030626909174582795743768891482264),(669,1277977),(670,11806492730053185962031),(679,172634801659930),(681,1135039612752363721),(695,100949475365900790123339790),(701,1094475326778867880),(711,5030631860934739919246071394664592),(712,869295345477476524),(715,3210102802479558344718),(716,136349912072312),(719,15101321302),(730,11677589519),(733,1139516820879212719),(737,139101174423697),(742,71938207521027039251513483),(743,8191286724913870004366),(744,136349106503705),(750,15033663640),(752,139104932790453),(758,576487143736918030),(759,104878779481598909382877239),(762,15033958556),(773,576529479565672540),(774,8302034750498101444753),(776,8929264569304701395113),(779,1941725),(781,3473536),(787,4612231016110881308737),(790,74962293209714411527741616),(792,74054676273596627674144918),(793,103367400792108542871592982),(794,213856219643910),(795,589328980125787104886683426950),(796,213308745809960),(797,220457719136328),(798,222652312666118),(799,224851335921670),(800,8855306451275415355536),(801,3449143),(802,3022976),(803,3514655),(804,3547451),(805,123160269160622),(806,589329282504815960585777045638),(810,1121530462063755417),(811,122609976180888),(812,3539072),(813,126456722931809),(814,1013431426891784399),(815,74962256325246109491724454),(816,1121523864993988761),(818,8781690607368437637255),(819,255041945181199821217651351566),(820,3547439),(822,4243016880121228607514),(823,16624574905800796888285198),(824,76171219011321789555351721),(825,299616249334424700353090347033),(826,3547447),(827,1117014765660536929),(828,3416379),(831,13872496542762679066649),(832,1441220604597829680),(834,3547457),(835,576491542320398358),(836,1139543212849496237),(837,7674750842310646415500),(838,76473745663671322218782898),(839,86319984803898),(840,576509136654090295),(841,139103322177743),(842,16980123816),(843,8781474434586323828871),(844,8781690634857772146863),(845,3481935),(846,3514703),(848,71937949280123555516113068),(849,3449175),(850,8560262142083443318919),(851,3514711),(853,1085463728873414795),(854,3416411),(855,68010194907122952981561548),(856,3514715),(857,1013431976647655624),(858,106115288629401),(859,1824024375511933004),(860,8965959888621209206918),(861,3514721),(865,3449191),(866,3481959),(868,9298172445126194438300),(869,4722830383871055749134),(871,9150548933144977547322),(872,3416435),(873,3449203),(875,8892330556458291216526),(878,3449209),(879,1040449725315760270),(880,102266796662930),(881,122609976475804),(883,136905573990571),(884,138553498763388),(885,106115154288785),(886,126455515504777),(887,9298244511517264707756),(888,70372704010266),(889,3440768),(890,584374197506495572480309166218),(891,69520872399639044158505094),(892,1099011912291958931),(895,1080969473349263407),(902,15033663632),(914,117659959230487),(925,116010826260627),(936,14832836817),(938,11142869348493644128270),(941,15033630864),(951,8486466157489234174016),(960,846824134927031085112714854422),(969,16913399937),(975,4888595568657767060404891605606545),(979,72846562281876172924600518),(980,133605830647955),(982,623997044324505296463363227822),(983,1179713),(984,113259898847297),(985,8117274542246028517515),(995,71939277558301698507194507),(1000,138554573062273),(1007,1094498968694833299),(1008,136355549028477),(1009,138554572284025),(1010,1094498968694874259),(1012,8781650092016033931406),(1014,9150621011627119288416),(1015,119311441690777),(1016,623997044361407779714067169424),(1017,1035947773545725979),(1018,4722911466257004249113),(1019,576527280542253112),(1020,100617260703894),(1021,10200997911),(1022,1117024664621293736),(1023,74962256325246109491986630),(1024,8781623074816718921863),(1025,106115221586088),(1026,71939277598836844201033870),(1027,4722875446807444709393),(1028,71334740879533037279838348),(1029,954876934080757899),(1030,3547423),(1031,828762948495417479),(1032,3506304),(1033,15033958544),(1034,1094477525801844870),(1035,71939388301816535211712654),(1036,623996740321928747607938793624),(1037,109962371203209),(1038,837771247731761298),(1039,1139534415480987802),(1040,9187491964736656015496),(1041,132506252411087),(1042,73450471757835527735664806),(1043,123160269013145),(1044,132504104657065),(1045,1085491220154351817),(1046,139101174333608),(1047,1116998272919207993),(1048,626470808192523857961066045641),(1049,9298028310144627409052),(1050,1040449725382910154),(1051,576490992228941846),(1052,139103322218696),(1053,8781690611216795689130),(1054,10470162497),(1055,3481903),(1056,1396217593001721878),(1057,1013429227197423769),(1058,1013431976714690713),(1059,8781519465083025612815),(1060,9335065931624279081170),(1061,73148535495879095664435357),(1062,2596457950851484363688857282224150),(1063,1040432131183337622),(1064,9150593984536427307062),(1065,3416445),(1066,1121531011886751928),(1067,9187573042176412975271),(1068,106115422879897),(1069,106114953126063),(1070,1008911881526960301),(1071,106115422847144),(1072,2176963526167573512214),(1073,842273747645841542),(1074,15503990991),(1075,1121523314097250473),(1076,9298172437973059895374),(1077,138555109933185),(1078,136355549806721),(1079,16644964481),(1080,1085494517078286505),(1081,139101174399144),(1082,16644055165),(1083,71939388256781089298251974),(1084,1558296054712647739),(1085,133605831123122),(1086,1071980420265517254),(1087,1044962120432017583),(1088,1040432130981970062),(1090,13208413754460270542886),(1091,8080597228530393317516),(1092,74962293218737005958398120),(1093,842274297670213779),(1094,72846562295392470304424112),(1095,589326562126542392894805885066),(1096,792727552393306248),(1097,1116998273120780461),(1098,1135009373095297180),(1099,576527279736946744),(1100,75264192533143952200892568),(1101,71937986182618902122774670),(1102,842270998531358858),(1103,17833574512392270791196678),(1104,130853629173902),(1105,7969961800084342595720),(1106,136352327213111),(1107,71939277558301695017074823),(1108,13651153631026661179442),(1109,8781487944834846146698),(1110,1116998270905163831),(1112,601710797078850408706309668998),(1113,9335169527061367455956),(1114,1414193508872806426),(1115,1071953479747092526),(1116,72544035543942849479958575),(1117,1013431976647655631),(1118,1085491220020134095),(1119,102816418168989),(1120,83568722632727),(1121,1076474122610204806),(1123,123158188458080),(1124,121510196502728),(1125,114912791191690),(1127,123709622509772),(1128,136904298930380),(1129,1116998273120706712),(1130,8523368657784717525126),(1131,9298280542513307254996),(1132,123709890977992),(1133,113643749955257344492765209),(1134,9335147007962980720844),(1135,1139544862251253964),(1136,136903694753961),(1137,136903694622889),(1138,106114617417881),(1139,12953493680),(1140,16040878255),(1141,9187564039927510958281),(1142,138555110105300),(1143,16645005533),(1144,8781695141206178603177),(1145,119859653607514),(1146,132506252378321),(1147,1094477526070509718),(1148,1573020),(1149,9150598492536249622680),(1150,76473413518691904609910956),(1151,83022926962826),(1152,1094477526070542490),(1153,12953518253),(1154,972895730905047175),(1155,123709958095049),(1157,977398780709625990),(1158,136905573990569),(1159,1094498968359362743),(1160,1013431976714674321),(1161,563016481593032760),(1162,1504246261309030447),(1163,27506161805062804009533446),(1164,1071983718934585510),(1165,9187491980683735875734),(1166,139104597278893),(1167,1121531011685253288),(1168,1040450275608486038),(1169,27506272503542194532073478),(1170,123709622419609),(1171,136354475212865),(1172,8523206506205483950226),(1173,8965694149300729634845),(1174,62871522110316104501043340),(1175,999917878962176135),(1176,3408000),(1177,100616656593031),(1178,589328980125800619537413562570),(1179,12952477745),(1180,76473745663680668939722921),(1181,76473708761184222754242733),(1183,1013431976446206097),(1184,16980115643),(1185,824256049930616982),(1186,869295345343209638),(1187,1135030266232520905),(1188,9187550532427432263849),(1189,1121529913046130869),(1190,71939646596776410226499790),(1191,76171514204273961841959128),(1192,1139547611231781084),(1193,1080992019110232231),(1194,1121529911972389045),(1195,544757696995541912651406917772),(1196,1558296054712582203),(1197,9298276039463033012434),(1198,1121514516997619865),(1199,1085463729074946190),(1200,7708172398800220013494626989596701),(1201,74962256325246109491986503),(1202,1139544312227045589),(1203,123709958037712),(1204,136902151102633),(1205,1040450275608510671),(1206,517514552801962505459857457288),(1207,101167352135815),(1208,117657945956491),(1209,4722830383870988599310),(1210,16175128798),(1211,71939277603338244805198022),(1212,113262583742542),(1213,132504104640657),(1214,9003105606939157643476),(1215,76171477315273469722001586),(1216,459421589025406982),(1217,1013431975707648145),(1218,1085473625149415592),(1219,2351232),(1220,130853629173775),(1221,8597223194669492920498),(1222,75264635322574957228515506),(1224,9187573055923462873301),(1225,827016490278240978391219650574),(1226,8781492448434943303819),(1227,136902151184556),(1228,576524531696156754),(1229,8781442908838840983698),(1230,132504104632497),(1231,225331384385924658206408327174),(1232,27506272508047443628711954),(1233,1835160),(1234,824242854582960266),(1235,8302025745497937526988),(1236,106114416181405),(1237,106115221397649),(1238,11437499272096353927190),(1239,616566986126441793166385987784),(1240,4908900264506118325158471269326939),(1241,1670886045396910106),(1242,12081045672),(1243,68727597850716),(1244,73148203422957272563351750),(1245,1085494518957662409),(1246,9187550532427432255689),(1247,1139544311555875029),(1248,1040432130579177622),(1249,116009685147786),(1250,106114953126033),(1251,28455182449),(1252,8929066404872709161106),(1253,1094477526070411414),(1254,118207768879242),(1255,73148203431966121018425546),(1256,1085491220154384596),(1257,8265145753304180457519),(1258,132506252443863),(1259,70370489188366),(1260,70372703944730),(1261,1094477526137757862),(1262,65289816507438526236926088),(1263,3383424),(1264,1139543211977195736),(1265,8929061901822569136274),(1266,132505379938449),(1267,136902151110809),(1268,12416549032),(1269,1121523865061171353),(1270,15033958552),(1271,626472924366146514227314466984),(1272,1135044011537080521),(1273,4722884447410435317786),(1275,16443654365),(1276,1121498024323219628),(1277,1121523865061089449),(1279,9664323599),(1280,576523978181894170),(1281,623997044361407791259610415304),(1282,9187519004481060266153),(1283,1121529912375042229),(1284,8966135548799832473746),(1285,616567590146571189319584022696),(1286,4722911480553876947000),(1287,517286693199944774364586859855298941681784),(1288,1044962122311327951),(1289,1121515068766822581),(1290,932325396946477190),(1291,113809252556943),(1292,842273747176325270),(1293,67404514350054094482522262),(1294,121510599155912),(1295,1121529913046376658),(1296,856682315837033564719473180678),(1297,9335169527061703000269),(1298,1121523315305160857),(1299,133605831155925),(1300,106114953052317),(1301,12618090910408166268950),(1302,9298276039463032750258),(1303,1004398935782244491),(1304,8892330562506611876041),(1305,1139547610023706832),(1306,12765664862997775466522),(1307,72846562326917117336223944),(1308,1121520016837714127),(1309,235846989168654),(1311,71937986182618901518598190),(1312,9298280542512569057464),(1314,576509136654090262),(1315,1013431975439179921),(1316,97318457401482),(1317,31131869222130632009891854),(1318,7674777866107433869448),(1319,136902151200953),(1320,3121280),(1321,123158188458009),(1322,1071953480082743435),(1323,4462667441652123926058495919726737),(1324,12550733981),(1325,224854087524358),(1326,123709890822301),(1327,102816485294234),(1329,1013430876397731993),(1330,71939277553795349765021835),(1331,981904030141407378),(1332,69823804979453883109982342),(1333,8781695141208057569449),(1334,123709823770769),(1335,106114684625049),(1336,106114214731921),(1337,12953387165),(1338,105563317993536),(1339,4722884429266077171738),(1341,824258249557745814),(1342,1040428282691272873),(1343,12953542824),(1344,589326562126542396194884272263),(1345,1400667868462891030),(1346,8191327264457341853834),(1347,9150670557827942441133),(1348,114360820310152),(1349,98416425255046),(1350,71937949280120804455039111),(1351,15101321294),(1352,71939609680754869359984774),(1353,8781690629910171271334),(1354,1040455773166624934),(1355,9187482952041386860713),(1356,8855274904080005603375),(1357,111829918476942290041921591),(1358,576524531696025650),(1359,1013428677374443677),(1360,1049465720260690092),(1361,69823805015486530030190735),(1362,557135888647129120346935074961),(1363,16175055055),(1364,8486511180284925698087),(1365,8302034753797106557085),(1366,1013431976446255261),(1367,104580127014836859749089308),(1368,309521584144435491192600977448),(1369,5030631862748276263157399928823974),(1370,9187491980684071477455),(1371,752171509736661006),(1372,1859699),(1373,1135020364452995150),(1374,113259361722383),(1375,111225898279992691517685777),(1376,1540279456911474743),(1377,113262583808078),(1378,1932092074401251350),(1379,113260167282753),(1380,15101321306),(1381,927847080649941007),(1382,16309174453),(1383,106115422912680),(1384,824256600088977543),(1385,9298276039463032791218),(1386,1085464278964977830),(1387,534850549461060152197859377286),(1388,102816283992218),(1389,1116998273120755879),(1390,71939609680763667063554182),(1391,8486466149785069477952),(1392,1071958427885191337),(1393,995415378779332754),(1394,1089998668676251814),(1395,136901614207129),(1396,833262149740863630),(1397,1288072927291588630),(1398,8265123232005697019962),(1399,1121502422503882920),(1400,846837428277405361447641497622),(1401,7018560560291902968519433935601686),(1402,73148793781826272322265294),(1403,98967926169768),(1404,7600878270131204579382),(1405,53199082445646305766228104),(1406,27506272503543844001349638),(1407,8301958157414907936913),(1408,1085491220153868441),(1409,136902151110825),(1410,1085494517749383337),(1411,1013432525933666450),(1412,67103352950441142543122578),(1413,8781690634856295686279),(1414,71937986160098154804035729),(1415,788210208870621318),(1416,6494042137350181625991),(1417,123709286916241),(1418,1071953480082710663),(1419,1004399485672153223),(1420,8228076619823022727334),(1422,623997044361407791257462661287),(1423,828762948696744074),(1424,589329281028905280860004360358),(1425,1071958978312134825),(1426,136905372786861),(1427,74962293209714411527602344),(1428,9187564047073665196177),(1429,5111783787408283668599256194359496),(1430,16712007861),(1431,1117024664621359272),(1432,131957033476281),(1433,963883583378350223),(1434,981896331680506002),(1435,1089987120515678387),(1436,1013423729169260689),(1437,1139534415682281617),(1438,9150548930945954291766),(1439,1835033),(1440,2744448),(1441,76171514204273961841655988),(1442,106115154387089),(1443,106115154436265),(1444,134704335896755),(1445,1080981022584717456),(1446,9187491980682728808593),(1448,8929061902373466046630),(1449,136905372475579),(1450,8892402627796895400081),(1451,7969961814928823361671),(1452,1085491220154228889),(1453,1085491219280551951),(1454,1071984816164249742),(1455,9187564047072390119593),(1456,1022416083205062823),(1457,15503966383),(1458,123709756252314),(1459,8302034753247417917647),(1460,1013431976379154636),(1461,7969822201690302128264),(1462,11142914363599129722894),(1463,4722830402015615115286),(1464,225331384349031170059056332806),(1465,16443080872),(1466,8117508757464802345108),(1467,13208337187767973437478),(1468,71939277616853991556767886),(1469,12080971917),(1470,8855450587356493750401),(1471,101167351849095),(1472,8781487945385206186150),(1473,136901614297260),(1474,75264635363083714307678375),(1475,12349448321),(1476,1121520016233717961),(1477,72543851211627149206864016),(1479,3408064),(1480,9150269686871960772624),(1481,136352328024184),(1483,136354877808745),(1484,1135044008248565943),(1486,72846562218811482409656486),(1487,1121515067424596148),(1488,128103306305670),(1489,136902151200951),(1490,76171477315281164759933111),(1491,1245249),(1492,76171477315259724081848489),(1493,1013431426757615773),(1494,1573016),(1495,15101190319),(1496,842273747646120104),(1497,119854485659731),(1498,113648177709826065356980280),(1499,105560699969583),(1500,6789226074074460078218),(1504,1094477526137757831),(1506,103367622207080622914215958),(1507,8560311685525890449543),(1508,136903225057464),(1512,8781492450084345192587),(1516,8523238036351483216022),(1519,15973703895),(1520,15973671119),(1522,9298280542513306992820),(1523,9298280542513239957673),(1524,8302034751046783672473),(1527,11437499272096421175318),(1528,8523413698176957669511),(1529,824254950418882710),(1530,119857236893723),(1531,10469466139),(1532,1139547611231748280),(1533,136905372475561),(1534,139104932995265),(1536,1396215943801389078),(1537,9150620988537844391975),(1538,1085495069049110694),(1539,1094495120404390089),(1541,1396163716999208998),(1542,1819518574713471015),(1543,1121502422369714342),(1544,968358042658816138),(1545,1121523315305357481),(1546,114910240563337),(1547,1121520017106133149),(1548,8855301948225745174700),(1549,1013431426757140633),(1550,126454038577217),(1553,98967926202513),(1554,1040432681274515591),(1555,8781582520977380950155),(1556,8929264565456276480169),(1557,213858971246598),(1559,1121530462734844057),(1560,8892402629996791070865),(1561,123709555335313),(1562,8302034751047857315985),(1563,1013431976445845649),(1564,1013431972486389905),(1565,15973703887),(1566,8966135553199758000274),(1567,9187573055923462873297),(1568,16175055023),(1569,792729753094307879),(1570,1121529912375124149),(1571,1013431976446296209),(1573,534854781291855221996496420998),(1574,1085491220020134033),(1575,9335174016363987919017),(1576,1013430876934668433),(1577,1121528813467713756),(1578,1013431976714248337),(1579,72846488431829688402452620),(1580,1121520017106231513),(1582,1121520017173250205),(1583,1360184397399375886),(1584,9003105606937009897652),(1585,1085491220154384529),(1587,8892402627797768069296),(1589,1121530462734917785),(1591,12282405030),(1592,1013431976647590045),(1593,8302034753246813847705),(1595,1139534415615631505),(1596,534853270097682722958366417041),(1597,9298276030114096889970),(1598,1071984270166507591),(1599,1071953479478657070),(1600,12214525975),(1602,74055672641000129959452838),(1604,1049431081818857606),(1611,8781474434036165386382),(1613,134702188167317),(1616,8892402629997260775591),(1617,1121528813870317752),(1619,119857237680263),(1620,119859250946183),(1622,1121528812863299737),(1623,534850550051423518200243028102),(1625,534850550051491072194787803270),(1628,601707171445247327774319198361),(1631,1040455773703315625),(1633,1121529912375025817),(1634,131945757810735),(1635,9187437916593593720982),(1636,1135039613222322352),(1637,623988277804297955955510034580),(1639,1835200),(1640,75264598465117808737321139),(1641,1085498367650832557),(1642,102265051160634),(1643,1278049),(1645,106111530041441),(1648,12886147169),(1649,1179745),(1650,8523413698178098471065),(1651,10470162529),(1652,7969745625102869921927),(1654,16309305525),(1655,8228216246805170692244),(1656,72542670448853150797578384),(1657,12953428065),(1658,102264245854266),(1659,138554572284001),(1660,927843781712404495),(1661,106115422691473),(1662,10470228065),(1664,8855473044873370263623),(1667,132504104542361),(1668,10201260055),(1670,106115221495953),(1672,138548935098393),(1676,1089973376754573478),(1679,8965959893569615552647),(1680,9298276039463301185714),(1681,1135026965348057115),(1683,981886983012048912),(1686,8486371569801224315014),(1688,9298244511517197738153),(1689,1245281),(1690,119310837670039),(1692,981886983817609243),(1697,9150512881256066572303),(1700,15033966775),(1701,7707632599821088315953015314612276),(1703,1245328),(1704,119856969154650),(1705,133051377188978),(1708,138548935262332),(1709,133051377123442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573844,get4 s2573844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae1498b43032d 0x74e15c855f17c9 0xad415d88bf02c1 0xe400181d302d6) (w 0x5820b5c255049a 0x17d41ea88d11966 0x2f940f1855d0b42 0x22fc14282ef042e)) (q (w 0x71c355835f1436 0x93412a81d302d6 0x5ae001861d0072 0xe412689f90525) (w 0xa145ec8b1c838f 0x71e01c8255038e 0x584617847d0c61 0xa145cc80390bea))) (q (q (w 0x74e0b581c705f2 0xad40fcc2f902c1 0x71c0e982930576 0x58a0b5c03902d6) (w 0x71e30e8bdf17c2 0x137c2de849312f9 0x5fc1588b1883a7 0x339a126c1730432)) (q (w 0x33f4159831b043e 0xe0e1288a7a86bf 0xc6a1dbc30306bd 0xedc3e143d9856a) (w 0x1f0c17f835e876f 0xd7c1db824c86bf 0x68c49c8b50849b 0xede4bd875a86bf)))) (q (q (q (w 0x124e1be8bb70b25 0xe6a205cc3f0815 0x11f430344b38772 0x87c18d44dd8576) (w 0x14c44086368abb 0x93430f45958b0e 0x9363cd8587175e 0xecc2efc6450b25)) (q (w 0xad42c18d2c8c63 0x200a31bc021001e 0x18dc30f4645968a 0x34640ed857a8c6f) (w 0x303c15a8b450636 0x128c55a457b801e 0x35243ee8a510c1e 0x6bc3018bf90b8e))) (q (q (w 0xc6c32088e11a32 0x3c15a86370af6 0xc6c0d189b48af7 0xad4148829304d2) (w 0x19022bdc57b001e 0x21da31bc31b0346 0x26d2355c3d112ce 0xad418d8b4504d2)) (q (w 0x9342bd879a8d7b 0x15ee1808644849b 0xad43ce86230f46 0x160c29c86aa8db7) (w 0x19141468479165a 0xad42ae831b1866 0xad42bd428d981e 0x93436d828d0fa2))))) (q (q (q (q (w 0x15ee2e18460851b 0x9342bd86bd0519 0xa340bf8636851b 0x6bc18d428d8562) (w 0x5bc1468b5117f2 0x2aec3ce428d8562 0x19140998b7c8c8b 0x1f44470883308e6)) (q (w 0xac40b7824d051a 0x1f7434a824d10de 0x93612687d70c46 0x932146c8750fb9) (w 0xa34007424d954e 0x145c51888388d57 0x1a4e1e786930552 0x1e82126c24d0f35))) (q (q (w 0x1b6e00786bd8c42 0x20a418d84b91309 0x2141d744b9856a 0x9345478d488e13) (w 0x3c1798460849b 0x1c6e6a48a8f049a 0x1c6a01cc0390525 0x93238dc24d1746)) (q (w 0x2a9c36d47d19746 0x1e8a36dc71b0fa2 0xbcc38d86db154e 0x217c12646db849a) (w 0x936177824c8fa3 0x343439181550e0d 0x1f44158822d14de 0x1b6c6a484fb049a)))) (q (q (q (w 0x8c47b424d8e36 0x7468f4025804a 0x1c6e41e87888db7 0x28a3e8cac70efd) (w 0xe414747eb878e 0x200e27b8b628073 0x7c23d3c57f0f4d 0x56c3c4483d998a)) (q (w 0x54c3e148778e22 0x220e6a4837c9103 0x2e22457c5d50b79 0x3bc52948c58792) (w 0x74e0e381d281df 0x23722bdc57b06f9 0x15f469848cd8646 0x93e156824e91bb))) (q (q (w 0x1992484c58714c9 0x265c1be46658b0a 0x24f62bf8c669273 0x29aa154c4f70551) (w 0x5b402e497b8b0a 0x1a4e27d869280bb 0x19c2287c5810a1d 0x188442646718366)) (q (w 0x223e2c3888e909b 0x19ca4c2c4f916d1 0x1342ca46738542 0x183627c860c8b2b) (w 0x1e7a271c62909c5 0x16045ce479f8642 0x22e61be88b8931f 0x27ea258c7e30961)))))) (q (q (q (q (q (w 0xae414985431a6a 0x15640c385410b06 0x27d649c84608fc7 0x2d7a4fcca7f06f9) (w 0x18a450649fd82da 0x16560018594941b 0x2ed24f7c2af13dd 0xf7c3cf4a1b90de)) (q (w 0x1e7e2be87ac87bf 0xdca0b2c4f902c9 0x17ac258437389ee 0x17ae47785c08963) (w 0x2fe2241c31f0905 0x12f43ee47ad91e2 0x352427b800f0c42 0x13dc35548f18fb6))) (q (q (w 0x18a43894a319a92 0xf543574a3d8e2e 0x1abe15484f713a2 0x186431b849d051d) (w 0xe1c42482b1168e 0x15ec1f18b4b02e6 0x145418089070d5e 0x9341c982a9060a)) (q (w 0x352427b8a31001e 0x18843df449d91e2 0x188438b46198f7a 0x239c5bd48498e32) (w 0x2d141f082310142 0x21222bdcd490af6 0x93425b8077105a 0x23c641480710af6)))) (q (q (q (w 0x1dc0ea895f0ea5 0x93447883051092 0x1d4a478c0710af6 0x118403b83010b76) (w 0x9342bd88f1147a 0x13644d8457b80e2 0xc0403a870b0e32 0x2d1c24e817305fe)) (q (w 0x9341c98abd0ea6 0x22846a4857b001e 0x9341c98abd0ea6 0x15ec007861d00e2) (w 0x87c45083ba89b3 0x15ec007861d00e2 0x9342da84d9168a 0x7840f18c5689b3))) (q (q (w 0x18b430e86c88af7 0x78c18283030b42 0xc1435545b5844e 0x1f6c25a88968b77) (w 0x13e46698549051a 0xa5c15985bb0c3a 0xc0c18282ef1066 0x2ada2ddcd4902e2)) (q (w 0xc3c18d8c6f0406 0x16ec25b84d9112a 0x20b4146882914fe 0x20a453985bb1052) (w 0x44c454874c896f 0x53c3a0411387de 0x1eac089870b0b77 0x191c6ac8d5b0296))))) (q (q (q (q (w 0x32c49888110da2 0x13e41478293047e 0xbc44ed8461001e 0x2d145a3863705e6) (w 0xbb417781730562 0x12dc26c849d1a92 0x204408f8a3a8227 0x33c6a881550e06)) (q (w 0x1eda158c72d0fc2 0x47c1d6862d8ade 0x1f8430d86f10d36 0x107448c851a875b) (w 0x18742a28d35068a 0x15bc3ba441d89f2 0x186c34d83ad0ef2 0x349c0a543ad8fc2))) (q (q (w 0x10744088647075a 0x2514149823f0196 0x18dc0d781ad1266 0xac4159831b0c82) (w 0x13e426c83930f56 0x44c25b87e11a92 0xac612681e5093a 0x1eea1c9c11303ed)) (q (w 0xeb63d2870b0c5a 0xeb4495814f0e05 0x1d1220ec61b0d36 0x18b63a486fd0ade) (w 0x186c20e869b0e7e 0x13e426c824d0726 0x127408984b70fc2 0x35241588753039e)))) (q (q (q (w 0x1c0c4b087148727 0xeb43d5862d029e 0x19e435688530d36 0xe4c0fb89310c36) (w 0x9341588753039e 0x13e408984d9093a 0x7de25b87e11a92 0x19e450784b50961)) (q (w 0x1f8449888530d5a 0x6341428d210c12 0xa5c15981d503f6 0x15740e788e7061e) (w 0x352427c861d043e 0x12740898609096e 0x1bac0fb41cf83ee 0x239c1558c6e83ef))) (q (q (w 0x24ac3a342ab89b2 0x12dc3f087b90eee 0xac60fb8113093a 0xacc3ec84b51225) (w 0x283c1558833052e 0x19e43568853107e 0x7dc15889310c36 0x18243f081cf0ea6)) (q (w 0x13e408984b7093a 0x170c38841cf9a92 0x73c3ee8747029e 0x1d34314874883ef) (w 0xc0c2c88cf08557 0x1cd40a582b30196 0x348c40881550c8e 0x127418384610e32))))))) (q (q (q (q (q (q (w 0x73c08984b709b2 0x28a2089c1f705fe 0x7dc17f8113168a 0x44c437800e8227) (w 0xad41af400f896e 0x1f72089c16f001e 0x2fe430841cf8c46 0x7de00782b50ab2)) (q (w 0xc040b981138226 0xad40e78ba30636 0x3c15a8b87001e 0x188c3a441cf8fae) (w 0x1ec12642b18e9e 0x9dc6378b850ea6 0xad418d81db02e6 0x2e143a985ed001e))) (q (q (w 0x5cc637817504ee 0xad418d820303b6 0x1f32159c1cf001e 0x1eac126844b16de) (w 0x6bc30185b70fc6 0xa4c06581a1181e 0x11a415a831b0346 0x73c00782b311c2)) (q (w 0x73e1ec800e8343 0x3c08989ef10e5 0x44e0d081cf05e6 0xbcc18281f702e5) (w 0x35240d081130602 0x6865a084ea8227 0x3e08984b9001d 0x22a02ec04d00b9)))) (q (q (q (w 0x13ac4bc411393ca 0x7de2c38c26839f 0x333a126c00f0dc5 0x33434342b399e6) (w 0x1d7c39487c90542 0x1dcc08f86f0856b 0x1dea1afc86b0f6a 0xc6a1c9c71f054e)) (q (w 0x17721ecc1731646 0x13e43e1441d8606 0x1ee425287dc893b 0x13f41fa85bd0b8e) (w 0x33f2252c49d137e 0x22c2258cce105e2 0x12d60c1897b035e 0x1d8c25bc2a10fed))) (q (q (w 0x117e39687db08be 0x12e62de85f90889 0x22fc64d899515ad 0x209c29f8815087e) (w 0x11c430e89bd09f2 0x32ba26cca0502e6 0x187445f89951936 0x17ec0048173104e)) (q (w 0x26f412c85bd09b2 0x12c450284710c3a 0x9ac56b44d989f2 0x10ec40a88bf132a) (w 0x26f4238817309b2 0x209c252861d140a 0x256a26cc4f90962 0x9ac56d8cef05f6))))) (q (q (q (q (w 0x129445f8a2f05de 0x20540b984f9104e 0x209c25a84d90962 0x1f0c27c861d0962) (w 0xc0c077426b89f2 0x34cc394814d0e86 0xd042a3818902e6 0x9ac0c788270c3a)) (q (w 0xbbc66740ef89f2 0x151c0d4817309f2 0x3bc2e284390a7e 0xf941c840ef8c3a) (w 0x11c4cd821503be 0x2cd409a8a910386 0x21740fe40479952 0x1db20c4c0510b9a))) (q (q (w 0xe420efc795023e 0x16403e83e503c6 0xc0318a910312 0x151c29f81a902e6) (w 0x1a40a28cfc80c7 0x18c00440698eb6 0xa44023818f1252 0xc9421d85bf0bf6)) (q (w 0x5cc2a884a5137a 0x10e42a3853f0352 0x71c07785c507fa 0x187428084fd09f2) (w 0x209c063806880c7 0x17ec148804700c6 0x26f4192843b0b7e 0x6a40b98551094a)))) (q (q (q (w 0xff421c85470a7e 0x13e40e380ef0b8a 0x1f0c30e850109fa 0xc142fa404789f2) (w 0x1a60b980638616 0x18742a3853f0352 0x11c51684f90872 0x17466540478b8a)) (q (w 0x9340ed805d8eb6 0x64400484a5018e 0x634413818702e6 0xff412d800f0a8e) (w 0x71c07780470872 0x5cc48e861d09f2 0x2d2412d8547030e 0x71c30e83fd0872))) (q (q (w 0x9320c4c04701de 0x10fc149418f8616 0x18742a085470bf6 0x10cc29c860684d7) (w 0x10fe25c853e85f7 0x9ac145828505f6 0xa4a135c5bd0c3a 0x5cc65f818706de)) (q (w 0x187413585e9031e 0x6242de8047094a 0x21b422f82b484d7 0x15540da8109056b) (w 0x17542e3823f02e6 0xb32031c0630a82 0x18c0d98173060a 0x18742a085470866)))))) (q (q (q (q (q (w 0x282405980af09f2 0x175402380ef04d6 0x2282031c1890b7a 0x5cc0c986890226) (w 0x44c2aa8ca08227 0x44e4dd83250ae2 0x1a40c188270569 0x18742ea80630226)) (q (w 0x8fc25284f90a02 0x1c00285bd0b8e 0x3bc0c4826b1412 0x187421f4063808e) (w 0xb2c181865680d3 0x27ac66585f48227 0xbec0e384f90226 0x7ea089c4330a72))) (q (q (w 0xad610a819383aa 0x140430e88ab0116 0x195c0358144859b 0x71c27c82cd104e) (w 0x5cc19280690226 0x18c4ad8a05137a 0x1c3d480af0166 0x6241358a09000a)) (q (w 0x129430e80ef008e 0x18e5818ce0808f 0x18e0318b03118d 0x1a61fe82590b89) (w 0x256a035c1a31285 0xa4c070843b00c6 0xd7a077c4a509f2 0x2e94516823f19c2)))) (q (q (q (w 0x44e00782b70572 0x29a0c4c00f0619 0x5fc0c4890f0876 0x29e0b68047030a) (w 0x3ba0bfc825121d 0x256c1438607035e 0x129421a843b0b8a 0x44c14940ef814e)) (q (w 0x13e427e80a701de 0x3be02e8008814f 0x3bc089cca91995 0x13e400784fd038e) (w 0x17d43f284a5018e 0x13e44ad81730576 0x5fc053800f094a 0x1b412640ef8526))) (q (q (w 0x7fc00481350102 0x71c27e861d009e 0x62603280a4830b 0x1404013808d049a) (w 0x934007805c84b3 0x5cc0c282590012 0xd8418f8359018e 0x71c300823b0576)) (q (w 0x1f9427c8047094a 0x10e42178293014e 0xa540bf80ef1692 0xf941b18808830b) (w 0x2040e681d70026 0x7ec0ec83770012 0x1594413804f03fe 0x10bc21c818505aa))))) (q (q (q (q (w 0x13f4280861d01de 0x11c25281c709f2 0x5fc05387e5001e 0x76441340ef8526) (w 0x61630e82d51112 0x204a0ebc4f91025 0x3bc0b981851652 0x13e402384a50c3a)) (q (w 0xa4c0bf80a7001e 0x616026813481df 0x3be05389b501dd 0x13e40ed805d1515) (w 0x31c0bf800f038e 0x171405381730fca 0x38c07084a50876 0x3c27c85f501de))) (q (q (w 0xa2c21d85c480bb 0x1954144835e81c7 0x13f42df823f050a 0x3be02e84f9001e) (w 0x19842dc83470889 0x17a415d895d08e2 0x1404413818b01de 0x38c02384a509f2)) (q (w 0x61445040ef80ba 0x65a0bfc00f1996 0x18740b9817f0226 0x3c02381c709fa) (w 0x31c126805d014e 0x3be3f284a501de 0x4bc6538bd1032d 0x9544e58173117e)))) (q (q (q (w 0x29c02e80e301de 0x11c27e861d0fca 0x66400e88a080bb 0x11c02e81950c3a) (w 0x1ea40c240a782da 0x209c109819281c7 0x13e437186570c3a 0x44e18180ef814e)) (q (w 0x4be00280070115 0x64e665817f818e 0x13e4409861d0569 0x1f7a053c113014e) (w 0x204a0cac0c7015e 0x2720cbc4f90226 0x22645d0856706b2 0x1ea40718a09085e))) (q (q (w 0x5b427e80471952 0x13e405388270226 0x129463085e91652 0x65c032805d0c3a) (w 0x209c0ca8ccb01de 0x13e40778113014e 0x1772053c4a5038e 0x3be05384f905f2)) (q (w 0x9c4109821503ad 0x29c07788270382 0x11c27c861d02da 0x57438340a780ba) (w 0x44e67187c281df 0x1874586419589f2 0x6540b984f9104e 0x1f0c6998069014e)))))))) (q (q (q (q (q (q (q (w 0x1984031406989f2 0x5cc0d481a3034a 0x2d5c587419589f2 0xb2423881ff1146) (w 0x204c2fa88270062 0x13e430e8b0300c6 0x1d6c6868ce0832f 0x65c0d781ab0cc2)) (q (w 0x1f0c0b9819509f2 0x1a463085e909f2 0x176252805d014e 0x7f42878b55025d) (w 0xc1c6674069843a 0x1a2053c4a70e8e 0xfac5048007039a 0x19fc3968827014e))) (q (q (w 0x24c437986ad0dba 0x1d8c3bb87db0c56 0x140427c87b90c3a 0x13e40b987c309fa) (w 0x17463085d5094a 0x76c49d4069808e 0x187463085d500d2 0x2222034c05d008e)) (q (w 0x5b42b981db12a2 0x17402381c70c3a 0x209c4f2875a814f 0x1d6a0cac61d0b42) (w 0x5cc217843907be 0x209c30985bd064a 0x29c35081950ae2 0x17427c84a50c3a)))) (q (q (q (w 0x1d6a0cbc069032b 0x13e4035822f01c2 0x1a4053819702e6 0x5cc035819480d3) (w 0x16f4630843b014e 0x1ca2034c0690b8e 0x33844938317054e 0x5a4397406b8416)) (q (w 0x1964342806b0f8a 0x1ae007888313a6 0x1d4c350821b0eb5 0x1ae0b6861d00d6) (w 0x13e441380e117e5 0x13e4034806a814f 0x10bc627406b814e 0x1ae02e806b115e))) (q (q (w 0x174035818f02e5 0x5a627c8cce80d7 0x21b437986dd1435 0x209c182852e831f) (w 0x65e101831a832b 0x164c2a581530e89 0x1b1c1da8307032e 0x1f0c14b886d13be)) (q (w 0x171c2ea818f0fae 0xc1c2cc418f89f2 0x11c0b4818f032a 0x1a40358c610baa) (w 0x1cf2023c4f900ba 0x11c3cb830702a6 0x17427c850102d2 0x1a608f89d8808f))))) (q (q (q (q (w 0x17417982fd0dc5 0x10642f44047808e 0x10bc232897e80bb 0x13e415987c280d7) (w 0x78c4a8416982e6 0x86c30e8180831f 0x36e06d82f68303 0x18742d081af0b39)) (q (w 0x13e405389ec832b 0x10cc30340a782d2 0x220cbc55910ce 0x1994018804f01b6) (w 0x204c2fa89ed0436 0x5a40c184f90c3a 0x17d206dc0470a42 0x2f1c21980091146))) (q (q (w 0x6c4167804f0a8a 0x187406d81ab0366 0x5a40c180a709f2 0x27b2053c0470a42) (w 0x29c0cb84f90592 0x192c023852102d2 0xfd406440a789f2 0xd040168109088a)) (q (w 0xb8c045812f00d6 0x65c02781ff139a 0xc3c2908b6114fa 0x29c40b685010c3a) (w 0x864161804711ca 0x5a405384f9104e 0x14845b08b20805b 0xbcc035c16d0c3a)))) (q (q (q (w 0x13e44138219005a 0x268c0538169008e 0x139438f402d89f2 0x9a434685e0808f) (w 0x1a543f340a7805a 0x29c1db8cf68193 0xb40b784f90192 0x11c424e862b0c4a)) (q (w 0x189431580c9188a 0x29e24e802d02de 0x1c64064c21f11cd 0x56439a882702ba) (w 0x127401684f90602 0x24c4176804681b7 0x29c06d81590e4e 0x11e01684fd093a))) (q (q (w 0x209c17f80c90e19 0x11e01684f9008e 0x187400b801303fd 0x29e02386e2802f) (w 0x33ba064cacd0059 0x27b406180c904de 0xb427c8047014e 0x11e17f870c805b)) (q (w 0x29e156824f1771 0x1d82064cd010f39 0xdc4ee40db81ae 0x42623f89ea806f) (w 0x5a620b8751146d 0x1de20cbc8d10c0d 0x14a440941c7876a 0x2b0457c80da83af)))))) (q (q (q (q (q (w 0x3a206dc429084e 0x15fc19983c50f8e 0x75e0eb875a81d3 0x76662e83dd1699) (w 0x260c03384fb0de9 0x291c50e422f87ae 0x13ec59c8c3318aa 0x26144678c34849b)) (q (w 0x5a44a7424f9306 0x30ba12cc5510afa 0x208c0b2426b8576 0x2af4333428588d2) (w 0x14a44164287841a 0x20b438d42b3860a 0x249401b8838856b 0x132c269816f0586))) (q (q (w 0xc1415a4037899e 0x134c11b871b006e 0x1dc1068666856b 0xb3e03a8714859b) (w 0x1e240a884d30e8d 0xbde5fa8d3885c7 0xb8c180803702e5 0xbf60a7874685f7)) (q (w 0xc1417d43338e22 0x53439342e385c6 0x8ac01a806e85f7 0xc040b9823700df) (w 0x133c17183050a16 0xb8c0b084d30996 0x2edc3eb42e389a6 0x1c403d88b68683)))) (q (q (q (w 0x2c4c53143478c3a 0xdbe1f08a6286bf 0x1ba1bbc22b0665 0x8dc589851b0906) (w 0x5cc1bbc37714de 0x13e42ea85db060a 0xede17188f90602 0xdda1e2c22d1609)) (q (w 0xedc48e8173119a 0xb8c47c830109f2 0xf1453783be86ef 0x31842908377045a) (w 0xedc48e8173001e 0xdde17188f90602 0x31ac581822b046d 0xedc48e817306ee))) (q (q (w 0xc0617188f90602 0x193c1bbc6791169 0x1d745e28766876f 0x1944351800f076e) (w 0x12441ca814a876f 0xfbc1db85ef0ce6 0x1d043a5874d0e6e 0x1eac396800f029a)) (q (w 0x1c9427b830105ee 0x29bc54784f9001e 0x1ce21cac8f917fa 0xe541dbc71f029a) (w 0xeda1cac8f914de 0x1fd21dbc8f914de 0xaac3a68737048e 0x3c3d58b03029a))))) (q (q (q (q (w 0x29bc6a942ab89f2 0x1ccc3148a00877f 0x2c0c155872f0e3a 0x29bc1ca83b7077e) (w 0x13dc17b88f9001e 0x149467242ab8602 0x52c329883f0eaa 0x1d4c03d8203046e)) (q (w 0xaac1158a8f0432 0x23e400782f70602 0x13e43d58c8109ee 0x23e2155c8f9001e) (w 0x8da155c2ab0d2a 0xc0617b814b108e 0x191c3b1800f08c5 0xede08f87b8872b))) (q (q (w 0x1d7400781570f05 0x1e221dfc4f7023e 0x325c3a943c5860a 0x1c43ab8acb0e0a) (w 0x5541e284d5060e 0xe541df81570296 0xe5615584fb0c3a 0x1d4c64b830b09a9)) (q (w 0x56c038807b0df6 0x1c84393811f0296 0x3c1be8987001e 0x18741ca87230e3a) (w 0x342427b82ab09f6 0x1f6a1cac4f90f56 0x1bcc36e872d11b6 0x63c2e383bf915a)))) (q (q (q (w 0x1eac1ca82e3123a 0xaac183837d09f2 0xefe1be83be831f 0x1b5446f83790c75) (w 0x10342a285d30aaa 0x10b42148327069a 0x31842e0852107d6 0x9040ba83bf0b8e)) (q (w 0x22b43438281047e 0x169c13d861d0c12 0x204435386590cea 0x1eb2120c8c106fa) (w 0x14842158559064e 0x17544868c610896 0x187440886a70482 0x5cc1be88c104f6))) (q (q (w 0xb8c1848307031e 0x13e43d583950556 0x1cc40ab878c831f 0x9061be8687048e) (w 0x9021dfc1570f11 0x1eac460818f115a 0xaac183839509f2 0x230414b8240878b)) (q (w 0xa7439843df8f56 0x103654d878907fb 0x105e393829d0f05 0x2e3c12086d1081a) (w 0x13e43d584f71182 0xaac183818f072a 0x28ac1fe440d8b8e 0x90435384170f02))))))) (q (q (q (q (q (q (w 0xf7c302844b1022 0xf14183837d081a 0x13dc1ca88c1031e 0x1ddc15584f90f56) (w 0x90618382aa831f 0x68c1cacb330a89 0x2740528521035e 0xc8c1c3838f12fa)) (q (w 0xdbc2bc43c5863e 0x13ec30e8613078a 0xc2c17184f709f2 0xf160c780310556) (w 0x8bc04e80510721 0x25941af8b1300ce 0xaac17184f7078a 0x1c4a117c18f0062))) (q (q (w 0x24921afc78b02b6 0xb8c28d81950ae2 0x8bc43b4195831e 0xaac185824102e6) (w 0x1d5c0ad8700845f 0xddc167814a878b 0x1c2a167c0d7023e 0x6821bbc78302b6)) (q (w 0x346461481a3068e 0x27641e281b9056e 0x191c1bb811f059e 0xb3e3d5837d1022) (w 0xb3c3b5815b0e05 0x2e3c0c784fb12f2 0x13e4117824109ee 0xb8c511818f06de)))) (q (q (q (w 0xecc0ca42cf845e 0xaac1858173059e 0x35c3fc8762832b 0x2bc0a242cf8196) (w 0x2912130c261016e 0x2044353831112c6 0x146c2258261059e 0x237c18f8387071e)) (q (w 0xb8c30e85e51166 0x654547837d0556 0x13e43d5824109ee 0x682130c22f0a4a) (w 0x2c8c65f875300f6 0xecc1f18031021a 0xc8c23a80c50a36 0x187429282610642))) (q (q (w 0x63c17184f909f6 0x8bc120837d0556 0x5cc0ca8a8f09ee 0xaaa0cac2ab0616) (w 0x2d743a9422f8612 0x13ac038807b04c3 0xecc1648a250c0e 0x1a740b9847d0a36)) (q (w 0x13dc30e8a8f1022 0x8bc0ca824106fa 0xaac185818f05c6 0x844387418f89f2) (w 0x326195876f0192 0x25020cac07104c1 0xd120c7c18f05e6 0x6cc2a24025804a))))) (q (q (q (q (w 0x1c420c3c18713b6 0x55c393422f8772 0x77404e82388483 0xebc02888d48473) (w 0x3092028c801106a 0x1a741ce42618576 0xb3e5d882948557 0x25da171c1b51911)) (q (w 0x13ec2c18513097e 0x3740c88027011a 0xd841aa89e91126 0x15942b587fd063e) (w 0x18c428d40278366 0x1dfa188c37d0617 0x9c1888c17100e 0x1e2c38281e506fa))) (q (q (w 0xa1a013c5490dfe 0x1e2c3c387570772 0x1b2c38042878e0a 0xa1c188c15b0e1e) (w 0x2a3c3d580dd157a 0x31744c2810b09f6 0xc7c1ac83610aae 0x204c37f871b06fa)) (q (w 0x152452e830a850f 0x2af4188430b88fa 0x317401382bb09f6 0xc2c1ac8557050e) (w 0x204c38d837d08fa 0x21e2013c35f0dfe 0x33a2143c3ef0bde 0x9d4063430b8052)))) (q (q (q (w 0x3c3c440c7800e 0xc461e8896684eb 0x27a1aac7af04e9 0xd74411409f9492) (w 0x1cca1aec5650ad2 0xd24051436f82ae 0x138c32d87ec870f 0x249c1be820b0bbe)) (q (w 0xe3c0af87c4871f 0xe3e0ab872e82bf 0x229a1cec6a70851 0xbc1b143df8036) (w 0x2d44e5402f866e 0x9544878c3d0172 0xcde66d837c84ab 0x62c0e0821715a9))) (q (q (w 0x1c6c306851887fb 0x17d40b0846b09f2 0x1036007816101c2 0x1c6c0b08a470be9) (w 0xeac1d34417801e 0x22a417b89b2874f 0x17d2129c23f04a6 0xa421d5c00f0a32)) (q (w 0x24941c680a50202 0x3641e882570756 0x5842fa871b0692 0x222c0984291801e) (w 0x3fc0808253017a 0x2e4c47980a507de 0x11f446c838d07fe 0xeac20b892508ea)))))) (q (q (q (q (q (w 0x3641e8840d0f56 0x17d459d846d0692 0x128c007871b02c2 0x58462a82910fb2) (w 0x2f6007871b0bea 0xf440418029070d 0x28402f82628107 0x20c004807f0692)) (q (w 0x5842fa83d1017a 0x1aca02fc00f0e36 0x2cea041c4f7148e 0x117427340bd831e) (w 0x6d42b54101895e 0xf4c1ef413186c2 0xa6c0808d4a84a7 0x277c36c85f10dca))) (q (q (w 0x98e37085ea8203 0x284454a859b03e9 0x1b820fac57d067a 0x147c4cc42918166) (w 0x18f448b86bf0b96 0x161434c429b86d2 0xe1e27b88268693 0xe3628a891111a1)) (q (w 0x13dc5ac88d90951 0x12ec47588d88757 0x145a1e9c4f718a6 0x4fc08643df911a) (w 0x10362c0822287ff 0x105e27d8b790a31 0x34e1f880d315e5 0x109e2e78057111d)))) (q (q (q (w 0x234a217c5870e11 0x3c0e6800901b2 0x10ce08f814a839b 0x142074c32101d1) (w 0x301c46c4051867a 0x20c41f1443582c6 0xe161c284f90fe2 0x251a028c58300a1)) (q (w 0x116c3de43098612 0x10ac21683ef0e4e 0x1d1c40f87b88873 0x52c0878111023e) (w 0x28cc349886e8877 0x1cc3cd871107a2 0xb7221fc18f00f6 0x30ac0a5864f0cf2))) (q (q (w 0x5dc0f581bb0c72 0x1d4c3b181bd02f2 0xcda22ec37d001e 0x2ff452043378c5e) (w 0xdf416381670b4e 0x117e19b87c308fa 0x27f447a8a1302e5 0x145428d861d1206)) (q (w 0xdf4163847d08be 0x165a22fc3370f86 0xfbc195811f00f6 0x13ec3d5879b0e4a) (w 0x1f0c1be800f09f2 0x23d462e446d866e 0x13cc430447f899a 0x1d1c3648115050a))))) (q (q (q (q (w 0x5ec2368c5308fe 0x1ee43cf872d0f9a 0x91c1e9852508be 0x7945fe81670b4e) (w 0x1f0c1be800f0ec6 0x275208ac7d7066e 0xa160c789e10672 0x63c34986af13c1)) (q (w 0x2a0c1404339897a 0x25d43e6817b0656 0x1e6c22587ab01a2 0xa8434989e1050a) (w 0x63c1be800f0ec6 0x121a142c3370f86 0x1cb45ac89e11072 0x18843ee818f050a))) (q (q (w 0x1f0c3bb81150fb6 0xdf2142c7d7066e 0x2d4c3ed445f85e6 0xa1422f87dd0c42) (w 0x1172142c37d0fae 0x233458942998532 0x91c0de87d916da 0xbcc3bb800f0ec6)) (q (w 0x162c4378a3306fa 0xa1431187dd031e 0x9fa0dec3370f86 0x20fc0de82830532) (w 0x10ec32886530c86 0x1d8c0f2843f019a 0x1f741798777001e 0xcdc3e182850c46)))) (q (q (q (w 0x19020dec72d06fa 0x11f405e8515006e 0x1f740c781bd058e 0xa142c5862310de) (w 0x7941be83370f86 0x1f5403b84f0806f 0x1f4a0dec3b310d2 0x18843d08d4309e2)) (q (w 0x269c3ec8619037a 0xf842078a271092 0x145c4e888fb0766 0x1484377893d0c3a) (w 0x237411682c30366 0x11842c582ef02e6 0x6f61be87ab0896 0x962142c6bd0f45))) (q (q (w 0x1c4a12cc165086a 0x1d9214cc7190c46 0xdf400787690c46 0xcde19b87c28587) (w 0x10d63b486210ecd 0x2f2452e8b750649 0x53c14c443b98ba 0x2c4c23e8206887f)) (q (w 0x133c0374207988e 0x1be1be8b130a2e 0x11763ea86230f9d 0x10fc5818a730561) (w 0xd1222fc46106fa 0x11e42a181b70032 0x5cc6688c130ab2 0x2194230837d13ea))))))))) (q (q (q (q (q (q (q (q (w 0x279c048803c8033 0x1b8422f8005000e 0x5b40dbc2ef03c2 0x35c33781750032) (w 0x7941be800f0f56 0xb0c2308269047e 0x66432864500f6 0x111c2dc85350c01)) (q (w 0xa42223c4691236 0x304c0b9844705de 0x9a41be800f08d2 0x2b3a00cc01908c2) (w 0x3c00c825d17ce 0x66230826906fa 0xa4617789f50635 0x9a41be800f04ba))) (q (q (w 0xa46148837c888f 0x5b40f082070531 0x3174337830f00e6 0x287c3d5813301ae) (w 0x1b8405980bb1236 0x16240bd84470522 0xb0c00c852108ba 0x7941be800f08c2)) (q (w 0x187c134823f006e 0x29bc03782368033 0xc1412e88cd02e6 0x3c00c82f3060e) (w 0x8da00cc26906fa 0x5cc11581ad0206 0xc1c37080b3015e 0xc64134800f05e6)))) (q (q (q (w 0x1be00c81db06fa 0x2bc21d8323032d 0x3c3708833016e 0xac2081c26906fa) (w 0x6bc08182f1087e 0x1bc23081730456 0xdf400c831903b6 0x3214301401984d2)) (q (w 0x76c0b981af17ce 0x1be134837d0632 0x1bc58181b702e5 0x19bc525817508ba) (w 0x118416180d700f6 0x63c27d8a8f0f56 0x3c00c861d09f2 0x8fc01b81e506fa))) (q (q (w 0x2d4c12e401984d2 0xdf400781670b4e 0x1452037c01904d2 0x16f44ad88ef0832) (w 0x40e29088890c3a 0xf5411b89250209 0x332461885a105c6 0x2ec05781030afa)) (q (w 0x1b8412e80050166 0x5cc17781e30606 0x64134837d001e 0x313403640b380de) (w 0x256c26f8323144e 0x1c05b80bb015e 0x9a400786e1061e 0xdf446e852102da))))) (q (q (q (q (w 0xdf400784348207 0x1d140a6872a832f 0xa1403d87fb1496 0x65c18d81b3127a) (w 0x6de178837d14de 0x237411f80370206 0x1bc00c837d0166 0x40c0db825c8207)) (q (w 0x3c03780b311ba 0x9a411f803706fa 0x9a41be899d0032 0x26741be406f8032) (w 0x108423a82368167 0xf6c47a88390bb6 0x185428b410387c2 0x40c58285210b7a))) (q (q (w 0x2cc0b980af031e 0x97437080bb060e 0xc1400c800f05e6 0xcdc134837d00de) (w 0x7b449b827c8033 0x19f433d883f0c86 0x5ec1be824705b6 0x2ce56987d880df)) (q (w 0x6401b819700de 0x162c08a85270a42 0xdf418d87770033 0x1bc527831a80df) (w 0x1fec14040bb86fa 0x1dc0f986630c86 0x29bc0d9893d050a 0x65c4fc884902f6)))) (q (q (q (w 0x1bc18d82970176 0xde19b803706fa 0x169c292879f0f99 0xdc1be800f02ce) (w 0x1f7443a81e5066e 0x237400c87d4806f 0xc4c181868f02e6 0x1be1be831b11ce)) (q (w 0xc3c4ea81bd0a35 0x1de19b816d0ce2 0x5cc16883ab0b69 0xcdc1be800f00ee) (w 0x2fec2bd81728177 0xc6c03780bb13ce 0xdc1f0837d11ce 0x239c1be406f866e))) (q (q (w 0x15f44f385688177 0x2a2461885a506c2 0xdf40b981e30af6 0xcdc01b80bb07c2) (w 0xc6c5fd80768207 0xdc05d83e106fa 0x1dea01bc103066e 0xc6c5fd87d30032)) (q (w 0x40c46e806f0c42 0x661be803705e2 0x5cc08a82ed0eed 0x89c116858b06fa) (w 0x1f6200cc37d0032 0x6414640378b8a 0x1be1be86950033 0x20e447a85610b49)))))) (q (q (q (q (q (w 0x8b419b84cb0c2e 0x1be1be801900de 0x63c28b83e10665 0x1bc1be8307066e) (w 0x53438f40198032 0x14742d5803680df 0x31dc1c6403787d6 0xcca03bc18f1466)) (q (w 0xcdc03b837d060e 0x40e00c886f0177 0x4561e8841714d9 0x6600c81030f25) (w 0x10ca081c3eb0739 0x1d42b7416780f6 0x2ec620886e832f 0xcdc00c8753031e))) (q (q (w 0x1e4a0dbc28d0177 0x2c9413841bd8176 0x3c18d8bfb1272 0x16041be8221036e) (w 0x2ec3c980190ea6 0xc6c0ea89968177 0xdf411080bb036e 0x660de80190ea6)) (q (w 0x1c5a05dc3b90599 0x53c39987c9049a 0x6de3a6814d02a6 0x5543c78a6f0e65) (w 0x31520dec71702b6 0x11ac619808302c6 0xbdc0a5408389f2 0x15ac0d9810c83db)))) (q (q (q (w 0x107423d41318262 0x152424987d683e7 0xecc58985d70c02 0x277c36389e707c2) (w 0x140a103c01908fa 0x1d4a113c827010a 0x76c450803b040e 0x5cc47c80c5020a)) (q (w 0x9ac4868c6b01da 0x13e430e85d71986 0xc8400380030a1a 0x52c0658cc6840f) (w 0x191c18b8347052e 0x33144ef88110d06 0x14c52a87530f12 0x16c0628145021e))) (q (q (w 0xf84547850b0c3a 0x22e2126c01913ce 0x124c2a484dd129a 0x18744ef84c10d8e) (w 0x2a3c29283b309f2 0x30ba12ec01909f6 0x22445738031123e 0x9743a981fd0386)) (q (w 0xf8430e89e7049a 0x178c61742699626 0x271412e427d8582 0xa16611875307c2) (w 0x208408681db1831 0x2646118285018a 0xa1613e83e10a1a 0x9a412e807d0ea5))))) (q (q (q (q (w 0x2c4c14289e7049a 0x27fc275407d87c2 0x1ab41d984f909c2 0x13dc408869d171e) (w 0x93600c818f09f6 0x3b2134c61d1141 0x414086801b0576 0x5ca146c12f182a)) (q (w 0x2af40e7426984d2 0xa3413481cf8ea6 0x204434e824d018a 0x18743ec8525135e) (w 0x9f419083b309f2 0x143427d8b4b195a 0x93600c84f713ce 0x2044134869d039d))) (q (q (w 0x264447c80c5051a 0xecc27c84f7049a 0x13ec5a58cad04fa 0x73e00c89e70a1a) (w 0xa3407381db0465 0x2bdc4f58601083e 0x2d2c65681cf0b36 0x143427c84fb04fa)) (q (w 0x190c60583c481cf 0x5d40e7c0190de6 0x330c16489b48467 0x14340c788d70c0e) (w 0x35c343424d81ce 0x1eac2e0823f0ec6 0x9f600c8b0709f2 0xb1c11ec1db0479)))) (q (q (q (w 0x39c47a824d035e 0x8f60d7823c851b 0x30bc11e890316e5 0x9340d780e711ea) (w 0x16dc4c5423d851a 0x17141458546849b 0x32cc06c8b07049a 0x13ec30e8c25068a)) (q (w 0x3661ac850d09f2 0x254c0b689db0619 0x63c2f380d90ace 0x9ac11e89e701ce) (w 0x36626e83590576 0x9b413c896f195d 0x23d406c428b82de 0x9ac15d83590516))) (q (q (w 0x366073850d09ba 0x2c54013c0270ea5 0x42c05f80ed0517 0x159c47c81b5021a) (w 0x2f2411e89e70c3a 0x364286860711ea 0xa2a146c0e709f2 0x5c013428b8c3a)) (q (w 0x8f44f3828b0216 0x39c286860711ea 0x5c01d8c4a802f 0x36411e89e711f2) (w 0xa345128bc909f2 0x14945f840178a1a 0x23d411e89e7004e 0x39c0c7850d11ae))))))) (q (q (q (q (q (q (w 0x190c60584f4804f 0x5d44ef86f30d8e 0x13ec30e804f0517 0xa3600c84f90f56) (w 0xa34045828b03fd 0x13e43d584fb0c3a 0x177c1af428b8032 0xa2c3a9828d8dfe)) (q (w 0x235c2a488f5004e 0x39c28683b3031e 0xa5c06c823d13ce 0xa32013c019002e) (w 0x4bc0ff428b8032 0x14cc145875304fa 0x18742a485fb12fa 0xecc27c84f709f6))) (q (q (w 0x1eaa097c40b052e 0x73e0ba84f9039e 0x13ec18f83450a8a 0x246213ec61d09f2) (w 0x187413e8325039e 0x9f65a0839a839f 0x7c0ff8753157a 0x13ec30e8545064e)) (q (w 0x8cc145c019151e 0x9c0b9812f039e 0x8f44f380e70766 0xa5c27c80d90f56) (w 0x9e00b82c90582 0x140e08b071411 0x2af43a9838b04e2 0x1484408869d09d6)))) (q (q (q (w 0x2a3c27c84f70c3a 0xecc0b9801909f6 0x4bc4f88b2a825f 0x5c16082c9004e) (w 0x63c073823d01b2 0xc2c0cc40178a1a 0x36603884ea804f 0x13e427b861d03fe)) (q (w 0x13e427b80d881cf 0x39c3a940d98766 0x9c275807b050a 0x107c54783b30592) (w 0x14341ee8a030476 0x5c1f088110d3a 0x6427c818f09ee 0x4340188566804f))) (q (q (w 0xaec01340e78c0e 0x280c11d841f01ce 0xf741f0850d031e 0x17ec57a4027802e) (w 0x13e401384fb0c3a 0x13045db85de81cf 0x4be00c85490ea6 0x23cc00c80690eed)) (q (w 0x4bc034c1fd0372 0x41466580990126 0x2e405a817315b2 0x18042108407166e) (w 0xecc0c7861d01ce 0x13dc00b83e10a16 0xb042868027144a 0x2e627c82bb058e))))) (q (q (q (q (w 0x9743a98bf10011 0xb1c292807d050a 0xc9405c80c1018a 0xf741eb83e1004e) (w 0x51403440b9802e 0x2c7c0588a9115b2 0x1f454581730012 0x2544f383450a4a)) (q (w 0x43404c80930052 0x18742f3841f020e 0x142c0c784f909f6 0x289427b801707ba) (w 0x143405c8c2f004e 0x9c2f18b12804f 0x9e00b80b9185e 0x30bc034c5d71625))) (q (q (w 0x4d203ec027002e 0xfe417c8185040e 0x175c0628421028a 0x5cc47c80651626) (w 0x330c03e82c9058e 0x142c27b8017004e 0x261c18040178a1a 0xc0c1778c610a66)) (q (w 0x5c30e87250596 0xf7411d8601151e 0x13e4486817307c2 0x9e00c850d09ee) (w 0x20ea03ec38f0f15 0x6429e40938c3a 0x124c36686850f12 0x1d4c00787d70133)))) (q (q (q (w 0xecc0ed86e70126 0x2c628686010a92 0x8ea05cc0190bbd 0x14341f083dd0162) (w 0x175c4868173004e 0x9e58982970a1a 0x2c617c82ef11f1 0xb9c0ff817f0289)) (q (w 0x142c27d861d0396 0x13ec14583428183 0x2b8404686b909f2 0x6941d984fb0182) (w 0x6ac0d988f90362 0xc7c27c808f0c3a 0x49c4ab40c18712 0x142c1c480c1000e))) (q (q (w 0x2af451f400791f2 0x204434e84eb00e2 0x2a3c00383e31232 0x24344fd86ef0bae) (w 0x23840d981a50356 0x13e427d861d02e6 0x9c00b850d0766 0x2c400c818f09ee)) (q (w 0x5c1818236800f 0x9c43b80270183 0x5cc470830c804f 0x14340c78007004e) (w 0x5cc0608876800f 0x9e286887711c2 0x187404d881b0601 0x3c3928a8f09ee)))))) (q (q (q (q (q (w 0x1c40f640c189f2 0x78440886470182 0x5cc17782250606 0x13e400788e10e4a) (w 0x27c427b80170a1a 0x64013818f000e 0x152404c807c8183 0x364049894d0ea6)) (q (w 0xecc27c861d0d3a 0x5b41658a8f052e 0x7540ed83e109f6 0x36600c88108133) (w 0x206c00a81f913c5 0x26401e809b000a 0xb2c0f081db01b2 0x1c4f8852502da))) (q (q (w 0x5c0608027031e 0x204434e8914800b 0xc9c1a286650ea6 0x13e427d852315ca) (w 0x1ec63f403d8032 0x204434e84eb00e2 0x6940d5803d1292 0x2a3c00281730366)) (q (w 0x187400389f1004e 0xecc0c784f909ee 0x1f2002c0190a1a 0x277c36387530926) (w 0x5d460040078032 0x164c1018b0b15ba 0x1b1c32180070fae 0x187429289df0de6)))) (q (q (q (w 0x6427d84f90e4a 0x161378004800f 0x1c45ad82690ea5 0x25e447a85e30342) (w 0xecc27c84f709f6 0x157c65183e10c0a 0x1434303859b0636 0x20f2013c019000a)) (q (w 0x19643348a8f00f6 0x124c3c5403d8032 0x1d4c4ef86c7007a 0xe40ba8953031a) (w 0x181c2a48bc90766 0x64013850d000a 0x254c18a8006807b 0x2a8c27540078a92))) (q (q (w 0x13ec30e81ff00e2 0x1d4c00384f909ee 0xecc05c82030416 0x181c2a48bc9002e) (w 0x9c547850d000a 0x204434e8789007a 0x149401387d70032 0x1e0c0678166800f)) (q (w 0x2e410587210ed6 0x1d4c408864700fa 0x28d201ec0190a92 0x33c08f83ef15e2) (w 0x1f64390876b0f06 0x1bcc3518b8f0d5a 0x26600c88110c8e 0x28d40218243037d))))) (q (q (q (q (w 0x1c9c08f82df0de2 0x7943ec81570e3e 0x2e3c3568679007a 0x277c363858d03a2) (w 0x2a3c05c8099041e 0x143400286070a92 0x1c3d5807d0766 0x13dc00b802709f2)) (q (w 0x1430288550032 0x23844da40078a1a 0x181400385d90636 0x64a021c50d000a) (w 0x7f429980e31626 0x7543d5803d03f6 0x159c0b981db05f2 0x13e427b84fb0c3a))) (q (q (w 0x5c28583b3031e 0x9c5478bc90c0e 0x1430285d70bb2 0x1c02188f90a1a) (w 0xe6c48a8194802f 0x2044363869d0192 0xecc27c861d13be 0x15640218a8f0a92)) (q (w 0x14340028607002e 0x1eac00c84fb004e 0x1a4003401789f2 0x5c28680050c0a) (w 0x56c0ab86fa800b 0x1c640ad8790800f 0x245c2278428802f 0x6413e40278232)))) (q (q (q (w 0x52c4918026807b 0xca4196836906ce 0x1a741cd83991902 0x1bcc40886a30c8e) (w 0x13e43d583b30fb6 0x643888075000a 0xd54013ca8f1592 0x1a600382748087)) (q (w 0x15244a68b970fad 0x1427c84fb0c3a 0x14b203ac04307c2 0x2e419586c303d2) (w 0x6843eb87cd0de6 0xecc27c84f70c3a 0x1d402183e1151e 0x1ec01e40758032))) (q (q (w 0x6a41938ab30ea6 0x1d44a6856b0ffe 0xecc27c84fb0c3a 0xf8454783dd000a) (w 0xf627c87ab0086 0x641f785c91331 0x26608f82dc80eb 0x64255856d0c15)) (q (w 0x4741b484908173 0x32608c80d28183 0x2454069c9a10731 0x61c52c40e380f6) (w 0x1874007802511f2 0x10c1ee84f909f6 0x9601e85210a4a 0xa5c14f855d0f11)))))))) (q (q (q (q (q (q (w 0x2c22b891681cf 0xc9c1a283970d22 0x674558412f8032 0x15ac2c685f3112e) (w 0x5d409785450a92 0x38c3a980e71816 0x191c34e86b10192 0x1b1c36c86430d46)) (q (w 0x277c37988110fb6 0x2c4c20483dd0ec6 0x1402183e1151e 0x187427d84f90766) (w 0x642cf803d0a42 0x21fc568834481cf 0x31407181310ea6 0x1ac411f8ba70192))) (q (q (w 0x1bc434d86a30c8e 0x47c4e386f31022 0x3c20487890eee 0x3c01288f90032) (w 0x2c4c1ee850d01ce 0x1402183e1151e 0x148427d84f90766 0x13dc3dc859f007a)) (q (w 0x1f7402183e10fae 0x130c24d4005831e 0x20da012c37109fe 0x6453b824703d6) (w 0x10e1fd87d8807b 0x1f62071c2510fb1 0x16fc3ec40e78bb2 0x4c62de87d8825f)))) (q (q (q (w 0xc5a0bfc5c10fb1 0x169c12f41878032 0x6562d384048327 0x17ca0ccc0190bed) (w 0xfd43ec419d8032 0x73e2d38402837f 0x141a0e8c5a7080d 0x6430741e98032)) (q (w 0x7b62eb87d883d7 0x1f620fcc2570fb1 0x256c3ec420790ae 0x89600c8686841f) (w 0x1f62119c8f70fb1 0x64348423d92aa 0x9462d389b88487 0x1fda12bc01913bd))) (q (q (w 0x6432c425d8032 0x9a600c86f284bf 0x186a138c0191261 0x64170427d8032) (w 0xa2e43d87d8850b 0x27c2146c5a7139d 0x25f43ec42918b4e 0xa7e50387d88533)) (q (w 0x1f62158c01909d9 0x169c52042c1944e 0xb2e2d389f68587 0x1f62166c019157d) (w 0x276c3ec42df9782 0xb8e5d487d885c3 0x1f62173c5a717cd 0x1be43ec43019412))))) (q (q (q (q (w 0xc564a587d88617 0x1b2a18bcc3d0fb1 0x644ec43198032 0xcde65c87d8863f) (w 0x225a1a1c0191401 0x6433b43458032 0x58e0b187d8868f 0x12121b0c01912e5)) (q (w 0x644f943678032 0xdf62d38ae486d3 0x1f621c4c9010fb1 0x31143ec438b9416) (w 0xe5e67687d8871f 0x2dba1b9c3730fb1 0x2b343ec43c58032 0xf5e00c89d687ab))) (q (q (w 0x7121edc0191489 0x74c3ec41c58032 0xf762d389c883a7 0x1f621fac0191539) (w 0x640d043f98db6 0xfee00c84b68343 0x1f62016c02d0fb1 0x6414d426384c6)) (q (w 0x6600c81008537 0x1f62080c3c30fb1 0x169c425425584aa 0xe162d383848787) (w 0x1f62041c0830fb1 0xe0c3ec44039986 0x93612687d88707 0x9e28a80270a35)))) (q (q (q (w 0x1ef20cacb8b0329 0x892202c7b508a6 0x1e40a54407848e 0x1264207828c80f3) (w 0x10263518268851b 0xffc28d440b9456 0x4fc62843ff924a 0x76c186413f818a)) (q (w 0x19c04a8a628833 0xffa04ac03314ba 0x27405180670356 0x4fc08243ff8062) (w 0x5fa082c067124a 0x13e4127413f847e 0x107e5b38514883b 0x297426883c91309))) (q (q (w 0x2aac01343c9883e 0x13ec62e8a39083f 0x58e25f81628843 0x204a21ac0730631) (w 0x89c1114047808e 0x8a40c44223904e 0x1ad4014810c8453 0xd4e1a98a928877)) (q (w 0x1dc221fc03d07ad 0x111e112840b048e 0x16ba15ac2b50e19 0x4fa22bc51f181a) (w 0x267c245413f8b8e 0x514184803a88bb 0x70c0b980c316d6 0xd4c44c403b8092)))))) (q (q (q (q (w 0x1a140c343098aae 0xee4069418784be 0x9dc41943538966 0x118625684c488bf) (w 0x31c2106c20d0869 0x2854409443589ee 0x1026204842888db 0x1404074880b0f4d)) (q (w 0x1fc1e383a881d3 0x8ec1a387c288eb 0xf441e383cd0826 0x140436b83a90dbe) (w 0x11ee21880b5142e 0x11ec3c480e1000d 0x1c53a447b801e 0x121607080688907))) (q (q (w 0x2d421889050011 0xe7c28c89ec890f 0x27b21cfc501001e 0x3c1cf83af07a2) (w 0x1fc07084310a02 0x38623d8487090a 0x30dc1e8843514cd 0x27b40b0800709f6)) (q (w 0x2d413a89a5016a 0x2112003c0e1001e 0x12821cfc4ff097e 0x11b440983a9079a) (w 0xdc402f8129073e 0x17e001800f09fe 0xecc1a3815f0f09 0x1b5c1d485830476)))) (q (q (q (w 0x165402a87530762 0x11b4409805b028a 0x57e00788f90006 0xd1e02580550289) (w 0x5ca0afc51502bd 0x5144508a5518f2 0x204c64b83a900b6 0x187427d882708da)) (q (w 0x104c47c834702be 0x2b8c2008321082a 0xc007805f14ce 0x2d4070800712e2) (w 0x17e56280d8800f 0x32c3d5832707d6 0x146a003c007087a 0x210c01340e187a2))) (q (w 0x57e27f834f0cba 0xea424a836b18e5 0x8c27f808f02be 0x1c05a80ed0036) (w 0x2bf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(2,15101321425),(3,116012369764503),(7,1581239),(11,138551351181436),(12,2535600817008984034902384092586039),(18,8080619774019407945867),(19,1013430876934422672),(22,14967038066),(23,70125667467950870095929479),(26,954875282531164297),(27,97863179329587),(28,1121499123901980838),(29,20463453997893821506213007461907448666840921890950),(30,34758794277445106273533967),(33,120410953375858),(35,15033868432),(39,1071953480082833547),(40,8523395679932775006415),(46,1135043461982658740),(47,47834259308566),(49,1121519464330109080),(52,12282167440),(53,68614768348755578674602153),(54,66498447057536491931697290),(55,102264782405661),(58,4612231017210795745367),(59,139104932864145),(60,1288072925882269703),(62,131954281480304),(65,1013428123927191666),(68,932341341542989959),(70,113261375783055),(71,117659959230615),(73,8523400165387843002538),(74,8301741982433166860425),(76,172629432950834),(79,62870562857093628412641416),(83,824258249356419210),(85,28110587807869520008265734),(88,1532077),(89,9298276030114432434290),(92,563013732679770189),(93,34155954825249060334985233),(94,139103321661585),(96,1558295504352829451),(99,116558434312331),(100,104584702257691367991533587),(105,6774550139004043850762386988482574),(108,428),(109,103371644007166285533864018),(112,1013430876934627473),(113,100617462112370),(115,136905640812658),(116,8892299034010014236811),(117,12618090910408166268998),(119,113259362132046),(128,1139534414810308722),(129,1932160244524965910),(130,68007870320095251968139400),(132,1121523864255864985),(137,1835152),(138,1071980420265025678),(144,102816619585650),(145,102814874558598),(150,8265132242505567469707),(151,134155586650226),(152,134155586912370),(153,123709286916303),(159,115456573587507),(161,8154397726069675401352),(165,157231907782670),(175,8302021239149598204055),(176,12886179992),(177,8302030246898272804978),(178,69521536658088626178605256),(179,10551947481162623344662),(180,8892402627797499715784),(181,76171514118675878886400139),(190,30829305680793252013359110),(191,134154512908402),(192,1004398935513636999),(194,981886983751221391),(195,4362534960),(196,7674638263315883761800),(199,16980386015),(201,819754100241612915),(202,4868335444997506042271882347151475),(203,12322934004626561294353),(204,1693419987324829752),(206,1693419988130267192),(208,8486484176278274039822),(219,1117006518786687096),(222,1116989475953705080),(223,118211795902578),(226,69521130482871455388450832),(227,8855274878243026100282),(230,614074481362280256629311094918),(231,963886882650996851),(232,981902380672106611),(233,1099002568859426930),(235,123157047746704),(236,1121520017172832401),(239,981897980947316763),(244,1585320401323098192),(245,208915598835804),(246,136905641074802),(249,123156913389632),(250,596756922740564275981603750065),(251,932341891634380939),(252,100617327632498),(258,15503966254),(259,9187451427393482580082),(260,1080959577744744497),(262,508963386433069073),(263,9298276030116244635762),(264,13577312602188029632529),(273,4888650041646826541360625438892177),(274,30790016974870),(275,67708074128178485023350927),(276,8892267487368790024328),(279,79172421165135),(281,842273746773524594),(282,594274090083935937876026572940),(283,10470228112),(284,594274090083949449776299360392),(285,9187577558973267247304),(286,1121511768218574962),(288,119856968712257),(289,48384350666807),(293,757657087291571744494617780242),(294,74055303674590706443673714),(295,1013431976378736785),(296,67103426741923787801411699),(297,72846562281873420386967687),(298,8338910223695779127410),(299,413),(300,41875732783971268429745876967517438152),(302,66528238829624),(303,432),(304,1121523313090437255),(305,74961555222845776997793906),(308,420),(309,1121530462734835865),(312,416),(314,1499200),(318,424),(322,32438948806682),(323,36574249208860685067837495),(324,1572961),(325,124259109585010),(326,67103500542411981167607923),(328,1135044009322422387),(332,9003029041347177382002),(333,20771520163811004558456401839370944518),(335,1121515066753458290),(337,172634801659954),(338,940931148534689195368192213057),(340,139103322202320),(341,1932087675817869326),(344,4243215057748501389391),(345,139101174358169),(346,139103053250704),(352,124259378307186),(353,9298280530967361159283),(357,16443482227),(358,13577312602188029493265),(359,6899906536868456743062),(361,1116994424628682904),(364,93693927983656080322551830),(367,842274297670066290),(368,842274297670320242),(369,76171477063056495614435442),(370,1080987069696835665),(371,9298280536463375671411),(379,119859250954267),(381,119856968712221),(382,1277969),(384,8338874179505261527154),(388,5050909320590848315227378921291928),(389,1098981125093744754),(392,1013431976244928657),(394,1121520564311597170),(395,8338910223695174844530),(396,463901001410535438),(398,30830707804499984368852998),(399,3959767066),(407,139104932864207),(408,30830781564451929039388678),(409,1278096),(410,1040450824827379878),(411,559614792110196108040810471538),(412,139104395993307),(413,91282754745906969293742122),(415,7933036814230610911367),(416,131954280636463),(417,63225878470682),(418,66527433523256),(419,990903528989032587),(420,1040455772025577647),(423,1013431976647139473),(425,6774604609574808925587948934668302),(426,1499280),(430,9150634525732053311656),(431,131954281414768),(432,463901001343385614),(435,50583642456090),(436,517964540790104090),(439,136349643374657),(441,1013430877135446130),(443,119859653509210),(446,1044962120431878259),(447,923349533773119624),(449,824258247879999602),(450,5050914270538354700687120524247155),(451,122610244763801),(452,842273747041992818),(453,616562451916671906465533198450),(454,1121520017173348497),(455,1121515067424546930),(457,9150422813657874776121),(458,589329584920738304981307015311),(459,15168086130),(460,1504246261309063182),(461,1504246261309030414),(462,1932092624492707862),(463,1013430326574424217),(467,71939277616854541312581830),(468,936862535504150670),(469,132506252435609),(470,6774919088359793276237139554197518),(475,14630215707),(477,106114684649640),(478,1278104),(479,1572889),(481,69823768117498631878320243),(482,463919145969901590),(483,116562259992721),(484,1013431976379146397),(485,12322934001327489499150),(489,136905372737755),(490,14094344306),(491,1745010702),(492,71938207548051386331947180),(493,48384350666774),(494,6899902032168378056819),(495,8892402623949276053680),(498,1080987069898670224),(499,1067475718978773158),(500,1080987070167130256),(506,63779392602162),(507,7600743172038122463310),(508,842273745229897842),(509,544999332492271641),(510,8892172917275381571719),(511,68009751960052213207933070),(513,1121515066619011186),(514,9150593986729276547159),(515,517946396499173398),(516,48384350765078),(517,517963990832963606),(518,1085463728604979342),(523,8781663610511900139662),(524,1135012671697354929),(525,8486322008206566809616),(526,123709487816849),(527,68010268680582949298741392),(528,9187491972435183640720),(531,67103426701382042822992014),(532,1540279456911474710),(533,1540279456911376406),(534,1540278906820018198),(535,8191291231262276444305),(537,1288079525166628878),(538,123709756670109),(540,846825948315481241548315213846),(541,65289115477105685801607303),(543,4243016879570935824406),(545,123159933321306),(547,539798076422185381665561829398),(548,9150593984536695742522),(554,123155503587415),(555,8195009662498524279108251458830375),(558,57490977024712531842706829708556910598),(559,9298262501173675622556),(560,104576695600647841765367834),(561,3506368),(566,8265073695707660148870),(570,7822351843439678726283),(575,9187564039927511097501),(576,6937153602761000305435512970862614),(577,12886147216),(581,1558296054712647754),(582,1558296054712647706),(583,1558296054712582170),(584,1558295504352788506),(590,14967038048),(601,12322933991431280402446),(609,121510733349021),(610,12765664863547799822362),(619,1558331241366511698),(622,1121523865665069209),(627,508960090381549647),(628,136349642858551),(629,100953792421997814362005518),(631,918831641232777354),(648,126458870825062),(660,106114617516185),(664,113260167888974),(667,5030626909174582795743768891482264),(669,1277977),(679,172634801659930),(681,1135039612752363721),(686,106115221545105),(711,5030631860934739919246071394664592),(733,119857237147665),(744,136349106503705),(750,15033663640),(762,15033958556),(774,1013428127685329041),(787,4612231016110881308737),(793,103367400792108542871592982),(794,213856219643910),(798,222652312666118),(799,224851335921670),(800,8855306451275415355536),(801,3449143),(803,3514655),(804,3547451),(806,589329282504815960585777045638),(815,74962256325246109491724454),(818,1040428282691068039),(820,3547439),(822,4243016880121228607514),(824,9298244502169805332649),(826,3547447),(828,3416379),(832,1441220604597829680),(834,3547457),(837,7674750842310646415500),(843,8781474434586323828871),(845,3481935),(846,3514703),(849,3449175),(850,8560262142083443318919),(851,3514711),(854,3416411),(856,3514715),(858,106115288629401),(859,1824024375511933004),(861,3514721),(865,3449191),(866,3481959),(871,9150548933144977547322),(873,3449203),(875,8892330556458291216526),(879,1040449725315760270),(880,102266796662930),(883,136905573990571),(884,138553498763388),(886,126455515504777),(891,69520872399639044158505094),(895,1080969473349263407),(902,15033663632),(914,117659959230487),(925,116010826260627),(941,15033630864),(951,8486466157489234174016),(979,8892330559207405863110),(983,1179713),(984,113259898847297),(985,8117274542246028517515),(1000,113262583840846),(1012,8781650092016033931406),(1013,7822351829142470770824),(1015,119311441690777),(1017,1035947773545725979),(1021,10200997911),(1025,127008694296751),(1026,71939277598836844201033870),(1030,3547423),(1031,828762948495417479),(1033,15033958544),(1035,71939388301816535211712654),(1036,623996740321928747607938793624),(1038,837771247731761298),(1041,132506252411087),(1043,123160269013145),(1045,1085491220154351817),(1047,1116998272919207993),(1050,1040449725382910154),(1054,11142914320168420425742),(1055,3481903),(1056,1396217593001721878),(1058,1013431976714690713),(1062,309521584070549423609117614102),(1063,1040432131183337622),(1064,9150593984536427307062),(1065,3416445),(1068,106115422879897),(1069,106114953126063),(1071,106115422847144),(1073,842273747645841542),(1075,1121523314097250473),(1080,1085494517078286505),(1084,1558296054712647739),(1086,1071980420265517254),(1088,1835037),(1090,13208413754460270542886),(1091,8080597228530393317516),(1095,67103426701382042822754442),(1096,792727552393306248),(1098,1135009373095297180),(1100,75264192533143952200892568),(1101,71937986182618902122774670),(1102,842270998531358858),(1103,17833574512392270791196678),(1104,130853629173902),(1105,7969961800084342595720),(1106,136352327213111),(1109,8781487944834846146698),(1114,1414193508872806426),(1117,1013431976647655631),(1118,1085491220020134095),(1119,102816418168989),(1121,1076474122610204806),(1122,136904298848457),(1124,121510196502728),(1125,114912791191690),(1128,136904298930380),(1132,123709890977992),(1136,136903694753961),(1137,136903694622889),(1138,106114617417881),(1139,12953493680),(1140,16040878255),(1142,138555110105300),(1148,1573020),(1149,9150598492536249622680),(1150,76473413518691904609910956),(1151,83022926962826),(1153,12953518253),(1155,123709958095049),(1156,8191286724913870004363),(1157,977398780709625990),(1158,136905573990569),(1161,563016481593032760),(1162,1504246261309030447),(1163,27506161805062804009533446),(1168,1040450275608486038),(1169,27506272503542194532073478),(1170,123709622419609),(1174,62871522110316104501043340),(1175,999917878962176135),(1177,100616656593031),(1178,589328980125800619537413562570),(1183,1013431976446206097),(1196,1558296054712582203),(1204,136902151102633),(1205,1040450275608510671),(1206,517514552801962505459857457288),(1207,101167352135815),(1210,16175128798),(1211,71939277603338244805198022),(1212,113262583742542),(1216,459421589025406982),(1218,123709488234700),(1220,130853629173775),(1222,75264635322574957228515506),(1223,8892267494516890919078),(1225,827016490278240978391219650574),(1233,1835160),(1236,106114416181405),(1237,106115221397649),(1238,11437499272096353927190),(1243,68727597850716),(1248,1040432130579177622),(1249,116009685147786),(1258,132506252443863),(1264,1139543211977195736),(1268,12416549032),(1270,15033958552),(1277,1121523865061089449),(1286,544997684231733304),(1292,842273747176325270),(1294,121510599155912),(1296,856682315837033564719473180678),(1300,106114953052317),(1301,12618090910408166268950),(1306,12765664862997775466522),(1315,1013431975439179921),(1318,7674777866107433869448),(1323,4462667441652123926058495919726737),(1324,12550733981),(1325,224854087524358),(1326,123709890822301),(1327,102816485294234),(1331,981904030141407378),(1332,69823804979453883109982342),(1334,123709823770769),(1336,106114214731921),(1337,12953387165),(1343,12953542824),(1344,589326562126542396194884272263),(1346,8191327264457341853834),(1347,9150670557827942441133),(1348,114360820310152),(1350,71937949280120804455039111),(1351,15101321294),(1354,1040455773166624934),(1355,9187482952041386860713),(1356,8855274904080005603375),(1359,1013428677374443677),(1360,1049465720260690092),(1362,557135888647129120346935074961),(1363,16175055055),(1364,8486511180284925698087),(1366,1013431976446255261),(1367,104580127014836859749089308),(1370,9187491980684071477455),(1372,1859699),(1374,113259361722383),(1376,1540279456911474743),(1377,113262583808078),(1380,15101321306),(1383,106115422912680),(1384,824256600088977543),(1388,102816283992218),(1390,71939609680763667063554182),(1391,8486466149785069477952),(1393,995415378779332754),(1396,833262149740863630),(1397,1288072927291588630),(1398,8265123232005697019962),(1399,1121502422503882920),(1403,98967926169768),(1405,53199082445646305766228104),(1406,27506272503543844001349638),(1407,8301958157414907936913),(1408,1085491220153868441),(1409,136902151110825),(1412,67103352950441142543122578),(1416,6494042137350181625991),(1419,1004399485672153223),(1420,8228076619823022727334),(1427,74962293209714411527602344),(1431,1117024664621359272),(1432,131957033476281),(1438,9150548930945954291766),(1439,1835033),(1445,1080981022584717456),(1457,15503966383),(1458,123709756252314),(1461,7969822201690302128264),(1462,11142914363599129722894),(1464,225331384349031170059056332806),(1467,13208337187767973437478),(1471,101167351849095),(1472,8781487945385206186150),(1473,136901614297260),(1479,3408064),(1480,9150269686871960772624),(1487,1121515067424596148),(1493,1013431426757615773),(1494,1573016),(1497,119854485659731),(1506,103367622207080622914215958),(1524,8302034751046783672473),(1527,11437499272096421175318),(1530,119857236893723),(1531,10469466139),(1533,136905372475561),(1537,9150620988537844391975),(1538,1085495069049110694),(1541,1396163716999208998),(1544,968358042658816138),(1548,8855301948225745174700),(1549,1013431426757140633),(1550,126454038577217),(1553,98967926202513),(1554,1040432681274515591),(1561,123709555335313),(1563,1013431976445845649),(1564,1013431972486389905),(1565,15973703887),(1569,792729753094307879),(1577,1121528813467713756),(1580,1121520017106231513),(1582,1121520017173250205),(1583,1360184397399375886),(1585,1085491220154384529),(1591,12282405030),(1597,9298276030114096889970),(1598,1071984270166507591),(1611,8781474434036165386382),(1634,131945757810735),(1637,623988277804297955955510034580),(1639,1835200),(1642,102265051160634),(1643,1278049),(1649,1179745),(1651,10470162529),(1658,102264245854266),(1660,927843781712404495),(1661,106115422691473),(1667,132504104542361),(1672,138548935098393),(1689,1245281),(1703,1245328),(1704,119856969154650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22740e581710325 0x5743e1417187ba 0x72e036870c8327 0xf76191841100d9) (w 0x13fc24f836b00d9 0x42440e80b280db 0xd641ab810d05e2 0x130c26484c70752)) (q (w 0xf740e7806d092a 0xc1c4708c7a80db 0x73c17886410dc2 0x2d406280f501ee) (w 0x1ad418285e8818b 0x10a4225810d058e 0x73c06c812f0d4e 0x4ac1d486e107d2))) (q (q (w 0x11c062806d092e 0xfac06588130e1a 0x54001808f0f56 0x14842bf858702be) (w 0x2d4076801b0046 0x1b60038c3b0b06 0x31660184531551 0x1a9c33a84290502)) (q (w 0x8ec14b80d904be 0x103c20a8413021a 0x3d61f583c7079a 0x426086843b1831) (w 0x1022095c40f082a 0xfac06581090896 0x3b404780150f56 0x6bc0174109816a)))) (q (q (q (w 0x42406180f702e6 0x13bc0ee812b064a 0xea404e80a306d6 0x32c3b1806d01ea) (w 0x54001808f0f56 0x2d4076801b0046 0x161c3a9857f02be 0xbe0038c3b0b06)) (q (w 0xdd41d4802707d1 0x6c01180030646 0x2b8c533800701da 0x1b605a802f0802) (w 0x3d62a28521072d 0x22410e859b15ee 0x1b5c1d48827162e 0x8c010800306ea))) (q (q (w 0x1b445e857f0036 0x299c00380ed011e 0x100419181d115c6 0x94a036c0b5005e) (w 0x226010857f0446 0xc8c00d80231501 0x2d4076802f0802 0x3141414109800e)) (q (w 0x1a9c33a842910a2 0xa2c06c825f047e 0x160c11d87530a42 0x31619087ab0b0e) (w 0x308c201856b01e9 0x4244138b170302 0x1b40708089018a 0x10040e883210826))))) (q (q (q (q (w 0x8c0178a6715c6 0x32c076808f0042 0x8e00380b507d6 0x1c7a017c4331531) (w 0x2d447f406d82b2 0x2406f875a8113 0x2241d483c7011f 0x8c21e83f3016a)) (q (w 0x3861068710818b 0x3d6389815d0f89 0x426387815d0f81 0x3d408480e10ec5) (w 0x24243a98a690257 0x1e9c062800308ea 0xfcc21e8501000e 0x31601180431572))) (q (q (w 0xdc4047c0b5011d 0x300a097c023018a 0x171c39586050542 0xa0c2d8829702f6) (w 0x37c3bb824717de 0x161c0b887530012 0x19d43698089075e 0xf1c12f82690ec6)) (q (w 0x2d41f580cb025e 0x125c21e84310a02 0xdc44e18a9507e6 0x10c0038ab9018a) (w 0x109c0fb40438046 0x140453481f5010e 0x109c37b40899572 0x2a14044819b010e)))) (q (q (q (w 0x29a40cd40898a02 0x17d410f81f6818b 0x15c02a87b3018a 0x2241f4807f0762) (w 0x2a1401088c312ee 0x10541918ab9000e 0x10c421e82510822 0x22602180230a02)) (q (w 0x161c04384270401 0xea436b83e8818b 0x5143d98347008a 0x123401e8aec808b) (w 0x11417b84430296 0xf43bb412f8ec6 0x4bc087814b0ec6 0x1d4c06c86470d62))) (q (q (w 0x10541f580cb018a 0x10c421e82510822 0x8c04480430a02 0x210418d40c5800e) (w 0x51412f80970cea 0x17744f6875302f6 0x37c19f888f0a22 0x1d8c0e580090036)) (q (w 0x2a5420884150196 0xdd40038ab90112 0x10c421e82510646 0x31409a80230a02) (w 0x27b2044c043016a 0x2406f85dd05e2 0x25e0448023016a 0x1ba2022c1270089)))))) (q (q (q (q (q (w 0xbcc022844309ae 0x25c06c86b1025a 0x94420a84110112 0x10f4218850107d6) (w 0x2322022c0230086 0x1fc23a805b0d16 0x30c42d4089878e 0x2424213834703ee)) (q (w 0xf1c0894097810e 0x3160118045037e 0x1d4c08480e101e9 0x25e409870d012e) (w 0xdb4025868b0649 0x25c025c07f08ea 0x10c428080c500a2 0x1140df80e90086))) (q (q (w 0xc0728023087a 0x1460038763016a 0x11d4044836d09b5 0x1c0c43c870a80ff) (w 0x1fc06c86b10326 0x10c1f580510946 0x8c21e8045037e 0x2d4003800301ca)) (q (w 0x204c178870c80a3 0x12e1e3804a80ff 0x394025807f00a1 0x10f400380b50006) (w 0x12e0118045037e 0x22028c023011e 0xea41ba837f002a 0x12c021843d016a)))) (q (q (q (w 0x1140df8051078e 0x12c05a88ff0046 0x4cc20880268087 0x10c003851907a2) (w 0x1e01185010862 0xc453981db0469 0x16c5848a4d0142 0x110400483a1074a)) (q (w 0x1c280892f0b0e 0x25ac2c387530256 0x69c5394023800e 0x12410f804f0136) (w 0x10c294803a8087 0x1bdc02981c30d6a 0x1c001800f12d6 0x21c2c385010792))) (q (q (w 0x10dc23288048077 0x9401d40438a02 0x25ac37b80570fd2 0x3c2c380870086) (w 0x9628080070006 0xa0c1238cf50ee5 0x190c084876302f6 0x1404553403b84d2)) (q (w 0x3c011861e8087 0x3b402185010792 0x29ca011c00f0006 0xec131404394e2) (w 0x5144b682f1106a 0x1d4c28083c9001e 0xc02022c06106da 0x49c36f803b0a42))))) (q (q (q (q (w 0xdb423a8045009a 0x11c407d87ef08ca 0x8c21b80f701fa 0x14041e480250ea6) (w 0x39407680cb000e 0x26a2011c00f0006 0x184481809b0456 0xc0c2bb4025809a)) (q (w 0xf9409d8391060e 0x1842358055004a 0xbc3da40258fde 0x1aec33481ef03d2) (w 0x36412f81b90c8e 0x1d4c0468abd00b2 0x11ac225852905ca 0x5142378a1d0946))) (q (q (w 0xc0c0b982f1110e 0xbe3f7806105fe 0x5cc017822b0149 0x944b682ff0606) (w 0x3f407d87ef00c2 0x39407680cb01ee 0x96011800f0006 0x434017c1ad0635)) (q (w 0x39407c802e8077 0xbe539800f0006 0xbc08683030d69 0x94007800301ca) (w 0x11627c8826805f 0x1a741cc80ef0f2d 0x72402c836501b2 0xb943a98abd011a)))) (q (q (q (w 0xbc418180450a2a 0x8c012813d0a52 0xc0728a7301da 0x29c4007802f0282) (w 0x3c00180e514e6 0x1d4c55e83d68047 0x4dc35a803a805f 0x94011830314e6)) (q (w 0x8e007800301ca 0x3940118d0714e5 0x8e608800f0006 0xe6a012c8e707b1) (w 0xc0c012403b81a6 0x25ac0038920804b 0x1160c78b62800f 0x2262024c2c10531))) (q (q (w 0x7ac3ee404b8aae 0x171c251827110a6 0x2c40b9405183a6 0x156020833080a7) (w 0x1a202bc02d0a05 0xadc0d581b10136 0x48c1fc82df02e6 0x16609c82f505f2)) (q (w 0x1c3a030c2151621 0x9043c1406982b6 0x146c2b18a5c80ff 0xb2447c847d0c0e) (w 0x264c1dc81c4810f 0xca448b803b0a8a 0xfc41f68327065a 0x1a8c34d84290856))))))) (q (q (q (q (q (q (w 0x1c9455e826904fa 0x1d4c3ad84fb151e 0x25a422581a3035e 0x2fec470831b0456) (w 0x1ee430e800f058a 0x1e1a044c02d0f56 0x19c1e2809d072a 0x1eac30e88d1019e)) (q (w 0x11e422584fb000a 0x1d8c14e8186811f 0x5b4047830d0072 0x80c24184fb1586) (w 0x6bc0d681ab0346 0x23e0c7816f11c6 0xc6419385451839 0xc3401c87630486))) (q (q (w 0x112c047872100f6 0x68c0d588e3035e 0x5b40b7861d0406 0x13ec561818f0f56) (w 0x7c02d8090811f 0x158c1b180a3014a 0x7b42688a5d006a 0x13ec002890d0a36)) (q (w 0x1340638afe812f 0x294050802b0122 0x25c23988d100ce 0x23e43a98483011e) (w 0x224016800509f6 0x3072015c08913da 0x1c943c4804d878a 0x6044858867152e)))) (q (q (q (w 0x13ec2418ac30436 0xb43d5844b13da 0x50a015c02b0112 0x238c24184d1006a) (w 0x7b400288f90a36 0x22401589ed121a 0x89c236808a8057 0x209c02781ff162e)) (q (w 0x1404340358c3a 0x43408580ad006a 0x81c30381b5035e 0xb240b6802d11c2) (w 0x2143f540358056 0x15c0eb821b0062 0xd423b847d104e 0xf143e6402b8056))) (q (q (w 0xd601680488063 0xc9c19e82430f55 0x1f2c12787188093 0x19e688815902aa) (w 0xe2043c54b0331 0xe615c89fb0352 0x412044c4f7069d 0xa8c0fd408b812a)) (q (w 0x36434e803a811f 0x2ab460d88448077 0x16602c83888123 0x25612e813f0449) (w 0xc4204bc18f13c1 0x13e41e4409b89f6 0x1ae0b7806a815b 0x314a062c4f90785))))) (q (q (q (q (w 0xb419b40c788fe 0x34e0078818805b 0x87c4738025061d 0x37e39d8a66804b) (w 0xe72070c4fb1175 0xfec11280d90b52 0x1e22072c2a101a2 0xa5c5528203030e)) (q (w 0x1f74313871681d3 0xd7c12b86c70422 0xd2c25180e904ea 0x2a3c598856b0a36) (w 0x15142a48005031e 0x99c16a801f0c3a 0x23e45bf816d052a 0x3a6007801b003a))) (q (q (w 0x8a40468217131d 0x4c27d800501d2 0x3a6007801d11f2 0x3a42ff8557153d) (w 0x1430e85210a8a 0x7447c8b7f003e 0x2a2424140e9801e 0x26438140ef800a)) (q (w 0x1a741d6835f0772 0x684138867901b2 0x2341f38a87151e 0x151c07782bb1512) (w 0x13ec002861d01d2 0x7c03884f709f2 0x2dfc14a823f0026 0x4e007801b003a)))) (q (q (q (w 0x1d4c3c4820b030d 0x168c03e84830302 0x5cc0d581b31266 0xa5414b82670026) (w 0x3c00e801b16fe 0x1b3a009c0050c3a 0x1fc60e8a0d0132 0x19e4007807d06de)) (q (w 0x22c04e401b84e2 0x5cc10a8238803f 0xa449982ad0146 0x1d4a046c005001e) (w 0x61c101820b0d2e 0x1e3c22d8a0c81d3 0x1f407487870e42 0x65c382407d801e))) (q (q (w 0x822074c7870f16 0x264340823f15a2 0x56c00b87030e16 0x19e412b8683001e) (w 0x1f404680e904e2 0x1eac30e800f052e 0x1a74547801309f2 0x5e0c784f701b2)) (q (w 0x7c410180a30411 0xa4c0ba86ed00f6 0x1440780dd0ea6 0x264393407d951e) (w 0x6c1c980e982ae 0x20fc00984f900fa 0x13dc138867904fa 0x6e00b896f047e)))))) (q (q (q (q (q (w 0x32c1008aeb0ea5 0x5d414282930372 0x1e3c3c18885023e 0x2b7c3b587870f16) (w 0x5c4b7823f0036 0x36413e86470d8a 0x13dc27c861d001e 0x26200bca8f0026)) (q (w 0x64400dc295047e 0x80203ec2710cf2 0x32c57587530a9e 0x9c4323867900fa) (w 0x644009861d01b2 0x5c04cca8f023e 0x3094046870281df 0x3bc0ab871f02b6))) (q (q (w 0x3be13a80170026 0x1c2c03f808d1849 0x13dc00780ef02b6 0x5e13a80170026) (w 0x23656480990eed 0x15243838b7700d1 0x1f42034c5a30146 0x1ec04e87b10116)) (q (w 0x1a410181f1157a 0x18740ba86ed0042 0x56c27d81e5000a 0x7e014801e80d3) (w 0x1ec43e8897901ba 0xa627d8005001e 0xa40b380cb0035 0x4c00b87b900d2)))) (q (q (q (w 0x118c32384f90f56 0x9f4362883f001e 0x13dc04682710cf2 0x120a00dc00f0f12) (w 0x103410e8af7014e 0x1d4c0c5820103fe 0x1874001800f0036 0x1c0a00bc0170026)) (q (w 0x5440ad8739003e 0x1dac0ab871f01ba 0x4c002800f002e 0x203c376810a802f) (w 0x98406e847d0526 0x28a00bc0170576 0x2b0c241807b18be 0x1413e883f001e))) (q (q (w 0x5c27d81750026 0x7e0ab871e8037 0x6e3a986ed0035 0x6c14a823f01d1) (w 0x13dc1388679003e 0xc546401b802e 0x1f400f40298c3a 0x4c014801b1592)) (q (w 0x59c00f401b802e 0x1d4c56480d90c8e 0x6c54780cb002e 0x4c30e80031156) (w 0x4e13a801b0042 0x32406089810b65 0x191c35386b10da6 0x2a3c1f780d904d2))))) (q (q (q (q (w 0x2c06e8295047e 0x1cd200bc1910a4e 0x92c2d9401b82ae 0x1b04335851f0b5a) (w 0x324060863f0c7a 0x1ac4353864707de 0x9ec13486d301b2 0x149c00982d70016)) (q (w 0x63c13a80170036 0x2e27c87ab151e 0x14742a48c050cbd 0x172411f85af033a) (w 0x30943de8295052e 0x1c9c499826101ba 0x9a436c86d302ae 0x187400587bf04ae))) (q (q (w 0x13dc13a8191031e 0x1874637889a8017 0x4c0c882e107f2 0x27c24140178016) (w 0x16400a80dd002e 0x2c11983f911f2 0x14001800f0322 0x18cc03f400b8026)) (q (w 0x36435387ab1586 0x3c29082550f9a 0x13e427b80cb01ba 0x5627d800b0026) (w 0x3c50c89331759 0x61a00bc0150026 0x543c48293052e 0x78c2d0401b801e)))) (q (q (q (w 0x86002861d003f 0x5c0108cc50035 0x61a00dc00f0f12 0xa5c3c4801b0406) (w 0x5600a800f0526 0x7740f8809d1579 0x97c33480050406 0x28c55e401b89f6)) (q (w 0x97c334800503e2 0x14051402189f6 0xa400f86fe8053 0x1bb400e801b0042) (w 0x1874007801502ea 0x5c00581e5000a 0x1c411784ea802b 0x2a3c3eb820100c2))) (q (q (w 0x62c30e83fd0382 0x36434e80150ea6 0x13dc00584f90026 0x20464b82ce802f) (w 0x1eac31983550196 0x62c30e8a8f0f72 0x1a9c3e680150ea6 0x13e4290825501b2)) (q (w 0x4c00b84f70016 0xb6c01f82dc8017 0x1e8415087228027 0x5e2518368802b) (w 0x42a00dc4fb111d 0xaac06c401d81da 0x43c56c401f8656 0x1e0c08f876a8043)))))))) (q (q (q (q (q (q (q (w 0x87c4728ce68053 0x33545fa866c807f 0xc0c0ea81fb02ea 0x239c18d8173052e) (w 0x1d8c294861d10b2 0x333c413803f001e 0x13f427c849d00ae 0x34cc24e403f8a02)) (q (w 0x8c4069403f807e 0x87c03183ba80af 0x238453940598eb6 0xd72030cb9108d2) (w 0x5a450e822d106a 0x27541ef846708d2 0xfc1e788230afe 0x1a61508a0c80c7))) (q (q (w 0x1f614882590709 0x2e02040c41d0779 0xc6c0d282f10606 0x2ca045ca730432) (w 0x23a42038225047e 0x2c0c381831b0116 0x29cc17883070432 0x1d8c0aa80cd00c2)) (q (w 0x20411b872d001e 0x268a030cd330f86 0x300a040c3bd083a 0x1f43348b6d136e) (w 0x2614415806704be 0x13445d580c509a6 0xfc251816314ba 0x1cb40568abd001e)))) (q (q (q (w 0x1d4c040875b046e 0x5e402a406780c2 0xe6c1cc8a0d0a9a 0x1c4c13f82810152) (w 0x55406683d70e0e 0x36434e82a1068a 0x2af4211825f0cea 0x112c23483b30ba2)) (q (w 0x19c28a851713aa 0x20411b875b015a 0xfc39680610ea6 0x111202ac00f0ec6) (w 0xd6c45181950046 0x2c0452e816306a2 0x145425f8519015a 0x154199803f08d6))) (q (q (w 0x10fc67c83d68047 0x29fc17b820500c3 0x594044808317d2 0x145430680cb1866) (w 0xfc523846b0a32 0x3c3b180550046 0x15401f80231872 0x15602180548047)) (q (w 0x1d1a033c0231101 0x8c089806700aa 0x106202acccf0047 0x1e22033c7b30186) (w 0x107447c407d8046 0x245a011c7af0046 0xdbc3c7408180f2 0x23625987108107))))) (q (q (q (q (w 0x29404e818500cd 0x9d4417405b80b6 0x8c02a4067854e 0x10c144402380fa) (w 0x6bc2a240439a66 0x10c67140558346 0xfc3d5404399ae 0x218a04cc45500fb)) (q (w 0x9dc302409d82d6 0x27a052c2af013f 0x112c052409f84de 0x29e196845c814b) (w 0x1e8421c83ef0192 0x116c22880f10f7a 0x1ccc4db87348153 0x128c27d818f0152))) (q (q (w 0x191c22580050a36 0x13dc06c86b10d4e 0x2a601f87ab0132 0xa601483690f05) (w 0x1d8c5f78a290e71 0x3c16182bf11c2 0x97c33a84a30052 0x1312014c03f0f56)) (q (w 0x1e0c0b9809d0042 0x3c0058039014a 0x1428d84a3031e 0x1eac06c86b10896) (w 0x2a404c84f7007e 0xbac16586e68043 0xda45cf807e8073 0x8fc04f8039021e)))) (q (q (q (w 0xa40108763044a 0x13dc0c78157029a 0x146c251803f0f56 0x2a42258099000a) (w 0x8639680f301e2 0x3c14f88bf11f1 0xda014c4f70056 0x29c02f4037847e)) (q (w 0x1ac40bf80c907d6 0x23b411f86470d4e 0x2cf4266822501b2 0x20c0a6800f0e9a) (w 0x63c27b87bd0f42 0x146c251802109f6 0x3c42258099000a 0x1eac228845b01e6))) (q (q (w 0x55c13a4039807e 0x21e403c8afc8107 0x128c3bb811f12b2 0x1ac432380050a36) (w 0xe3c514409d81b2 0x2963b58739013f 0x128c08f808112b1 0x191c22580050a36)) (q (w 0x20612280d90d62 0x112c03f809f0e81 0x8404c84f70056 0x27c0408a8e813f) (w 0x20c3b18225014a 0x3c42258157029a 0x1eac228845901e6 0x26427b802b007e)))))) (q (q (q (q (q (w 0x2972040c0390042 0x1428d88f90612 0x20401484f70056 0x112c04c80210072) (w 0xe3c567409f8c3a 0x14ac01b805e814b 0x27c2a487870ede 0xa040ba80a51132)) (q (w 0x97c13486750d86 0x3c427d8157044a 0x1d8c27b802b01e6 0x8401c80810052) (w 0xfc3d5844b0132 0xac43b040218e5a 0x252014c7590eba 0x1f0a01bc0d90206))) (q (q (w 0xf143c340398086 0x19c42640438efe 0x2b0c026804280cf 0x1ee403387dc8087) (w 0x2132026c0cf0fb6 0x1d8c3dc87dd0542 0x1f6c026800f0e4a 0x1f40c784f7007e)) (q (w 0xa8401b404d8072 0x1f43ed804d0ec6 0xefc00787250042 0x64489404d807e) (w 0x136026872c8033 0x2e0c14f80df0479 0x19e015803f02e6 0x39c18a80e31319)))) (q (q (q (w 0x102a03ecb8302e6 0xfc3d58021019e 0xfac1ea407f80fe 0x9a435180818852) (w 0x840b9807d0e4a 0x134015803f0f56 0x11e40ed892c80fb 0x12a032c0650a36)) (q (w 0x1942848a5d0106 0x584241800500fa 0x13403f802b13da 0x12c27b89ec8097) (w 0x13ec06780428097 0xfc3d58021167e 0x102c24040438096 0xa413480d10d46))) (q (q (w 0xc0c57789aa8053 0x1346a8814d0e82 0xb9c20584f70086 0x1d8c068804d0042) (w 0xfc021800f0f56 0x13ec0148039031e 0x1eac010803909ee 0xa601f8043001e)) (q (w 0xf540b983030a75 0x9a4351842907d6 0x1eac3b180d10042 0xac01f8043001e) (w 0x13401c84f70052 0x35c4d640218e5a 0x1ec1a081f08053 0x51c00b851a8087))))) (q (q (q (q (w 0x1a9c075805f0896 0x28d200bc3ef01b2 0x191c06482f70536 0x36435883ef0d4e) (w 0xe6425583c08097 0x18d414d869f0916 0x52406c86b10d3a 0x1e2414d815b146a)) (q (w 0x304195832d0652 0x1ac435386470192 0x162c54783ef01b2 0x5c0c787dd0a0a) (w 0x333c002803f0f56 0x5d40218752809b 0xcac3e68add0692 0x5c193804d151e))) (q (q (w 0x2c12f86690c3a 0x13ec01f87ab1572 0x13dc3dc8ccf000a 0xcb414d4043999e) (w 0xd3406c86a70c66 0x46454783ef0816 0x146c25183690916 0xfbc00b840b0896)) (q (w 0x1eac3ee80d90d62 0x5e002818f007e 0x1d8c06b804d8f72 0x13dc01f87ab0086) (w 0x2c3264043999e 0x19627d803f0c3a 0x10a03ec8e50041 0x10c294885f05de)))) (q (q (q (w 0x5c3b8407f8042 0xbdc3b180d70686 0xe427b807d00fe 0xfc021800f0f56) (w 0x209c1c3804c802f 0x1d8c06b8021002e 0xfc021800f0f56 0xab4071828e802f)) (q (w 0x10e00b8021031a 0x240e681f9109d 0x13c58c80930cca 0x18740c68173042a) (w 0x86c035404d802e 0x2cc016404d809a 0x63c27b80170042 0xadc171402d8072))) (q (q (w 0x48c56c8a5900ce 0x63c010800b0242 0x13e00b803909ee 0x10c01c804d00c9) (w 0x932021c2750f5e 0x10c13584dd0576 0xe400b802100ca 0x146c22580808087)) (q (w 0x1eac01c8005002e 0xa943ed404d807e 0x1f7412f86850fae 0x154c3c48039031e) (w 0x142518a5d0696 0x63c5c7885311f2 0x2dc66540658072 0xfac0bf825b015e))))))) (q (q (q (q (q (q (w 0x134225805d0852 0x23e40c780050a36 0xfc3d58039002e 0x1a9c06b806500cf) (w 0xfc3d5876301b2 0xd2c04e87b880cb 0x11f428d8a5d151e 0x843b180d700ca)) (q (w 0x23e401f87ab000a 0x132032c03909ee 0x5c01083830196 0x2402d87ae809b) (w 0x43c66580bf01fe 0x191c005802115d6 0x1e2406c86a7009a 0x19427b80430ea6))) (q (q (w 0x1428d818f11f2 0x106459340098072 0x32c4e081730aea 0x146c492804d0012) (w 0x14010855314ba 0x19406c86a711f2 0x1dda026c039031e 0x354510405b82ce)) (q (w 0xd2c3dc805b028e 0xfc3d584a314ba 0x191c5c786ad11f2 0x1d4c01c84f701b2) (w 0x20f2035c0650086 0x2704597854502ea 0x146c004890b0196 0x97c334804d00d6)))) (q (q (q (w 0x8401f861d00f6 0x1e2400584fb000a 0x19402187530072 0x2601c84fb0f36) (w 0xaec28d824d00a1 0x2423e826b09ba 0x1400b802100ca 0x74a004c039031e)) (q (w 0x63c00b84cd0bd2 0x17401a400b8072 0x38c01ac00b0a36 0x1427b8017005a) (w 0x23e42908039031e 0x2d4083402d8012 0x9e4139820f062e 0x2c28484cd04da))) (q (q (w 0x35c290806703a6 0x364353802d0ec6 0x23e401f87ab0042 0xe40c784f7002e) (w 0x171c0f5400b8012 0x128c29087dd03a6 0x84005847d0a36 0x2e3c4298017000a)) (q (w 0x2601c818f0012 0x90c193887114b1 0x154c52e851b0896 0x13c3b1818f000a) (w 0x1eac01c88f90012 0x1e4510400b807e 0x60c2ad8c7c805b 0xb40a48a59011a))))) (q (q (q (q (w 0x35c30e837706be 0x1a743238b8f0d5a 0x13c3b184f701b2 0x1eac01c88f90012) (w 0x50a016c34b007e 0xb40198a590436 0x1401084a314ba 0xb601c800911f2)) (q (w 0x35c0de88a5006d 0x90c1938a5900aa 0x2c016851b0896 0x240278763000a) (w 0xe401f87ab11f2 0xba452b861d002e 0x15402e81fb02fe 0xfac52c816f0306))) (q (q (w 0x24941218ac1064e 0x2c016851b0896 0x1a9c00280210c3a 0x13c3b1818f01b2) (w 0xe400b88f90012 0x248a005c03f0f56 0xca419687b9023a 0x24941218ac106f2)) (q (w 0x36435380210896 0xfc3d5803909ee 0x15140588aa0805b 0x6e40ba832714be) (w 0xd7c19d81f1011a 0x1a7427d861d0dfe 0x154c12f866901b2 0xde01c818f000a)))) (q (q (q (w 0x10e010826f16d5 0xe400281db0311 0x1a9414b801c809b 0x8fc2ad83ff044a) (w 0x2b8c026817f02e6 0xcc02185e90616 0x146c2668a5d006e 0x1ec575810f005a)) (q (w 0x14010800b0ea6 0x63c06c864701ae 0x24027876309ee 0x1eac01c801711f2) (w 0x2e01c8a8f007e 0x13dc00b83970069 0x148401c818f000a 0x14a002c8f90016))) (q (q (w 0x23e400282f50056 0x5c01c800909ee 0xaf42ae8332800b 0x1d4c450852902e6) (w 0xbdc1eb8aeb00e2 0x36432380210c3a 0xfc3d580d709ee 0x2a3c002800f0ec6)) (q (w 0x2b2401c40098072 0x2403e875300b6 0x1eac06b80d90c8e 0x140078763007e) (w 0xcca004c039151e 0x1401082f119f6 0x261d380058012 0x1e22580070891)))))) (q (q (q (q (q (w 0x3aa005c4d314d9 0x1afc35b863d065a 0x2e406480c10a3e 0x1a9c35885c900ea) (w 0x97c06c877d101a 0x1dec381871f017a 0xc7200bc3ef0eda 0x52c1a6800d089e)) (q (w 0x2034575805f0816 0x1ac4248837b04be 0x361b483ef01b2 0x23e43d78c390e59) (w 0x1e24667800502ae 0x86002861e803b 0x2d9414681291195 0x1425f85170a2a))) (q (q (w 0xb608082a88057 0x15ac0bf816f00b9 0x124560854507d6 0x8fc6058175066a) (w 0x9a411286a70c86 0x112c2c180d701b2 0xd6002842e8067 0x10b201bc00518c5)) (q (w 0x7e195801f0912 0x5f201fc1c70ed9 0x24fc46c4043833e 0xa0a026c0050a2a) (w 0x91c5f781170086 0x12440b87108087 0x140ec8420809f 0x142c1804e80a3)))) (q (q (q (w 0x14e1fb87a0809f 0x141e78b010a6d 0x384225804880ab 0xa40ba85830a8e) (w 0x1eac13486431572 0xe400787630046 0xfbc202405b8eee 0x35c193804900be)) (q (w 0xa40ba854680bb 0x102a032cab90b06 0x1740328771000e 0x1eac134864301ae) (w 0x1e00787630046 0x35c1938bb300bd 0x3c3b180230f56 0xbdc225841e80bb))) (q (q (w 0x25dc006840b07a2 0x19443e877b0ee2 0x190c02d800700ba 0x1d8c06b852704d2) (w 0x160c01187ab001e 0x2ad2003c0050ea6 0x231400280e111b2 0x1ce2006c0070072)) (q (w 0xf43b8877d08c2 0x35c06c83d70d62 0xe4197805105ee 0x1eac3a98007001a) (w 0x1e00787630046 0x87c109804702e5 0x162006c31b0432 0xf600682c703e6))))) (q (q (q (q (w 0xbf2023c0850229 0x146a8870b0122 0x1aa432488b480b3 0x1eac06b844b1456) (w 0x17608f87630046 0x6da032c0051559 0x9c03284a3050e 0x1d8c01187ab00ba)) (q (w 0x24439c4067801e 0x1c0c0aa814f0e3e 0x19c02c406b800a 0x1c023806b00b6) (w 0x16ea033c0390b06 0x1d6007870b00a2 0xad411b82c70585 0x1d402e802700ca))) (q (q (w 0xe4023806b00ce 0x3c2c1800700b6 0x19a444f81ee800f 0x79c16d402784be) (w 0x147c13285ae808f 0x296c3608047004e 0x1924014817902ee 0x52408b86430da6)) (q (w 0x184134825f044a 0x1d8c06b8527048e 0x1c01187ab001e 0x2b041bd80aa804f) (w 0x90c2738329065a 0x11e02080d90d4e 0x181412485c707e9 0x109419682c70002)))) (q (q (q (w 0x11c48a844b0892 0x36434e83cb0082 0xed40a9806d00c2 0x1db43bc8cf90ee6) (w 0x3c3b180d7004e 0x600380230f56 0x91c11282970019 0x1eac007876301ae)) (q (w 0x172400c400d8046 0x112403682b30efa 0x1db43bc87730ef6 0x3c3b18023001a) (w 0x113401d400d800e 0x1dcc01f840b0232 0x4030876d19f2 0x3c3b180d7004e))) (q (q (w 0x600380230f56 0x1d4c189803d0019 0x39438f40018002 0x1eac02680890896) (w 0x3600787630046 0x5d42a4832706f9 0x1c0c0f882cd0966 0x400680199532)) (q (w 0x9c67c87790eda 0x36434e82570d8e 0xee003825f0cd2 0x4642278353002d) (w 0xec3b8840b178a 0x18406c869d0d4e 0x3c3b180d70a4e 0x1db400080230f56))))))))) (q (q (q (q (q (q (w 0x1dec0038cf90ef2 0x31641c64017804e 0x1de201dc005009a 0xec17b40198032) (w 0x1a74334801903b2 0x95c06c825f0d8e 0x1db467c801700c2 0x3c3b180d7004e)) (q (w 0x400380230f56 0x29cc39e4017800a 0x112c28c83b30736 0xc6c008821907b6) (w 0x46c14b80290086 0x1a7432181490222 0x3641348343044a 0x1d4c01187ab01ae))) (q (q (w 0x140078763048e 0x145c48383e28023 0x149c0084019800a 0x1e00b8001000e) (w 0x53c38f88e50e71 0xec3bd401182aa 0xbdc1b4400d801a 0x112c28a8c370946)) (q (w 0xa5c00684470ee2 0x1c00887030aba 0x35c00080170ea6 0x8c3d5800f0ec6) (w 0x1b0422b4001800a 0x45c52d81bb0c7a 0x91c1a1801305b6 0x97c32482690da6)))) (q (q (q (w 0x91c06b822502f2 0x1eac13486430052 0x1e00787630046 0x1c3a98221011d) (w 0x190c324802902ea 0x8c3d5826904be 0x149c0078763048e 0x10d2006c0010afa)) (q (w 0x534381873907c2 0x4e1d5871f02aa 0x29743be832d0095 0x20ac28a80970eda) (w 0x17c225834d1046 0x1d8c06b85270816 0x4c3b883ef001e 0x1eac00680010072))) (q (q (w 0xca000c0050046 0x21f449288d109d2 0xb4070844b0092 0x160c3b180230f56) (w 0x112c619400d801e 0x1c4039804f0e22 0x1d8c06b83b707ae 0x343a980230f56)) (q (w 0x3601c800f0002 0xbc0878b650665 0x4e01187ab01ae 0x12fc2988bf715d5) (w 0x35c00983730112 0x36432387530002 0x1d8c01187ab0072 0x1e6a000c00d001e))))) (q (q (q (q (w 0x191c06b83b715d6 0x4e01187ab01b2 0x5e17b8aeb0a61 0x1d4c00680010025) (w 0xcca000c00f0ec6 0xf5c03888a1004a 0x161406b88e505ee 0x8c3d580451006)) (q (w 0x3601c800f0ec6 0x92013c5850115 0xbdc11b83d71312 0x200c022800d004e) (w 0x1d8c06b80010b0a 0xe401187ab001e 0x63bb800512ea 0x1d8c003817b0051))) (q (q (w 0x1e00780230f56 0x360bd82d906c1 0x960fe81b9063d 0x1e8400a8053010d) (w 0x1c0a00ac79d0f32 0x2dc44ac40118022 0xd2c251807906ce 0x163c00c811f0192)) (q (w 0x35c47d8d51002a 0x1a9c32380230f56 0x95c36c80d90d62 0x2ec3814019800a) (w 0x34a013c7750eda 0xa6044803b043e 0x12fc1cf8a6d1a9d 0x22403740338072)))) (q (q (q (w 0x83a01ec06b0e72 0x4c4160845f0bfa 0xcc01e8007005a 0x3842258ac107d6) (w 0x1d4c01187ab0ec6 0x19d406c86a70b0e 0x3c290803904be 0x36a016c0210002)) (q (w 0x494225830107d6 0x12fc5b2802b0a2a 0x429080d90d4e 0x1eac0168039001e) (w 0x23f2015c0050046 0xb4c47d84bd120e 0x13401d855d0052 0x162401c800f0112))) (q (q (w 0x8c0008021005a 0xac19980050056 0xf4c19c80568043 0x841d5802b046e) (w 0x1a43bd40218072 0xa63ba87790e3e 0xd43a98007041d 0x1e1e8800b0136)) (q (w 0x6c21380030ded 0xa02001c005001e 0x1d4c039841b1722 0x47c1eb80710006) (w 0xfac014800700b2 0x1a9c33a83271582 0x1eac06c825f0486 0x2ab405687fb0896)))))) (q (q (q (q (q (w 0x14843b180510122 0x40108039001e 0x249417d4003800a 0xd941c0848f155e) (w 0x128c12183270752 0xf446198a6d0896 0x8417b83d700e2 0x1ac43d5876301ae)) (q (w 0xe4007802301b2 0xc2001c0030666 0x76461b80150896 0x95c36c80031872) (w 0x8c3d580d70002 0x1401c800f0ec6 0x440138752800f 0x8c3d580010ef2))) (q (q (w 0x2af400687f28017 0x97c33a8753005e 0x2d2c4b4838a801b 0x6408f8c5d0686) (w 0x3418188e51aa2 0x1eac06b80070016 0x3c29087630046 0xc00080210072)) (q (w 0x7546214007800a 0x87c14b88950502 0x4c67c400b8aba 0x97c33a800b0ea6) (w 0x1eac06b83d700e2 0x3c3b1802305ee 0x2ba44488afa8017 0xc1413782d10362)))) (q (q (q (w 0x5c3a9855d043e 0xc0058077017a 0xf5c03880d90c8e 0x1c17b87ab01ae) (w 0x3c3b180230042 0xe00383330072 0x134c338826f05a1 0xf8411880370636)) (q (w 0x140638b01001e 0x15fc0568054800f 0x77a005c005018e 0x1eac0a487f3003e) (w 0x94008400d8046 0x2af43a985810442 0x341eb80710023 0x2c06c86a71aa2))) (q (q (w 0x1d8c58087fb000e 0x8401c800f0002 0x24d2003c0050006 0x145c00484170746) (w 0xf3c2bf80631046 0x7844f44005800a 0x28c050831b0362 0x1c400883e10462)) (q (w 0x1eac3b180d707ae 0x3c00080050046 0x1c17b80030072 0xbc4000c01d0042) (w 0x1617680008007 0x29c40b982ef0001 0xc1de4001800a 0x400e4005975a))))) (w 0xc1994001800a 0x1d0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h79 h94 h95 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573844 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1181 u95 95),(R Z2112 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z332,(R (R Z1366 u31 31) u59 59),Z2271,Z3613⟩,⟨Z611,(R u94 Z1539 94),(R u127 Z2425 127),Z3901⟩,⟨Z949,(R u98 Z1936 98),(R u127 Z2841 127),Z4068⟩⟩,⟨⟨(R u65 Z128 65),Z1217,Z2166,(R u63 Z3265 63)⟩,⟨(R Z403 u80 80),Z1404,(R Z2328 u125 125),Z3716⟩,⟨Z643,(R u98 Z1736 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3925⟩,⟨(R u18 Z985 18),Z1990,(R Z2909 u128 128),Z4112⟩⟩,⟨⟨(R u1 Z212 1),Z1236,(R Z2217 u123 123),Z3328⟩,⟨Z489,Z1436,Z2361,Z3774⟩,⟨(R u94 Z716 94),Z1792,(R Z2642 u123 123),Z3951⟩,⟨Z1051,Z2037,(R (R Z2961 u123 123) u125 125),Z4135⟩⟩,⟨⟨Z282,(R Z1286 u81 81),Z2250,Z3517⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2380,Z3866⟩,⟨(R u16 Z789 16),(R u98 Z1841 98),Z2692,Z4044⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2057,Z3004,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1190,Z2117,Z3177⟩,⟨Z345,Z1375,Z2294,Z3632⟩,⟨Z615,(R u94 Z1545 94),Z2462,Z3907⟩,⟨Z953,(R u98 Z1944 98),(R Z2855 u117 117),(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨Z172,Z1224,(R Z2193 u59 59),(R u63 Z3269 63)⟩,⟨(R u1 Z423 1),Z1414,Z2335,Z3724⟩,⟨Z653,Z1751,Z2597,Z3931⟩,⟨(R u82 Z1000 82),Z2006,Z2922,Z4118⟩⟩,⟨⟨(R u65 Z226 65),Z1251,(R Z2222 u123 123),Z3339⟩,⟨(R Z510 u66 66),Z1440,Z2365,Z3829⟩,⟨(R u16 (R u15 Z726 15) 16),(R Z1796 u97 97),Z2647,Z3957⟩,⟨(R (R Z1071 u81 81) u117 117),Z2042,Z2966,Z4139⟩⟩,⟨⟨Z289,(R u94 (R u82 Z1319 82) 94),Z2255,Z3543⟩,⟨(R Z561 u79 79),Z1490,(R u63 (R u15 Z2392 15) 63),Z3875⟩,⟨(R u16 Z796 16),Z1867,(R Z2697 u114 114),Z4049⟩,⟨Z1135,Z2063,(R Z3017 u114 114),Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1202,(R u98 Z2148 98),(R (R Z3201 u30 30) u61 61)⟩,⟨(R Z352 u79 79),(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3639⟩,⟨(R u15 Z621 15),(R u94 Z1552 94),(R Z2482 u128 128),(R (R Z3913 u53 53) u117 117)⟩,⟨Z963,Z1955,(R Z2883 u55 55),Z4078⟩⟩,⟨⟨Z184,Z1228,Z2200,(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),Z1425,Z2345,Z3739⟩,⟨(R Z667 u79 79),(R Z1770 u33 33),Z2623,Z3937⟩,⟨(R u82 Z1010 82),Z2010,(R (R Z2935 u59 59) u61 61),Z4122⟩⟩,⟨⟨(R u65 Z233 65),Z1265,Z2227,Z3463⟩,⟨Z522,Z1444,Z2370,Z3835⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z1826 98),Z2678,Z4019⟩,⟨(R u18 Z1089 18),Z2046,Z2978,Z4155⟩⟩,⟨⟨Z300,(R u82 Z1328 82),Z2259,Z3577⟩,⟨(R u16 Z572 16),(R u94 Z1529 94),(R u63 Z2399 63),Z3882⟩,⟨(R u82 Z910 82),Z1893,Z2793,Z4055⟩,⟨(R (R Z1154 u31 31) u55 55),Z2077,(R Z3092 u59 59),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1213,(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z398,Z1397,(R Z2323 u125 125),Z3683⟩,⟨(R u15 Z631 15),(R u94 Z1643 94),(R (R Z2486 u80 80) u128 128),Z3917⟩,⟨(R Z967 u81 81),(R Z1982 u55 55),Z2901,Z4108⟩⟩,⟨⟨(R Z189 u66 66),Z1232,Z2207,Z3321⟩,⟨(R u65 Z450 65),Z1429,Z2356,Z3758⟩,⟨(R u94 Z705 94),Z1780,Z2630,Z3945⟩,⟨Z1023,Z2021,Z2948,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨Z244,Z1280,Z2232,Z3488⟩,⟨Z541,Z1464,Z2376,Z3858⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 Z1837 98),Z2682,Z4038⟩,⟨(R u82 Z1109 82),Z2053,Z2995,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1334 82),Z2266,Z3591⟩,⟨Z599,(R u94 Z1534 94),(R u127 Z2414 127),Z3886⟩,⟨Z934,Z1905,(R (R Z2802 u114 114) u117 117),Z4061⟩,⟨(R Z1176 u95 95),Z2100,Z3111,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z333,(R (R Z1367 u31 31) u59 59),Z2273,Z3614⟩,⟨(R Z612 u80 80),(R u94 Z1540 94),(R Z2430 u79 79),Z3902⟩,⟨Z950,(R u98 Z1938 98),(R u127 Z2849 127),Z4069⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2170,(R u63 Z3266 63)⟩,⟨(R Z404 u80 80),Z1410,Z2329,Z3719⟩,⟨Z650,(R u98 Z1739 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3928⟩,⟨(R u82 Z997 82),Z1997,(R Z2910 u128 128),Z4113⟩⟩,⟨⟨(R u1 Z213 1),Z1242,(R Z2219 u123 123),Z3333⟩,⟨Z497,Z1437,Z2362,Z3787⟩,⟨(R u94 Z717 94),(R Z1793 u97 97),(R Z2644 u123 123),Z3952⟩,⟨Z1052,Z2039,(R Z2962 u123 123),(R (R Z4136 u53 53) u117 117)⟩⟩,⟨⟨Z283,Z1288,Z2252,Z3539⟩,⟨Z558,(R u94 Z1478 94),Z2382,Z3868⟩,⟨(R u16 Z790 16),Z1850,Z2693,(R (R Z4045 u53 53) u117 117)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2060,Z3007,Z4164⟩⟩⟩,⟨⟨⟨Z88,Z1191,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨(R Z348 u79 79),Z1381,(R Z2297 u61 61),Z3633⟩,⟨(R Z616 u80 80),(R u94 Z1546 94),Z2463,Z3908⟩,⟨Z960,(R u98 Z1948 98),Z2859,Z4075⟩⟩,⟨⟨Z173,Z1225,(R Z2195 u59 59),(R u63 Z3270 63)⟩,⟨(R u1 Z424 1),Z1421,Z2337,Z3733⟩,⟨Z654,Z1763,(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨(R u82 Z1007 82),Z2007,Z2932,(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1256 u17 17),Z2223,Z3341⟩,⟨Z512,Z1441,Z2367,Z3830⟩,⟨(R (R u15 Z750 15) u31 31),Z1799,Z2652,Z3958⟩,⟨(R (R Z1072 u81 81) u117 117),Z2043,Z2971,Z4140⟩⟩,⟨⟨Z293,(R u82 Z1322 82),Z2256,Z3560⟩,⟨(R Z563 u79 79),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3876⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1880,(R Z2699 u114 114),Z4050⟩,⟨Z1141,Z2064,Z3071,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,(R u98 Z2151 98),(R u94 Z3221 94)⟩,⟨Z386,(R (R Z1392 u95 95) u123 123),Z2303,Z3641⟩,⟨(R u15 Z622 15),Z1606,(R Z2483 u80 80),Z3914⟩,⟨(R Z964 u81 81),Z1958,(R Z2884 u55 55),Z4103⟩⟩,⟨⟨Z185,Z1229,Z2201,(R u63 Z3274 63)⟩,⟨(R u65 Z446 65),Z1426,Z2348,Z3741⟩,⟨(R Z668 u79 79),Z1777,Z2624,Z3938⟩,⟨(R u82 Z1011 82),Z2011,(R (R Z2938 u59 59) u61 61),Z4123⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2229,Z3464⟩,⟨(R u15 Z525 15),Z1445,Z2371,Z3837⟩,⟨(R u16 (R u15 Z781 15) 16),(R u98 Z1827 98),Z2679,(R (R Z4029 u53 53) u117 117)⟩,⟨(R u82 Z1103 82),Z2047,(R Z2990 u50 50),Z4156⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1329 82),Z2261,Z3578⟩,⟨(R u16 Z584 16),(R u94 Z1530 94),(R u63 (R u15 Z2401 15) 63),Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1901 u97 97) u117 117),Z2794,Z4056⟩,⟨(R (R Z1155 u31 31) u55 55),Z2091,(R Z3093 u59 59),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1214,(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z400 u80 80),Z1398,Z2324,Z3684⟩,⟨(R u15 Z632 15),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2487 u80 80) u128 128),Z3918⟩,⟨(R Z969 u81 81),(R Z1983 u55 55),Z2904,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1233,Z2209,Z3324⟩,⟨(R u65 Z452 65),Z1430,Z2357,Z3762⟩,⟨(R u94 Z707 94),Z1781,Z2632,Z3946⟩,⟨Z1025,Z2027,Z2958,Z4129⟩⟩,⟨⟨Z275,(R Z1282 u81 81),Z2233,Z3495⟩,⟨Z542,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2377,Z3859⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z1838 98),Z2683,Z4039⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2054,Z2997,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u15 Z320 15),Z1341,Z2267,Z3593⟩,⟨Z600,(R u94 Z1535 94),(R u127 Z2416 127),Z3895⟩,⟨Z935,(R u34 Z1910 34),(R (R Z2804 u114 114) u117 117),Z4063⟩,⟨(R Z1177 u95 95),Z2102,Z3112,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1186,(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨Z336,Z1369,Z2275,Z3619⟩,⟨(R Z613 u80 80),(R u94 Z1541 94),Z2435,Z3903⟩,⟨Z951,(R u98 Z1942 98),(R u127 Z2850 127),Z4070⟩⟩,⟨⟨(R u65 Z130 65),Z1222,Z2172,(R u63 Z3267 63)⟩,⟨(R Z405 u80 80),Z1412,Z2332,Z3721⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3929⟩,⟨(R u82 Z998 82),Z2003,(R Z2911 u128 128),Z4114⟩⟩,⟨⟨(R u65 Z221 65),Z1247,(R Z2220 u123 123),Z3335⟩,⟨Z498,Z1438,Z2363,Z3789⟩,⟨(R Z719 u80 80),(R Z1794 u97 97),(R Z2645 u123 123),Z3955⟩,⟨Z1057,Z2040,(R (R Z2964 u123 123) u125 125),Z4137⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2253,Z3540⟩,⟨(R Z559 u79 79),(R u94 Z1479 94),(R u63 Z2385 63),Z3873⟩,⟨(R u16 Z791 16),Z1852,(R Z2695 u114 114),Z4046⟩,⟨Z1129,Z2061,(R Z3015 u114 114),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1192,(R u34 Z2131 34),(R (R Z3199 u30 30) u61 61)⟩,⟨(R Z350 u79 79),(R Z1388 u95 95),(R Z2299 u61 61),Z3635⟩,⟨(R Z617 u80 80),(R u94 Z1548 94),Z2466,Z3909⟩,⟨Z961,(R u98 Z1949 98),(R Z2880 u55 55),Z4076⟩⟩,⟨⟨Z175,Z1226,(R Z2196 u59 59),(R u63 Z3271 63)⟩,⟨(R u65 Z434 65),Z1423,Z2339,Z3735⟩,⟨Z664,Z1764,(R (R Z2619 u55 55) u59 59),(R (R Z3935 u53 53) u117 117)⟩,⟨(R u82 Z1008 82),Z2008,(R (R Z2933 u59 59) u61 61),Z4120⟩⟩,⟨⟨(R u65 Z231 65),Z1262,Z2224,Z3445⟩,⟨(R u15 Z518 15),Z1442,Z2368,Z3832⟩,⟨(R u16 (R u15 Z778 15) 16),(R u34 Z1801 34),Z2664,Z3959⟩,⟨(R (R Z1074 u81 81) u117 117),Z2044,Z2972,(R (R Z4153 u53 53) u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),Z2257,Z3574⟩,⟨(R Z564 u79 79),(R u94 Z1527 94),(R u63 Z2396 63),Z3880⟩,⟨(R u82 Z906 82),Z1882,Z2767,Z4053⟩,⟨(R (R Z1151 u31 31) u55 55),Z2065,Z3086,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1211,(R u98 Z2152 98),(R u94 Z3222 94)⟩,⟨Z392,(R (R Z1393 u95 95) u123 123),Z2307,Z3644⟩,⟨Z628,(R u16 Z1623 16),(R (R Z2484 u80 80) u128 128),Z3915⟩,⟨(R Z965 u81 81),Z1971,Z2891,Z4104⟩⟩,⟨⟨Z186,Z1230,Z2203,Z3317⟩,⟨(R u65 Z447 65),Z1427,Z2349,Z3745⟩,⟨(R Z670 u79 79),Z1778,Z2626,Z3939⟩,⟨(R u82 Z1012 82),Z2019,Z2946,Z4124⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2230,Z3465⟩,⟨(R u15 Z530 15),Z1446,Z2374,Z3847⟩,⟨(R u16 (R u15 Z782 15) 16),(R u98 Z1828 98),Z2680,Z4030⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2051,Z2992,Z4157⟩⟩,⟨⟨(R u15 Z309 15),(R u94 (R u82 Z1331 82) 94),Z2262,Z3579⟩,⟨Z594,(R u94 Z1532 94),(R u63 (R u15 Z2402 15) 63),Z3884⟩,⟨Z917,(R (R Z1903 u97 97) u117 117),Z2795,Z4059⟩,⟨Z1161,Z2093,(R Z3094 u59 59),Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1215,(R u98 Z2161 98),(R u127 Z3260 127)⟩,⟨(R Z401 u80 80),Z1400,(R Z2325 u125 125),Z3686⟩,⟨(R u15 Z633 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2488,Z3923⟩,⟨Z970,(R Z1984 u55 55),(R Z2906 u128 128),Z4110⟩⟩,⟨⟨(R Z191 u66 66),Z1234,Z2211,Z3325⟩,⟨Z455,Z1432,Z2358,Z3763⟩,⟨(R u94 Z714 94),Z1789,Z2633,Z3949⟩,⟨Z1037,Z2030,(R (R Z2959 u123 123) u125 125),Z4131⟩⟩,⟨⟨Z276,(R Z1283 u81 81),Z2235,Z3496⟩,⟨Z546,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2378,Z3860⟩,⟨(R u16 (R u15 Z786 15) 16),(R u98 Z1839 98),Z2690,Z4040⟩,⟨(R u82 Z1114 82),Z2055,Z2998,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u59 59),Z2268,Z3594⟩,⟨Z601,(R u94 Z1536 94),(R u127 Z2420 127),Z3896⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R u127 Z2837 127),Z4064⟩,⟨(R Z1179 u95 95),Z2106,Z3113,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1189,(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z342,Z1370,Z2276,Z3620⟩,⟨(R Z614 u80 80),(R u94 Z1542 94),Z2456,Z3906⟩,⟨Z952,(R u98 Z1943 98),(R u127 Z2852 127),Z4073⟩⟩,⟨⟨Z139,Z1223,(R Z2191 u59 59),(R u63 Z3268 63)⟩,⟨(R u1 Z420 1),Z1413,Z2333,Z3722⟩,⟨Z652,Z1746,Z2594,Z3930⟩,⟨(R u82 Z999 82),Z2005,Z2912,Z4115⟩⟩,⟨⟨(R u65 Z225 65),Z1248,(R Z2221 u123 123),Z3337⟩,⟨(R Z509 u66 66),Z1439,Z2364,Z3826⟩,⟨(R u16 (R u15 Z725 15) 16),(R Z1795 u97 97),(R Z2646 u123 123),(R (R Z3956 u53 53) u117 117)⟩,⟨Z1063,Z2041,Z2965,Z4138⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2254,Z3542⟩,⟨(R Z560 u79 79),(R u94 Z1481 94),(R u63 Z2390 63),Z3874⟩,⟨(R u16 Z794 16),Z1854,(R Z2696 u114 114),Z4048⟩,⟨Z1130,Z2062,(R Z3016 u114 114),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1200,(R u98 Z2145 98),(R (R Z3200 u30 30) u61 61)⟩,⟨(R Z351 u79 79),(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3637⟩,⟨Z618,(R u94 Z1551 94),Z2472,Z3912⟩,⟨Z962,(R u98 Z1950 98),(R Z2881 u55 55),Z4077⟩⟩,⟨⟨Z176,Z1227,Z2197,(R u63 Z3272 63)⟩,⟨(R u65 Z440 65),Z1424,Z2341,Z3737⟩,⟨(R Z666 u79 79),(R Z1769 u33 33),Z2621,Z3936⟩,⟨(R u82 Z1009 82),Z2009,(R (R Z2934 u59 59) u61 61),Z4121⟩⟩,⟨⟨(R u65 Z232 65),Z1264,Z2226,Z3462⟩,⟨(R u15 Z519 15),Z1443,Z2369,Z3833⟩,⟨(R u16 (R u15 Z779 15) 16),(R u34 Z1802 34),Z2665,Z3960⟩,⟨Z1076,Z2045,Z2977,Z4154⟩⟩,⟨⟨(R Z298 u66 66),(R u94 (R u82 Z1325 82) 94),Z2258,Z3575⟩,⟨Z565,(R u94 Z1528 94),(R u63 (R u15 Z2398 15) 63),Z3881⟩,⟨(R u82 Z907 82),Z1887,Z2768,Z4054⟩,⟨(R (R Z1153 u31 31) u55 55),Z2076,Z3087,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1212,(R u98 Z2154 98),(R u94 Z3223 94)⟩,⟨Z395,Z1394,Z2320,Z3651⟩,⟨(R u15 Z630 15),(R (R Z1628 u30 30) u31 31),(R (R Z2485 u80 80) u128 128),Z3916⟩,⟨(R Z966 u81 81),(R Z1979 u55 55),Z2897,Z4105⟩⟩,⟨⟨Z187,Z1231,Z2205,Z3318⟩,⟨(R u65 Z449 65),Z1428,Z2351,Z3756⟩,⟨(R u94 Z703 94),Z1779,Z2627,Z3944⟩,⟨Z1021,Z2020,Z2947,Z4127⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2231,Z3467⟩,⟨(R u15 Z531 15),Z1447,Z2375,Z3854⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z1836 98),Z2681,Z4035⟩,⟨(R u82 Z1108 82),Z2052,Z2994,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨Z310,(R u94 (R u82 Z1332 82) 94),Z2265,Z3589⟩,⟨Z595,(R u94 Z1533 94),(R u127 Z2411 127),Z3885⟩,⟨Z922,(R (R Z1904 u97 97) u117 117),(R (R Z2801 u114 114) u117 117),(R (R Z4060 u53 53) u117 117)⟩,⟨Z1162,Z2096,(R Z3096 u59 59),Z1162⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1216,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z402,Z1401,(R Z2326 u125 125),Z3689⟩,⟨(R u15 Z634 15),(R u98 Z1735 98),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3924⟩,⟨(R u18 Z972 18),Z1987,(R Z2907 u128 128),Z4111⟩⟩,⟨⟨(R u1 Z211 1),Z1235,Z2214,Z3327⟩,⟨Z486,Z1433,Z2359,Z3773⟩,⟨Z715,Z1790,(R Z2641 u123 123),Z3950⟩,⟨(R (R Z1046 u17 17) u53 53),Z2031,(R (R Z2960 u123 123) u125 125),Z4132⟩⟩,⟨⟨Z277,(R Z1285 u81 81),Z2242,Z3505⟩,⟨Z547,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2379,Z3861⟩,⟨(R u16 (R u15 Z787 15) 16),(R u98 Z1840 98),Z2691,Z4041⟩,⟨(R u82 Z1115 82),Z2056,Z3003,Z4162⟩⟩,⟨⟨Z330,(R (R Z1364 u31 31) u59 59),Z2269,Z3596⟩,⟨Z606,(R u94 Z1538 94),(R u127 Z2422 127),Z3900⟩,⟨Z948,(R u98 Z1932 98),(R u127 Z2840 127),Z4067⟩,⟨(R Z1180 u95 95),(R Z2111 u97 97),Z3117,(R Z1180 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
