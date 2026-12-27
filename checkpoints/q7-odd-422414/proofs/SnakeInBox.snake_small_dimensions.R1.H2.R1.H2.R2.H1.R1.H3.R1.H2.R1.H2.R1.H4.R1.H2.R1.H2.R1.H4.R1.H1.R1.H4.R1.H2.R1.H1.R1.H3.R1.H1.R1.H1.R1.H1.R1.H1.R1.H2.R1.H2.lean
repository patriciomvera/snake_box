import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2456094 : Store4 := (node (node (node (node (node (lf 155659) (lf 4094124061) (lf 12986944728738332016672) (lf 3359083)) (node (lf 48930482233367) (lf 14564335817) (lf 129207784521898) (lf 10200834072)) (node (lf 1482921) (lf 114912858316945) (lf 1121530463204868280) (lf 1425509)) (node (lf 3825639445) (lf 51133398212635) (lf 3359031) (lf 15435874405))) (node (node (lf 13490135177) (lf 516127) (lf 133056612303075) (lf 3359091)) (node (lf 50029859659795) (lf 129206509478091) (lf 202317388120144) (lf 10469269532)) (node (lf 12416524455) (lf 1744981) (lf 2072825) (lf 133053121708086)) (node (lf 31339772698647) (lf 53332555817045) (lf 3178821) (lf 138554169589866))) (node (node (lf 113811198713999) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3375485)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 133605831098546) (lf 1425438)) (node (lf 15906349229) (lf 14564352199) (lf 3514795) (lf 15033172035)) (node (lf 66524279136281) (lf 123709890977949) (lf 3457359) (lf 66524279136281))) (node (node (lf 5570453523) (lf 1646791) (lf 136904835915945) (lf 1179683)) (node (lf 6509830175) (lf 114912858300615) (lf 139104664576213) (lf 12482723875)) (node (lf 63225610002451) (lf 16711885013) (lf 3227941) (lf 138552290541646)) (node (lf 33539064487963) (lf 9298167940976811278492) (lf 3408225) (lf 33539064487963)))) (node (node (node (lf 1237129) (lf 4094074909) (lf 15101304993) (lf 3506539)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 8389501005) (lf 10201096216)) (node (lf 1876149) (lf 123709085556881) (lf 68727329235005) (lf 16241770610)) (node (lf 12416622771) (lf 12765570287955624935450) (lf 3211577) (lf 16241279077))) (node (node (lf 5033287691) (lf 516157) (lf 893029) (lf 3178869)) (node (lf 85232590957988797898440714) (lf 128656686547147) (lf 63228563054643) (lf 10469531676)) (node (lf 15637749897) (lf 6241853525) (lf 3162371) (lf 113262180548666)) (node (lf 11437260579116744491030) (lf 68725718605909) (lf 3342661) (lf 11437260579116744491030))) (node (node (lf 720655664502898824) (lf 1745101) (lf 127558852821190) (lf 3473789)) (node (lf 18144022454295) (lf 14027432077) (lf 66528306159669) (lf 13825064990)) (node (lf 11745444006) (lf 118761350283414) (lf 3244303) (lf 15704342595)) (node (lf 11511308765289750364184) (lf 121510733389981) (lf 3293523) (lf 11511308765289750364184))) (node (node (lf 116560313385109) (lf 1892551) (lf 58830516477995) (lf 13825605710)) (node (lf 6509830169) (lf 114363102478478) (lf 66528306077785) (lf 1876003)) (node (lf 92487031319405306755432466) (lf 15101272217) (lf 3162407) (lf 126458467762266)) (node (lf 11584834534455804051482) (lf 6510338127) (lf 3539297) (lf 11584834534455804051482)))) (node (node (node (lf 1368207) (lf 103916399665309) (lf 1859683) (lf 3285391)) (node (lf 1269787) (lf 58829979639883) (lf 1135037413930598604) (lf 10201374744)) (node (lf 161635054706722) (lf 63228026200147) (lf 1711436585662906428) (lf 12214362166)) (node (lf 12685090997) (lf 121510733373595) (lf 3277117) (lf 16912449637))) (node (node (lf 95118293082253) (lf 499745) (lf 1941733) (lf 3375481)) (node (lf 14631256219) (lf 5436448843) (lf 1666395090623021106) (lf 10469810204)) (node (lf 1342130965958639626) (lf 14564368595) (lf 3260675) (lf 15369453626)) (node (lf 101167352135830) (lf 68725987057741) (lf 3342663) (lf 101167352135830))) (node (node (lf 936836693155233928) (lf 1630279) (lf 127008761233574) (lf 3408255)) (node (lf 86441664369572614550798350) (lf 1695823) (lf 68727597867061) (lf 1875998)) (node (lf 96218677297294) (lf 66526963769429) (lf 3490077) (lf 119860592590926)) (node (lf 136901614297257) (lf 139103322218701) (lf 3359067) (lf 136901614297257))) (node (node (lf 30238650343447) (lf 7047028807) (lf 1630361895557480490) (lf 1876112)) (node (lf 123705863905425) (lf 53331750412365) (lf 1693419988130267192) (lf 16643981347)) (node (lf 133603213631667) (lf 123709622493337) (lf 3162411) (lf 138553095848026)) (node (lf 103916399583387) (lf 6375989279) (lf 3359079) (lf 103916399583387)))) (node (node (node (lf 1630375) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 50029859676187) (lf 99739700883462732043010058) (lf 7315726417) (lf 133051108442136)) (node (lf 12282355879) (lf 16309199059) (lf 16980353213) (lf 12214640694)) (node (lf 9002857885867424759956) (lf 120960977551514) (lf 3440961) (lf 136354877866086))) (node (node (lf 43432789794827) (lf 614467) (lf 57731273482279) (lf 3506553)) (node (lf 121506572230805) (lf 5436448781) (lf 134156727894226) (lf 133051376877596)) (node (lf 129205167055019) (lf 14832836821) (lf 3350935) (lf 136351925076026)) (node (lf 1515577) (lf 105181121517887267174711324) (lf 3293515) (lf 1515577))) (node (node (lf 3422740499) (lf 13893181639) (lf 66527500755017) (lf 3539327)) (node (lf 2214846493) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 16643981342)) (node (lf 32439150206995) (lf 66526963769369) (lf 3490079) (lf 126457662455886)) (node (lf 833265998702641304) (lf 139103053652125) (lf 3244381) (lf 833265998702641304))) (node (node (lf 1253527) (lf 14027399367) (lf 129207851638955) (lf 16644178040)) (node (lf 417827) (lf 6510223439) (lf 16712016089) (lf 1425475)) (node (lf 3825639475) (lf 1794139) (lf 3326251) (lf 128657893703776)) (node (lf 103366643761306) (lf 53332555735073) (lf 3506535) (lf 103366643761306))))) (node (node (node (node (lf 548875) (lf 8389107771) (lf 123709890961617) (lf 3391851)) (node (lf 119307280490633) (lf 15638077641) (lf 1941613) (lf 11678187544)) (node (lf 1876137) (lf 123709085573321) (lf 2072701) (lf 1876142)) (node (lf 7852204085) (lf 50033349713947) (lf 3408183) (lf 15436914790))) (node (node (lf 110511187435657) (lf 4228341815) (lf 1876069) (lf 3391859)) (node (lf 32437673615371) (lf 129207314784459) (lf 1990771) (lf 11678220316)) (node (lf 11342766217) (lf 5973385299) (lf 2072801) (lf 136351656640566)) (node (lf 11437260579666835947558) (lf 53332555817037) (lf 3195205) (lf 136355683172466))) (node (node (lf 13892968591) (lf 1679561) (lf 128108608643271) (lf 3391869)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 2007157) (lf 12214255646)) (node (lf 15906218125) (lf 14564352151) (lf 3547567) (lf 827459)) (node (lf 3825639449) (lf 139103053766869) (lf 3490127) (lf 3825639449))) (node (node (lf 46732801122323) (lf 15503843527) (lf 1117020815994978472) (lf 1425552)) (node (lf 2214830105) (lf 114912858300559) (lf 9150688575524852891828) (lf 13825064995)) (node (lf 63225878437907) (lf 14564368537) (lf 3260709) (lf 123159932829786)) (node (lf 33539064422427) (lf 9298154428528259072156) (lf 3440993) (lf 33539064422427)))) (node (node (node (lf 1368201) (lf 8389107765) (lf 15101272273) (lf 3539307)) (node (lf 7969822190145161576596) (lf 1663051) (lf 13429788191944845590604) (lf 113259898847256)) (node (lf 125356406571176) (lf 123709085524113) (lf 68726792364093) (lf 16644423800)) (node (lf 12685058227) (lf 12765570287405265141786) (lf 3359035) (lf 16242221170))) (node (node (lf 2885902347) (lf 4228325409) (lf 958565) (lf 3309941)) (node (lf 120409073885339) (lf 128657491853515) (lf 1666395641519816786) (lf 113260167282716)) (node (lf 1400875) (lf 7852466261) (lf 3187075) (lf 119859250413626)) (node (lf 101717107957911) (lf 68725718605853) (lf 3162439) (lf 101717107957911))) (node (node (lf 7674566190327676371080) (lf 1876173) (lf 127558852821158) (lf 3539325)) (node (lf 18144022421519) (lf 15906611405) (lf 68727329415253) (lf 14630469662)) (node (lf 96218677297294) (lf 14497136790) (lf 3211543) (lf 16241279043)) (node (lf 101717107974297) (lf 139103053766813) (lf 3342675) (lf 101717107974297))) (node (node (lf 116560313417877) (lf 1646665) (lf 1630362445917470794) (lf 14630912090)) (node (lf 88521223381137) (lf 114363102445710) (lf 66528305946681) (lf 15435874339)) (node (lf 102816619602099) (lf 16711885001) (lf 3211559) (lf 128657491050586)) (node (lf 11584834534455803985946) (lf 6510338079) (lf 3162467) (lf 11584834534455803985946)))) (node (node (node (lf 1630351) (lf 103916399599773) (lf 63229100089443) (lf 3375473)) (node (lf 17044376608787) (lf 50033081278475) (lf 1135037413930598572) (lf 15369175064)) (node (lf 11745435815) (lf 12470404363979179180050) (lf 1711436585126035516) (lf 113261912113206)) (node (lf 12416622741) (lf 120410684874907) (lf 3350935) (lf 16913309820))) (node (node (lf 112710479126669) (lf 466977) (lf 2007269) (lf 3408249)) (node (lf 1286173) (lf 6241755211) (lf 134706483716307) (lf 15369207836)) (node (lf 102816082665643) (lf 14832804051) (lf 3285391) (lf 126456320278586)) (node (lf 828762948696850582) (lf 53332555702301) (lf 3162443) (lf 828762948696850582))) (node (node (lf 936836693155217544) (lf 56630151028807) (lf 1908841) (lf 3441023)) (node (lf 86441664369572614550765582) (lf 44535523139655) (lf 66528305913909) (lf 15435874334)) (node (lf 1466419) (lf 53332287332377) (lf 3359007) (lf 123159127523406)) (node (lf 136901614297241) (lf 123709890863261) (lf 3391835) (lf 136901614297241))) (node (node (lf 30238650327059) (lf 5973352521) (lf 130307900334283) (lf 15436218470)) (node (lf 123156108083344) (lf 5436465229) (lf 1693419988130136120) (lf 16912449571)) (node (lf 102266796671155) (lf 136903762026649) (lf 3195179) (lf 15033213024)) (node (lf 102816351084699) (lf 1843297) (lf 3408231) (lf 102816351084699)))) (node (node (node (lf 891803995751956616) (lf 139100905906333) (lf 133606435250403) (lf 3482023)) (node (lf 50029725442067) (lf 99740291179273090748661770) (lf 893033) (lf 136349643374616)) (node (lf 127005875364007) (lf 133605361361107) (lf 1139544861982818492) (lf 15369420854)) (node (lf 1499191) (lf 990912328639266970) (lf 3506497) (lf 138553901154406))) (node (node (lf 148439304364042) (lf 680003) (lf 1612345848116297798) (lf 3539321)) (node (lf 121508719730843) (lf 7315628109) (lf 134156727894194) (lf 136349911810076)) (node (lf 102266259734699) (lf 16443449557) (lf 3416479) (lf 138550948364346)) (node (lf 3825655861) (lf 123709890978005) (lf 3342667) (lf 3825655861))) (node (node (lf 5570224147) (lf 127007486189767) (lf 8121032777) (lf 10201727000)) (node (lf 53328528793629) (lf 12322848423588720623630) (lf 139104933028083) (lf 16912449566)) (node (lf 63225878454323) (lf 12691792317210304249880) (lf 3522847) (lf 128656685744206)) (node (lf 1116994424628740264) (lf 9298167940976811344076) (lf 3342685) (lf 1116994424628740264))) (node (node (lf 12282175639) (lf 14564270279) (lf 129758144512202) (lf 16912613500)) (node (lf 811043) (lf 6510223437) (lf 16712016057) (lf 13825851470)) (node (lf 4094074931) (lf 52233044189259) (lf 3162419) (lf 133055940280416)) (node (lf 102816283967642) (lf 12986944728738600517712) (lf 3539303) (lf 102816283967642))))) (node (node (node (node (lf 1161964990027153418) (lf 68723570860085) (lf 15101305049) (lf 3441003)) (node (lf 119309428007061) (lf 15638143177) (lf 8389501035) (lf 100065759117336)) (node (lf 1482925) (lf 114912858284177) (lf 68727329366109) (lf 15436464230)) (node (lf 7852236853) (lf 12765570287955625001034) (lf 3424567) (lf 15704342629))) (node (node (lf 1812062219) (lf 4228341791) (lf 827491) (lf 3424627)) (node (lf 50029859659787) (lf 129207314800843) (lf 64329148555315) (lf 100066027552796)) (node (lf 15637749927) (lf 6241820755) (lf 2040033) (lf 138550679928886)) (node (lf 11437260579666835947542) (lf 68725987057755) (lf 3227973) (lf 138554706460786))) (node (node (lf 114908697059469) (lf 1745097) (lf 128108608643239) (lf 3416479)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 68727597867123) (lf 12482723870)) (node (lf 1062952877763674252) (lf 14497235142) (lf 3383707) (lf 1876035)) (node (lf 8120639541) (lf 121510733455517) (lf 3539279) (lf 8120639541))) (node (node (lf 99516339658901) (lf 1695943) (lf 1925227) (lf 12214992950)) (node (lf 53328528777241) (lf 114363102478534) (lf 9298276040562678857908) (lf 14630469667)) (node (lf 92484965266054652776169490) (lf 15101272265) (lf 3309861) (lf 14630559834)) (node (lf 32439015923739) (lf 9298167940976408625308) (lf 3490145) (lf 32439015923739)))) (node (node (node (lf 1630345) (lf 8389107741) (lf 15101272225) (lf 3178861)) (node (lf 7969822190145161576584) (lf 50033081294923) (lf 139104127639757) (lf 119856968712216)) (node (lf 1368103) (lf 1008921229187940496) (lf 1711436585663037532) (lf 16912859260)) (node (lf 12148170901) (lf 121510733439179) (lf 3391803) (lf 16643981413))) (node (node (lf 5033385995) (lf 516129) (lf 1876195) (lf 3342709)) (node (lf 12483526811) (lf 128657491869899) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 58827831861259) (lf 5973385237) (lf 3195139) (lf 123157785346106)) (node (lf 100617327796375) (lf 68725987057749) (lf 3211591) (lf 100617327796375))) (node (node (lf 936828446616682632) (lf 1876181) (lf 1044962122311188646) (lf 3359103)) (node (lf 17044242358287) (lf 14832738445) (lf 68727329415221) (lf 15033171998)) (node (lf 11745443982) (lf 14094483606) (lf 3244315) (lf 16643981379)) (node (lf 136901614297269) (lf 139103322218709) (lf 3178841) (lf 136901614297269))) (node (node (lf 1237015) (lf 5436416071) (lf 1630362445917470762) (lf 15033565280)) (node (lf 123705863938201) (lf 113813011087502) (lf 66527500640313) (lf 15704342563)) (node (lf 133602945179827) (lf 14564270233) (lf 3309863) (lf 133055537627226)) (node (lf 11584834533905444192282) (lf 6376087631) (lf 3309923) (lf 11584834533905444192282)))) (node (node (node (lf 1368215) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3408241)) (node (lf 17044376608779) (lf 58829174300683) (lf 1067481769849749676) (lf 126454038577176)) (node (lf 12282306727) (lf 12470512450370236071954) (lf 16980549853) (lf 119858981978166)) (node (lf 16443187381) (lf 120960977617098) (lf 3375425) (lf 128658296356966))) (node (node (lf 112161730035853) (lf 1441185969646010400) (lf 1892455) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 134706483585203) (lf 126454307012636)) (node (lf 129204361732267) (lf 16443416787) (lf 3293443) (lf 128655343566906)) (node (lf 101167352037526) (lf 68725987057693) (lf 3195211) (lf 101167352037526))) (node (node (lf 5570207763) (lf 1468216364308684866) (lf 8121032807) (lf 3473791)) (node (lf 1318945) (lf 44535523139599) (lf 112434528969722038816768052) (lf 15704342558)) (node (lf 32439284441139) (lf 66526963769417) (lf 3408159) (lf 13825253454)) (node (lf 136901614280857) (lf 139103322218653) (lf 3473755) (lf 136901614280857))) (node (node (lf 1252030384833749010) (lf 7047094345) (lf 130307900334251) (lf 15704653930)) (node (lf 319523) (lf 53331750412361) (lf 1693419987324829752) (lf 12215238710)) (node (lf 133053122248883) (lf 123709622395033) (lf 3244331) (lf 15369764960)) (node (lf 103366643826858) (lf 53332555800657) (lf 3424615) (lf 103366643826858)))) (node (node (node (lf 10268844169) (lf 516155) (lf 128658297356515) (lf 3506545)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 893009) (lf 138548666662936)) (node (lf 15503581351) (lf 16309248211) (lf 778303) (lf 126456051843126)) (node (lf 31339772796967) (lf 120410617757850) (lf 3522881) (lf 133056611369066))) (node (node (lf 11745239183) (lf 811075) (lf 1612345848116297766) (lf 3187075)) (node (lf 121506572181645) (lf 14027432139) (lf 134156727763122) (lf 138548935098396)) (node (lf 12684992683) (lf 16443482325) (lf 3449251) (lf 13825065027)) (node (lf 3825655833) (lf 123709890977997) (lf 3359055) (lf 3825655833))) (node (node (lf 3422773267) (lf 13893181639) (lf 13282196222757368004680) (lf 10470162460)) (node (lf 2214846489) (lf 12322848423588720590862) (lf 136905641320661) (lf 1425443)) (node (lf 32439284424723) (lf 12691900403601361141784) (lf 3178789) (lf 133054732320846)) (node (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3318163) (lf 1116994424494424216))) (node (node (lf 1499287) (lf 15638012103) (lf 129758144512170) (lf 85772107743256)) (node (lf 160535408967714) (lf 6510223433) (lf 16711884985) (lf 14631157850)) (node (lf 7852171315) (lf 51133398278219) (lf 3277107) (lf 136354475212896)) (node (lf 1548349) (lf 12986944728738600517664) (lf 3309929) (lf 1548349))))) (node (node (node (node (lf 1171593) (lf 68723570860061) (lf 15101305041) (lf 3457387)) (node (lf 6789122479188201341064) (lf 15638012041) (lf 7315742797) (lf 102264782405656)) (node (lf 1876141) (lf 123709085573265) (lf 68727329366077) (lf 15704899690)) (node (lf 93091568025198314593337364) (lf 12765570287955625000986) (lf 3522871) (lf 15705350250))) (node (node (lf 2885804043) (lf 4228309023) (lf 860261) (lf 3473779)) (node (lf 50031738740763) (lf 119860593524939) (lf 64329148424243) (lf 102265050841116)) (node (lf 15637881001) (lf 7852433491) (lf 16913465568) (lf 12482797626)) (node (lf 11437260579666835849238) (lf 53332555816989) (lf 3293509) (lf 138555109113976))) (node (node (lf 114908697043081) (lf 1876169) (lf 127008828350631) (lf 3441021)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 66528306159701) (lf 548894)) (node (lf 96218677297294) (lf 14497235094) (lf 3211535) (lf 15435874371)) (node (lf 8120639513) (lf 139103053766861) (lf 3162451) (lf 8120639513))) (node (node (lf 117108525703317) (lf 15503843527) (lf 59930565173323) (lf 12483428410)) (node (lf 6509830173) (lf 936862535504150670) (lf 2039929) (lf 15033172003)) (node (lf 92487031301390908245950482) (lf 16711950553) (lf 3326245) (lf 15369715802)) (node (lf 11584834534455804051498) (lf 6510338139) (lf 3514795) (lf 11584834534455804051498)))) (node (node (node (lf 1237135) (lf 11658900734477227950108) (lf 1013430876934635680) (lf 3244397)) (node (lf 7969822190145161560200) (lf 58829174317131) (lf 130307900154029) (lf 123155503644696)) (node (lf 161631833481250) (lf 1728595) (lf 1711436585663037500) (lf 102266795671606)) (node (lf 16443154611) (lf 121510733439131) (lf 3522875) (lf 16644874360))) (node (node (lf 5033517067) (lf 499769) (lf 1908965) (lf 3252619)) (node (lf 14631010459) (lf 1679437) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 1342104577679573002) (lf 7852499029) (lf 3227907) (lf 12483076154)) (node (lf 101167352135846) (lf 53332555767837) (lf 3293511) (lf 101167352135846))) (node (node (lf 936836693155233932) (lf 125358554317000) (lf 127558852591782) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 68727597867093) (lf 827422)) (node (lf 11745411214) (lf 1777753) (lf 3391773) (lf 16912449603)) (node (lf 101717107875993) (lf 123709890928797) (lf 3211609) (lf 101717107875993))) (node (node (lf 17044108140563) (lf 5973286983) (lf 1630362445917274154) (lf 1179749)) (node (lf 123705863938193) (lf 1712209) (lf 1693419988130267224) (lf 16241279011)) (node (lf 133603213615283) (lf 16711884953) (lf 3326247) (lf 136354072559706)) (node (lf 103916399648939) (lf 6376087583) (lf 3342691) (lf 103916399648939)))) (node (node (node (lf 1630359) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3441009)) (node (lf 32437673631771) (lf 58829979607051) (lf 1135037413527748780) (lf 128653061865496)) (node (lf 127005875314855) (lf 14698586323) (lf 16980484317) (lf 123157516910646)) (node (lf 16443220149) (lf 120960977617050) (lf 3408193) (lf 133056342933606))) (node (node (lf 1171471) (lf 581699) (lf 57731273482311) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 133605898215603) (lf 128653330300956)) (node (lf 129205167038635) (lf 14295916693) (lf 3326211) (lf 133053390143546)) (node (lf 100617260679318) (lf 105180088500219139439820828) (lf 3244363) (lf 100617260679318))) (node (node (lf 1812127763) (lf 1468229558448218178) (lf 7047274569) (lf 3506559)) (node (lf 18144022470681) (lf 43435743043599) (lf 112434676543674628493180980) (lf 16241279006)) (node (lf 63225610018867) (lf 53332287234073) (lf 3440927) (lf 15369617486)) (node (lf 136901614182553) (lf 139103053717661) (lf 3490139) (lf 136901614182553))) (node (node (lf 12282175639) (lf 7047159881) (lf 130307900137643) (lf 16241524850)) (node (lf 352291) (lf 5436465225) (lf 16712114409) (lf 12483674170)) (node (lf 133053390684339) (lf 9150593986187708924056) (lf 3309867) (lf 126458870415456)) (node (lf 103366643826842) (lf 53332555800609) (lf 3457383) (lf 103366643826842)))) (node (node (node (lf 13490069641) (lf 516151) (lf 133056343867619) (lf 3539313)) (node (lf 32437673615379) (lf 120410416455883) (lf 860241) (lf 10469228572)) (node (lf 15503646887) (lf 133055538430163) (lf 25636356158) (lf 128655075131446)) (node (lf 31339772796951) (lf 1810525) (lf 3547567) (lf 136355146301546))) (node (node (lf 13892722831) (lf 630857) (lf 1612345848116068390) (lf 3219847)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 1099011914909499570) (lf 286750)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3482023) (lf 14630469699)) (node (lf 8120639543) (lf 139103322218715) (lf 3440975) (lf 8120639543))) (node (node (lf 5570256915) (lf 15503794375) (lf 136904835915977) (lf 1179678)) (node (lf 53328528793625) (lf 12322848423038629232654) (lf 136905641320629) (lf 12214255651)) (node (lf 63225878470707) (lf 15101272277) (lf 3195173) (lf 136353267253326)) (node (lf 1531963) (lf 9298167940976811344028) (lf 3375457) (lf 1531963))) (node (node (lf 1253401) (lf 13490512009) (lf 129758144315562) (lf 10200793112)) (node (lf 1417385) (lf 123709085573325) (lf 136904835801273) (lf 15033811040)) (node (lf 4094107701) (lf 51133398278171) (lf 3391797) (lf 138553498501216)) (node (lf 4094124085) (lf 12986944728738600452128) (lf 3342697) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a3d4c31d0689 0xfa416c47ab8852 0x8f421d47ad85f2 0x12d41a347af846e) (w 0x3ec21e47b18362 0xa0412747b381ea 0x1ede32785f08f6b 0x16542a9c64f0aa5)) (q (w 0x1df23ddc0cf0f73 0x1a523dec77708aa 0x29c06747bf86b2 0xf9c07087c18442) (w 0x1f0e3b786d90e72 0x1043e2c30105d1 0x16762a1859c8f8f 0x1efe3cc87bf0eed))) (q (q (w 0x18d23e4c09103ed 0x16662cc87cb8c6e 0x18dc30b47cd89e2 0xc1433647cf8c6a) (w 0x1f4e053872c8fa3 0x93a3eac41b0891 0x87c37a47d786da 0x1f6e2a986308fb3)) (q (w 0x1f76021803f0cc5 0x1f7e31a86370bc5 0xfac20047e18802 0x115427747e381c2) (w 0x1da405387328fcb 0x1fa62a985de8fcf 0x15043f5c6570a3d 0x1fbe06987ed8ab2)))) (q (q (q (w 0x15143f8c64d0a3d 0x18c23fac6310fe7 0x193c2ef47f78c9e 0x1fee327864c8ff3) (w 0x1ffe28f87fd8bbe 0x1edc31848018802 0x11543f2843b1007 0x162e327858a900b)) (q (w 0x17da403c7f509e5 0x202e22088098a7e 0x1f923fdc7fb0c61 0x1fdc2c0480d8fea) (w 0x203e15283948fef 0xe52408c12508c5 0x3c1754813863a 0x205e15e87b4902b))) (q (q (w 0x193c309481985d6 0x93a40ec64d1037 0x1b5240fc301060a 0x8743f8482181c2) (w 0x150c2ad47f18a8a 0x1694317860e8ab7 0x542411c2410916 0x5c40d848258272)) (q (w 0x20a608c81b4904f 0x1962415c0e10da5 0x1ab2416c51f0a86 0x6c2417c2350402) (w 0x4340db483180da 0x1e41a548338882 0x87410f870e906b 0x20e605380d0906f))))) (q (q (q (q (w 0x6ba40cc81905d9 0x20ee08b844f024e 0x20f61f383eb0d95 0x20f43b183ef0d99) (w 0x20fe070866c907b 0x113a420c21d0ded 0xc1c1754843823a 0x157431e857a908b)) (q (w 0x68a0b3c0fd02ce 0x654272457b837e 0x1344102850e832b 0x9e4140834a908f) (w 0x128440d85f09093 0x1f260fe87c89037 0x89c06f807101a5 0x21362c585949097))) (q (q (w 0x1782427c11b0895 0x1792428c6430c8a 0x186c2e048538bce 0x170e2f385c290ab) (w 0xffa29ec53d0b09 0x193c2e845858fd2 0x163242cc5df10af 0x21762aa885b8c8a)) (q (w 0x90442fc5390b51 0x98c17248618ace 0x2196329851e90c7 0x93a416c82d0b0d) (w 0xe621e8c3d1079a 0x1f5a433c3c7053e 0xbfc12747d786c6 0x21ae327858090d3)))) (q (q (q (w 0x54c0f4486d8b2a 0x21c629e855690df 0x93a439c11b036d 0x19143214875878e) (w 0x15062a0855890ef 0x156638b81bf0ef9 0x158c0b485330af9 0x14ce2d0824082d3)) (q (w 0x1b0243cc7930215 0x14e42b3487b844e 0x6042d4853981fa 0x87c36145678482) (w 0x10b421984ba90fb 0x220609c814890ff 0x160a441c13908fd 0x46c0a7488590b6))) (q (q (w 0x16f632785bc910f 0x19142e948898bbe 0x222e12c82ea8ba7 0x223637d83f10d81) (w 0x223e10182010d79 0x2246351820d0e19 0x1dba449c2210d81 0x10fa44ac6d907de)) (q (w 0xfc43af489788aa 0xfac36948998db2 0x104c36a489b8eee 0x1de244fc6d7113b) (w 0x63403548a18826 0x1b441f587749147 0x10b421984b8914b 0x14fe29f8618914f)))))) (q (q (q (q (q (w 0xc3612282490619 0x18c4300c64f0c01 0x12843e784f48c33 0x22ae13382ea9153) (w 0x1882312c6370c49 0x4140ed48ad8c9e 0x121428941db81fe 0x14ee29d8643115f)) (q (w 0x1282458c0430d81 0x180432048b388aa 0x184a45bc46b116b 0x19142c148b9915a) (w 0x49c14448bb8c46 0x6240c881f6917b 0x2306099814c917f 0x230e11a884d03d1))) (q (q (w 0x1574462c63d0a51 0x13ca463c0fd000a 0xd6427948c9898e 0x233626286d89197) (w 0x188a467c1fd03ed 0x22b431846238c8a 0x12b445d81a491a3 0x6fc3cf48d38a3a)) (q (w 0x233646686da91ab 0x14a629585290009 0x54c2a285810349 0x21dc30a452b8c62) (w 0x236626284ae91af 0x1fde0d387f709e9 0x236e0de81bf0d35 0x143246ec1bf0de9)))) (q (q (q (w 0x121423548df890a 0x14740af81ec91c3 0x150e2a1858e91c7 0x1d7a472c4c50a21) (w 0x70446548e7837e 0x107e216841e9197 0x13d2474c58b0c81 0xfac36448eb88aa)) (q (w 0xfc436648ed87d2 0xa94476c8ed0ea6 0x4ac0a848ef907a 0x23ce09c814c91e3) (w 0x23d633f83eb0d1d 0x23de38b83eb0d85 0x21d247cc15f0961 0x23ee1ca88758786))) (q (q (w 0x21b611a886d0349 0x23f636083eb0dfd 0x23fe3bc83eb0da9 0x7a2303c61b0c0d) (w 0x1914301490182be 0x240e2a181e68c07 0x16842e3c63d0b8d 0x168431e85b2920b)) (q (w 0x1d8214cc2410532 0x114c27a45b3898a 0x24261af824e920f 0x242e1a6834704b2) (w 0xd94486c2590695 0x244618e839c921f 0xbb2489c6370be9 0xef4127491584c6))))) (q (q (q (q (w 0x5400c834c922f 0x246e19c824e9233 0x24761628849068e 0x247e1af8365049d) (w 0x12aa490c2650699 0x93a310c5450c42 0xeec48b49238666 0x221644281a4924b)) (q (w 0x144a493c2e10689 0x181c23748b7916e 0x21a618188689253 0x1474471815f1109) (w 0x15143208512910b 0x1446285a08a8b 0x57446345a18482 0x104425d48c582aa))) (q (q (w 0x24ae0b881b691c7 0x3f2496c17103f5 0x24be267886190c2 0x1bfa20ec42d0839) (w 0xf82498c6fb07d2 0x18721efc3df0492 0xc741a343e18bce 0x24ce3eb88348c3b)) (q (w 0xb9249ac33d0971 0x9ec1a34937854a 0x5a407e4939869a 0xe7415f839682d3) (w 0x24f626288069277 0x194249fc7ff07f9 0x147c1c289418ba6 0xa3414985a09287)))) (q (q (q (w 0x168615483948527 0x138a4a2c20d0469 0x147a25ac18f096a 0x79425849478fb2) (w 0x15142e8494988e2 0x93a2e8c3850a8b 0xe224a5c37506e2 0x10024a6c2910132)) (q (w 0x25c067494f8fd2 0x1f8427a4951844a 0xa9a3f0c45506b2 0x13a4a9c24f062e) (w 0xd32003c053000e 0x5c437b495584c6 0x1a0c0e384f492af 0x256e246847a92b3))) (q (q (w 0x194c4aec8930a3d 0x71c27a86350c6e 0xf861f085e48c6b 0x21824afc56501f9) (w 0x1434289832b030a 0x5c425d49618c82 0x1c243ec884112c7 0x130c0c184cd046a)) (q (w 0x8c428949658416 0x2594287496787fe 0xbf425049658416 0x384360496988ae) (w 0x25b60c1823492d7 0x12f24b7c4dd08c5 0x20b40d2497182a6 0x100444482d8905b))))))) (q (q (q (q (q (q (w 0x25d6261897092e7 0x33a4bbc1f70ded 0x18c447549798fda 0x25f622a843a92f7) (w 0x33a4bfc21f0349 0xbe4250494f929e 0x260e17a84009303 0x10024c2c35907f9)) (q (w 0x193432785df05f2 0x210428f49878a3e 0x18dc2fa897c9313 0x1a0a4c5c51f0ca6) (w 0x1fb43e0498d81be 0x263e2f083fc8fdb 0x24fa4c8c6510a3d 0x85c3514993876a))) (q (q (w 0xe941d3870d132b 0x26663228990932f 0x2676286899b8c86 0x267e08a81cf0369) (w 0x19424d0c3a5127d 0xffa4d1c6430c8a 0x16a412049a585f2 0x269e208897c8b53)) (q (w 0x26a622480190895 0x138424b80ff12de 0x25be124841b0972 0x13d24d5c07b0d05) (w 0x1c1422a843b1006 0xff43fc85809007 0x89c03880df034a 0x206e40d843a8b03)))) (q (q (q (w 0x22a24d6c3070cc5 0x259a454c45505f2 0xfea4b3c5df0c82 0x206a3fcc64d0ff2) (w 0x144a40dc45505f2 0x80c4d7c51f1346 0x104440d49b19082 0x26d61d586a29367)) (q (w 0x147c0f685430cb1 0x23a64748512936f 0x190c322865112b9 0x1f943e784a09373) (w 0x26ee38284550f9f 0x26f62f4859d1289 0x1c2a2c3c59f0b0d 0x1bec37f84b91366))) (q (q (w 0x94448f833b06c2 0x1f41a683471242 0x26ce12484830e06 0x26fe1a28017068d) (w 0x1bd40e085810d81 0xd8c34187051366 0x1bfc1d283610e16 0x54c1248703123e)) (q (w 0xf9c4df833b097a 0x26fc48f86ff069e 0x24fa2c0c2490e06 0x74c28049b381d2) (w 0x4c17249c18d06 0x160437e49c385d2 0x271600782ec8b03 0xd324e3c92104ca))))) (q (q (q (q (w 0x70412886f500fa 0x1a0c38588a91036 0xd8c1b086fb0dfe 0x26fc4e3834f123e) (w 0x12e420882490e06 0x1c34382848309c2 0x1fec27845818b02 0x143a40dc8dd128e)) (q (w 0x26fa454c51f1346 0x11cc4d1c4b90676 0x26fa2c0c5811393 0x27361ca89cb8672) (w 0xbe44dd45818b02 0x16064e485809377 0x4ea4e4c6550a3d 0x7d437b49cf83e6))) (q (q (w 0x1604381896e93a3 0x251c0b889888b03 0xfec4b4896092df 0x193432785df0c26) (w 0x1b7437c87d90a3e 0xd124c4c7050e02 0xbe44c449d3869e 0x27564e389898df6)) (q (w 0x27540b889b10ded 0x14a4d8c3a507ce 0x7440d786630246 0x115438584df0216) (w 0xbe41ff84a101aa 0x18544a389c30df6 0x190c32286510bc2 0x26c425e84c30a1a)))) (q (q (q (w 0xb1c16082af0906 0xf9c38282cf091e 0x93c246870d074a 0x251a091c7030b02) (w 0x194632186450ca2 0xd1a4d8c3ef0d81 0x193c31884f5069e 0x251c416864d00da)) (q (w 0x115437a88dd0fb2 0x7a405386c0928f 0x147c32c859f0b1e 0x5c437b821d0406) (w 0x54c292870b128e 0x1bec1f6870d0e0a 0xb1c09186ff1386 0x1c0c12782c1091a))) (q (q (w 0x130c40d458f8b02 0x540d8459f88aa 0x167c4a3c1af1037 0x12f4292870b032a) (w 0x270c37d83ed0b1e 0x123438282c70582 0x1bfc3818581049e 0xe5437e41238246)) (q (w 0x93c16582c10246 0x26a2091c7030b02 0x42c272858f88c2 0x106c25c84c1031e) (w 0x93c246848f0246 0x2622091c7030b02 0x79a2c0c4831386 0x4ac10e820311d2)))))) (q (q (q (q (q (w 0x12dc0b884810dee 0x167e091848302a6 0xe1c42cc85907fd 0xffa474c0a701c2) (w 0x19142f0898992d6 0xf9c261850d0c86 0x80c4e849a9874a 0x114c4e049d183fa)) (q (w 0xffc250834f01d2 0x19142f0861507f6 0x11d44e885130c86 0xbe42cf89a90976) (w 0xe942c089c30df6 0xabc24682c70e1a 0x266a23ac3e70906 0x27440fa85131082))) (q (q (w 0x4fc0a08481096e 0x14843868497074a 0x48c241870308ea 0x1234293447587ce) (w 0x93a23ac6ff08ea 0x1c0c23a85818632 0x5c442044758246 0x1c0c16085808b3f)) (q (w 0x1bf223ac4750246 0x11d60918475063a 0x207428f46158a4a 0xda431a86828c87) (w 0x3c43414635869e 0x13d433181c7103b 0x3bc4da49a98c62 0x1284139866312c2)))) (q (q (q (w 0x193432786131352 0xfb431a840f12ba 0xc7437e89c30df6 0x115438086dd0df2) (w 0xb1c38682af0e0a 0x120c160848d0596 0x185438584750246 0x11d609187030b02)) (q (w 0x137c127848f0215 0x45c225448d866a 0xe6231ac4610c2b 0xb2c2478481139e) (w 0x106c18d824f0582 0x26d629286fe9353 0x19422d2c5a50481 0x130c246850d0c6a))) (q (q (w 0xf9c23a841b0906 0x48c290870d074a 0x19344b746358e06 0x1bec17c89670c9e) (w 0x93c16082c710c6 0xe941f384750906 0xc6438185210e1a 0x11d420d86350976)) (q (w 0x123231ac9b50246 0x1bf44d484bb0b1e 0x106c09187030c6a 0x235c286412388ea) (w 0x99c228448d8942 0x1124408845084cf 0x16364cc858c8b1f 0x9a42c7463583d6))))) (q (q (q (q (w 0x11d420d81230ca3 0x148438641238e06 0x20464c686c088eb 0x257246bc2a1138d) (w 0xfec2f285e70cae 0x1bec17c83e7074a 0x235c23a89bf069e 0x147a23ac703049e)) (q (w 0x21024aec3f31262 0x1bd448c807d1256 0x179c32b895d10f6 0xbe41a783fb0bca) (w 0x271c37d8931137e 0x1bf41518395073e 0x1c0c12783f308ea 0x3841ff4475936a))) (q (q (w 0x147c326864f0bbe 0x21ee00e804a8caf 0xa8c4aec3bd0729 0x198a4b7c6fd12cf) (w 0xc24331498d81de 0x26a6208843a9333 0xdda4dac0a70711 0x27061a2834d00f6)) (q (w 0x235e38188d7049d 0x94c2d3c5a70481 0x10442b2843b0bba 0x133c26884b901fa) (w 0x18e42fc87e50986 0x11541fd85e50bce 0xa8c1ca456585f2 0x15941cf83a50dfa)))) (q (q (q (w 0x1bec49889bf069e 0x1b7437c86ff11ae 0x93c15787050e02 0x159623a870b0e06) (w 0x1bf22f2c3ef0a3d 0x224c36085e512ba 0x10ec2fb861b0caa 0x11ec172841104a2)) (q (w 0x1c1422a82a105fe 0x17943fd84f48bef 0x12e22fcc2270382 0x10ec26186398822) (w 0x18dc31885f50fca 0x115432686530c9e 0x13040c784e48ff7 0x71c40149318972))) (q (q (w 0x140c49884110e16 0x217c2b7495d8e06 0x10f4267810f0482 0x18dc31885f50fca) (w 0x179432686530c9e 0x1be436088930bf2 0x1c2c22a87010dba 0x1c0c28189310822)) (q (w 0x25bc382895d04a6 0x26fc1a783690d06 0x48c2b285f70df6 0x1c2c381824f055e) (w 0x1834245456588ea 0x17ac261863d1376 0x1be420884190972 0x119425187010dba)))))))) (q (q (q (q (q (q (q (w 0x177c11584008917 0x200c2f8864f0a3e 0x1c1422a87fb0876 0x1f8a115c2f907ce) (w 0x1b0411387f30bbe 0x8ac12889c10dea 0x26fc17c834f0916 0x1bfc1f388d70df6)) (q (w 0x1c2c381824f055e 0x8d2115c56508ea 0x8aa23ac1c701c6 0x8ae2b2870d0a46) (w 0x1bf2245c2a311f5 0x1594386848b0456 0x13ba115c703049e 0x1fe428f448b8fbe))) (q (q (w 0x2644ca86f68acb 0x2414120456f814e 0x17d61b089be8be3 0x1f622ebc5e70bad) (w 0x17d4115459f8b3e 0x17de4c587048beb 0xcfa2fcc80d0e09 0xd7c4df433f80ce)) (q (w 0x18de28185268c1b 0x11ea326c9bd07f9 0x16340f4464f854e 0x194e306822a8b1b) (w 0x18de32985f50c6d 0x194e46e81c71355 0x3a427a85990469 0x146c34181fd038e)))) (q (q (q (w 0x26fc1a783390fae 0x12f437f84550b3e 0x18dc38684e10a46 0x8ac12481230e06) (w 0x8ae38285f50e16 0xffa2ccc9b10df9 0x17961d285e50ffa 0xe1a2fac091070d)) (q (w 0x27431bc51f1282 0x7bc09e813a8ff3 0x1fee1318344827b 0x112a3fec7030ca1) (w 0x12e43fe84f71232 0xb72115c22b0836 0x186c1a585c104a2 0x147c3f7865500da))) (q (q (w 0x138e21984e289ef 0x13920cac4330329 0x10c424a44e58866 0x118e2178462892b) (w 0x124224bc431092d 0x10c424944918862 0x12d621984b48927 0x135a098c0f70261)) (q (w 0x8dc12b44d78856 0xa7611c829c84af 0x117214dc2390535 0x10ac26c445d884e) (w 0x135621584d489b3 0x43a0b2c0f902c9 0x8ec189410f81ea 0xc5611d83148627))))) (q (q (q (q (w 0x442097c0f7025d 0x8dc12a411181ea 0x105e07d841684ab 0x106220ac0fb0829) (w 0xfac425441981f6 0x186e1f787c08b83 0x15ea32ac077133d 0x3e40b3457b843e)) (q (w 0xa4e11c829282cf 0x26823e0c3e912e5 0xfac4a747fd87ce 0x17961f585e49007) (w 0x1229ac5350009 0x14b400245378a6e 0x14be29780048a5b 0x3f2002c5310009))) (q (q (w 0x157c07e45318aba 0x157e2b080fc8abb 0x61a07ec56301f9 0x168c12041878afe) (w 0x147e32c851e8483 0x61a2a7c6450a9d 0x179c2a841878c8a 0x158631e85ea8aa3)) (q (w 0x15a22b1c63d0b55 0x18f42b845698c7a 0x15ce31f85728ae3 0x14b22bfc63f0b69) (w 0x18fc2ae452d8c7e 0x90631f82408abb 0x157a297c62f0a5d 0x18bc2d2455f8c5e)))) (q (q (q (w 0x1630880048b47 0x16ba07ec61101f9 0x17742dc45a58bba 0x16be2ee85c88b57) (w 0x169a29ac5dd0a69 0x164c2bc45a78bba 0x14de2c985368af3 0x105220bc23d082d)) (q (w 0x8f420c4415847a 0x105e21284168833 0x106220ac4250829 0x10b42104419884a) (w 0x12d619a84b48843 0x160638185810455 0x1a22c9c5d31321 0x1a8c07680c5031a))) (q (q (w 0x4f420783ab0122 0xb0c15f83850716 0x12dc23d847d0516 0x3164d88249061e) (w 0xe1c351809b0525 0x1c041cf83d3070a 0x14244b0409b8dba 0x103c06a82350a0e)) (q (w 0x13d4278832b0136 0x944129834b0ca6 0x31425d84110bee 0xc3c36e86f90e02) (w 0x174c3f98455055e 0x1f2c28f859d1322 0x26c4449899910ca 0xda44ac409b8e0a)))))) (q (q (q (q (q (w 0x944172413d869e 0x104415085f70b6b 0x31404d84bb0df6 0x115443287cb027a) (w 0x1c144c885d31332 0x237204dc9b11126 0x65427886530f62 0x1f2c09e809b0986)) (q (w 0x1c34385845510ca 0x92438285230a4a 0x8ac4d881231126 0x8ac18e86fd0b02) (w 0x1c0c29286508137 0x13c204dc09b0836 0x21dc318850f045e 0x26c4062c9910fe6))) (q (q (w 0x130c2cf8455090a 0x130425c870d0e16 0x1c1420e85230a4a 0xc6404d87070dfa) (w 0x268a09ec703049e 0x1c0c127813d0636 0x1a8a09ec09b083a 0x1fcc4bd4581931a)) (q (w 0x16e610082348b3f 0x21822e4c1c71289 0x1fcc2ca45dd84e6 0x194c08681b48bcf) (w 0x13d421f81b911ba 0x14e42d4827304da 0x202426884cf0942 0x272406286130c62)))) (q (q (q (w 0x1b7437c87010fe6 0x121444989b108aa 0x148c292870d0e16 0x26c38387050dfa) (w 0x24c22f5c13d055e 0x17ac2918525063a 0x1074381813d0492 0x1f2c27a413d8136)) (q (w 0x18462c381a48bd7 0x24d2317c86b12f5 0xcd4260463d8666 0x181c470463f8976) (w 0x34436046459392 0x191632287068cb3 0x1bf23d8c0a10d81 0x1bec1f683190b42))) (q (q (w 0x104414888b69097 0xf3c31e86fd1122 0x1c34242839f0776 0x148c322870c90bf) (w 0x6b422548b79126 0x20b406286f508a6 0x12e4261815300da 0x194c45b84110c7e)) (q (w 0x1bf414883471126 0x1214292870b0b42 0x148c37d885f0e1a 0x1c1c09e8703049e) (w 0x93c18c835f0136 0x14e42f741ad8e06 0x1c04208841712ca 0x19042ca84a30dba))))) (q (q (q (q (w 0xd7c3fd48b78fe6 0x4f40d6831911af 0x212a0d6c703049e 0x235c38386fb10be) (w 0x26c29181ad0632 0x6b6381824f027a 0x104416c82510b1d 0x1c0c3f586450b86)) (q (w 0x217e22d88609097 0x2532321c6430941 0xc3c31c48d78756 0x1804208846a8c73) (w 0x144c18786411262 0xe7c1e988910ba2 0x241628182490e06 0x22441d585451299))) (q (q (w 0x263436085030d46 0x12144cc8905081e 0x1c1c0d682910a4a 0x22444d745458136) (w 0x2416281839f07a6 0x1a8c44883ab135d 0x2414207898d0a06 0x151437d82ff090a)) (q (w 0x26c38381ad1126 0x24162c9894c8a8b 0xa2c14888630df5 0x10d445b8644926b) (w 0x24d406e8707090a 0xda434186c10e0e 0x26c2a2813d0816 0xcc027413d9126)))) (q (q (q (w 0x22de29b85ca8a8b 0x1c3249ac30f0979 0x4f609e89418a46 0x26ba471c15311c5) (w 0x2ac37b494f890a 0x251411a86a30406 0x251406e86c0928b 0x10443224959838e)) (q (w 0xc741ca89310516 0x26c38185230e1a 0x1bf444983bd0492 0xe5a04dc1ad027a) (w 0x26a09ec091061e 0x9a41a6409b8a4a 0xe5414f888c92bb 0x26c2cc83bd063a))) (q (q (w 0x94416c409b835a 0x22444dc8510835b 0x1c2426283cf073e 0x93c1e6870d0136) (w 0xeec37e89b10e06 0x8d21e6c703049e 0xf34385496f8b3a 0x121414885d0879b)) (q (w 0x25ce4bc86c08ba3 0x8d21e6c5250799 0x129c288497b8bce 0x265606786c09317) (w 0xc3c1be81ad0689 0x4fc4e8850e835b 0x10443278483092e 0xde425784ab02a6))))))) (q (q (q (q (q (q (w 0x217c278499f8e1a 0x1434329820b0912 0xc3c0d683470a22 0x190431185c3133e) (w 0x1fcc4c887eb0c62 0x1be438086fb1126 0x1c0c12783210dba 0x1c24291870d098a)) (q (w 0xf3420782ef0136 0x267e09f849690bf 0x268e23d89a18902 0xf3420789ad10bd) (w 0x1724341485f8e16 0x198c32580f10b3a 0x13141d5820d0a22 0x1606449858101aa))) (q (q (w 0x1c2c291870d10be 0x212a2e4c09b0e12 0x26b438286fb0522 0xbbc44980c508aa) (w 0x1c2426283cd081e 0x1c34242870b0136 0x16042e487070a46 0x1c2438585230e1a)) (q (w 0x54c41845818136 0x20c60e3893c8b93 0x16062c087031211 0x23822fec5a70bf9) (w 0x131420987e50c32 0x212e2f389588c33 0x93c42fc317137d 0xe4c4e149098e06)))) (q (q (q (w 0x1c1c24288a892b3 0x160448486fc9153 0xe5c42589409213 0x242419883710d06) (w 0x93c2c086fd1126 0xdc638583cd0e06 0xdc41af885f0b31 0x21821b8c703049e)) (q (w 0x121425043cd8912 0x242629283708b03 0xd1a4a0c2a51345 0x266448449a3861e) (w 0x26ae009834c9333 0x20c61b488310d05 0xc524d6c7030215 0xa441c245f18be2))) (q (q (w 0x250e1488942935f 0x257a4d8c2570f59 0xbe42b249b98992 0xf5c1ec824e8acb) (w 0x262617c89889377 0xe124dec7eb10a6 0x10dc25049cf861e 0x184c23589b10f5a)) (q (w 0x1fac3f986030b86 0x48c38382911322 0xcfa21bc3550906 0x95a4d8c4e10632) (w 0xfd412082d90b5a 0x3a411a49d186aa 0x275e3f186c093ab 0x714257817b0469))))) (q (q (q (q (w 0x6b42d3895f0992 0x275c1a7835507ee 0xbe44c483a30742 0x16743f588530b86) (w 0x1c2c43286250a3e 0x6b638086f90dba 0x12b24c4c31f0689 0x97c22449d78822)) (q (w 0x276e12b82d893b3 0x24c241ac2691069 0x1f5438349dd8836 0x1c144e8825f0522) (w 0x14fc250845308aa 0x10dc3f589c90b86 0xd5412085ad07ea 0xe841d186f90e02))) (q (q (w 0x16c4b944378906 0x106c23d437f86fe 0xa2c148870712e7 0x1be4380870513a2) (w 0x17c24efc3a10746 0xdfe37c870106fe 0xe2c01287b10a6d 0x1eac14882db06fe)) (q (w 0x14fc4ef84550942 0x1fac4e485d30b86 0xfdc1d286dd1322 0x168c30785a907ea) (w 0xe8c37c870106aa 0x6b438484370742 0x135a0d6c9bd0e16 0x10021bfc4f50306)))) (q (q (q (w 0xbe43f5885312d6 0x12e20d6c1ad086f 0x13ba307c4e10632 0x1ec1a5437f86fe) (w 0x1ec625989c08f57 0x277e15a82b305b1 0x275a4f0c2c10551 0x17641dc49d782a6)) (q (w 0x18418945d98b46 0x26fa4f1c4ad0956 0x1c0c1ca82a30fae 0x279e03c834c93cb) (w 0xb7416c80290539 0x1f5c161804a853b 0x1bc006868301d6 0xe40368537069a))) (q (q (w 0x16a406880cf006e 0x1c0c17782f507f2 0xec436e86f90e02 0xfe61da86a3075a) (w 0x37c12889e70d05 0x198c1fc840105b2 0xa2c04886c1137e 0xe7c18e8395072e)) (q (w 0x204603c881087f3 0x1c124f3c07d12b9 0xd3c1ac8683106a 0xa8c381893293d3) (w 0x12bc18789e493d7 0x13c4383895f02f2 0x278c4f484550826 0x171c43286250f96)))))) (q (q (q (q (q (w 0xec426285a70a66 0x1bf436e86f90e02 0x1a0c1a88355073e 0x95c14e49e586b2) (w 0x9042d185ad0b6e 0x168e1fa835106aa 0x277c2dbc2511265 0x1c0c23285a3055e)) (q (w 0xd6434186f90e02 0x265603689948b47 0x26544f4c2690695 0x274414583990122) (w 0xd3c1cf86f90e02 0x147c2ad83f706a2 0x274638287eb0b86 0x15cc4af815b025d))) (q (q (w 0x16b42d28027095e 0x276c237830f09d2 0xacc2d084a105b6 0x1c1c4e882af0576) (w 0xb4436e87010b46 0x219431283f506aa 0x1fac2e189910c06 0x1c2c21b89c90a7e)) (q (w 0x15ce0d686fd073e 0x12842d1c2bb1045 0x1c0423289d188aa 0xd2a4f6c70b0df2) (w 0xacc23549ef84a2 0x26e44f149f18576 0x27c42d385330b8e 0x15cc4f687070826)))) (q (q (q (w 0x272431286030a7e 0x1c044f288651322 0xd540d686dd0df2 0x1c2c21b83f506a2) (w 0x279618e89be8ae7 0xd3c4f285730e11 0x6b60d686fd086e 0xd1221bc5390bfd)) (q (w 0x21441fe457384be 0x91411545ff8a22 0x22da115c70313ba 0x12ac25689e300c2) (w 0x6b60d689bc80c3 0x125a428c4c511bd 0x1204091813f0486 0x112a45bc41b12e6))) (q (q (w 0x1f0246fc45104fa 0x6544a347c185f2 0x27ce05581f6928f 0x193a0cbc19709c9) (w 0x27d620d8973057e 0x7e44fbc18b02e9 0x98412749f983f6 0x16162c280ce93f7)) (q (w 0x8d24fec1530349 0xc2c33147cd8f9a 0x28064cd851093ff 0x21ba501c2510891) (w 0x28161cb84bd0122 0x281e26884cf0799 0x24c2504c5130a22 0xa2c4e74a0b861e))))) (q (q (q (q (w 0x8ae45b822b139f 0x144245bc4111415 0x27fc2074a0b89d6 0x1a8c4488474941b) (w 0x2076331881d08eb 0x23824ffc9ff0135 0x180c1488943116e 0x4dc24b48b79322)) (q (w 0x20764c6881c941f 0x26362408a0f08f5 0x122617984890941 0xda423d82c7081d) (w 0x212c25586830822 0xa8c4b38399061e 0x212e4328625098a 0x212c1b8891f1419))) (q (q (w 0x1c0c28f859d103a 0x1c3438481ad0dfe 0xd3c418484b8e16 0xe6414589da9063) (w 0x1bdc4af80ab0b4a 0x82c22a845b05de 0x31420782031122 0x20c4242881d0a1e)) (q (w 0x1fac2ce88770b86 0x212c383851f1322 0x6b437f86dd0e02 0x1c2c3868709098a) (w 0xf044488a008b4b 0x6b437f85a5073e 0x1c2c3868709098a 0x91413c89888b4b)))) (q (q (q (w 0x167440e840f1332 0x6b437f851f1062 0x1694385870d0e12 0x91412f89889097) (w 0x266420f864e9333 0x224424183d306e2 0x2144288850d0e0e 0xe7c4c8883110ee)) (q (w 0x1c2426285a51096 0x1bfc386870b05a2 0x179c40e4371835a 0x1c2c4ff85a5881e) (w 0x1bfc1b8809b06ca 0x10442fb481d835a 0x1ea4498825104be 0x9143858703063a))) (q (q (w 0xd2a418c09b06ca 0x141c4b0484b84c2 0x212c32984f509e2 0x8ac38284550912) (w 0x21dc29f87071412 0x1fcc45b87cb0ba6 0x1c0c43289911392 0x9ac36e86f90e02)) (q (w 0x20c437e8245073e 0x207404d83650e16 0x1c340d686ff06e2 0xdc603689a28457) (w 0x8aa283c4150955 0x6b60d686ff0a46 0x6ba115c5a71371 0x14e4316481d82e2))))))))) (q (q (q (q (q (q (q (q (w 0x22de19584d71063 0x25860378039118d 0x26e61e483c5049d 0x11ec24082cb133d) (w 0x157c2ba8130933f 0x15d63ff83fe8abf 0x58c25749ff85f2 0xbe407383fe941b)) (q (w 0x1172507c7eb10a6 0x9dc1d683b10bfa 0x214c25083ff0802 0x17f64e487eb0a7e) (w 0x6dc0da818902ed 0x284e1a784009423 0x93a40bc331102d 0x14a250ac36b06c2))) (q (q (w 0x1bd429984af02c2 0xffc03e83530a0a 0x1a0c18788110802 0xe44f583450696) (w 0x1eb416d825104a6 0x37c20041618516 0x20461b7834f0d06 0x11ec240848f0275)) (q (w 0x285e22f844893d7 0xa8c3d6824f04a2 0x18250cc47b0516 0xeb42828a190822) (w 0x214c241803907fe 0x17f427b862510aa 0x139c43289c90fd6 0x2762030c2f9086a)))) (q (q (q (w 0x1f44f444f788be 0x1c0c42f80608a0b 0x1c2436e86f90e02 0x1bfc0d686fd0d82) (w 0x3440e1896080c3 0x156c0488945019e 0x1a0c2f483990b3a 0x28541b787e30546)) (q (w 0xbe40708061069e 0x1b7437c87010e06 0x1c3437e86c10dfe 0x1c040b04061835a) (w 0x21820b0c6dd0df2 0x1be4380896912ca 0x58423d49458dba 0xeb41d889450906))) (q (q (w 0x189438680e107fe 0x21544c8887710ca 0x1fac42989c90a7e 0xbe4384851f0b3a) (w 0x1bfc0d682f91022 0x214c20f86fd0d82 0x18603087050fd6 0x58619c82c50f69)) (q (w 0x1bfc17c839f0cad 0x6b2030c6c100c2 0x18603087b58a42 0x1be438080e10bf9) (w 0x8d22fec43509ce 0x12142fe48118406 0x1c1c0d6870d05f2 0x13340ad84ac8bfb))))) (q (q (q (q (w 0x1c042bc8539025e 0x132c28644cd8dba 0x11b426685a9075a 0x121414a828f12d2) (w 0x104c37c87010c8a 0x18943f986410c26 0x1c1c4c8860310ca 0x1c2438685fd0e0a)) (q (w 0x148403086c10dfe 0x54c0d94061835a 0x17f6151895a899b 0x1820bac17503e9) (w 0x4ba030c1ad0a4a 0x6b24a2c5310ae2 0x1894255495b8a4a 0x114c224496190ca))) (q (q (w 0x26f61d289bc92cb 0x18637f80610e1a 0x1824ecc30f0691 0x92448440618f6a) (w 0x256c0304a19848a 0x86410d89ac80c3 0x13fc22281b48433 0x256e1d28564888b)) (q (w 0xd324d6c3430361 0xb141274a1b80da 0x287e0b881f6943b 0x256e1a7895b0dfd) (w 0x15042e183f90ac9 0x1bfc3f987eb0bbe 0x1844ad86fd069e 0x256e17c858087f3)))) (q (q (q (w 0xfe63da83f90e19 0x1ed620888090875 0x26f638689bd0dfd 0x1844de89e50df9) (w 0x82c29c406187f2 0x26f6018804887f3 0x1860d6852100c1 0x182510c41b09ed)) (q (w 0x16d2030c1ad0a4a 0x98c22441ad8516 0xd3c4b5893e8b6b 0xa6601782989447) (w 0x1962511ca230dfd 0x4fc09d4659806e 0x99440a834a8277 0x12c40be84d8902b))) (q (q (w 0x6e42804a258956 0x15d2514c4c3144f 0x1bec4b5881505de 0xc143314a2b80c2) (w 0x28ac37f4a2d849e 0x24432c4a239446 0x28ae4dc83988cb3 0x28be12282591311)) (q (w 0x1a0a518c4b50a35 0xd3c1ac834b00f2 0xa9432c83989467 0x28de15289c2946b) (w 0xa9440789590731 0x28e6142858e92b3 0x28ee131801105d5 0xff251ec2e10729)))))) (q (q (q (q (q (w 0x16b412a47df8fbe 0x131c1154a3f8482 0x17e417e82fb0457 0x290636e86f90e02) (w 0x2182521c24507b9 0x6742784a4585f6 0x292624f84f4948f 0xba2525c17902cd)) (q (w 0x18ac26a4a4d8516 0xa844b94a4f8b4e 0x28843078123049e 0x246a091c41b0e06) (w 0xbf44304a51857e 0xa1440a4a5385f6 0x106c3ea858f0506 0x12f252ac2630e06))) (q (q (w 0x1384074861b12ae 0x1ec4e086830d82 0x1fec4aa828100da 0x13524abc2630dfe) (w 0xcac5274a579062 0xbbc40a4a59830a 0x144c52c850c94b7 0x1f1615087c494b3)) (q (w 0x16d252ec2a105c9 0x218a52fc7fb0966 0x186c3604a618556 0x13d2531c95500da) (w 0x15f40b24a658fea 0x15f62d3862a82cb 0x2442b780a712ed 0x12841f0840092ef)))) (q (q (q (w 0x11442298a3b05de 0xa62533c2630b6a 0x180c29f846d12d2 0x104c4c889c90c8a) (w 0x121403086f90e02 0x156c51a42998e0e 0x100413285e905da 0xe7c4ac82a505de)) (q (w 0x1bfc51183a50dfa 0x1c12322c0610df6 0x108414c848514ce 0x18437d86450e0e) (w 0x288c1d283b1075a 0x2502322c7090dfe 0x3c4f4841f13d6 0xe64055826505da))) (q (q (w 0x5422849eb854a 0xa6438282630696 0x19141a789eb0842 0x1a8c1d883ad073e) (w 0x1c341d286fd076a 0x18437d86ff1446 0x57c43642998e12 0x21b609684708c8b)) (q (w 0x1b04490806d12f1 0xe7c18e83970122 0x1bf414c80610df6 0x1bfc511870d074a) (w 0x27ae198831e8533 0x2054175800f12aa 0x265c37b4a6784c6 0xcec2398a630a36))))) (q (q (q (q (w 0xa0440c858f0662 0x17a42ad839f0e06 0x146a37bc26305da 0xcd423980cf0ade) (w 0x26fc4c4858f00da 0xbb437b8a2f0696 0x156c2908a670e06 0x288c1cf82630bd2)) (q (w 0x1bec14c86ff0dfa 0xc7c4e3433580c2 0xcd401f82e3061a 0x1b0403086fb14ce) (w 0x10041778a6685c7 0x1bfc03086fb05c6 0xc36290858e85c7 0x10041778815050a))) (q (q (w 0x108422487f30bbe 0xa6437f870305c6 0xb8e03086fb04c6 0x290419ac5210e15) (w 0x1fcc2ef84010dfe 0xb8c2b7c6ff0532 0x28cc38542e38e12 0x1bde37f82630a42)) (q (w 0xcd41fa835513a1 0x1bdc38287f30c26 0x140c37c870108ca 0x288c37f86fd0742) (w 0xc3237bc0610df6 0xd3c38182631332 0xa642fb8334861b 0x28fa19ac7050826)))) (q (q (q (w 0x1be4380833504de 0x1bfc51183a10746 0x1c1c210830d00c2 0x18437d82e30dee) (w 0xb8e37e87090532 0x1002186ca390891 0x284c4f443358916 0x28d42a9800f0bbe)) (q (w 0x256415282ef05da 0x98c511839f0dfe 0x2652245c0610df6 0x1bde1cb89550122) (w 0xa7c433865905d9 0x1c0c37b8317049e 0x541a5465984c6 0x177c200834f0def))) (q (q (w 0xbbc14186590aa6 0x10842da84511476 0xe7c37f82630916 0x1bec14c82e31446) (w 0x96c50b448b80c2 0x1c24245856e8cb3 0x21242ad89948adf 0xe64127861f0122)) (q (w 0x256415285fd13da 0x1bec281839f0e06 0x94451945fd80c2 0x17f438384130bee) (w 0x1484385835510be 0x1c1414c82e30e12 0xfd41a7848b083e 0x288c2b783290dfe))))))) (q (q (q (q (q (q (w 0x48e0918a5485c7 0x146c16382c110c5 0x270425b883b0432 0x1c0c12182490b1e) (w 0x28b210cc2630a42 0x17a42ad89570632 0x86453082ef0802 0xe9c351839f0e06)) (q (w 0x148437f8a230dfa 0x18437d82e30246 0x1ec42c742198532 0xa041418a5e8917) (w 0x1384245824314c2 0x98c29087030432 0x1bec14c82e30246 0x2924200412380c2))) (q (q (w 0x1fac43288530f96 0x1bfc09188dd0433 0x48e14c85210e16 0x25e4416815312ed) (w 0x194c03d86c10dea 0xd641a5868300da 0x1bec1318123069e 0x1c2c37e86ff00c2)) (q (w 0xdfa091c2990a42 0xbf42d3862b0fea 0x13c2140c7ff0802 0x71411a848b830a) (w 0x1fcc3e585950a72 0xe8c1aa85a910ca 0x115414084550742 0x148438581230e0a)))) (q (q (q (w 0x1c0437e83a30742 0x288c37f86dd0df2 0xa6417184a30a06 0xa0617788028247) (w 0x1b400786c105d6 0x1386048826312aa 0x1bd406787db1195 0xd34036807d0d82)) (q (w 0x12e41bb84c304b2 0x1a0c270841d0c1e 0x1c2c14f80910fae 0x14841ca8397101e) (w 0x1c0c4f2831d069e 0xb8c511839f0dfe 0x18437d81230532 0x17e2091c6ff12d6))) (q (q (w 0x26c38484c51156 0x2864434884504f6 0x1c2c38180610df6 0xfc1a781230a4a) (w 0x2864434840f0e1a 0x18437d80ef0e06 0x9fc02842998246 0x1bec50c8869108a)) (q (w 0xfc091870300c2 0x242407780610df6 0x198c091829907a6 0x1bf41d58a0084ff) (w 0x131413f88910d46 0x1c3409185250e16 0x242412d841e8533 0xa941de82e5133e))))) (q (q (q (q (w 0x131414c88a912b2 0x128c292870b1122 0x1bec0918a1910d2 0x9fc386870300c2) (w 0x1a0c2f384748533 0x1c2404d827f06ea 0x48c292870b0532 0x21a41f185a485c7)) (q (w 0x1c0c03086fb1432 0xa64384809b0486 0x9fc09185250e16 0x9643d4427f85c6) (w 0x26c171827f06eb 0x1bec14c87090246 0x186091852300c2 0x163a091c09d070d))) (q (q (w 0x9941a5427f8836 0x1c9410b86a48533 0x1c4a171c3a5074e 0xcb42b3447585f2) (w 0x2de05b80b50572 0xd2a15cc0e10d85 0xed4326432d86d2 0x159e0e3872289c3)) (q (w 0x9941a583311031 0x116c1e6456f9242 0x27c05185368b4b 0x71410582348bcf) (w 0x8d40c185108bef 0x29429a45f98416 0xf3c12745fd8142 0xa843e3462b87a6)))) (q (q (q (w 0x7e40c581fa8c9b 0x1bd402086648317 0x1b7620889648ca7 0x1bee19d83310971) (w 0x199237fc03d029d 0x106c37d4703860e 0x1f6e19c89168f63 0x53a155c2bd0555)) (q (w 0xb0415347f5802a 0x17aa3ffc48108fa 0xdfa2f5c60508aa 0x1c6c085437f8afa) (w 0x20ee11087ea8afb 0x21164b9841b1341 0x137e0b784df0975 0x2382424c4e90a19))) (q (q (w 0x96c12746398c72 0x6d427e834a84b7 0x22a60a888fc9123 0x1b400788850256) (w 0xe4c04889191242 0x23d450a86d90382 0x20f4476829f0fae 0x22a2442c3eb114a)) (q (w 0x206419d851b03e2 0x1b6a454c8ed114a 0x11aa46ec6d90c32 0x237445484830bd6) (w 0x24641328921001e 0xd3c20988850d8a 0x23fc1c983910516 0x285436c81c111de)))))) (q (q (q (q (q (w 0x23b414f87d711ea 0x17ae1f588a5107a 0x248431d806d0c21 0x12e40a984c31196) (w 0x10742f586d70982 0xe4c477851d086a 0x23d450a86d90382 0x20f4476829f0fae)) (q (w 0x12f22f5c3eb114a 0x114c19d84f50a56 0x114422788190842 0x98c0368919001e) (w 0x7042f586d312aa 0x28543eb86d911ea 0x1474477829f0726 0xfac41e88ed114a))) (q (q (w 0x247451e452b869e 0x4340a545eb869a 0x93c18b89cc8c23 0x23da442c8a5107a) (w 0x5841cb852b00fa 0x17ac44282e1068a 0x93c18b86cd11da 0xc04182883d114a)) (q (w 0xfc17542e191da 0xe5a295c265060b 0xb8429545eb90ea 0x271c47642e191da) (w 0x22a645c84a0910b 0xd1245cc4c30a01 0x232e407893702c2 0x1fda170c2e10cbd)))) (q (q (q (w 0x11242288453021a 0x113c31889068fef 0x54c0d2891910d6 0x7043fb8421097a) (w 0xcec1b088f50efa 0x1b4465851d06c6 0x1fec03e88f7069e 0x20f417083eb04c6)) (q (w 0x1fde4768955114a 0x1fec3fb800f1031 0x23b44aa88a504c6 0x23f4007814e8fef) (w 0xd3c31748cb869a 0x69c08688ca8c5f 0x704036851d0c5e 0x1f447b8a150efa))) (q (q (w 0xa7c3eb88f5069a 0xb841f58345110a 0x226c45288ed107a 0x18be47682650fee) (w 0x23b445280431031 0x18bc1a0883d062e 0xc0433647f791fa 0x18bc18b824f11da)) (q (w 0xb841f588a5107a 0xc063fb88ed102a 0xc0412c89c50695 0x93a180c7f711da) (w 0x18bc18b829f0fa2 0xc0417083eb114a 0x1dfa170c8ed107a 0xb8440a430191c2))))) (q (q (q (q (w 0x53a170c8ed0fee 0x27ac1a5462f821a 0xe641998a1c8fa3 0x5ca13cc279073a) (w 0x1fde26084b9031e 0xd2a155c2ab05d5 0x13c240bc2eb102e 0xc74260483d8f96)) (q (w 0x12e40c784c0910b 0x5cc260418f863a 0x53a44dc31d031e 0x46c0da48a58232) (w 0x2376074868c9197 0x99449083310695 0x120409d847a91db 0xbb413c82e88277))) (q (q (w 0x23be12f824e84f3 0x28fa47ac4130955 0x188c25748f7846e 0x23fe0af81a291fb) (w 0x10b421785b50f05 0x245440b8954920f 0xd0440c481784c6 0x109446349178662)) (q (w 0x98c22748c7847a 0x255e0a08496923b 0x11424acc0111421 0x13c24b2c0110026) (w 0x5c228496b898a 0x55410281e692e7 0x104c25642238446 0x11f4160848092ef)))) (q (q (q (w 0x265644680608583 0x1f6403049979126 0xa8c1de83988fb3 0x270618e84b89343) (w 0x53a4e2c3b507f9 0x27364b289c7823a 0x7e24f6c2f905b5 0x255e160847d12ae)) (q (w 0x240e10189030a3d 0x284e09785350aed 0x52250bc78b0215 0x4cc50cc14d0022) (w 0x21f6110887c943b 0x197a511c6d10215 0x115441e4a2d807a 0x18fc0ca483d8c8e))) (q (q (w 0x106c22841958976 0x28d60c881f49467 0x5d251cc1210291 0x840444175842a) (w 0x4fe09f84948043 0x1af251ac1891469 0x19f251dc3a5074e 0x1a3251ec6bb06b2)) (q (w 0x105a51fc76f06b2 0xb6220bc5390bde 0x24ec1544a418522 0x4640db4a49873a) (w 0x297e45684ae94ab 0x28ec35683b50ee1 0x29862d9875c9477 0x53a531c4130e39)))))))) (q (q (q (q (q (q (q (w 0x4e43ff41218242 0x24d626189348fff 0xf8a533c21f0e29 0x1b52534c243048a) (w 0x44c37f4a6b890a 0x29be0998a2314db 0x29be537803d0299 0x44c538c03d028d)) (q (w 0xc24185824e94e7 0x1fd600787f494eb 0x12840bf82b50bb9 0x14c22eec50f0a1a) (w 0x87c4d94a778ac6 0x1b2a53cc3f305c2 0xa441c44a7b8522 0x29fe055839694fb))) (q (q (w 0x118a321c4850c85 0x13fe27f8127050a 0x1f52540c3a50d95 0x1b02541c28504f6) (w 0x9a420d8451023a 0x2a1615282e88d83 0x2a1e183804105d1 0x202e209880b1391)) (q (w 0x19fa141c28308c5 0xa443d04a8986b2 0x2a360bb81ae9517 0x53a547c6c10dad) (w 0x20fc32f4a91824a 0x1f6e1b287da907f 0x29524dac3ef1369 0xfb44a64a5580fa)))) (q (q (q (w 0x26c61b189b0929b 0x20e246bc3ed11ad 0xfac41d483987de 0x231e07d88c69077) (w 0x17c2498c8a71261 0x10ac52745f18476 0x284e07b8a12949f 0x16921e6c4290799)) (q (w 0x10a450345a5884e 0x240e10e8902940f 0x20e24d8c3d71361 0xfa44f64225844a) (w 0x26961f489a49073 0x250a2b2c3e90ac9 0x152401d494387da 0x139425d49ed8a5e))) (q (q (w 0x3c4d54a938c7e 0x2a5608c8a109357 0x9e254bc4130879 0x10c43274a99854a) (w 0x2a76216824b1537 0x118a29dc53b0bc1 0x1e9a2f0c44b11be 0x43a54fc79b08aa)) (q (w 0x10dc22e4aa18ad6 0x11f41608496886f 0x1e5c22a87a288bb 0x1e5422a879e9547) (w 0x2a9e3c7810a954b 0x12fa554c29108e1 0x1f7c27a44bf8986 0x2aae03d81b08fbf))))) (q (q (q (q (w 0x652556c07b0cfd 0xf4c48f4aaf82e2 0x1e2c26287929563 0x2ad60858ab38f1e) (w 0x42a55bc42d0215 0x3f42c84ab982d6 0x1646262872281fb 0x245255dc45509e1)) (q (w 0x220c38f49158086 0x286255ec483090a 0x24c29b4abf8272 0x14ec4d24093812a) (w 0x14ee0558398812b 0x6d2560c20d115d 0x206c40e4ac3802e 0x2ae40d8481b82e2))) (q (q (w 0x53a40ec015022a 0x21f44498119145a 0xd3413d891a9127 0x7f40fa491b868e) (w 0x1074134844e945b 0x4400781b4958b 0x97612e82e6958f 0x53a550c55d1541)) (q (w 0xe72564c119158e 0x45c55c4acb8516 0x2392566c1b1036a 0x24d42884acf9336) (w 0x175c3208935870e 0x1b52568c7eb0fe6 0x692360c6d70d82 0x74455b4ad382be)))) (q (q (q (w 0xfbc33f4ad5839a 0xfc433f4ad78d1a 0x21040304ad98d16 0x2b6e04b86ac9083) (w 0x1d8a56ec4130ed1 0x2b6a56fc7530522 0x248c4df4adb814e 0x1a641ac893e9247)) (q (w 0x23fa570c2e10ef6 0x29c34f48ff843a 0xfbc3644ae3813a 0x180c2374ae587da) (w 0x2ba63ba810a95cf 0x11ba575c7830215 0x246c1cb4aed8516 0x1ea2577c31d1276))) (q (q (w 0x272213ec27d050a 0x8742c64af1843a 0x2bce0ff85388b1b 0x15ec21e84c311c5) (w 0x1f2c29e891309e2 0x2bd6128801a91c7 0x2bde0de80dd0469 0x79c0f4802b0261)) (q (w 0xb3c24b4af9843a 0x2bee1108892859f 0x13a57ec1710979 0x44c0a74aff8286) (w 0x2c0e1d685a69603 0x534174812b15d9 0xeb42d44aed8082 0x60c52b4b058762)))))) (q (q (q (q (q (w 0x2c1e095845c94af 0x2c0a4c1c3551305 0x128c5464b038762 0x131426884169613) (w 0x2c3608e82669617 0x1782587c45b0b51 0xfea588c44b1522 0x23c423648499092)) (q (w 0x17840098a909627 0x1146427811b08a2 0x442542c0411509 0x15d258ac5310ad2) (w 0x181c2364b17874e 0xd441aa83cc9633 0x2c7617789c29637 0x14a258fc043029d))) (q (q (w 0x2c645784b218146 0x3844bd4b23890a 0x126c2874b2587d6 0x2ca642989a4964f) (w 0x174c49a4b2b8b36 0xdc0a7493590ee 0x2cbe2ef89a4965b 0x18460d480370c21)) (q (w 0x2c82598c10d0af5 0x17c41c34b21813e 0x2cd620d88de9667 0x136259bc3a70245) (w 0x15a429844d9864e 0x2cee01b814c9673 0x2c5a480c21d1201 0x1cc2944b17843a)))) (q (q (q (w 0x2cfe20c843c967b 0xc4a1fdc35507f5 0x13642584b418b5e 0x15843168415095a) (w 0x12b226cc5310a72 0x17b44af84150992 0xe9405389349687 0x6560ca81b0968b)) (q (w 0x874053886f1689 0x9042e7835c90df 0x79c02e8a4a968b 0x2be25a3c21d03d6) (w 0x2d262bc853902b6 0x18525a5c7f51195 0xcac26b4615824e 0x11c226bc4f109ea))) (q (q (w 0x2d3620989910c06 0x13ba5a7c2530875 0x5225a8c43b04de 0x6fc11a4b53826a) (w 0x2d5e0df86a496ab 0x2d663d383a50edd 0x2a6297854d0151 0xdc086814f00c1)) (q (w 0x2d6e0a680608a9b 0x19aa4e3c043138d 0x3f41074b5d874a 0x1442107c17b01fb) (w 0x2bec0304b5f874a 0x123e247847e96c3 0x14c25b1c20d0d55 0xe40544b658376))))) (q (q (q (q (w 0x29c609c8a708153 0x54209bc137091d 0xe9450041518086 0x236c2b38684891f) (w 0x2806453878a8acf 0x2d9e33c81bf0cc9 0x269223bc47713c1 0x2d7433d43e187c2)) (q (w 0x2a0654086da93c3 0x16a25aec7650bb1 0x8d21d7c3b3075e 0x250c3a443b38412) (w 0x14e25b4c23b0e7e 0x8d42d48b6b8412 0x2dbe0a9858c96db 0x25ea08bc1171519))) (q (q (w 0x2a3636c86c3037e 0xe22516c12b1459 0x26442ba85d30562 0xfe45824b718746) (w 0x2dd63fe872496e7 0x1d25bbc0a70e1d 0x57c2c640758a96 0x54c036882c8a97)) (q (w 0xfee17a83fa96f3 0x288a5bdc0270a69 0x1d6a5bec2130422 0x2d5c35d4b7f890a) (w 0x239e473871296af 0x15f62be81bf154d 0x21825c0c0e70d55 0x2e0e3b286e50e7e)))) (q (q (q (w 0x1daa5c2c037009d 0xe6a5c3c7a1074a 0xe9c4a6439b873e 0x29414b838a9713) (w 0x1cd45c486a6852f 0x1ccc55d87389717 0x1cec11286da971b 0x2e461a78348971f)) (q (w 0x19fa5c9c7fd0e29 0x19f25cac0e101d2 0x1a7a06dc0df01b6 0x36e06d867f01ca) (w 0x39634583590ebd 0x42a5cbc3590e71 0xd643d346718ce2 0x2e5c3434b998d3a))) (q (q (w 0xffc17c80e4972f 0x2dfc3b04b9b87fa 0x1d845bf8512973b 0x4ee152813a973f) (w 0x24c21bfc32f06fd 0x2e3c3b84ba18df6 0x1cec0538770971f 0x2e96186834a9747)) (q (w 0x2e925d3c24906ed 0x17825d2c263120e 0x10d45d24ba9802a 0x45e0808116974b) (w 0xd2a5d5c42f0891 0x98c40c4bad84c6 0xbec17e837e975f 0x200449f880d0c62))))))) (q (q (q (q (q (q (w 0x1caa1bfc4550fe6 0x228a5d8c6a70132 0x2aac1a3808b066e 0x186c35648a380f6) (w 0x12144ce4bb392a2 0x2ede359810a976b 0x124c24882c715fd 0x50e0a182ce8927)) (q (w 0x7aa0f4c21d03d1 0x8740f641eb843a 0x79e10e81e683db 0x2cda167c3ed1481) (w 0xfbc14b4a4187ce 0x2bde10f8af6852f 0x10da4c1c3e91305 0x3dc4a24437884e))) (q (q (w 0x2bfe07d8b0a928b 0x2d722d1c4290b45 0x8744db4b0b8e7e 0xfae1f58584936f) (w 0x18d22c2c0f91189 0x8745024635843a 0x28164498a8c918b 0x2b4a437c3e710dd)) (q (w 0xfa41fd4a8d843a 0xfb61f68a7c87d3 0x2c921fdc42b15fd 0xf9c2474a7d8442) (w 0x123e07384e087cf 0x13864d580130fa1 0x7a23e8c4850ef1 0x27435e4ad382a6)))) (q (q (q (w 0x299449e8a9e95ff 0x2cde0a0845c964b 0x5925aec11b0bc1 0x2c945514005800a) (w 0x131434e416594ca 0x1ce43ef872c964b 0x35e06b86ae8fbf 0x7aa5dcc4130f41)) (q (w 0x4d40a64bbb8256 0x259c48f89be826b 0x17725dfc31d177b 0x4945d445dd879a) (w 0x4962da8267174a 0x81c5d2c09703d1 0x15ce2b9824e9753 0x24c25e0c34f1345))) (q (q (w 0x2741f64bc38c7a 0xbc0bd8944978b 0x186428784ad08da 0x1c0438384850826) (w 0x21dc31888ad0c02 0x131438287e50c66 0x1a1a319c70b0e12 0xfe42d4470181d2)) (q (w 0x964433824e8e0b 0x135e41884d68e0f 0x1a7a385c3190979 0x1b22418c0e701c2) (w 0xf2c1cb4bc781c2 0x2dee5bd895e9793 0xbf4191817910c1 0x8d449f8b710b1a))))) (q (q (q (q (w 0xe9c04e8b171482 0x175c3f985950402 0x17c258bc21d0fd6 0xf2c35d4bcb80b6) (w 0x24fc5e08386979b 0x25e403687eb0bae 0x2f3e07086d89783 0x2f4607c80fb0961)) (q (w 0xf6a5e9c39f0729 0x3843684bd58c7a 0x216c101886e97af 0x2f6629282e090df) (w 0x2b9436583f10ea1 0x2f6e08c8b1e95cb 0x13925eecaaf1035 0x63c4e0835f0a46))) (q (q (w 0x63e5ec82e113ca 0xb9e14f895905cd 0xb9a272c90905c1 0x10740c784e505fe) (w 0x1f413282e1121e 0xfc43ab42e797b6 0xc5c4fd44e58da2 0xb8448f89bf0696)) (q (w 0x1b4c1f887589213 0x256606e868a921f 0x1f41738a951119 0xb82173c41d031e) (w 0x18cc3864bdf8a46 0x77c20e818f17b2 0xd2c1a78bdf05ce 0xbaa173c07d04ca)))) (q (q (q (w 0xb9c02186338816 0x1f417082650696 0x1b54466897685cf 0x29844bb470d8dae) (w 0x1c341f8875b0eba 0x6e44758631115a 0x46452a81b502a6 0x226403e834f111a)) (q (w 0x2232386c90f17b2 0xd2c00c8013029e 0x1f45ef82e70e1a 0x6d20c7c41d031e) (w 0xc74210844d09fe 0x47c4f3850504d2 0x24220c7c07d031e 0xb8418e8967114e))) (q (q (w 0x1394291894085cf 0x270a386c2e11212 0x2234484c2e110d2 0x1c3412582490546) (w 0x1f40c782e7083e 0x284409c82c09387 0x107c4e181190e1a 0x1c3603e818f05ce)) (q (w 0x3fc0d98acd02ed 0x10bc23184ff0202 0x1414134844f06ca 0x63c173870d023e) (w 0x3fe5ec82e100fa 0x26fc1a5831913f5 0x1b4a0c7c2e1123e 0x1b6a0d9c76907de)))))) (q (q (q (q (q (w 0x26a173c77107de 0x1f4170818f0486 0x63c0218916831f 0x1f413289210696) (w 0x2b944768921063e 0x1d9a0c7c07d01fe 0x63c27fc6d107de 0xc7c49040ff81fe)) (q (w 0xfc43b0418f91da 0xc64485470d8db6 0x1b5a476c2ff10d2 0x274a485c6d30c32) (w 0x23d42778251061e 0x1edc45687cb12fa 0x115420986410c8e 0x249e49383949387))) (q (q (w 0x186448583ef0ed9 0xfbc36a490b8366 0x270c42849d38ed6 0x29861f8875c93f7) (w 0x1804470889f0826 0x2b3624284a10c26 0x2f8636a83f10eb5 0x23d2530ca610dad)) (q (w 0x184c1ca88ad061e 0x131456684a10516 0x29845f0848508aa 0x23d446887e4959b) (w 0xd3c1b38899098a 0x13144fd48d185c2 0x2f8e19b808893f7 0x1db63b683ef0dad)))) (q (q (q (w 0x18640d6c1ad1009 0x1e2c3c38ab30826 0x2acc24287ce900b 0x1f3e22a87870f26) (w 0x22a624288a911e9 0x163a186cbab0619 0x1b122c7c3410842 0x197a5d5c72907e2)) (q (w 0x2f9653a866907e2 0xc5c4344be786be 0x45e30a811697d3 0x3fc36183f10e25) (w 0x185628e864487e3 0xb8427283650ca1 0x114c086844c8c8b 0x12ac208830c97d7))) (q (q (w 0xc943aa88f697db 0x234430c826d05a6 0x247c1578acd13f6 0x18c43db897d09ca) (w 0x2b640e0834f11d6 0x104c1f882e106d2 0x1942169ca6117c2 0x237a30cc4e50486)) (q (w 0x234612f86518dee 0x26fc18b8619049e 0xb8429284e50c8a 0x2b3618789be8c8b) (w 0x13c431888ad11ea 0x1914487845505a6 0x1c342628be10842 0x22640df8a610a46))))) (q (q (q (q (w 0xb4e1f882e10a4a 0x259c318830f14bd 0xb841a7891f09e6 0x22b418788d88c8b) (w 0x8d40368595068e 0x191420780d50c2a 0xb8428e815f0406 0x188230ac1bf098a)) (q (w 0x259c3188411061e 0xd3c48f84f30c32 0x186644c84e505c2 0x5400788251119) (w 0x22640df861913d2 0x18661f882e10a4a 0xb0616081391119 0xe4c4ab81391329))) (q (q (w 0xb0448f898d137e 0x18545d58619083e 0x148c38684c505a6 0xb8428e85251132) (w 0xb061f88a6109ca 0xb82169c31717c9 0x185616084e517ce 0xb8430a82d3137d)) (q (w 0x247a160c2c109ca 0x1f3c3c142d3853e 0x1e4c402878e8c2b 0xb841a782d30f06) (w 0xb9230cc421024a 0x149430c83950682 0xb8429182c105c2 0x24dc1a0880e8c33)))) (q (q (q (w 0xb0440a82c10c32 0x250409286148c33 0xd9c48f842d0f1e 0x22a230ac2e1069e) (w 0x2acc3c3878308aa 0x21a43c9878b0f1e 0x21a2310c30f062e 0x203c4a08317085a)) (q (w 0x1884493464585fe 0x19142108525024a 0x186417f82ef0c2a 0xb8429182e10582) (w 0x1b0c1f787148583 0x6b448540ff81fe 0x6cc20984c515ca 0xdec5c141ad8eda))) (q (q (w 0x10ec47089f104de 0x13c431887b70c02 0xca428781bf0416 0x104c0d689fb1386) (w 0x49424281b308aa 0x225426280ff15ca 0x108416089d30eda 0x10f45238976835b)) (q (w 0x185c3db88ad0f96 0x115420984a10c26 0xbbc09284850366 0x2b944e98421035a) (w 0x1db444a84c501fe 0xa8448f41ad8582 0xb84431881506f7 0xd7c1bd89088c2b)))))))))) (q (q (w 0x186657284ff05c2 0x2afc39583ef0d89 0x167411a85990406 0x3540df84f10c76) (w 0x6cc22a8619081e 0x2b94170851d0c2a 0x225426280ff09fe 0xb0417381ad0eda)) (w 0x35b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425616602537183590800834570),(3,114359947894924),(16,7969898751338826875028),(48,11677712446),(58,1765440742353985554),(73,15089733908563597959195),(74,37782879903088682245521440),(77,133605763907758),(84,14955417426364607916704153666395979791),(91,25942769225122153660684405521167855158816384720922),(98,37783396497499936804028478),(107,8264843959342521901081),(109,85772108308513),(114,9150512885652569923662),(126,37480390031619712922959900),(127,14630510646),(135,19730448423),(136,19730841639),(139,8929264587446643253417),(144,101716571005070),(145,104575551798932480008347677),(146,136354945843407),(151,163831125205002),(152,163834346430474),(154,129204361732238),(155,1058458625931436205),(157,8670987648569691291822),(158,120960976576539),(159,130307833036971),(161,16913375373),(168,113811198918822),(176,125359158403281),(178,5111781311528204629397266617581624),(179,4206308038458818846738),(180,34458075469069042502090770),(186,76473487157030168680571050),(195,126034796609696959604080660),(197,102816485294234),(199,133055538389142),(202,76171477315281164491440278),(203,1135043461982617789),(214,9298276038912874512479),(217,126458467762271),(237,136351858475181),(243,1414163272303001642),(244,1414163272303001626),(245,1414163272302936090),(246,1414162721943142426),(263,37480390031619712855851036),(268,36573585135079579833532448),(273,11585118260682304167978),(274,10551947470165694996494),(277,299616854830487293131156373538),(288,14499591248083033849922),(298,179225630408775),(299,179227241021511),(301,8523422699330979070151),(302,936862535504175246),(307,127008761307302),(316,8412701699742960402574),(318,133606300934345),(319,74962366992199753001402566),(320,517488256119320807409365237782),(321,136355079921832),(329,247615514018881117783834509330),(331,12765628834200420605963),(332,14497210518),(333,12175328513094859710474),(334,6775141880085588885621298107613254),(341,8634058125027915120782),(348,100062068129825),(352,133055672705119),(359,12322906976431257542726),(361,8412728727938801459403),(368,1835103),(369,57128644878783260614418486),(371,138553095848031),(384,109417084843002236905455690),(386,114363102445713),(390,1117019716349272262),(393,1522266157712302098),(394,1522279351851835410),(406,123708346933398),(410,299616552193190518950048956448),(415,73752592536779443454320793),(440,14496194583),(442,1094495120471482569),(445,8670996659068152176843),(447,168800160878671465421519274137336574099488),(461,986403780672307293),(471,123314123386407213708361757),(473,11806195461140892614685),(486,37782953631507185939152930),(488,1139536065151606984),(495,1135030266232520860),(496,1661881594988322848),(499,4612208489316584243260),(500,12987052816778924777545),(501,240188175866973202366140203030),(502,12765628834750780792858),(504,13825204278),(508,1842040973782655010),(509,563016481727365219),(522,194620672491619),(523,4206317070949995151394),(524,194621209395299),(526,15705358563),(527,16242229475),(528,16242262243),(539,4427691511731091570722),(546,75264229494205337832972438),(552,1117019716348993711),(558,1135036313881641130),(561,136355079848104),(570,927841585306673206),(571,130305953980587),(580,1657393389329047629),(581,13872496536163193389109),(582,4612208495364770857040),(583,37782510954694209008238621),(584,138554371817676),(585,9298226494914899878030),(586,130307833036972),(587,138554371571884),(602,136355885244595),(607,1094498968359288949),(614,828762947891413043),(618,13724918087124272185396),(619,7626493056676983223133020365422626),(620,61479310120983581885907998329176211490),(623,1121529913046163637),(624,133055537922191),(625,1117027414004367540),(626,15369617503),(635,136904701657289),(639,15369715807),(642,15503917239),(643,111838699131638170830815314),(655,28991799358),(660,1751936541212688394),(661,13960339601),(662,1769950939722170378),(663,1787965338231652362),(664,213311967100962),(665,14315123807345938333762),(666,1823994135250616330),(667,1842008533760098314),(668,224856839192610),(669,990912328102273181),(670,3449143),(671,3481969),(672,3514655),(673,3547451),(674,7674768860558251925646),(677,4243174508307478405146),(678,51681207574543),(679,3416349),(680,3514653),(681,3383583),(684,1117015865104793657),(685,3547423),(686,216060746170402),(687,3911160132179350274058),(688,3187043),(689,3187015),(690,436899747296043070),(691,136351656902713),(692,3186983),(695,125358218330254),(696,3186987),(697,8523422701530337919180),(698,3579091739247529934880),(700,3350827),(701,1396182408629731366),(702,9150404814659709632569),(703,3219787),(704,1657393389530579024),(706,3689646084756601200650),(707,3547447),(709,3383611),(710,423371354281492506),(711,614091408131751984783917998280),(712,9150404784419448447030),(713,23287545918),(718,3547457),(719,4464575988282283245624),(720,8634067138824709456076),(721,37480722275694266527842370),(722,309521583849251543470790049826),(723,14942313105852063088706),(724,15052993570294320398402),(725,3318091),(727,3318099),(729,9298086821201158496334),(730,127558852821199),(731,125358017028167),(732,11806195462790361382941),(734,3383631),(736,10551974489564368805902),(737,3514703),(739,3187027),(740,101167351095319),(744,309517352055422027111600873532),(745,3416411),(747,3514715),(748,2515266406971510306941989988876316),(750,34714767393885933318021884050347961804440849514530),(752,1117019716348870822),(754,37782510941179012079419423),(755,15089733922307694649371),(757,9335079442422691332250),(760,34458075586179676921987090),(762,12765845008632473411666),(763,11806479223652149010464),(764,114859759342597480827494432),(766,14942272563556993196059),(767,309520072249205632218914324512),(768,3383659),(769,3416427),(771,3481963),(774,15101239506),(775,139104530219221),(776,767575721133716148941920321551),(781,10551947470165694996502),(782,133605361385622),(785,3416435),(786,3449203),(789,1026944424931295389),(791,11745214503),(793,1013429227063132302),(794,423371354281426970),(795,3468402267056396288026),(796,109416789780675346681192522),(798,133605831188693),(799,133605831123122),(801,4612167960768430080062),(806,1058459725644292241),(807,8707921672962785788108),(808,1040455773233684678),(809,113811668459574),(810,12282306713),(811,3579091739247529934879),(812,1121523315976560841),(824,98967590600848),(864,127001244287006),(878,127006881423459),(891,14497136807),(893,133605831155925),(895,11745411217),(896,837753100084658209),(897,1013424829016490038),(898,309515236066230751995881824290),(899,76472970792327787375550618),(901,134156727787698),(902,138552290541663),(980,133605361385670),(981,118760544854169),(982,1504255607157899334),(983,196819561537603),(984,1094503917571219669),(985,196819561537571),(986,1914154643182379078),(987,3383655),(988,2629919),(989,97019765291200619829477398),(990,1117019166458323040),(991,9150621011629736509529),(992,3579064710502537543712),(993,86447346669393527331102742),(994,1058459725644046478),(995,932357836364963985),(996,102816283074587),(997,3449209),(998,36574286156376083284820000),(1000,1053965466496508000),(1001,8264979067335235330075),(1002,1094503917638443206),(1003,125358889861273),(1004,12215238750),(1005,1026944424931451097),(1006,1695887),(1007,41210611589628740188066691079513505824),(1008,299612622926008835875686055961),(1009,1585320401054597151),(1010,1693419988130259032),(1011,8486484160886587252763),(1012,2892063),(1013,28723363902),(1014,28413114347620815381717014),(1015,3468267126628559273998),(1016,27716730939),(1017,27716730942),(1018,1433751),(1019,1094498968359354550),(1020,28413151371725998391779357),(1021,127008090243279),(1022,4612122917624927993888),(1023,8670987648019868377263),(1024,3579091737048506679328),(1025,240186966941153587736965496854),(1027,4464634535077439062072),(1028,3481959),(1029,34760565381074805980643366),(1030,4464634540025644253246),(1032,11806479191216354689056),(1033,133605428519114),(1034,14497218767),(1035,1040456872140914830),(1036,8412692695292820635790),(1037,133603213639863),(1038,8412557571909225906343),(1039,1026937277300465809),(1040,128649974784033),(1041,307042076882518956593744773186),(1042,1058448728514674830),(1043,1094477526137757846),(1044,101167352111254),(1045,126450683093025),(1046,3468267139824309649430),(1047,792347517355601882278124781600),(1048,10469777441),(1049,108205613165563492789141574),(1050,15503917209),(1051,12483739711),(1052,1504255607157899278),(1053,28723388447),(1054,1715937986267111480),(1055,15033565217),(1056,12483674206),(1057,127558852591791),(1058,9298253517067185127626),(1059,14020088512500382261301),(1060,63145469517485573163278127267844948048),(1061,14497161366),(1062,2629947),(1063,1044962122311065775),(1064,14020088512500852416604),(1065,3514721),(1066,3481935),(1067,3383643),(1068,12802477288001504935968),(1069,3416379),(1070,2580767),(1071,14698610901),(1072,30226244885683271100694562),(1073,127007553347786),(1074,28186492990),(1075,1139531116141191322),(1076,1026944424327389391),(1077,3383607),(1078,13355924648406880313355),(1079,126039482375448200147853343),(1080,2547999),(1081,1040432131183337622),(1082,1139536064883155144),(1083,3416445),(1084,1135006073687965820),(1085,7674566194725924225164),(1086,1491007),(1087,16309330098),(1088,129205167055014),(1089,1062978718233223343),(1090,133605831172274),(1091,127005875363982),(1092,2892111),(1093,114363102470286),(1095,138548934582331),(1096,1121505171148685462),(1097,516126),(1098,136354072559711),(1099,1612355193964904486),(1100,136353267253343),(1101,1094498968963334326),(1102,1053905541636317214),(1103,1089999759597133854),(1104,8634085096041432768608),(1105,7969822202790015107225),(1106,12282355854),(1107,16309330130),(1109,127007553347726),(1110,3383667),(1111,1711436585058926652),(1112,13892706334),(1113,1657391190574424144),(1114,3121515),(1115,37481017459632091525709858),(1116,1121523865061097589),(1117,3039543),(1118,65289669010057027776749704),(1119,102816753819802),(1120,102816082665614),(1121,18740564079058765050282010),(1122,777500098112323837167787278395),(1123,54429315383306),(1124,13872496542212319518776),(1125,1040432681274695830),(1126,1135043453391888414),(1127,102816283836477),(1128,127008761381065),(1129,287236849347511855567058911254),(1130,1117021357562339383),(1131,104576695564619044209549341),(1132,13651153631026661179442),(1133,136349642858551),(1134,981868288160776225),(1135,127008761258150),(1136,1630371791766306890),(1137,1042418959786412277014991396902),(1138,14020088512500852293692),(1139,1117005969499996217),(1140,240188780772735499330029838367),(1141,1693419987257720888),(1142,8966144564246968131734),(1143,1040456872476901575),(1144,96218408665131),(1145,129205167054990),(1147,3689727159996663791687),(1148,13651108582383788974135),(1149,9335079442422691348680),(1150,1878064824006098994),(1151,11437499272096421175334),(1152,11585073225236054728730),(1153,563001634427650090),(1154,264947581558443103177536692253),(1155,15369625702),(1158,118761148981398),(1159,126457662455903),(1160,133605361270938),(1161,3449191),(1162,127007486197935),(1163,1026940026213752974),(1164,1720487),(1165,1026942225169875094),(1166,127558852665510),(1167,125359426838732),(1168,14094557334),(1169,1026942225572528328),(1170,1026944424931451080),(1172,1914089222441615402),(1173,1094477526070509718),(1174,1094477526070542490),(1175,2535600817310735779875735797661730),(1176,9298276039463033012434),(1177,125358017396889),(1178,8458366497383650343857979038072858),(1180,14094508182),(1181,120410617782426),(1182,37783396492988639521259576),(1183,3579091739248066805792),(1184,9298217483321558556876),(1185,3948017612972844769342),(1186,450391852064268298),(1187,9298276040561604878514),(1188,7505387856700126030729720984199195),(1189,1026944424662892697),(1190,104576031414278396255133725),(1191,4612167955270737575996),(1192,86441664356061815668711446),(1193,8412665670396320243912),(1194,127007687565462),(1195,9298217483319410770074),(1196,927825091356794911),(1197,13577366647034503503951),(1198,15503868054),(1199,222108060123170),(1200,4280162592940142247998),(1201,1099011914909311159),(1202,15503999119),(1203,1058469622188753101),(1204,1657384043413250121),(1205,13872514559911175979064),(1206,11806443162419402809376),(1207,1950092727538876448),(1208,134156727762995),(1209,127008760971415),(1210,133604756594739),(1211,13651113095330943262770),(1212,3468267126628559306774),(1213,423372453860278304),(1214,1612355193965133894),(1215,1396146674501828630),(1216,1657384043480358991),(1217,12987052816778052313120),(1218,106389936675054052161355801),(1219,3579091737048439570464),(1220,1089990971088339142),(1221,114852565067372739238002739),(1223,15348127970173423124512),(1224,27918057534),(1225,37782510954694209008042013),(1227,1687726),(1228,1089998118048170185),(1229,25569247294),(1230,4612208495364099768382),(1231,1135036313882042570),(1232,1058469622188712090),(1233,14496743507),(1234,1585320401323024416),(1235,1612413469289406534),(1236,1612413468148555846),(1237,1720463),(1238,977397129965658290),(1239,104576031423286146071412815),(1240,1139544310682984601),(1241,3579091739248066805785),(1242,12765561280205473407007),(1243,423370803921633306),(1244,1026942225773822109),(1245,1139536064882999453),(1246,6383294111765278867592),(1247,1769682),(1248,134156727894235),(1250,106390084249006641569333277),(1251,15503843503),(1252,28454928446),(1253,14832804050),(1254,15503999151),(1255,12766097270135124099163),(1256,500916249595990120877827675837286534676546),(1257,128657491050591),(1258,11806353090426855424025),(1259,1666456668710273139),(1260,118760544583763),(1261,827042477460491789297842208840),(1262,623996742166823858302160109778),(1263,12322848430735546228806),(1264,1135026962529263709),(1265,111838108835827811588194388),(1266,16309248216),(1267,15503868087),(1268,15503917206),(1269,133055538471123),(1270,2877989331767002259466),(1271,14496743495),(1272,1630361895557636173),(1273,986391685037965469),(1274,73450951463264434129682638),(1275,133053592027315),(1276,1089973926376063130),(1278,11437787504121840328726),(1279,3579091739247462826016),(1280,15369650290),(1281,127558852821063),(1282,9150404767373192331294),(1283,37783396502004084039499810),(1284,7707625170971151912696707281289250),(1285,114852565094394337404878905),(1286,13651113095329265180691),(1287,3579091739247462826013),(1288,1089973376687325334),(1289,297269464129486858),(1290,136904500256972),(1291,1089970077414260850),(1292,1433770),(1293,14094483479),(1294,12550791341),(1295,1094478076094898330),(1296,1121529913650503881),(1297,98967590600734),(1298,921139219441970303187357958226),(1299,1121530463204868153),(1300,1121523865060548665),(1301,8412701696994047139994),(1302,102816283074603),(1303,1089990971088298185),(1304,76473708738656327737770163),(1305,1094503917571063974),(1306,102816753819818),(1307,129207314809039),(1308,101716571013289),(1309,1135026963334570077),(1310,9150287705671201398812),(1311,9150566928848098377817),(1312,12765583798204147130397),(1313,8265136760399987286172),(1314,247617327407619545277181362210),(1316,1053962723422486682),(1317,4206308040108220506130),(1318,114363101986891),(1319,297140974714950986839901093940),(1320,1026942225639629000),(1321,30226724537062932370325538),(1322,12282380463),(1323,36272091640017462015500322),(1324,517249969341432039186687935647780430217282),(1325,14497210449),(1326,1058460275534569670),(1328,133054732320863),(1329,8486321992267675230262),(1330,4464580491881910616120),(1331,119858981978175),(1332,1135028616763613340),(1333,128651249950750),(1334,11745435793),(1335,842272098110021662),(1336,1058448728514674833),(1337,96218677321873),(1338,1026944424327389329),(1339,179776862453794),(1340,436899747295846425),(1341,981843547941068830),(1342,53330340937759),(1343,990912328639144093),(1344,1135026959375114270),(1345,1094503917571219657),(1346,8670956117324985655441),(1347,1013423729169260689),(1348,684613670324084766),(1349,9298212923638247186507),(1350,11437499272096421175318),(1351,129208119345182),(1352,128104850071694),(1353,9298276039463032750258),(1354,1089973376687399062),(1355,13208386729564038815782),(1356,8670996655768945770638),(1357,8671001163217602461900),(1358,129207985979598),(1359,1135043460975263849),(1360,450389653040980002),(1361,1117025763930816617),(1362,1117021365884239977),(1363,1116991675178483832),(1364,13355924648408021327914),(1365,101167352135833),(1366,100615447625752),(1367,76171477315281164759933111),(1368,1026944424931434653),(1369,1135043461781430389),(1370,76171477310752275358351477),(1371,124806650757288),(1372,8412557571359201657000),(1373,1693419988130259000),(1374,61057653792573688533327926),(1375,15772115119),(1376,1711436585058926621),(1377,109413756493990),(1378,128658431565990),(1379,12349530255),(1380,12349530287),(1381,120410617364555),(1382,1769555),(1383,37783396492988639789695036),(1384,4929066278123741773621262914387994),(1385,1414228693312036890),(1386,1121521114201645228),(1387,119856968753176),(1388,113259898986520),(1389,981870484633411611),(1390,8486484121854260568154),(1391,8265123242997524987979),(1392,599230684468377668925912498208),(1393,85768014356507),(1394,14631419999),(1395,1878060425422651434),(1396,1008905284121591904),(1397,1035926881885814886),(1398,109415461452999943349174379),(1399,1094500068474699926),(1400,28454928443),(1401,1842027227270045730),(1402,747680011046158407),(1403,1441184869798633497),(1404,11585897409256698110002),(1405,63),(1406,1099011913835569335),(1407,9297861642867312123931),(1408,11745435790),(1409,122408351372412926619615298),(1410,123315045737123898500644930),(1411,1135036313881641003),(1412,6863017558368784269427),(1413,539779337260333621221463228444),(1414,127008761307311),(1415,123314898185690955624579138),(1416,9150625516330419536014),(1417,109414243783225349371682914),(1418,459422141063159842),(1419,2028481149145902771803269584125981),(1420,1914089222441812010),(1421,309521583849215517422550155298),(1422,13893189713),(1423,13892968614),(1424,14351864159359312584731),(1425,4612167957469895024682),(1426,9297843626821280489496),(1427,1711436585663012924),(1428,1932097572630552608),(1429,1445708812874539040),(1430,11745411087),(1431,1855536378965254176),(1432,1396207701826396210),(1433,470969739345992489385703566724623493185554),(1434,1094503917571088550),(1435,9298226495469085237418),(1436,162184676409378),(1437,11745443855),(1438,117570471175457090184601610),(1439,108211921663782136115421222),(1440,1824007332746125330),(1441,8195009592078595304595242908794914),(1442,297135835857880420980431011864),(1443,777460802746696892727100358698),(1444,1012729857055509386751004598306),(1445,127005942538415),(1446,34760565381074806249078826),(1447,13208337187768711635017),(1448,931039112868096016611281748041),(1449,129204361732262),(1450,11806461176817912307744),(1451,1116992773615460380),(1452,9298276025712023183453),(1453,93468018589758),(1454,9150625516330956480680),(1455,14020088509750865256508),(1456,1425502),(1457,927827293534535741),(1458,1747451634826797090),(1459,136351656837177),(1460,8634058061797673951294),(1461,1842027227269840925),(1462,435578046712659140037342491049290899914781),(1463,806196014372839450),(1464,29319919523410516331724826),(1465,309515236545922659105995464738),(1466,623976789503702350425024282656),(1467,6863008500583537827867),(1468,6604614473612960137271),(1469,30225580694794281433579535),(1470,851283145185796126),(1471,1053955570891857998),(1472,927827291655487521),(1473,8043185786288417079348),(1474,936836693155217423),(1475,9298212975316300472413),(1476,104576031436796394391986205),(1477,7018293135022669957784852675117087),(1478,113648177664765879021682744),(1479,86447494243346117275418638),(1480,115462009700441),(1481,539796867865341181457382948896),(1482,10201341985),(1483,9150422813660022513722),(1484,9298275989428407902297),(1485,871584748658466979382133751840),(1486,1135035762783133774),(1487,114857251076358489888112700),(1488,9298276039463033053394),(1489,9298140900131283918875),(1490,11584825526706189361181),(1491,9150593986187239162008),(1492,11585118260681968443421),(1493,113262180687930),(1494,127008090218646),(1495,8523422702080093708430),(1496,8043618171433854951451),(1497,708167594684214036332414230550),(1498,4612208494814343954494),(1499,810742502202245148),(1500,9298212923639857995875),(1501,1414224295265525786),(1502,1058471271858921682),(1503,1094503917369958619),(1504,240188780772735488331692105754),(1505,9298276039463033086162),(1506,104576031414278396255363101),(1507,113256207859745),(1508,1139531116342124698),(1509,34458075586179676921987095),(1510,9335169515515353694236),(1511,136347495702561),(1512,203417369329699),(1513,120410617757789),(1514,76171292771278136769462476),(1515,15368724513),(1516,2039903),(1517,13893034159),(1518,9298276039463032807607),(1519,2072671),(1520,128656685744223),(1521,65289853522512868277403784),(1524,8412728727938398822607),(1525,1040455772024938535),(1526,916150590995370662466572673106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456094,get4 s2456094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c33583ef0cbd 0x2b9417081ad07df 0xb842918bd90582 0x694036895c835b) (w 0x13cc26184bd02a6 0x182c30285870f96 0x2b640e0834f0a3a 0x23841f882e106d2)) (q (w 0x6b418e83950516 0x24c4208841d13ca 0x226438685a10492 0xb060d6831d17c2) (w 0xb8416082d313c9 0x6b418e8395114e 0x2ef2160cbd917be 0x6b4170831d114e))) (q (q (w 0x4422742c18582 0x18143e584f508a6 0xa2c20888e104c6 0x218c1318baf061a) (w 0x46170835f069e 0x24c448b80430135 0x148c1738011083a 0xd7c1b28ad70382)) (q (w 0x3fc27f8ae506d2 0x149444a89d3035a 0x2b9440a82c105c2 0x54c25f40118582) (w 0x6fc28e81a509e2 0x187c30b85870f96 0x121444a84550942 0xb9c0d9841d0a4a)))) (q (q (q (w 0xc64291806d0ff6 0xbfc43488ed123e 0xb844e9801105de 0xb0407f84ff15ca) (w 0x148c4984011835a 0x18c43db897d0822 0x6cc128834111d6 0x2b5c43182e50382)) (q (w 0xd3c1b4835f06f6 0x4444a81ad01fe 0xb8457284ff0a4a 0xb0457288150582) (w 0xb0457282e107de 0x14940df88988023 0x13c207fc3f105c2 0x161c3e581a717d6))) (q (q (w 0x2144036864b0c8e 0xe7c28e825f0696 0x13145f083f10022 0x20f442841ad8e1a) (w 0x226426281ad121e 0x10845f080ff0a4a 0xefc3868a61073e 0xeec1de824f123e)) (q (w 0x6b627282e10022 0x19045d588cf11c9 0x234c456815302be 0x1b44cf84110956) (w 0xd2c187838d071e 0x247c1f8839f068a 0x1c3426283bd09ca 0x98400882e1077e))))) (q (q (q (q (w 0x6b407f85251132 0xef42728a61049e 0x3fe17080110776 0xd9c1b2878f049d) (w 0xb842028814835b 0x13c207fc01101fe 0x161c31881a512ea 0x104421d85fb0f6e)) (q (w 0x226449881bf08aa 0x94412f890f0a4a 0xfc448f824f0f52 0x1b41dd83bf0a3a) (w 0x4417083bd1236 0x6ce07f831d114e 0x229c48f8375049d 0xef407f81b3063a))) (q (q (w 0x3fe17080110776 0x3fc008840705c1 0xb84202801081ff 0x6ce07f8ae5102a) (w 0xbfc20183031245 0x2b9400882e10366 0x1682008c0ff09fe 0x2cd207fc2490636)) (q (w 0x23bc3d441b3821a 0x1cd4560873a8583 0x64c03542d38d4e 0x11ea035c089011a) (w 0x445ad42e1858e 0x1d841f6877085cb 0x2bfc3b842e78f42 0xdee457876a85ff)))) (q (q (q (w 0x21dc2e982e7070e 0x44502438d8022 0x4c007834a871f 0xef606c865c8777) (w 0xfbe38d80710d25 0x1b2c36489430da9 0x44053838687e3 0x101e07786668807)) (q (w 0x1d4a255c0a71781 0x3843bc44bf978e 0x13ce06e868e89cb 0xe3227fc21d1021) (w 0x1b2a1c6c06d1346 0x139436a451d81c2 0x1b2c06c86ac8b33 0x181606e867c8bf7))) (q (q (w 0x11bc1f681e3115d 0x1fcc30385d70c82 0x121410e8af10fd6 0x80c1bd460b8022) (w 0x8745b78ad08c2b 0x18f41f146178022 0x18664fa841b0596 0x4457b80710f75)) (q (w 0x18862168a9a8c3f 0x250a31dcad31269 0x1d844df8645861e 0x29f443b8a0a8c8f) (w 0x192e0088991127e 0x27d420d82cb17a9 0x165c2c5863a8e1b 0x10445e1458b8b2a)))))) (q (q (q (q (q (w 0x18ee1018b9e8b2f 0x182a3b6c2030c2d 0x21dc31d86d50522 0x4410e839f1322) (w 0x15ce45385728c17 0x1db22e8c0110ba1 0xe7c305863b814e 0x18ac1358a088c17)) (q (w 0x182c4cd86148edb 0x1856008821d073e 0x1eee103809d0c2d 0x190a3e7c40307e1) (w 0xbe42b28bb509d2 0x1db435547fb8022 0xe7c4c887bb10ee 0x1b8c39e8755043a))) (q (q (w 0x1d7c00882030eae 0x80c57186168edb 0x9ac1e647bb873e 0x1e0c3a386eb0c56) (w 0x17bc20c897c900b 0x1ebc504853904a6 0xe7c40284550f66 0x134426789f50852)) (q (w 0xe7c28985110906 0x264443b84650946 0x4410e88651226 0x27744e788448f5f) (w 0x80c3d748058022 0x1db63dd86150eda 0x1b623d7c251134d 0x1db41018617014e)))) (q (q (q (w 0x442c5476d873e 0x1afc1f48a068b17 0x29c36486cd0d8e 0x21dc30b85130a22) (w 0x8743f588531322 0x1b6230bc2030022 0x4410e899110de 0xe7c3b686170efa)) (q (w 0x16ac129829c8c2f 0x13444fa895f0ed2 0x144411f82f70906 0x21dc2e18a090a26) (w 0x8741cf89910fd6 0x1b943b2873f08ca 0x1dbc00882030ea2 0x18aa2d5c6150c2e))) (q (q (w 0x288430c870d0862 0x18562d5860b13ea 0x2d3a30bc63b0d91 0x79c0be8a4f04ee) (w 0x11ec23f84110256 0x80c2b283e70656 0x1b34145828d0596 0xe141ed86d30d8e)) (q (w 0xe7c18783330806 0x26fc00884e7043a 0x244c30585250c2e 0x264443285430ba6) (w 0x128c1cf86150a3e 0x5f600885ab043a 0x11ac4ad82510db9 0x16f4300853f059e))))) (q (q (q (q (w 0x121417c86410c92 0x2aaa146c291115e 0x14942d541d383a6 0x4410e85748b7b) (w 0xbe41cf851d0c17 0x5f43a885bd0ec6 0xbfc2c982e682fb 0x5f410e839f0c32)) (q (w 0x20143d042ff8022 0x1e4c4c889430ba6 0xc3c29285bd8022 0xbfc1e783d30ae6) (w 0x1dc43b0821d073e 0x21644da42ff82fa 0xa4436d801101c2 0x1dfc38682f90f42))) (q (q (w 0x1dc43b0839f05fe 0x1ebc1a242ff82fa 0xb9c187828b133e 0x1b6c0538403136a) (w 0x264443285d31226 0x1dc410e839f0f4e 0xbfc29280110f36 0x23a436d42ff82fa)) (q (w 0x1dfc4df82f9061e 0x1d843b8839f05fe 0x10140bec01102fa 0x181606c860485ff) (w 0x1b2425f886f131d 0x185e10e85648c2b 0x443a986150ea1 0x18664d786d48c2b)))) (q (q (q (w 0x6e431dcac91081 0x187c2c5871709fe 0x1a3c10180a701ba 0x8741cf87630d9a) (w 0x162e008836f03be 0x182e1cf82f90c15 0xdbc30a858b172a 0xbfc1a7839f0b56)) (q (w 0xbe43a8458b82fa 0x185614888e08b57 0x1e8420e86451261 0x1dfc30b87608c3f) (w 0x162c0be834f073e 0x48c35b417d85fe 0x174c008821d1286 0xbfe008821d1322))) (q (q (w 0x1b541a3806d1765 0x2b8c17f83ed061e 0x1fac2a089910ba6 0x5f217fc011043a) (w 0x984499458b8a46 0x1e7c4c286968c2f 0x1fac4a188530ef2 0x28fc49f46498022)) (q (w 0x1a2a36ec0110ec6 0x2f14357470d9366 0x1ebe4ff87628edb 0x1d4c3a88a410d55) (w 0x1b7646e86dc8f77 0x1de4357894d0d99 0xbfc4c888310ba6 0x2c5a17fc011043a))))))) (q (q (q (q (q (q (w 0x1cf437186ab097e 0x203e00887530eaa 0x1b32408c857165d 0x20c641886af01b2) (w 0x1d4217fc2ff101d 0xe7c41882ff0f5e 0xbfe008858b043a 0x1de456f89b50d99)) (q (w 0xd1c03d87f68f5f 0x8743e7480f861e 0x1ec20e87f68f9f 0x1f3c18783470ae6) (w 0x174c42987af1736 0x77c10e89910fd6 0x100c30c483d8022 0xe7c41e46198022))) (q (q (w 0x20f60be83d707b2 0x15cc18785930c31 0xf5c1ec821d073e 0x203c5ca46198022) (w 0x26442e987af0f9e 0x107400881df043a 0xe7c41e84bf0c32 0xbfe17f858b02fa)) (q (w 0x1d443b1851d13fd 0x8741cf858b05fe 0x164c3d742ff8022 0x27d22c9c011043a) (w 0x6fc0b346198a2e 0x48c11a818100aa 0x153c2e9859d016a 0x8044c8851f0b1a)))) (q (q (q (w 0x1dcc3be86af013a 0x874251839f0b16 0x268c20140558022 0x26444bc85d300da) (w 0x1541ea86cd014e 0x440be821d073e 0xb2c30783dc80ab 0x1d8a05ac9f50836)) (q (w 0x290a02ac0550b16 0x18640be41818486 0x4410e84aa8a9f 0x162e17c86c88957) (w 0x4410e85750956 0x12ac30587508957 0x212a02ac055073e 0xbe41f544ab80fa))) (q (q (w 0x8743fc86ae8c17 0xc3c29187af8022 0x1f3e0be839f137e 0x1ec12889a90fed) (w 0xc3c3478347068a 0x1ef4366840301ba 0x1fac43285d71226 0x1f3c1ea854f0eee)) (q (w 0x5f40ef821d073e 0x100e008805505fe 0x5f420185230ec5 0xd4441189808807) (w 0x1ad41f4856508aa 0x1eec35d86b10d52 0x177c30985d70246 0xfcc10e87f30fd6))))) (q (q (q (q (w 0x39c35641238022 0xccc1ee82af0246 0xe7c30c89bf061e 0xbfc02a84650a06) (w 0x48e20183f302fa 0x25f22a7cbd71375 0x193c48984110b6e 0x38436c851710ca)) (q (w 0xf6410e8b951056 0x48c2a78619048e 0x5f417f80550806 0x162c2ba40558022) (w 0x148402a41238022 0xd941e8405582fa 0x1c4c53c868a85ff 0x229c32287868807))) (q (q (w 0x1db43a9454f8eae 0x264417f85d30ef2 0x4410e839f0a9e 0x2e0217fc17d00aa) (w 0x16de008893f0aca 0xe7c17f834f043a 0x25d42c642ff80aa 0x274100830f101a)) (q (w 0x1df435787af0eee 0x2d42db8011043a 0xd3c10e839f05fe 0x27602a817d080a) (w 0x1c5417fc07b1051 0x167411a81b9037e 0x8041fe85e91082 0x1dbc3b186ad01ce)))) (q (q (q (w 0x10140c08377013a 0xd3c0ef821d073e 0x27600880550672 0x1dda0c0c39f0b25) (w 0x71c0c08a830b3e 0x1df44dd87d70d1e 0x1541a7821d0eea 0x5f404e83d907aa)) (q (w 0x159438641818022 0x1d5a2c9c011069e 0xd3c2c987d70aca 0x15410e839f0302) (w 0x6060be809d07b2 0x1d9c3b187d70db9 0x2741ea83d90302 0x1540be821d073e))) (q (q (w 0x154290817c80ab 0x258c0b8894680ab 0x24c42088614813b 0x1904187817d8c02) (w 0x1a9c10682d30ba2 0x60639487350e76 0xb4e008856712f5 0x181433f80e30d3d)) (q (w 0x1aac4a186b681c7 0x26442e983870132 0x164e008887d07e2 0x1b6a2dbcb630ec1) (w 0x4410687a1120a 0x121457389908c0b 0x181435e86b70522 0x18450c812b0b6e)))))) (q (q (q (q (q (w 0x441cf887d05a6 0xf7c20285050c8b 0x10745ee86448dbb 0xe7c02a81810dba) (w 0x10241ef464581c6 0x444cd8b9e8813 0x26441c689788dbb 0x253c35b438d8022)) (q (w 0xe3c1c680990d7a 0xfec470438d8022 0xa444c88bb50c06 0x181435e86bb0d6e) (w 0xe7c43e838d0b6e 0x111c0ca470d8022 0x5c403d81b70696 0xf7c1b484350e1a))) (q (q (w 0x164c55788a2832b 0x65420e89bf061e 0x60432283690812 0x6561cf83df00aa) (w 0x1b6c36a899b1581 0x18e2223c01101b2 0x2ed44a186030986 0x1adc2c9c2911322)) (q (w 0x21f422386bd0d56 0x641a544478022 0x111c0b8807b036e 0x6043228369032a) (w 0x6061ef8055073e 0x1a9c30a88b51581 0x65639487350e76 0x18145ab882d0d49)))) (q (q (q (w 0x4443e838d0b6e 0x54c0ca8afd088e 0x246c25e841100da 0xccc19e863d06be) (w 0xe7c0c0824d0492 0x3420c0c3df00aa 0x147c2ad8667170a 0x1a9c3628afb0132)) (q (w 0x36436241958022 0xf8c16282cd032a 0x18320cac0550d4e 0x10240ca438d8666) (w 0x26a0cac3df071a 0xafc0ca809b9106 0x6041c683e30596 0x26420c0ca6907be))) (q (q (w 0xe7c1bd887715f6 0x6043b886ad041a 0xafc04d41958022 0x6541c683e30596) (w 0x29a402a81810e56 0x442c9409b87be 0x65632387a08303 0x26e1ef85250135)) (q (w 0x42a1c6c0111321 0x27a20b7c16f0266 0x39420143df8fea 0x2841f643e38ea6) (w 0xd542eb82f10be2 0x20ec2ba894306a2 0x19e433780110ffa 0x19b4334865f0cea))))) (q (q (q (q (w 0x5bc0fb440390fa 0x5c452a416f83f2 0x111e08e86fe8813 0x2d82201c4030cf5) (w 0xd442f845938022 0x47c03e892a8b6f 0x1de457d8942823f 0x1cb407086c48c0b)) (q (w 0x18e64a187788c1b 0x190430a83fb0a19 0xe142ea88570c0e 0xfee00884850522) (w 0xf3c1e98ab10ae5 0x1904424895a8a1b 0x182430088530c26 0x191600882f9090a))) (q (q (w 0x1cb432285970c29 0x1ce41fd830f0a1a 0x1cc439487350e76 0x17d22cbc435073e) (w 0x7f44c881f70ba6 0x18522fac0110dba 0xa441c285d50c0e 0x1f2450445d58022)) (q (w 0x26442e98877070e 0x1d2437687850f3e 0x9ac2fa85bd0baa 0x104421684b70c56) (w 0xc3c1e983cf073e 0x14f459845d58022 0x18ac432815311be 0x1d5c3af87130bea)))) (q (q (q (w 0x18aa322c011073e 0x1e3a323c40511a2 0x16f4323878707f6 0x15cc18785d50c8a) (w 0xe7c204840510fa 0x2d841e983cf086a 0x20fc20143fb8022 0x165c1fd85268807)) (q (w 0x26921fdc0550136 0x15ce30488530462 0x82c2b9841711c1 0x1cec3968291051a) (w 0x1b8439487350e5e 0x66455b428d886a 0x2e409984fb08c2 0x7dc0fa82691086))) (q (q (w 0x2b1205cc4b3096e 0x84c085811d08c2 0x26fc21680b90422 0xe7c2518525051a) (w 0x66613488428173 0x11b205cc0b909f2 0xa363b0875b16fe 0xfec02a80b91399)) (q (w 0x1f443bf40b98136 0x1186008806087f7 0xdea05cc0b90b25 0x180c43b846d145a) (w 0x299c20884b71322 0x12141cf84090c8e 0x1d9c28687710ed6 0x1fea27dc6fd0022)))))))) (q (q (q (q (q (q (q (w 0x1bf2286c76f14ce 0x13ec3b1850d0812 0x1dac3958771073e 0x260428e83e089f7) (w 0x9a408e844f08a6 0x1d8c37e876b090a 0x1d443b884fb0a4a 0x26c02a839f0172)) (q (w 0x174411489428173 0xe7c39487350e76 0x17d45bc834a8453 0x2ac4315821f04c2) (w 0xe7c3ab88e70e26 0x82c4af43e18022 0x9ac1c38a090bfa 0x1e7c31585d310ee))) (q (q (w 0x187c5b486ed0f0a 0xfc44a1854f1322 0xe7c5ee83e110fa 0x18f4498830f0452) (w 0x15404d80b9083a 0xf443d43878022 0x19221f0c40301d6 0xf8c43e8605172a)) (q (w 0x10742518bdd07c2 0x24c41878229073e 0xb3416280550136 0x107431e838707b6) (w 0x2743ec43878172 0x24c41878229070e 0x15405c841d0c7a 0x1c141bd409d8022)))) (q (q (q (w 0x190c43b84cf05e6 0x1cfc57d8991133a 0x1dc424286e50eca 0x9ac3b784550ed6) (w 0x1d9c1cf862b0022 0x258c53342298ed2 0x1fec17c848d0986 0x121422a82290ec6)) (q (w 0x1cac3b5876f0ed2 0xe7c04e87510ee2 0x2e420e809b00aa 0xe7c57d8180813b) (w 0x8a639d87290e6a 0x2721bdc5d30719 0x12fc49f43878a4a 0x21dc309896914b2))) (q (q (w 0x1c4c10f89910fe6 0x1cf43b08b7f0eb2 0xf8600887530eaa 0x1de20c0c87d0301) (w 0x15943bf44038aca 0x21f41a784030302 0x100e43e89428303 0x100c27282f90bc9)) (q (w 0x654187863907e2 0xf8443e8181137e 0x107431e83db055e 0x2e404e84e7070e) (w 0x2d820c0c39f0946 0x15411481810812 0x115c52c41818022 0x26442b2864310ee))))) (q (q (q (q (w 0x12143b2873f14ce 0xabc204801105f2 0xe7c1c383db0ec6 0x1d44273863d0946) (w 0x1cac3b4876b0ee2 0x107404e80550302 0x2760c086fd0172 0x115429c84890b51)) (q (w 0x2e343998185099e 0x184c31888051412 0x26443f985d310ee 0x1cc43878837037e) (w 0x1ce4393872f0dc2 0x9ac25580110e76 0xf3c1e98ab10c56 0x274398809b073e))) (q (q (w 0x1b1205cc0550e52 0x1cb417c8afb0cae 0x154394839f0172 0x12dc3ff40b98022) (w 0x60609c81f5137e 0x255c0fd84b7137d 0x188448f81810176 0x27409c809b07a6)) (q (w 0xb2c15f88828137 0x2e455f809c8177 0x6060df88e28173 0x2bf20cac3331395) (w 0x164a114c333067a 0xcce29280b98172 0x1fcc2ef860d1349 0xe7c394872d106e)))) (q (q (q (w 0xcf6008833300aa 0xf6c19e80bb0fb1 0x44199809d032a 0x20ec0708b28867b) (w 0x1821c3c72d0d8a 0x295442043d38176 0xf8600889bf096e 0xcf41f084fd0c75)) (q (w 0xafc165847b0172 0xccc04e819507b6 0x2b5440d43e18022 0xafc23d83e1026e) (w 0x2e40ca83db0596 0x2e619e809d0666 0x154395809b0df9 0x2ec37e409b8172))) (q (q (w 0x6541ed41378e56 0x15404e809b026e 0x276291809b8172 0xffc1fe82f10b6d) (w 0xfb402f86c501c2 0x1fac2ef85d707d2 0xe7c39c89430fe6 0x1ca439a872d0e5e)) (q (w 0x2e2205cc011106e 0x2e209bc6c51022 0x1cac04d84a30a42 0x2db205cc055013a) (w 0x17a41a883550b3a 0xabc22a89a50fbe 0x1cbc39486e1073e 0x1a9c07387390e4e)))))) (q (q (q (q (q (w 0x26c05a87330e5a 0xf72199c01100aa 0x2e404e8333032a 0x1ce438781bf106e) (w 0x186404d433380aa 0x68c0d98b8c867b 0x8d407e817b030a 0x178c2ce85870f96)) (q (w 0x1b1407089a50bd2 0x6fc19980b31376 0x26c281839f106e 0x1cbc39486e10e62) (w 0x1cb439c870f0172 0x26c2908055013a 0x6ce2a787668173 0x13042c3806d13f9))) (q (q (w 0x250c187851f1236 0x1e7c199c011073e 0x253436143db8ede 0x174c0398b3287c3) (w 0x25e45b8827306a2 0x442ba893f1322 0x1d7c35586c90132 0xfa63a987550ea2)) (q (w 0x1abc3bc89050d99 0x444ff44038022 0x19aa201c8310806 0xfa420186fd088e) (w 0x274251839f1062 0x177c42b83e08813 0x1c5c38f80e7134a 0x102438a87130d4a)))) (q (q (q (w 0xfa21f0c09d073e 0xfa63a987131702 0x8241aa83511705 0x16743e5823509ea) (w 0x6fc4d285e90bc6 0x1dbc3b4876308aa 0xabc41884030d5a 0x26c20e860f07ba)) (q (w 0x128c04e83e107d2 0x283c38b43e1873e 0xe7c1f483e10d4a 0x21f4008809d0946) (w 0x6541e983dc87c3 0x4404e83e10172 0xccc3bc43d390fa 0x185c1f143e18ec6))) (q (q (w 0x1e543f0869687c7 0x1f8434643e98022 0xbe41f483330ed2 0x107446d83db07c2) (w 0xcce1f186170022 0x1c5a1edcbcf0ef9 0xa141ef42b98572 0x6cc4dd80610332)) (q (w 0x26c28b89f5073e 0x26ea142c3d30022 0xf5414281b30666 0xe7c1e9809b07b2) (w 0x1c544a1871e8667 0x26ec18783e30666 0xe7c20e81b30972 0x14541e983d507b2))))) (q (q (q (q (w 0x182199c2850136 0xccc030c2a71106 0x145c1e980b907b2 0xfc2199c0110136) (w 0x12e41f0830f01c2 0x12fc1cf841d0366 0xa1403083db037e 0x145c28a83330572)) (q (w 0xf4c1ea80b907b2 0x220a030c0110136 0x2e61ec8517054e 0x6ce5ca84f30d99) (w 0x18da030c87d00c1 0x29ec36a42858022 0xafc165847a854f 0x18215fc60f07ba))) (q (q (w 0x1cd2030c09b0a42 0x1a9c0738729026e 0x26c1cf85230e5a 0xe1a09bc0550e56) (w 0xe7c394813707aa 0x107209bc09b00aa 0x4dc28a8963023e 0x1bfa08fc0610136)) (q (w 0x10f43338841021a 0x269422a85df0f6e 0x2d420880e70e66 0x1a9c29182bf0e5a) (w 0x1ca408f809b073e 0x2d600880550e72 0x1c040e384550fbd 0x12ac30b834f0d0e)))) (q (q (q (w 0x26ec396833d0e66 0xe7c05a83d907aa 0x1cc408f80610136 0x15600880550e72) (w 0x2741ee80bb132d 0x18402a811f0452 0x18405c899680c3 0x15604d811f00aa)) (q (w 0x152030cafb0469 0x197a02ac09b0a42 0x2ac44cc409b877a 0x54c461409d8c56) (w 0x46c46581b70372 0x2e600880ce816b 0x100205dc01101a5 0x441fe40cf8022))) (q (q (w 0x34600880d081a7 0xe12073c0110711 0x441ff411f8022 0x8a6008838a826f) (w 0xb7215fc01105b5 0x4416c42db8022 0xb7600882de85b3 0x24fa16fc0110fdd)) (q (w 0x4449e43338022 0xe160088950867b 0x1fca1c3c0111059 0x4440343898022) (w 0x31600880c48717 0x21921dec0110a3d 0x443f543d38022 0xf7600889c887b3))))))) (q (q (q (q (q (q (w 0x276a14ec0110539 0x444db43e18022 0xfa6008897887c7 0x1fc21f8c01113bd) (w 0x4440043fd8022 0x1006008890287ff 0x202a201c0110c85 0x444b044098022)) (q (w 0xcd60088334891b 0x2032255c0110ae9 0x444ce44bf8022 0x13ce0088ace89cb) (w 0x2bc227dc0110b19 0x4459144fd8022 0x14560088b4c8a1b 0x1532247c011091d))) (q (q (w 0x445b845178022 0x147e00886348a3b 0x152a2a6c0111735 0x441bf454b8022) (w 0x596008816486ff 0x2ed22a7c0110b3d 0x444e245658022 0x15d60088a648ae7)) (q (w 0x17fa2c6c0111325 0x444c345978022 0x86600882188b3f 0x1182008c0110fd9) (w 0x6456145b7829e 0x1756145811e8b7b 0x1182270c00f09c1 0xf0404e414b8296)))) (q (q (q (w 0xd4c1ab85a8813b 0xd5e27f873686a7 0x11822f2c25105b5 0x1c822fac1b91696) (w 0x17d411a45ff9696 0x181603e82988beb 0x182617883a3026d 0x342307c39f115d)) (q (w 0x177c0674619812e 0x222409b461f8aa6 0x18d607086d68c43 0x1dea31bc55b0779) (w 0x18ee31a86398a46 0xe2432082311411 0x18ac292826b0f46 0x1b5c57d80d90d72))) (q (q (w 0x1bbc3a587890f16 0x1e941cf86350ef6 0x21dc1c6463b8c76 0x1916101851e8c87) (w 0x1174055812b0e6e 0x117604887a50c9e 0x107c22781270505 0x5400b81db08ba)) (q (w 0x74047808900ee 0x50406341db80ce 0x2a8a0a0c4970286 0x76c3ce8403088e) (w 0x36435c80670282 0xc2453a83070dae 0x149406a82ef0816 0x8b423085230f4a))))) (q (q (q (q (w 0x1e2c31d86350ef6 0x76c1b4840e83b7 0x18d43bd863b01aa 0x2fc041805283b7) (w 0x1176207894b0066 0x64450b80450241 0x3040238031011e 0x102c53a8067017e)) (q (w 0x1b5c06c86b908ba 0x1e2c116846103b6 0x18ec31a877b01aa 0x37436b40478cee) (w 0x285a023c0470d32 0x176c1db408f8396 0x72e17c80ce8243 0x183a0edc2ab05d9))) (q (q (w 0x104c3cf422d83fa 0x17142ad80d08557 0x1716427846088bb 0x7aa22ec45d057d) (w 0x16e4357460f90ba 0xaf432746358e5a 0x18941e9463b88f6 0x19261cf81368c8f)) (q (w 0xe1a32bc6470961 0x190c287466d82be 0x1bf657d838c8dbb 0xef237fc8fd0719) (w 0x74028470192de 0x24a41ee4705807a 0x7406a80528e1b 0x1e2e3fa84608edb)))) (q (q (q (w 0x14a3d7c03300a5 0x6e438047bb94ea 0x1f461d280d28f9f 0x33a3ecc7b90171) (w 0x1f2c2ef84f5093e 0xf722abc5570aa6 0x121436e47df8c0e 0xbac14f825a8dbb)) (q (w 0x5a212dc81f05d2 0x69c10587e180b2 0x16742c382350346 0x5ec3f047eb877a) (w 0x161c11a81a3034e 0x5a23f0c3bd0b3a 0x12a4114416982f6 0x5423f6c2911552))) (q (q (w 0x170c1ec47ef823a 0x1fce148870c8fe3 0x8a2049c09301a1 0x190c28947f98522) (w 0x1fee05d86c28a27 0x15040688b7b03d5 0x8741c6885b07b2 0x1c8c475871c8fff)) (q (w 0xbdc17985a89003 0x201600a882485e7 0x144a403c3b50955 0x131427245138406) (w 0xbac13d8a509017 0x2b41cb427b85d2 0x2bec06c85b8901b 0x1f663ec82348b73)))))) (q (q (q (q (q (w 0x1ce2238c7df08e1 0x17ec417480f837e 0x1aea2fdcafb0e56 0x57c1f1481181b2) (w 0x8f423587489037 0xcbc26a48238472 0x190410185130a1e 0x7fc298482d8712)) (q (w 0x33459e81e9105f 0xe1c5908b64906f 0x150c2c2883707d2 0x89c4494837877a) (w 0x17962f2834a907b 0x210610e80710021 0x1182421c3cb0a75 0xbe439448458292))) (q (q (w 0x212e5cb81ca9093 0x2e2428c2ef1155 0x10c428d47e98fd2 0x6ac56448578866) (w 0x22843bb41ab8b26 0x1b244ad86da90b3 0x2b24230485d8daa 0xd6161803490cb)) (q (w 0x1b32437c9770ed5 0x2f5c3ba487b9502 0x223609c847c9113 0x118244ac6370449) (w 0x128244cc0371182 0xbaa136c26d04e2 0x13ea15ec2ed057a 0xbaa2e4c3e90b92)))) (q (q (q (w 0x6ac0da48a18082 0x6dc08c84609147 0x2bec453c07d02e2 0x22d64ac86c89153) (w 0x4fc24a810502e9 0x5d65ed8460827f 0x10c132829f05d9 0x6be45181ae892b)) (q (w 0x91612283170bd5 0x6ba2abc5570171 0x168208ac11503a2 0x228e53a8307062e) (w 0xb6a461ca1d08c1 0x85c4f942db85de 0x6b61af81ac919f 0x186226dc4db0971))) (q (q (w 0x90c30b4619843a 0x91612682448c2f 0x157a008c21d0021 0x2bec1de455f81ee) (w 0x144e10e851291a3 0x24a09fc13f0921 0x87405a4093844e 0x89e1238616816b)) (q (w 0x592110c2210c95 0xdbc4f2416589ce 0x1ddc2ac8aba8923 0x192e0df86c28c2f) (w 0x1dd228cc51903ed 0xeec0a748d38a46 0x14ae40f852a91b7 0x35e06d80d70d1d))))) (q (q (q (q (w 0xcca06dc3890bbd 0x36c2a648dd95f6 0x1a1c0e3873881b7 0x226644c80d08a9b) (w 0x1b243a880a70e51 0x238e05387f891bf 0x1782472c11b0b25 0x2bec31b4127824e)) (q (w 0x21f443d84aa8bc3 0x23a654587708c6f 0x1fca475c07107d1 0x1d8c3a9877907f6) (w 0x354061883091df 0x185e30b877c91eb 0x1c3a47ec64b0db1 0x2aec36c480f901e))) (q (q (w 0x2aec3af49038da6 0x164a482c8e70eb2 0x3c00a8909829e 0x1d7c2cf877c9217) (w 0x248e0df84fe921f 0x17f44af49278ede 0x48e43d81229253 0x1b3230fc61f01a1)) (q (w 0x170231bc58b0c6e 0x83439d45c1806e 0x302447c88f0d4e 0x2bec09140b18162) (w 0x24ae4d287288247 0x7b4101815f0f49 0xdc172493383d6 0x24de01b82dc926b)))) (q (q (q (w 0x34c06782f51609 0x79c015855e819f 0x42af493d83d2 0x9cc05b400182ce) (w 0x59e1a789e4816f 0xfdc29c8b0f0ae9 0x133c43b88af0762 0x1b5436e86fd09a2)) (q (w 0x1b3c35f86c71126 0x69c040854e87ef 0x43408c86c30382 0xf4c29e814f1126) (w 0x224c01e85250db2 0x2060d986d30cfe 0x20249fc5230db5 0x190c4574081888e))) (q (q (w 0x230401a804e8c87 0xd61838a870082 0x1b5c29288cd0db9 0x1b54449892501fe) (w 0x1b6c3688a750616 0x1b2c1d5864281ff 0x148c36d820d01fe 0x1c1455f86d51126)) (q (w 0x20441880350d3e 0x404537403581aa 0x1b411981a481ff 0xf4c00e853d010e) (w 0x54c0b581890d86 0x406032889301aa 0x11b444f8b0d0da5 0xe343f986030d92))))))))) (q (q (q (q (q (q (q (q (w 0x5ae36a88930842 0x1b34325823107ed 0x137c54386d917ba 0x11b423784110516) (w 0xe343f986030d92 0x1b6c53586d51126 0x1b2c0b586cb157e 0x7d40fb812b0156)) (q (w 0x2afc36d8a6b0202 0x20401a80ff16fa 0x51401e84928203 0x40451181330062) (w 0x3fc5be8abf01aa 0xd3c2ba4101806a 0x21c04484550372 0x7422387f50da6))) (q (q (w 0x19444985210db2 0xf400e89bc828b 0xd408081451446 0xd606a808101fe) (w 0x1182040c88d08c1 0x36435940ff957e 0xdec1f641018da2 0x5ae14882be828b)) (q (w 0x62604681930111 0xf420c9cafb0711 0x2ec20fac3d50d66 0x80435543d195b6) (w 0xfde0dc85c887ab 0x1c52249cafb07b1 0x4e42c944df96ee 0x2bec50c84608b93)))) (q (q (q (w 0x224e47b843a8e0b 0x19f244fc91100a9 0x9bc2d44943838e 0xac415b846a928f) (w 0xc641b183468563 0x97c5418650856f 0x104c39946518836 0x298c38f494d8e6a)) (q (w 0x254618e89aa929f 0x255e22484f90619 0x1ec63d88a83049d 0x1e6a4acc0a70451) (w 0x2bec0ba495d890a 0x1de442c830092c3 0x25be46689028603 0x186a4bacb1f08c1))) (q (q (w 0x24823dcc4ff0f72 0x1042c9497980fa 0x26160a988d892f7 0x230e11a88c3111d) (w 0x261e255849d0a25 0x2bec35e85250d5e 0x2bec432498d8d4e 0x263e13b843690cb)) (q (w 0xeb417e820b1489 0x3a419983ff0e02 0xd3c1b7867d037a 0x1abc35486a10d62) (w 0x2bec29086bd0a4a 0xd2a432c8650d4a 0x16da3c5cafb0f16 0x2bec3c589918032))))) (q (q (q (q (w 0x2196432878b8776 0x20c24c9c10d0b6d 0x23ac33e49958a4a 0x7340ea80910d4a) (w 0x22fe57d8865117e 0x21940ec8a6d0cb9 0x1aac59588c283b3 0x14840e88961176e)) (q (w 0x21940dc85250d5e 0x4dc58e86aa932f 0x230c2cd8853134a 0x265c0ec81d7176e) (w 0x21940dc86af0a42 0x149441888bf15f6 0x263457d84610d3e 0x76629288310a42))) (q (q (w 0x230c2ca85531131 0x1acc0e681d10216 0x265404888650372 0xe64056869f15f6) (w 0x149435785211476 0x2eda056c1d9073e 0x19f446181d503ae 0xfa41c480710b2a)) (q (w 0xe6404888650372 0x149435785211476 0x1a944ca81d9073e 0x2b657d869f015a) (w 0x1adc09584850e19 0x2bec2308abf1432 0x2b414585210d7a 0x223c3e78864815b)))) (q (q (q (w 0x2b4353821d0a42 0xf9a056c5251062 0x746380833309d6 0x26fa0eacafb0715) (w 0x544b941d79742 0x197401e86a283b3 0x13ae01e865c87cf 0x6041e9459b914a)) (q (w 0x1aec22a85b7021a 0x2b42cd84eb0d4a 0x474588418195f6 0x13ac0c086b50b37) (w 0x25942cd4181815a 0x49e093844a89d7 0x60657d818108c1 0x118a2cdcafb07b9))) (q (q (w 0x2d5a094c2870252 0xa1e05681b9036a 0x1a8a231c0410d55 0x11b40958845023a) (w 0x107424283dd0c0e 0x1c360c0841108ca 0x1a8c32e82f308c5 0x1ac425085b70a72)) (q (w 0x1aec22a86a90d42 0x9bc26883cd015a 0x1a842a78abb0656 0x184c05686bb0d52) (w 0xa1a231c3890c62 0x118c4a18b5700ee 0x244c4be843d021a 0x106c35a845507a6)))))) (q (q (q (q (q (w 0x2b435d870d0d6e 0xd2a231c1810822 0xd3c51e80791322 0x10f232ec6af015a) (w 0x13d431887b71326 0x2b435d84550cba 0x1af429181810822 0x20c20c0c3e708c6)) (q (w 0x86435d43e78a46 0xf9c29186af015a 0x28f21f3c4630d7a 0x2b41f3834f106a) (w 0x118c35e85230d5e 0xf9c0c086b487cf 0xa1c08c86a28303 0x6044a18b5700ee))) (q (q (w 0x60657d80ad0d76 0x16da143c34f137d 0xd3c3c543e7802a 0x71427685dc887b) (w 0x148c19e86bc88c7 0x60435c82190d5e 0x2bec21e80ad0d76 0x197603b8a948bbb)) (q (w 0x6e44a182ff16ad 0x1a8c05686bb0bba 0x1af419e823305ff 0x1aec17f88310a46) (w 0x10f40c086b9015a 0x5e45a140ad95f6 0xbfe59b847c8303 0x93a21ec4030db5)))) (q (q (q (w 0xaf61318907057a 0x3dc07d8aa90dd9 0x1de40a287528bbb 0x1a86316882c828b) (w 0x11b42008539094a 0x13f430384850446 0x80c36e83bd0a86 0x14e43504223843a)) (q (w 0x3240d244a5843a 0x6ec0aa84ff09f6 0x8741de85870b3a 0x29c1db40c98406) (w 0x57c48082fd1752 0x14e425285db0b52 0x80c10e83bd0a86 0x5560648513056a))) (q (q (w 0x11a416c81250ebd 0x17c18943b78b86 0xedc25888e106fa 0x16a413884570f32) (w 0x181c1ec878d0e9a 0xcbc1c6862309fa 0x144c10e82030dba 0x17e2e58739090a)) (q (w 0x8fc4f88413086d 0x13f4303849f00be 0x121425285390a26 0x17e3c686f10e72) (w 0x17c20181550db1 0x128c0af89010842 0x1d343788223094a 0xcbc1de85430f1a))))) (q (q (q (q (w 0x144c10e82030dba 0x17e39c879f090a 0x1ce402f80c90db1 0x32601e867880bf) (w 0x55607b80fb08d9 0x126c24e8b1b0669 0x6fc27f87ea8447 0x213c2258721021a)) (q (w 0x100c2298aa30e12 0x119421087890dde 0x9c61de859d0f46 0x2bb426782f30eb9) (w 0x14e43848677018a 0x1e243a586ef093e 0x16a2062c2ef090a 0xccc1ff83a105ea))) (q (q (w 0xf64429860906a6 0xfa402d8228866b 0xdf61ec85d70142 0xa2c1cf8621057d) (w 0xe521cec39d072e 0x154c14585df0c92 0xe7404880d108ba 0x10de1ac8218876f)) (q (w 0x117638484470ced 0x1e24377822f09ad 0x1cda267c1ff08d3 0x11542678621957e) (w 0x14843d144cf8e12 0xfa40f081a48c93 0x1a861de858700e2 0x2092351c7f50e11)))) (q (q (q (w 0x1c02354c015001e 0x1dc34c46b9837a 0x1c360df81c70e42 0x1c040dc81bf0bfd) (w 0x1e94101870915f6 0x2ec36b45ff8e6e 0x201a3c5cafb00da 0x2a8c23447cf85f2)) (q (w 0x7fc3e585210f46 0x1e9457d851f07a6 0x24d406847eb8c8a 0x1fd657d83d90a82) (w 0x23a416c39f0665 0xd64324408f839e 0x12ac1d287a507fe 0x14da422c04715f6))) (q (q (w 0xa440b5803906fa 0xb3c4a383dd10aa 0x2d120b5c3dd10aa 0x1e5c21f889704ee) (w 0xf4c489884504c6 0xca41d1816b0eba 0x2bec02383ff0956 0x944377874b0f12)) (q (w 0xde40a7810d03b6 0x1b5c3ce816b0eba 0xffc25583290746 0x1d2c3c48afb008e) (w 0x1d7402087090dde 0x1d2c377879d02d6 0xe8c19487090f12 0x2bec1ff84ab0dae))))))) (q (q (q (q (q (q (w 0x11743f5416b808e 0x4ac3f5c737014e 0x1c24020814d11e6 0x4ac09c87ea908b) (w 0xe0441c47eb8e12 0x1fac0a6803701a2 0x1b5c0b588450eba 0x15041ee88550e12)) (q (w 0x11c57d84ab07b2 0x1e2c1a5416b8cee 0x119c21d825105ae 0x1a8c1a54467808e) (w 0x260423387ad04a2 0xf4c48987971546 0xf7442a83890c26 0xffc1a783d90a82))) (q (q (w 0x1c241ef804715f6 0xffc290879d069e 0xeca233c04715f6 0x169c2ec895f038a) (w 0x49455184a1090e 0x1e8c1aa84670eba 0x1e243a586ef0a42 0xca41c486130b2a)) (q (w 0x11c57d83ff0956 0x140c3ce842102d6 0x1b740c187008767 0x2c14233c53907f2) (w 0x1e9420186d784ee 0x1d2c377879d0766 0x2bec25583ff0f12 0x81439b43b3808e)))) (q (q (q (w 0x126c2878abf12be 0x81638487890dde 0x13a4284896d149d 0xe243208595040a) (w 0xec41d983ff0652 0x2bec255874b1606 0x8163d28789008e 0x1c040bc8af90c41)) (q (w 0x2bec1c6885b008e 0x142629c870908ca 0x15dc10284a10a16 0x1d2c3778b03160a) (w 0x12ac1c486130f12 0x1e941d9804715f6 0x1d744e38796840b 0x16ec20c829d0876))) (q (q (w 0x1422310c7090bde 0x128428586210af2 0xec4102826f04ee 0x244c3c486ef0f4a) (w 0x21541c4861307a6 0x2bec25583ff07ba 0x5ac1d98465008e 0x8161aa864882d7)) (q (w 0x1e8c4e8845d0f2d 0x184c3c4874b0a42 0x140c2328afb0712 0xffc2558329040a) (w 0xecc0b5804715f6 0x1c2455f835682d7 0xd5e0df8205808e 0x11c57d807b15c1))))) (q (q (q (q (w 0xece0b583f507e6 0x287404784370d31 0x2bec1a585bd0372 0x1a8c3d180470e12) (w 0x23c1a78218811f 0x2bec35188290372 0x23e3d180470e12 0x1c2454a83b30431)) (q (w 0x20a21d9cafb008e 0x23c1d981b90e1a 0x11a2047c7a30e12 0x8d424f848b093e) (w 0x11c0478721037e 0xe242ca83d30f96 0x1e8c281816b15f6 0x1d744508676811f))) (q (q (w 0xece177870905f2 0x1292047c521011d 0x1c840dd87370bfe 0x1e7408d8205157e) (w 0x4ac21f846f0f2e 0x53c0a6828b021a 0x19dc128804105d2 0x127424f83b30eba)) (q (w 0x1bbc04787a505f2 0x244c02387090f12 0x181c1c4859507a6 0x5ac1778afb07ba) (w 0x99402182ec811f 0x1fc4167416b854a 0xbb60478638840b 0x2ac53f89a10b1d)))) (q (q (q (w 0x1ae21d9c36706ca 0x7841c3443795f6 0x9c2234c3e90e02 0x1dec0238afb0a4a) (w 0x1344062448b811e 0x181c13881bf1576 0xf743d287a30c62 0x2bec29185250712)) (q (w 0x1e5c047877b008e 0x1c02138c79d08ba 0x18c40df8357099e 0x11c57d83890b2a) (w 0x1e8c22e82710f2e 0x9c6047877b0a4a 0x2be4062c0c50915 0x14c40d8857102a6))) (q (q (w 0x1bbc10184ff0372 0x181c1de85430f12 0x1e8c2fb86a307ba 0x1e94047877b0a4a) (w 0xe242ca804705da 0x9c657d82710e42 0x1cdc55f80c50f39 0x14943d185f704e2)) (q (w 0x23c3bd80470e12 0xe242ca82ed0f4a 0x11e57d83dd0c0e 0xc3c1cc828b1291) (w 0x7e2047cbc90796 0xa2c0958399045a 0x31624288e108da 0x1a6c2918b25097d)))))) (q (q (q (q (q (w 0x24c43da83dc845b 0x148c34e42718a06 0x8b4023827105db 0x9441a0869508aa) (w 0xd3c1508a5d10c6 0x1a6c1af8693123e 0x8b63458afb06ce 0xd3c2a781750acd)) (q (w 0x1a2c1b3869b15f6 0x238417641758d2a 0xf74303830d0822 0x98c34b8afb06ce) (w 0x21a40ba88630516 0x8b4349868b06be 0xd7c349868b10d2 0x8b657d84be82eb))) (q (q (w 0x11c291869d098a 0xd0c57e42718d36 0x26b425e4357904e 0x29c10181e902a6) (w 0x159c33f83570d0e 0x153c2a184c30372 0x1a7457d83bd097e 0x9c45df868d0a46)) (q (w 0x1a6c34a8693069e 0x1584283427186ce 0x13142d285310622 0x202c1d4886086af) (w 0x1a24340817f06ae 0x116c1e986250d22 0x16942d3818082ff 0x5fc288850f0752)))) (q (q (q (w 0x131434886890d02 0xf4c31283890c82 0xd045f6417f88b6 0x5fc3468967061e) (w 0xf4c318862509de 0x11c262833d0712 0x1a4c48f82af069e 0x1a6c138843508ca)) (q (w 0xd044ee417f86ce 0x1a4c281817f04fe 0x9c41af836506ce 0x23120bfcafb05da) (w 0x24dc0274181863a 0x1854208895704a2 0xf7414888550c0e 0x11a138c69d0066))) (q (q (w 0x202c320830f02fa 0xeac1068ac10ba2 0x9c432d417d890a 0x1a4c48f817d0cfa) (w 0x5d41b3869b06be 0x1a74206840b15f6 0x5f60bf86970a46 0x9c653f831d0765)) (q (w 0xc7448c89510b6d 0xd9626286dc86af 0x1a1c1018357008e 0x1a6c349891f04e2) (w 0x1a742028afb06ce 0x1a340bf86970a46 0x1f7c235427182fa 0xc7414589310822))))) (q (q (q (q (w 0x8341b280471026 0x5f43468271015a 0x148c202869d090a 0xd9c34d835f15f6) (w 0x24ba0bec17f0d2e 0x15d425f82f70306 0x1a4434486810806 0x1a4c48f82af069e)) (q (w 0x11540bf81750d2e 0x5f434a83670d36 0x159a0bacafb05da 0x1c0423081b91592) (w 0x8cc278417d8406 0x19040be8b2702ff 0x80c26283fd0c62 0x148c292869d0d36))) (q (q (w 0x5f63438afb008e 0xf7c20c897d0d29 0x281c29c826f0bde 0x126c27884f509a2) (w 0x128c34886890d02 0x54c3858a748307 0xe7c261893d081e 0x60c289850f108e)) (q (w 0x5f4348823308c2 0x216c27e88090406 0xe2431886fd10ee 0x149434d868715f6) (w 0x148c34e869301aa 0x13ea0c1c1750cb6 0x29d4053831912e2 0xe7c0c0840f0d1a)))) (q (q (q (w 0x60c36e88af0986 0x2bec37e885b10ee 0x80c34980d502fa 0x19fc32d85230d3a) (w 0x420c0c68702ea 0x27944f4868d00da 0x19fc343817d0302 0x1814169418382ea)) (q (w 0x1a1c291869d0406 0x149457d81750302 0xbdc49786dc8467 0x160424482030bee) (w 0x1a6c29184550d3a 0x1a4434486810a4a 0x1a5457d81810d0e 0x1a2c30985950306))) (q (q (w 0x7aa0c1c1930466 0x17dc42d80390abe 0x1a7437e88950406 0x604348869b0a46) (w 0x8cc345859515f6 0x279434680a70326 0x19fc0ba817d0306 0x27920bec5250d0e)) (q (w 0x2b34142418182ea 0x2bec0ba81810d1a 0x149434d4181873e 0x11c1cf8afb09e6) (w 0x6060c081838d3a 0xeec2eb85d504b9 0xc0c1a2830f07b2 0x18ac346805504b2)))))))) (q (q (q (q (q (q (w 0x2bec0ba86930782 0x279434641eb873e 0x5d433f867d0132 0x6060c0818303d6) (w 0x60410681eb0cf9 0xc7c4df41838d3a 0x8ce209861483d7 0x8cc34b8abf0d05)) (q (w 0x1a5434586fd0c06 0x60c023809d145e 0x19f41e0862b0d1a 0x1a4c34e8181041a) (w 0x606291817d02ea 0x94434a86f7089d 0x100c102845308aa 0xc2434588a30d1a))) (q (q (w 0x60457d8693060e 0x1194292869b02ea 0x11a0c1c5230d3a 0xb4c119c365114e) (w 0x354077867d041a 0x2bec0be8183081e 0x5d40c085230d3a 0x5f20c1c5250d36)) (q (w 0x60c34b8afb01fe 0x3fc11986968307 0x3bc33e820d05a6 0x60c177840f01aa) (w 0x148c34e8afb02fa 0x149434d81750302 0x28cc02341758cb6 0xe841d1853282fb)))) (q (q (q (w 0x60e44280468303 0x57c40d813d0dfd 0x8ce0388174827b 0x11a12ec3bf072d) (w 0x16140f342718982 0x15413e892485a7 0x534020867885db 0xbde03d81dc829b)) (q (w 0x1a6c2b380dd0e01 0x1c8c41e86d903fa 0x161c30882de8607 0x3240a34357877a) (w 0xcb41a7890e8193 0x1b406480190696 0x20f436c814d06ae 0x7ec0a983030e46))) (q (q (w 0x2a9a0a3c92d03f2 0x2044109867914e6 0x1b640fc818b028e 0x27dc08c80c8828f) (w 0x3260fd81f9028e 0x1e9a0a3c29105b9 0x19044c5414d8a46 0x7ee1c484fb050a)) (q (w 0xfa2109c00f00a1 0xfdc380430395f6 0xd601a883e86af 0xece32f80dd0cb5) (w 0x12321dec1530dfd 0x80c0f443f7898a 0x25f43994405814e 0x57c0dd893c881b))))) (q (q (q (q (w 0x117654486d88833 0x5da18ec31d008d 0x5b402341778946 0x11ae25d804682db) (w 0x11a244c4b9008d 0x106c023448b897a 0x12e625184e28837 0x11a210c4a30841)) (q (w 0x12cc02344b7896e 0xc7e251831e8967 0x11a18cc319008d 0x5c4023431b8636) (w 0x12ee26e804682e3 0x107a25ec911008d 0x24c4023441f8946 0x13062518988897f))) (q (q (w 0x11a267c7d5008d 0x18f402344d19362 0x138e31f804689bb 0x11a283c4a31331) (w 0x9fc02345098f52 0x142e37d804684ff 0x11a1bac375008d 0x128c50845119136)) (q (w 0x161654980468af3 0x11a2c7c9e5008d 0x128c55945a59382 0x17462518ab48b7b) (w 0x11a2eac963008d 0x187402345ff8fee 0x185657780468c23 0x59213ec27d008d)))) (q (q (q (w 0x2efc02341658946 0x138625184e08c3b 0x11a0c7c4a3031d 0x128c08b462191da) (w 0x15602a8046822f 0x11a31cc813008d 0xb04023416f82de 0x136e26d80468583)) (q (w 0x4fa31eca1f008d 0x22a4023413f8946 0x192625189f88c7f 0x11a33bc4a313d5) (w 0x21fc02344918922 0x19f644f80468cf3 0x11a33fc4a31265 0x1944023416782ce))) (q (q (w 0x1a063d880468ca3 0x1972341c4a31529 0xadc023465d8946 0x75e0eb8046856f) (w 0x272348c951008d 0x128c0f5409d8946 0x11e176804683d7 0x1dfa176c4131551)) (q (w 0x251423844a39732 0x1a6618e8a488d2b 0x2c62351c5431775 0x1d6c35cc3dd0826) (w 0x11b2377cafb0eb2 0xf7430387f315ba 0x1c7c3f9871288db 0x1c2622a8a968df7)))))) (q (q (q (q (q (w 0x1c2e396859f0e51 0x1c5a386c5670679 0xcf42c6856706d2 0x1c8c43e86a5069e) (w 0x1c4c24a87148e43 0xd3c199859f074e 0x1f5c1b48717092b 0x1b0c06c887d0e36)) (q (w 0x86438b47378d4a 0x1c9439b85670a46 0xd3c39180d90e42 0x1c86361887d0d4a) (w 0x285443e84950d49 0x1b0c1b780d70e36 0x118439083670e2e 0x90c5d340d790fa))) (q (q (w 0x1c860e28a52892b 0x159a386c70d0e45 0xd3c273833d06d2 0xd9c391473790fa) (w 0x148c39247378e6e 0x7da39bc7370e97 0x2ac0608069031a 0x1c32060c33101ae)) (q (w 0xb0c50a418d869e 0x1c9403480bf031a 0xcc406082170422 0x21f438d853b14fe) (w 0x37c41680d70156 0x1cdc38b834f0d0a 0xd94392406990fa 0x1c7c06181fd042e)))) (q (q (q (w 0x28ac39182a30586 0x1f5c1b6836f0792 0x35c055887d0e36 0x38438b406980d2) (w 0x20c02540bf8e6e 0x199401980c7007e 0xe7c17181cb0e26 0x2fc1ff833305de)) (q (w 0x1c6c3eb83d910a6 0x1cdc38b80d7069e 0x2fe38a86c310fa 0x148439185670431) (w 0x21f434280df069e 0x37c5ba87370e2e 0x1a438a80bf0d0a 0x21f439b8717069e))) (q (q (w 0x131c52940698d86 0x1c6427a84ef038a 0x18c439187110dbe 0xe242ef834f0fc6) (w 0x127c39b87170d86 0xd3c1c485df0fc6 0x1b0c43e87370e2e 0x1a1406e86c2817f)) (q (w 0x1a9406c86c28183 0x35438d87ba8187 0xae206cc2b90492 0x1c6c06c80df9296) (w 0x36401980de81b3 0x103a06cc0c30e36 0x19c05e80df94ea 0x29d406a82128423))))) (q (q (q (q (w 0x1c6c06182110112 0x1141f3421381aa 0x22410983cf081e 0x21f438d82b90422) (w 0x11606c80c301aa 0x11406a800f0091 0x1c6c3dd82b88423 0x8440448067008a)) (q (w 0x7406180d901aa 0x19c04180de808b 0x1992041c0230c56 0x54c2454045808a) (w 0x11602280c08187 0x1c02060c5671001 0x1c3c02287250406 0x37e151863881b3))) (q (q (w 0x1e404580830119 0x2aec0dc86650ace 0x1c6c29287230b22 0x2bec1c486310e6e) (w 0x3bc33240838e3a 0x148c39280830117 0xe0c00288d88107 0x34415f8057014a)) (q (w 0x1c4436f82df112a 0x170c2a08715008a 0x15e1e9862507b2 0x220c09586450e1d) (w 0x1c7c09a849708fe 0x4d6392828b0522 0x33409a89ef05b1 0xfa209ac03700da)))) (q (q (w 0x15c37a81351252 0xc2439287230bee 0xbbc33285230a4a 0x11438886df0e32) (w 0x1c5438987370d86 0xf642e183890b2a 0x274207405795f6 0x20c39b871b01de)) (q (w 0x103a02bc66500ae 0x15c1e087370116 0x199442f8a748107 0x20c02b87370e36) (w 0x15c40a870300af 0x578e6e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34458297019150210945146923),(2,163425616602537183590800834570),(3,114359947894924),(8,409860003831472150),(16,7969898751338826875028),(26,1008909132612509726),(34,12214255649),(35,8597209682773582397554),(42,121510666289266),(43,1013409982253522998),(47,9150639005135713271863),(48,175925887434784),(52,8006729201186560172086),(53,65289816399338940839149704),(58,1765440742353985554),(64,1062978719843835966),(71,503678055741790088286143465109240276279323),(73,8296213649545309759541139105619982),(74,37782879903088682245521440),(77,10470162465),(84,14955417426364607916704153666395979791),(86,1277980),(88,66498963705999737239085204),(90,571983612963129055019895357466),(91,3166841946426044148030950735741811172514701338),(92,10551816850933027127318),(93,10551816850933027094542),(95,1117012016814252086),(96,113648177664763682414592054),(97,134154512384051),(98,940943845724080294949532033122),(100,9150427329908933083256),(103,8276094665860160089353458796740640),(104,10551816850933027127310),(105,1585320401323098144),(107,977381185167450166),(108,9297996782740024262710),(109,74961001559265853015834656),(111,1058466873409642610),(113,10470228001),(114,9150512885652569923662),(115,1558296054712582170),(126,37480390031619712922959900),(127,15772115006),(128,15369207841),(135,19730448423),(136,19730841639),(138,16711606441),(139,8523413677836462268531),(143,1558296054712647754),(144,123313975794438577060413468),(145,76170591758964634859864094),(146,136354945843407),(147,1117019716349010086),(148,16644907145),(151,163831125205002),(152,163834346430474),(155,1585320401323032608),(157,8670987648569691291822),(158,544759810254353795049513738282),(159,8744810645413869043827),(160,76171071383316655280201876),(161,16913375373),(162,579423645831947342402778808346),(163,12322906976431190360078),(165,93469629595710),(166,136354542354552),(168,113811198918822),(170,199018853261347),(176,125359158403281),(178,76170812682994327136747576),(179,14697775193),(180,34458075482583139919085586),(181,129207314800815),(182,100617462112370),(183,68915708536074926610923634),(184,102816619585650),(186,15100739608),(187,102266662445171),(190,1058472919313989746),(191,1693419988130267169),(192,117269494288334069109948482),(193,124259512238194),(195,126034796609696959604080660),(196,7969808679346279465096),(197,102816485294234),(198,614083850426562168683525292086),(199,119860660191347),(201,413),(202,1810645),(203,1135043461982617789),(204,15571148975),(213,12282388631),(214,123709622419576),(215,12349530278),(217,15033630753),(229,1585320401054588960),(232,309521583406471142754627321888),(233,136901480038553),(234,66528238829624),(235,1135043460707532914),(236,15503999127),(237,1053962173465280654),(243,1414163272303001642),(244,1414163272303001626),(245,119861264679027),(246,1414162721943142426),(250,1139534415615557660),(253,309519769833269760531089547290),(258,3948013103325702045758),(263,37480390031619712855851036),(268,4464548963384239259680),(272,37783396411922744837668895),(273,2535600817008836460937697976139808),(274,10551947470165694996494),(275,1646745),(276,1558295504352788506),(277,299616854830487293131156373538),(278,66528238952536),(281,1013393482733314071),(288,14499591248083033849922),(290,139102919499930),(298,179225630408775),(299,179227241021511),(301,69823878784447326914224270),(302,1139534415481421978),(307,127008761307302),(310,202317387866183),(312,124258908258418),(316,8412701699742960402574),(317,8412710712440176369806),(318,128107803123826),(319,74962071826278523992588402),(320,517488256119320807409365237782),(321,136355079921832),(322,414381199000584218),(323,1720409),(326,109417084888092659004588074),(329,247615514018881117783834509330),(331,12765628834200420605963),(332,14497210518),(333,12175328513094859710474),(334,827043686533867342118183862342),(339,1053962164874338334),(341,9150638968851158327395),(344,1630361895557537869),(347,117108257243250),(350,8523350638987691802726),(351,1504246261309063182),(352,69823878784449526273507442),(359,12322906976431257542726),(361,777456570251949644512605061130),(364,1504246261309063238),(365,1504317179809021966),(366,1504245711217672206),(367,279240771163570190),(368,1058470171273437386),(369,57128644878783260614418486),(370,11409670206),(371,856730678146176996341057290266),(374,109412029908202684592807978),(377,15052993570294656000066),(379,9150418327108396056727),(383,1135036313881780394),(384,896344759403363218228358414410),(385,17594266632214),(386,114363102445713),(390,1117019716349272262),(393,1522266157712302098),(394,1522279351851835410),(396,14295916658),(397,120410819158130),(398,14698569842),(399,119860996235379),(406,123708346933398),(409,436899747295903776),(410,8275470735617547397922289581555737),(414,4612231017210124419128),(415,73752592536779443454320793),(425,123314123386405014953541657),(427,55310643913882840110194714),(434,4612231017211399487548),(440,14496194583),(442,986407079543119986),(445,2842686),(446,3357640721874572009491),(447,20605488388509700368837798718706532384),(450,10551803340134145040406),(451,279253966913945622),(452,3383358),(453,544999332492329016),(454,3407934),(455,1116992767172804638),(461,986403780672307293),(462,542281211494560396289652293646),(471,123314123386407213708361757),(473,10201727009),(475,4442367667335618643084914249162766),(477,1769615),(478,806208112691920958),(486,37782953631507185939152930),(488,981886983817388059),(489,3440702),(490,927827290380279867),(492,3506238),(493,136354475212833),(494,3473470),(495,15503917231),(496,100957333674368742474727496),(497,32438948806682),(501,240188175866973202366140203030),(502,12765628834750780792858),(503,1031424380426772503),(504,1504253408134668358),(507,4612231017210795671614),(508,1842040973782655010),(509,1135035763991093344),(510,3383355),(511,436897547735777312),(512,68723436568618),(513,563008784273375294),(514,11585118278274758623263),(515,1013412181545558074),(516,4243233078742872473638),(518,108207347195519275251580986),(522,194620672491619),(523,4206317070949995151394),(524,777461105199692869803893530679),(525,129208120270962),(526,15705358563),(527,15436898419),(528,15705333875),(539,32989040082969),(542,9297640955489716518942),(546,75264229494205337832972438),(547,15503581329),(552,1117019716348993711),(558,1116976276981882910),(560,1425470),(561,4237642504136567911243672469065987765041569826),(563,123617277223554400372670496),(564,18740527172059267785285654),(565,134155586650226),(566,569518308771681508285745709098),(568,481939041164967978),(570,927841585306673206),(571,130305953980587),(580,134155586912370),(582,522480785270915134),(583,4612122915973915672605),(584,136903895752818),(585,428),(586,1117015867454496920),(593,9298276029012705771609),(594,309521281802277600145097261090),(597,436899746759032864),(601,134705409843314),(602,136355885244595),(603,124808731189362),(604,1117027411990839411),(605,136905641074802),(606,120410080493682),(607,9298276030116244635762),(608,981903480251269235),(614,828762947891413043),(615,1058473471284658290),(616,1139527814250438770),(618,13724918087124272185396),(619,7626493056676983223133020365422626),(620,61479310120983581885907998329176211490),(621,1139547610090717298),(622,124259646742642),(623,8043618185727237677083),(624,14630903923),(625,124259109585010),(626,563013732344234046),(629,136354945843375),(633,4612231017210392854588),(635,136904701657289),(637,32989308665882),(638,3473467),(639,1441220604195176480),(642,15503917239),(643,1040451375187173491),(644,120411020378226),(645,124259378307186),(646,563008783870550058),(648,1017933924792713330),(649,68726725247035),(650,4243233078743140909098),(651,4161069071),(652,1139532214310420634),(654,3579078220201102409754),(655,32989308600346),(660,1751936541212688394),(661,125358554341521),(662,1769950939722170378),(663,1787965338231652362),(664,213311967100962),(665,14315123807345938333762),(666,1823994135250616330),(667,1842008533760098314),(668,224856839192610),(669,990912328102273181),(670,3449143),(671,3481969),(672,3514655),(673,3547451),(674,7674768860558251925646),(677,517946946456313882),(678,1116994972370288697),(679,544992185666748472),(680,3514653),(681,3383583),(683,2454411749008129165077103063023638),(684,1117015865104793657),(685,3547423),(686,216060746170402),(687,477436539572674570),(688,3187043),(689,3187015),(690,563013732277125182),(691,136351656902713),(692,3186983),(695,125358218330254),(696,3186987),(697,12987070831177165439005),(698,544992735422562360),(700,837770147146154099),(701,1396182408629731366),(702,9150404814659709632569),(703,3219787),(704,1657393389530579024),(706,9298276030114096889970),(707,3547447),(709,113256207884318),(710,4612122915973915475997),(711,14698610802),(713,174),(715,37783211944482009621430304),(716,128657893703713),(717,424),(718,3547457),(719,436897547668668448),(720,8634067138824709456076),(721,37480722275694266527842370),(722,134155586986098),(723,14942313105852063088706),(724,15052993570294320398402),(725,981897974974726225),(727,3318099),(729,9298086821201158496334),(730,127558852821199),(731,11141234750),(732,1441184320109928477),(734,1135043460908097651),(736,10552181678238582693913),(737,3514703),(738,1044962122311065662),(739,3187027),(740,15772115115),(744,76171477031524700146016371),(745,3416411),(746,1099002566443196530),(747,3514715),(748,2515266406971510306941989988876316),(750,1630431714076123171),(752,287),(754,12323397901226233946126),(755,15089733922307694649371),(757,9335079442422691332250),(760,34458075586179676921987090),(762,11806956639297510801440),(763,11806479223652149010464),(764,114859759342597480827494432),(765,11806898094157930905656),(766,14942272563556993196059),(767,1017928976990388338),(768,3383659),(769,3416427),(770,14497210551),(771,3481963),(772,12986944727088460570656),(773,240188175830079714218721099798),(774,123157785034785),(775,1292566082363932698),(776,120411019985010),(778,1026941121899708530),(779,113648177664786774172270688),(780,10551803340134145040398),(781,10551947470165694996502),(782,1058471271858921586),(783,240186966941153587736965496846),(784,8412728722440571764850),(785,3416435),(786,3449203),(789,1026944424931295389),(791,11745214503),(793,1013429227063132302),(794,792349331851433204911765389344),(795,623989487689438335505612931102),(796,120960977551474),(797,8707921672962785812686),(798,846779546565034098),(799,12550856818),(801,563008783467921468),(803,3039294),(804,842273197286178931),(805,100063678767134),(806,1058459725644292241),(807,8707921672962785788108),(808,129208120057970),(809,113811668459574),(810,12282306713),(811,517967838720802866),(812,1121523315976560841),(814,837770147750158451),(822,4243030392569445408790),(824,98967590600848),(827,119861331779699),(828,15369388146),(830,995408780903792754),(831,94909974516707936260407322),(832,8671010171516301705330),(833,837770147750133875),(840,14698012786),(842,264949395168456883466030972938),(844,1053962723153625202),(848,153523003167104309697983012889),(849,1950152650922614810),(852,129205167054999),(860,4243237584543737692202),(864,127001244287006),(875,170158964014813480692652483613878909157408),(878,563013732276879420),(887,70730646877534465519370282),(891,14497136807),(893,579418204780369403677260562474),(894,416),(895,522480784197009458),(896,34088887451680),(898,170),(899,76472970792327787375550618),(900,13208413755560050876454),(901,67707446794695515482570784),(912,299611716231599089457958428706),(923,1013429225384730678),(933,123707272953910),(950,936832844864520225),(981,118760544854169),(982,1504255607157899334),(983,7674768860558251925640),(985,196819561537571),(987,3383655),(988,37782289436121743336136726),(990,1117019166458323040),(991,9150621011629736509529),(992,3579064710502537543712),(993,86447346669393527331102742),(994,1058459725644046478),(995,932357836364963985),(996,102816283074587),(997,3449209),(998,36574286156376083284820000),(999,4612122911026113151005),(1000,12987070831177367224352),(1001,8264979067335235330075),(1003,125358889861273),(1004,18740564065534770753519638),(1005,1026944424931451097),(1006,1695887),(1008,2312442301564637782956087240310816),(1010,1693419988130259032),(1011,8486484160886587252763),(1012,13023680556810107043862),(1014,7343088965789655503642497999257626),(1015,127007485976746),(1016,2744382),(1017,3984978655114472964138),(1018,93460636098586),(1020,12765628834200420999194),(1021,86444910996541682126864398),(1022,4612122917624927993888),(1023,16616688734915927710245041187701604370),(1025,240186966941153587736965496854),(1026,1058448728514551950),(1027,4612122911575868964893),(1028,3481959),(1029,4612231017211466842174),(1030,990912328639135900),(1031,1116994974383554617),(1034,14497218767),(1035,1040456872140914830),(1036,8412692695292820635790),(1037,517946396431958042),(1038,8412557571909225906343),(1039,1026937277300465809),(1040,128649974784033),(1041,199027308986435),(1042,1058448728514674830),(1044,101167352111254),(1045,126450683093025),(1047,1747451635095265314),(1048,15033663521),(1049,108205613165563492789141574),(1050,15503917209),(1051,16616688739867687978067026729555320842),(1052,1504255607157899278),(1053,28723388447),(1055,15033565217),(1056,3357573164031870754841),(1057,1139531115805499549),(1060,927843784329928762),(1061,871584747920597216432744775712),(1062,2629947),(1063,1044962122311065775),(1064,127007485706321),(1065,3514721),(1066,3481935),(1067,139103590645948),(1068,8634112177563386011744),(1069,3416379),(1070,111230473617514603169456158),(1072,30226244885683271100694562),(1075,1139531116141191322),(1077,3383607),(1078,13355924648406880313355),(1079,916146359274931756155043266610),(1080,2547999),(1081,1040432131183337622),(1082,1139536064883155144),(1083,3416445),(1084,1135006073687965820),(1085,1135030266030170142),(1086,1491007),(1088,129205167055014),(1091,127005875363982),(1092,15369764897),(1093,114363102470286),(1094,1062978719843836079),(1095,138550948626493),(1096,1121505171148685462),(1097,7261360160768999016160686343028808),(1098,3357586677029776121870),(1099,1612355193964904486),(1102,1053905541636317214),(1106,12282355854),(1109,127007553347726),(1110,3383667),(1111,1711436585058926652),(1112,13892706334),(1113,1657391190574424144),(1114,113259898847265),(1115,37481017459632091525709858),(1116,1121523865061097589),(1117,3039543),(1118,65289669010057027776749704),(1120,102816082665614),(1123,54429315383306),(1124,13872496542212319518776),(1125,1040432681274695830),(1126,1135043453391888414),(1127,1139531114798792861),(1128,432),(1129,16980418656),(1130,1117021357562339383),(1131,104576695564619044209549341),(1132,13651153631026661179442),(1133,14496948390),(1134,53332488683552),(1135,981897980947316763),(1136,1630371791766306890),(1137,104576031409769848825667615),(1138,15503646887),(1139,1117005969499996217),(1140,9298212975317508284491),(1141,2287643980713756409881),(1143,623992510225402357352665432106),(1144,96218408665131),(1145,129205167054990),(1146,8265132240304329556001),(1147,3689727159996663791687),(1148,13651108582383788974135),(1149,9335079442422691348680),(1150,136351656124446),(1151,11437499272096421175334),(1152,11585073225236054728730),(1153,13873068562588792979486),(1154,113648177664776878567620686),(1155,15369625702),(1156,1360014),(1157,151),(1158,118761148981398),(1159,74961665885259530552983584),(1161,3449191),(1162,127007486197935),(1163,1026940026213752974),(1164,1720487),(1165,1026942225169875094),(1166,127558852665510),(1167,125359426838732),(1168,14094557334),(1169,11806479223651947700256),(1170,1026944424931451080),(1171,792356586586802898517040226336),(1173,106393073022368598888759328),(1180,14094508182),(1181,120410617782426),(1182,94904587999884968685109298),(1183,15100510238),(1184,9298217483321558556876),(1186,450391852064268298),(1190,8634112156672665083962),(1191,8634112154473641828406),(1193,8412665670396320243912),(1194,127007687565462),(1195,127008761389254),(1196,12765556771658043711519),(1197,13577366647034503503951),(1198,1135033557250302054),(1199,222108060123170),(1200,1695927),(1204,1657384043413250121),(1205,13872514559911175979064),(1207,113648325319807451179450398),(1210,13892894782),(1211,13651113095330943262770),(1212,14094557367),(1213,13892722831),(1214,1612355193965133894),(1215,1396146674501828630),(1216,1657384043480358991),(1217,12987052816778052313120),(1218,13651396827605965365330),(1219,4612122918172938952736),(1223,4427691511732232421410),(1234,1585320401323024416),(1237,1720463),(1242,12765561280205473407007),(1244,1026942225773822109),(1245,1139536064882999453),(1247,1769682),(1254,15503999151),(1256,500916249595990120877827675837286534676546),(1258,11806353090426855424025),(1259,1666456668710273139),(1260,118760544583763),(1264,1135026962529263709),(1265,111838108835827811588194388),(1267,15503868087),(1268,15503917206),(1270,2877989331767002259466),(1272,1630361895557636173),(1280,15369650290),(1281,127558852821063),(1286,13651113095329265180691),(1289,297269464129486858),(1290,136904500256972),(1293,14094483479),(1297,98967590600734),(1298,921139219441970303187357958226),(1299,1121530463204868153),(1300,1121523865060548665),(1301,8412701696994047139994),(1304,76473708738656327737770163),(1306,102816753819818),(1307,129207314809039),(1308,101716571013289),(1311,9150566928848098377817),(1314,247617327407619545277181362210),(1316,1053962723422486682),(1317,4206308040108220506130),(1318,114363101986891),(1319,297140974714950986839901093940),(1320,1026942225639629000),(1321,30226724537062932370325538),(1322,12282380463),(1323,36272091640017462015500322),(1324,517249969341432039186687935647780430217282),(1325,14497210449),(1333,128651249950750),(1334,11745435793),(1336,1058448728514674833),(1338,1026944424327389329),(1339,179776862453794),(1342,53330340937759),(1343,990912328639144093),(1346,8670956117324985655441),(1347,1013423729169260689),(1350,11437499272096421175318),(1351,129208119345182),(1352,128104850071694),(1356,8670996655768945770638),(1358,129207985979598),(1359,1135043460975263849),(1360,450389653040980002),(1362,1117021365884239977),(1364,13355924648408021327914),(1365,101167352135833),(1366,100615447625752),(1372,8412557571359201657000),(1373,1693419988130259000),(1374,61057653792573688533327926),(1375,15772115119),(1378,128658431565990),(1379,12349530255),(1380,12349530287),(1381,120410617364555),(1391,8265123242997524987979),(1396,1008905284121591904),(1397,1035926881885814886),(1398,109415461452999943349174379),(1401,1842027227270045730),(1402,747680011046158407),(1403,1441184869798633497),(1405,63),(1408,11745435790),(1409,122408351372412926619615298),(1410,123315045737123898500644930),(1411,1135036313881641003),(1412,6863017558368784269427),(1413,539779337260333621221463228444),(1414,127008761307311),(1417,109414243783225349371682914),(1418,459422141063159842),(1424,14351864159359312584731),(1428,1932097572630552608),(1430,11745411087),(1436,162184676409378),(1437,11745443855),(1438,117570471175457090184601610),(1439,108211921663782136115421222),(1440,1824007332746125330),(1441,8195009592078595304595242908794914),(1442,297135835857880420980431011864),(1443,777460802746696892727100358698),(1444,1012729857055509386751004598306),(1445,127005942538415),(1448,931039112868096016611281748041),(1449,129204361732262),(1450,11806461176817912307744),(1451,1116992773615460380),(1452,9298276025712023183453),(1454,9150625516330956480680),(1455,14020088509750865256508),(1459,136351656837177),(1461,1842027227269840925),(1465,309515236545922659105995464738),(1471,1053955570891857998),(1475,9298212975316300472413),(1477,7018293135022669957784852675117087),(1478,113648177664765879021682744),(1479,86447494243346117275418638),(1480,115462009700441),(1481,539796867865341181457382948896),(1486,1135035762783133774),(1487,114857251076358489888112700),(1489,9298140900131283918875),(1490,11584825526706189361181),(1494,127008090218646),(1500,9298212923639857995875),(1508,1139531116342124698),(1509,34458075586179676921987095),(1510,9335169515515353694236),(1512,203417369329699),(1513,120410617757789),(1517,13893034159),(1521,65289853522512868277403784),(1524,8412728727938398822607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c28f812b05c9 0x29c11280370107 0x1c3c57d86c3008a 0x102c2a2891e8117) (w 0x199401b858f01de 0xc741cb809101a2 0x2bec36180450e36 0x22c38a80570782)) (q (w 0x2c4a045c74b0bc2 0xf4275811d0822 0x1c9455f871f090a 0x180c38e86650a4a) (w 0x1bd404585230dfa 0xbbc0058050813b 0x16dc479871f0806 0x115437a803d0e4a))) (q (q (w 0x14943918afb013a 0x1994077808b0a46 0x22e1d284aa8017 0x18d204ec1f50a35) (w 0x6fc3e640ef8ab2 0x44608881a2826b 0x1c3c38a88950d85 0x104426185a48347)) (q (w 0x94438e897d0fca 0x7d638d85090582 0x7d434087d70181 0x1edc38d83c3078e) (w 0x34c2f187cb0bbe 0x3063918045073e 0xc741b38523097d 0x2bec2ab41f58a16)))) (q (q (q (w 0x1c8c36180450ace 0x1c5c1a7806d09b6 0x1e4048850903ea 0x84618e834d072e) (w 0x1c9457d87e90ae5 0x1a9404886c30422 0x1b40228a7f072e 0x1c5c1a7831d069a)) (q (w 0x846288850903ea 0xc7449d8a150b1d 0x13433242138e36 0x1b401b834d001a) (w 0x1b0c02280b901a2 0x34c2ef855315f6 0xb14166858f069e 0x84c04880ab07ca))) (q (q (w 0x144418e8045097e 0x13626e839f07e6 0x1f2c22687e50e39 0x178c13e82610e46) (w 0x134069887509b6 0x24641a781f50e2e 0x1c6c18e80450b1e 0x1361cf85a50986)) (q (w 0x1c4c109c7c10e2d 0x163c132834f03ea 0x18e4108828b04a2 0x182a026c045009a) (w 0x14843928afb076a 0x1b0c02283f306ee 0x180c470874a83eb 0x2bec02280b90aaa))))) (q (q (q (q (w 0x1b403c81f50e2e 0x1c7c20e8269069a 0x92414f82a30e26 0xa2c02684110486) (w 0x163c1cb80910c72 0xc743618a7f0d4a 0x2bec14088aa83eb 0xe5c048841b0b42)) (q (w 0x107435486f48423 0x134022806d0422 0xc74361834f0d22 0x1c6c0fa891f0e2e) (w 0x209437a42118b1e 0x7d410889210b42 0x7d618e89190d22 0x1c4c20e861d0425))) (q (q (w 0xd34490825104d2 0x13418e871b008a 0x163c1a786390516 0x84e0e587128423) (w 0x163c1a78639054a 0x177c406800b0e2e 0x87436180b90aa6 0x1b402281f50e1e)) (q (w 0xc741cb80910422 0x10744558212844b 0x177c40182ef044a 0x2e400585530e2e) (w 0x84403686c3101a 0xd3c0fa870f043a 0x13402286910b1e 0x7d618e83970122)))) (q (q (q (w 0x7a4061c4c30185 0x11438782070b2e 0x29c420e42078e4a 0x286c13486650dea) (w 0x1b0c57d891907d6 0x1a9433e8091040e 0xc744dc887514a2 0x150c17c839f009a)) (q (w 0x1f6c38b81cb0bd2 0xd3c389871b03ea 0x24645624207808a 0x13405983e50182) (w 0xd3c3ed87170672 0x81c121836b04fa 0x30638d831d03ea 0x238438f88050de9))) (q (q (w 0x12f41ce828b006e 0x1a941e580ab0e4a 0xbe402684110182 0x1c5c0e585df0c02) (w 0x1141a787130fb6 0xc740fa82431236 0x36a026c2070e36 0xe7c387821d008a)) (q (w 0xdb41b587db0e2e 0x13438d81f5040e 0x185403687fa809b 0x34c2f4855b0722) (w 0x11438d87db0e2e 0x2bec0fa839f069e 0x34436140c1806e 0xdc06084bd0122)))))) (q (q (q (q (q (w 0x17a42ad816104f6 0x1c6c3ed871701a6 0x7d41cf834f008a 0x1362c7804d15f6) (w 0x1c82060c71b1429 0xffc38886df0e32 0xccc06087230742 0xd3c39b871715f6)) (q (w 0x8aa06dc715008a 0x36c2ba838b04ea 0xffc38886df0e32 0xccc06087230746) (w 0xd3c39b871715f6 0x176206dc715008a 0x159c464857504ea 0x2cc3888719031a))) (q (q (w 0xad41e987cb01ae 0x1cdc38b833307fe 0x6363918045069e 0x1f5a0fac0eb0cc9) (w 0xde4060818d0e36 0x167a060cafb01b6 0x2e4a06dc713008a 0x1c9406d87c7053e)) (q (w 0xd3c24a80f30a42 0x30439b8717008a 0x35c0fa887d0dea 0x11c438f406980d2) (w 0x7b411487c50952 0x9c01486650e26 0x174c42d80a70072 0x11444a8037071a)))) (q (q (q (w 0x14dc19a89ec81af 0x2254008806f01ae 0x11438886df0e32 0x21f406087370e2e) (w 0x1a14034870f0d86 0xa7c3e3406986de 0x1994022859f0e26 0x1c5c1a780690e2a)) (q (w 0x21f437a80c10e6e 0x2bec4774069817e 0x1c4c2cf871680df 0x2d643be40bf808a) (w 0x35e1f988d28183 0x1ae206dc28b05b1 0x2743c940f3890a 0x91c0fe82030402))) (q (q (w 0x11aa04ec4310866 0x10cc21684fb02a6 0x10b423e418d814e 0xbdc0db41ed8862) (w 0x1e1c384810d1612 0x54c1e9891303da 0x2bec3c7818d09f6 0x274575851f0256)) (q (w 0x29c08381090206 0xd943c3418d8e62 0x288c0c6876683db 0x42408181070a4a) (w 0x2bec2188080831b 0x1a4a040c42d031a 0xd3c1b484f5038e 0x104c4be82510982))))) (q (q (q (q (w 0x93422a80810f0e 0x244c3e585250f1e 0x10cc0c685d507a6 0x40c0838aeb085a) (w 0x10b42e28afb0212 0x16d2040cafb085e 0x103a0c6c42d085e 0x3c41b483ed073e)) (q (w 0x174c0d383ef019a 0xf4c1c682ef0a7a 0x19c43b38787059e 0x1c6c0818109020e) (w 0x14942be8a9d0fe2 0x424081818d0eae 0x204225810d020e 0x280c216842f15f6))) (q (q (w 0xfba066c42f085a 0x15f40d3806d065a 0x41c08481030a4a 0x15f20c6c71b15f6) (w 0x41c08181090a4a 0x81e2c388d083eb 0x241c06681470ead 0x1e1a066c7670f06)) (q (w 0x225c48380cd153a 0xf4c1ee891310aa 0x2bec103818d04a2 0x33604085250f1e) (w 0x2cf413985cd06b5 0x1c43c382970b02 0xc3c0b98387111a 0xcac33c8a0102a6)))) (q (q (q (w 0x115455d84610b7a 0x112c43c8aeb0a9e 0x40c21681090a46 0x1ba4218842f020e) (w 0x1f2c08683f30e8a 0x14fc1c685d307a6 0x33438d878f07ba 0x1d9c04081f50a4a)) (q (w 0x1c02040c6d115f6 0x6fc57d8731013a 0x2aaa066c5250f1e 0x6e40e3869302ee) (w 0x14943c78afb0e02 0x27421684330b4a 0x27608480810e62 0x10c4230888d03d9))) (q (q (w 0x21e457d85250f1e 0x10cc2d2809d01ae 0x40c084842d0102 0xc3c1de4147820e) (w 0xf040558a7f03ee 0x51c0fe820d0d66 0x27406b88790ba2 0x2bec08381090206)) (q (w 0x20421985a50a4a 0xaa429d409d885a 0x1acc44689070782 0x8343e584611576) (w 0x10c4125870107a6 0x21e40fa878f15f6 0x33406b85250ba2 0x10cc2d2809d0e36))))))) (q (q (q (q (q (q (w 0x40c084842d0102 0x2bec380409d820e 0x103c06582da819b 0x43412883c1034e) (w 0x112c2248a230202 0x10bc3c189070eae 0xd3c38d809d01aa 0x169457d81f5067a)) (q (w 0x14943c7842d0866 0x40c04080d710f2 0x7d455d8109020e 0x21541e9853d0f96) (w 0x16942e88afb07ba 0x41c084842d0866 0x1e3c081808101ae 0x11540bf40cb8a4a))) (q (q (w 0x1e3c065884f15d6 0x1f2c2d285250ba2 0x10bc219842d07a6 0x2bec08381090206) (w 0x118404080d7013a 0x5cc33c408195f6 0xd3c46d409d8212 0x1f40da81b90a9e)) (q (w 0x213c5758afb0232 0x41c04e842d085e 0x14843c781090206 0x204444409d8b26) (w 0x35e03e86828197 0xe7c080ca530955 0xd440fe81ff0a36 0x108c2198219019a)))) (q (q (q (w 0x2bec3a286e90862 0x15f43c780810eea 0x41c0cd81030212 0x35c38d41478a42) (w 0x27439880cb028e 0x51e03e818e813b 0x27657d809d08c1 0x2bec1d28889130d)) (q (w 0x27443c80810eea 0x42408181070e62 0x1a4c0de871a82e7 0xd0c1b781770362) (w 0xe7c0dc83970a02 0x10cc065898709fe 0x21e43ba8afb085e 0x165408481070206))) (q (q (w 0x274293873107fa 0x3c0d841778102 0x1a4c4ea80830372 0x13ec38d815303a6) (w 0x149c0bb80910a96 0x80c040877515f6 0x424081809d10f2 0x1cc41fe8595020e)) (q (w 0x2c12041c1730ece 0x108c242846712d2 0x1dd457d87450dd2 0x2c1c20041738102) (w 0xe942d2876682ef 0x2bec219842d0c86 0x21e410180810eea 0x41c0848103013a))))) (q (q (q (q (w 0x5da0bfc0830e62 0x5fc3c3867902a6 0x27443c842d0106 0x1cc408381090206) (w 0x269436b895a8107 0x1d1437484230b3e 0xe2430980810eea 0x184c0b9409d95f6)) (q (w 0x29120b9cafb0712 0xccc09b85f90656 0x241c4b481730aca 0x108c242809d0eae) (w 0x214c06587450dd2 0x4240818a231076 0x16540408775020e 0x1e1c1c486410c26))) (q (q (w 0x20c218842d111a 0x14843c9408395f6 0x296c3ab40838106 0xccc4d28137069e) (w 0x288c41d885315f6 0x1dd408381090206 0x15f204ec0cb0102 0x7f438081b91592)) (q (w 0x32c04e839f10ae 0x2bec08381090206 0x20404185270106 0x8ca040cafb08c2) (w 0x2bec0a54083865a 0x32e57d8974813b 0x40e36c864b1205 0x41e0408be905d5)))) (q (q (q (w 0x42657d801512e9 0x1520a5cafb05c9 0x5ce12483c9063e 0x1f5a0bbc081049d) (w 0x20443a417f8102 0x63e040891e831b 0x20620d3c08112a5 0x20408541b18102)) (q (w 0x74e0408a148217 0x26e20b0c08102c1 0x20413f41ed8102 0x81e040856e83eb) (w 0x205a106c0811375 0x20413c42118102 0x89604088fa8427 0x245a115c0810bd5))) (q (q (w 0x20453a42478102 0x9360408ab88497 0x1852127c0811039 0x20451542758102) (w 0x9ee040862084f3 0x5ba13ec0810e0d 0x204492416f8102 0xa06040862a84ff)) (q (w 0x14aa14fc081103d 0x20412d42a98102 0xae60408a9884b7 0x1f6a023c081008d) (w 0xcbc52b40818102 0xb0636e86430e02 0x4140e6824f035d 0x6be0848bac820b)))))) (q (q (q (q (q (w 0x170c0958b3b05b9 0x8e411b83d908e2 0x74c0d741cd847a 0x8ec11e88f8849f) (w 0x8ec11c89588587 0xfda166c6c7058b 0xb0a16dc23b047a 0xdec16242c38c8e)) (q (w 0x1c9c2c7873f058b 0x1aa414c42e595f6 0x76a14cc6f905ca 0xa641dd82650b1e) (w 0x10c13281b08533 0xa6437c841d0a16 0x10e02182068363 0x1cfa14cc6f90d52))) (q (q (w 0xa6439382c502d6 0x1b1c57d86f90362 0xf642eb82cc8363 0x1a543a4429995f6) (w 0x18942588157157e 0x8f411c81df07a6 0x1be411d80030e86 0xb0c393400395f6)) (q (w 0xe57d81b10006 0x1d020d8c21d0585 0x25f43d6874d0a4a 0xf4c1ee891310aa) (w 0x1cf411e8239046e 0x1c9c3a3821d0006 0x12644128822843b 0xb7416c810d006e)))) (q (q (q (w 0x2154303843b0882 0x8dc1e983dd1226 0x1d1c37c823d0472 0x87c10e80030e7a) (w 0x1eb43f7873c8007 0xf6210ec5230e82 0x4e43f742c3843e 0x11c409587ee8273)) (q (w 0x8f411c81390e92 0x4e637c8003043e 0x4e609c81b10e4d 0x1be410f81cd0e91) (w 0x1c9c47981390e7a 0x1cf416e81b1006e 0x1be411c82370272 0x1cfa09cc2c30b86))) (q (q (w 0xb0c2eb82cd0a22 0x4e455f87270836 0x4e60cd86f90006 0x181c470821d0e9d) (w 0x1d2423883dd0256 0xc16185c30272 0x1be411e8239046e 0xc744f34003843e)) (q (w 0x6c600187110273 0x180c47085230e9d 0x8e411b897d0be6 0x14943a641cd847a) (w 0x6c43a38749039a 0x13f455f8726839b 0x14943a6897d1012 0x1d1c11e8237039a))))) (q (q (q (q (w 0x1f020d8c6f90362 0x12441a7868901d2 0x1d0411c82370b1e 0x279c3a340e98362) (w 0x244c074874d12fa 0x8e411b87ad0b7e 0x1d040018711047a 0x1cf2074c31d0362)) (q (w 0x1c4418e80e912f2 0x18fc38840e98006 0xa6439341b18006 0x3a6074873f0362) (w 0x3a411d823d0cad 0x7361008ba48363 0x1104086814f0df1 0xf4c16f8913006e))) (q (q (w 0x38457d823d046e 0x1b43a387410d8e 0x54c4898832843b 0x1d1c10e81b107a6) (w 0x1c4457d823d046e 0x69c1cb41b18006 0x6e446541a78546 0xd3c229807d09ea)) (q (w 0x87608d81af123a 0x1d0411c82370f59 0x1d3403e8444843f 0x99c0d7891d043a) (w 0x2154318821f0e7a 0x54c2588627115a 0x46c074823b047a 0xc38881b10df2)))) (q (q (q (w 0x156c59680ba8363 0x1c440d88a548177 0x2cb2001c6f90006 0x18cc0d741b18236) (w 0x45c5ae421d84c6 0x1d3c57d82da822f 0x3a429285230e9a 0x45408540038006)) (q (w 0x4742c940e9820a 0x106c18686f6820b 0x5da08ac52502fa 0x9a408a411d84be) (w 0xe405280d0822b 0xcec1eb851a843f 0x1a3c47586cc846f 0x12c412889d88473))) (q (q (w 0xb8451b423b8876 0x4da11ec941054a 0x6541cb426385e2 0xa9425e4195862e) (w 0xa6630780b884cf 0xb0e57d834f0ff9 0x40600182310201 0x402118c0e10db5)) (q (w 0x7d2162c0fd074e 0x9a432884cf09f2 0x12dc1a641f593d2 0xb364f4826912ae) (w 0x2d4216dc06d0421 0xabc0bb42dd88b2 0xb8657d859e855f 0xffa172cafb06ad)))))))) (q (q (q (q (q (q (q (w 0x2cf40c042eb95f6 0xccc2a082f5043e 0x2bec00183d907fe 0x604137820485ef) (w 0xcbe0018afb07ea 0x2bec0d288710171 0x3fe57d80fe834b 0x7d400a826902f9)) (q (w 0x47e191811e82fb 0x4960d7836f0249 0x16742a18b470469 0x11e40a4423595f6) (w 0x2e657d80b88663 0x6a2068cafb01a1 0x2bec16f41a995f6 0xcce57d833c85bf))) (q (q (w 0xe1a19acafb0ff9 0x2bec401433995f6 0xcf657d83d28677 0x14d21abc0030a5d) (w 0xc29b435b8006 0xdae00189d086cf 0x169a1bbc0030bb1 0xc299437b8006)) (q (w 0xe1e00185a88707 0x14a2120c0030481 0xc29643898006 0xe360018a588717) (w 0xf321c8c003149d 0xc2fe439d8006 0xef657d85f8874f 0x179a1e1cafb0bed)))) (q (q (q (w 0xc50943c78006 0xf4e57d8402879b 0x12321ebcafb0811 0x2bec25543d995f6) (w 0xf9e0018b0287bb 0x13ca1f4cafb09c9 0xc58243eb95f6 0xfde0018b3c87df)) (q (w 0x14521ffc0031641 0xc2d1440395f6 0xebe00183ae8813 0x145a205cafb091d) (w 0x2bec28e442395f6 0x2a600180a8885b 0xdfe0018afb06fd 0x153a0b2cafb02c9))) (q (q (w 0x2bec2b2442f95f6 0x10ce57d858c8863 0xa1210ccafb0431 0x2bec2fa428595f6) (w 0xd4e00183528883 0x1f82222c0030ffd 0xc41b444995f6 0xc049444b95f6)) (q (w 0x113657d880a8127 0x1b7222cc0031689 0xc179446195f6 0x11c657d847085e7) (w 0x201a23ccafb0fe5 0xc4f6448b95f6 0x123e57d86fe891b 0x243a24acafb0c3d))))) (q (q (q (q (w 0xc529449795f6 0x2de00180b68933 0x33a255cafb1129 0x2bec0a240cf8006) (w 0x12de57d8986828b 0x742231c00308c5 0x2bec21e41d195f6 0x88e0018222887b)) (q (w 0x1a82002c0030009 0x2bec1db44bd95f6 0xdf657d837c876f 0x7ea25fcafb0f9d) (w 0x2bec23341fb95f6 0x13060018b7288cf 0x602169c00305a5 0xc43041818006))) (q (q (w 0x11a657d84688007 0x81209ecafb0279 0x2bec1b2420595f6 0x4d657d813486cb) (w 0x3ca267cafb16a9 0x2bec0d140f395f6 0x136e57d866c8347 0x22a26ecafb0e15)) (q (w 0x2bec321408b95f6 0x13ae57d86b889cb 0x1bea236cafb08d9 0x2bec08844ef95f6) (w 0x2fe57d80be8223 0xb0206ccafb01b1 0x2bec05d42c195f6 0x87e57d821e8177)))) (q (q (q (w 0x1f6211ccafb0471 0x2bec07744f395f6 0xa6657d829881df 0xb12080cafb0201) (w 0x30c19c42c595f6 0x1f2406640c383aa 0x142e04b851e83ab 0x23442ce8b6700c1)) (q (w 0x1cd4491879e80c3 0x1b6a28ac7a10e3e 0x145e366869f0916 0x147637987910895) (w 0xe5a118c2310efd 0xf345544529863a 0x14b647985928a57 0x164a297c1190b25))) (q (q (w 0x22942c9453394da 0x199c200867a8a6b 0x19540ee8a390256 0x54c08c8b530216) (w 0x2b1c0db852302da 0xf400781190a4a 0x5b4007868282db 0x4640a781191102)) (q (w 0x53e03e8206801f 0x21b20b6c00f0b25 0x5640c341b7852a 0x7fc0e284d300c6) (w 0x15ac1c582410aba 0xac0f44063821e 0x67c181402b83ce 0x9c2af410f89f6)))))) (q (q (q (q (q (w 0x61e1c4853082b3 0x776018821b018d 0x6920f3c2f9076d 0x7060af81c100e2) (w 0xa56480884d099d 0x87c4c183f70301 0x1bcc3c8854110a6 0x154405b43b7874a)) (q (w 0x20ec46e83dd14fa 0x6840ea80d0816f 0x75624985410846 0x134e40d803711e1) (w 0xbc415f82b307b9 0x12159c4930b86 0x124c2a0821f0022 0x109c2148980800b))) (q (q (w 0x14de5a58592857f 0xb6413783890301 0x60610f80a10702 0x186c03ac38b00e9) (w 0xd441c1438b843e 0x150410f83f705ee 0x740c445458926 0x5d4347454f80f2)) (q (w 0xfac1d580ac8aa3 0x1ac5f183468757 0xdb403c802080d7 0x37e0f680de8043) (w 0x12602882c90091 0x6cc418822703d9 0x98403c832c83db 0x7b41e0827f01c6)))) (q (q (q (w 0xecc019800683db 0xda4003c18f01c6 0x7b60f680d5081e 0x20c406a87af02fd) (w 0x7b40d9883f003a 0x42c13088bc86db 0xc6019803102ee 0x224046806700a6)) (q (w 0x1e400e836d0a9e 0x7b40d98831107e 0x89c140405381aa 0x3543b6883f081e) (w 0x7c1dd804a83db 0x6cc1d9840f0502 0x11a025c0d503da 0x7c144881503d6))) (q (q (w 0x103c1e7828104c2 0x14c06a81b30766 0xa0405e8020803f 0x19c0184021881e) (w 0x742a7808d0112 0x7c03c8021107e 0x1aa00fc0d50096 0x38c04d8079003a)) (q (w 0x1dda00fc0d5003e 0x743d740219056 0xda40bf8831107e 0x6ca018c01f01aa) (w 0x35400f8031000e 0xecc196883e800f 0xd2a00fc009001a 0x740d9824b06be))))) (q (q (q (q (w 0x1c0068009003e 0xb6406e82a68013 0x94432784930b86 0xbbc4f4834b083e) (w 0x3744b7401f800e 0x10840ec81930c62 0xa0c54885928063 0xc431d841f089e)) (q (w 0x1f400b80150ace 0xc6419b8141003e 0x22d44df83bb062e 0xc1c140835f0a46) (w 0x1494185824b0612 0x35407183b302ea 0x64484401f800e 0xda403c832d0776))) (q (q (w 0x1240bb401f803e 0x22403383bb044e 0x20c40d9800900f2 0xc600f80d5107e) (w 0x31c0c885330215 0x20c406a808503ba 0x149c0bf82c902c2 0xc41b78007107e)) (q (w 0x20fa023c01f0366 0x149c10d810b0a66 0x20c406a808700ca 0x8b4010404b8366) (w 0x130c25c84b3061a 0x21c032804b0a36 0x2406a8341008e 0x5841a780791062)))) (q (q (q (w 0x149c0bf82c707b6 0xc41b7800706c6 0x122003c01f0366 0x2406a80071356) (w 0x6cc018817f107e 0xd3c0d74007803e 0x7e49c81768013 0x5da018c05f0f4d)) (q (w 0xcac1c8404784b2 0x7ec0e883bd05ea 0xe94045833516be 0x1bf443b842d0406) (w 0xd32024c1930b2a 0xa12025c34b048e 0x1512029c30306e2 0x177c008805f8c12))) (q (q (w 0x151418140678326 0x15042e183a30302 0xbe4249835507ba 0x1e14376875b05c2) (w 0x18bc0d440859042 0x234416f8587006e 0x131420484a08113 0xd540c9861309d2)) (q (w 0x1052046c3f506a2 0x3f44f188ff0872 0xdec2f783af0746 0x26e4af85390b5e) (w 0x55c4bf8371095d 0x23427884c10136 0x64c31887850dda 0x23442c386fd0c46))))))) (q (q (q (q (q (q (w 0x2361a88355069e 0x40205ec49f09e1 0x2341ee80bd0992 0x1e143768351019a) (w 0x124a046c1930c62 0x4cc2c940bd9652 0x3760b78592818f 0x10da071c1b90199)) (q (w 0x130421b41338406 0x5862e383828283 0x1d8a0b7c35b0ad9 0x8bc20c41918fa6) (w 0x766020888683a3 0x77636c88fd0431 0x7ae43d84b70db5 0x12320f6c2e10eb1))) (q (q (w 0xbf417541fb852e 0x16540e884fe8437 0x91e37e885b0326 0x1de4130c2030581) (w 0xa0637387730efe 0x145a141c87b096d 0x98438f42858b16 0xa2638c86df0e1e)) (q (w 0x164a163cb390221 0xb5407340b5816a 0x6c406840e787ba 0x15120d8c4930a82) (w 0x1cbc39c870f1306 0xb2624988530c12 0xbdc16ac3f7065d 0x87c3c687230f3e)))) (q (q (q (w 0x1c9216cc4930a82 0x39c06083a5076e 0x124c2a080d10606 0x39e164872c8183) (w 0xe0c148837d0711 0x150410f87190e3e 0x1c642af42c98926 0xc2603d857885eb)) (q (w 0x7d2185c2030529 0xdc16d430d80da 0x206c096844a85b7 0x237c3ad87130956) (w 0xd063aa86e30e52 0x1d7c38989230ec1 0xccc39d434d8e52 0x12aa199c739101e))) (q (q (w 0x39216dc01105b6 0x6040d840e58612 0xf742a085c30b26 0x1cb417c82e10926) (w 0x1cbc37087290613 0x29c0d8435f8e56 0x1f42bc43638b26 0x6c42c9436d8236)) (q (w 0x1ec08d85788363 0x1d8c1708a3f0b26 0xd7e1af83630ea2 0xce404581570589) (w 0xd4417c80e7019a 0x1ce4387880f0e5a 0x1cbc37084dd0e52 0xdc61fb853082af))))) (q (q (q (q (w 0x441c8c1ff004e 0x57c27d83e30956 0x29c3c686f10e46 0x19c1aa82f68747) (w 0xc7c19b80b080cf 0xa4a058c0eb068e 0x260421384e9141a 0x8143d68bd10812)) (q (w 0xd2c1a38251061e 0x170c309862300da 0xf741a7835506a2 0x124c0c986fd0022) (w 0xe8c28182f905c2 0x124c2eb80c0840b 0x19a2060c0a7040a 0x1b4283820d0162))) (q (q (w 0x7f41ea8761069e 0xc2c10c81a50d16 0x239c0af81c1052a 0x29c060875f0e26) (w 0x112a060c35f02ae 0x81625581c18072 0x1d4c38b86e70ee6 0x3061af81570182)) (q (w 0xe7c03681fd0161 0xce406685fb0cd6 0x16741ee834f147e 0xbe4170815f037e) (w 0x1dbc3b1871511a2 0xd7c06087510e56 0x12b420881168163 0x2840cd80050b26)))) (q (q (q (w 0x275c43940058362 0x140368593022e 0x148c39d84c50786 0x234437e859d0c46) (w 0x2c437087290e72 0xe04181400586c6 0x126c1fb83e1089a 0x14c42d8845b093e)) (q (w 0x131410583f909e2 0x18c410f85230e76 0x64c06685410b86 0x1ce4387880f0926) (w 0x30639786e10e52 0x55e101851d0e49 0x152c02b83ab0e49 0x12ac01c852302ae))) (q (q (w 0x1406080a70746 0x1d820abc4350162 0x1d7c389830b0a46 0x1406080a702ae) (w 0x1dc2002c0b1086a 0x110410180c18a46 0x55e468859d0e56 0x30638a89230181)) (q (w 0x1dbc468859d02ae 0x1605880050e56 0x199c058c1d90b25 0x19aa0ecc363000a) (w 0x2c60ec80050162 0x1ce440782190e59 0x6bc1a782db03b3 0x762106c0b1000a)))))) (q (q (q (q (q (w 0x2410c42938012 0x1dbc3b18715037e 0x8360588005041a 0x8720d2c2330349) (w 0x164c333821d8082 0xc2e002820d05ef 0x1cdc1b4815f0349 0x6960538b67035e)) (q (w 0xc2c0d2821d0b25 0x2c610680b1000a 0x2c42c9821d0cd5 0x160038005041a) (w 0xe1a033c0670021 0x106c22840b195e6 0x8361b18738834b 0xd8c39786e10611))) (q (q (w 0xc2646f81b0843b 0xd3c282421d843a 0x8743b1875105c2 0xd440bd82c4843b) (w 0xb8407380cd0672 0x1c3c39c86e10e5e 0x203c39682f90116 0x1bc418682d88617)) (q (w 0xb24471808485b3 0x7d41a385dd061e 0xd3c19482d91306 0x29c170842d134a) (w 0x64c2ef801100da 0x20ba0fac4930bae 0x156438b80cd07ee 0x180c0fa86e70ee6)))) (q (q (q (w 0x12ac00886fd0072 0x7d6002821d0616 0x17c42eb81fb0eb5 0x10b4249830d00e6) (w 0x1b8c3aa84ab0022 0x8641aa83510e52 0x1d7c3a9871311ce 0x1410e81f511be)) (q (w 0x2c2c12883f083eb 0x1b410182010696 0x170c1a7835506a2 0xb841ee8469019a) (w 0x7ee0df872b0926 0x1dbc3b187150b56 0x7d610e81f50ea2 0x1cec47083c3082d))) (q (q (w 0x1cbc39a82910a46 0x10d40d885dd014e 0xc2408a88d10b3a 0x7d437e820d0c06) (w 0x55e0fa8157000a 0xdf40b4816f0221 0x203c39a84cf0522 0x167439787390e1e)) (q (w 0x23442ad821f0b0e 0x5a637e86030bba 0xc520b7c5230a29 0xc94106c3670b96) (w 0xa4447183ed06fa 0x17740b480a702de 0x23442ad859d043e 0x1bf430184930bae))))) (q (q (q (q (w 0x1cac060876e82d3 0x7d40ab88d10b3a 0x5a4291834c8183 0x55c468859d0182) (w 0x1421a81f5022a 0x3060d28592800b 0xa4a08ac9610009 0x55e08a800505ee)) (q (w 0x55e0ab82db0009 0x1b433580410421 0x1c540df84690b26 0x4540ab872b0ede) (w 0x4da002c007000a 0x33a08ac2f10762 0x4540e1853906a6 0x4c41ad8576826f))) (q (q (w 0x2d0c45d81108263 0x69c13c41578ada 0x5be1b6859282d3 0x25fc0ab805b1681) (w 0x13a404d817b095e 0x161c31184091302 0x3341aa83510c26 0x64c46886fd07ba)) (q (w 0x1ce4370872f03b2 0x203c387872d05f2 0xde421a850302de 0x26e3948465000a) (w 0x16541f783c30a71 0xb840c983dd06aa 0x1cb417c809b0e76 0x1cbc37087290e72)))) (q (q (q (w 0x46c19883988137 0x164c1cf8091022e 0x1417c83dd0362 0x13640ff80cc82af) (w 0x1bf42a1862303a2 0x1bc4391815f11a2 0x1b7c2ae416f8f1a 0x95c2af85ad027a)) (q (w 0xddc15983f10072 0x13a406685b903fe 0x10244c0842709da 0xe7c2ca86130b86) (w 0xff4249835506a2 0x5bc17c82e107ba 0x11941bc843502ae 0x4f6281809b000a))) (q (q (w 0x8640e3865d0d15 0x3963af811b01ca 0x21ac546806d13d1 0x12c418782868237) (w 0x105408885830c46 0x7fc29885610ad2 0xd3c08d8595099e 0x1c4c473815f0432)) (q (w 0x1b8c3af859301ca 0x119421a813d0eaa 0x91c3d340e58136 0xb1a088c78d0e46) (w 0x394293411b83fe 0x104408b859281cb 0x1abc5e4830f0962 0x80404881e10efe))))))))) (q (q (q (q (q (q (q (q (w 0x165422081b10406 0x46c267411787fa 0x45c38b855902be 0x1bf42ca85870c46) (w 0x1dcc3be83fd11a2 0x10d404d80e50dce 0x306060809b800a 0x1442072c1c105bd)) (q (w 0x26c20d80050182 0x30648a85928137 0x26e002809b054a 0x45e15181ad0a09) (w 0x2441a182030169 0x148c1cc83950f4e 0x1ce408b85050102 0x1cea05ac0050136))) (q (q (w 0xf041df888f07d6 0x2440d84117873e 0x4f608b811b8732 0x5d403681c709e5) (w 0x223c3d5834b012e 0xefc040825f015a 0x46c002827f0782 0x1404d80b5027a)) (q (w 0xa8c0c78504816b 0x2d6002809b016a 0x1ce40b785030221 0x278c190824a8223) (w 0x17bc2e5840f082a 0x223c29c8667080e 0x13141a786250416 0x1cec199833d019a)))) (q (q (q (w 0x1b8440781170a46 0x1404d83790e5e 0x10d423280b50222 0x157c01c8618822f) (w 0x124c28f81c50a82 0x25c14a871901b2 0xcb208dc0ad111e 0x136c036823304d2)) (q (w 0x119408d8057037e 0x91c3b040578136 0x148c02b87550e26 0x2d4088809b022e) (w 0x15e0be843508ca 0x28dc18389150cc5 0x1404d8057054a 0x2f43964057800e))) (q (q (w 0x57c0e6409b8e52 0x2d639c87230d76 0x108405ec9cd0b25 0x45e5b583ae8223) (w 0x33a08dc0570221 0x4544c1838706a2 0x4f61908498819f 0x4e608d81390009)) (q (w 0x25c100810f0b71 0x18420abc1930b2a 0x125c072834f00da 0x1e3408d80050ebe) (w 0x1c8c39c83db0de2 0x55c391416f8272 0xcec348885082fb 0x6bc1a78bc90122))))) (q (q (q (q (w 0xc418e895500da 0x1c8c0b7817d0d76 0xf6c39c877d0272 0x5be002811b00ae) (w 0x46c002816703b1 0xd3c10c417d8272 0x6fc234806d0c22 0x46c002817d009a)) (q (w 0x6da0bec13902de 0x257c288835b0822 0x334039860303fe 0x1c5c2ac80e50dfa) (w 0x1cb437387730ea6 0x15c002817d0ef2 0x5f600381390236 0x6fc4aa806d0185))) (q (q (w 0x6bc026831d069e 0x46c0b7813902fa 0xf1c18140c3800a 0x5bc039836682df) (w 0x63e29180c282fb 0x69626783650e49 0x1cec22483c31629 0x1b8439c870f101e)) (q (w 0x165408d84350e5e 0x69e0c781390326 0x1b7c0bc80590889 0x55c0e683850e32) (w 0x223c0668b57012e 0x23442a184930a82 0x8cc1b48610835b 0xc40df846900da)))) (q (q (q (w 0x63c0d381ad0016 0x30c02b80050236 0x10412d40058272 0xc60df80308187) (w 0x1cb2002c0070009 0x46e39587291716 0x1bba09cc1450ec5 0x804285414588da)) (q (w 0x1ab43588066831f 0x206c0ab83d501ee 0x46c07780b51202 0x64c2ca819b07a2) (w 0x23442a184930bae 0x133c10783388237 0x1ca439c880f01ce 0x66c395872f0dc2))) (q (q (w 0x46c05981930b2a 0x46e1a0875081cf 0x14e41bd83af04c5 0x164a0d3c20912be) (w 0x2f341cc41ad91e2 0x1aba0d8c091012e 0x23e0488097011e 0x26044c183a10811)) (q (w 0x1cb439c87290136 0x70e0c986130bbe 0xb120f0c03f029d 0x133c5c683510992) (w 0x7d6387880f03b2 0x18c433381c303c2 0x1cac22a81930b2a 0x1b8439c872d0e66)))))) (q (q (q (q (q (w 0x119428180050e5e 0x164c03686828387 0x124c2a087c30e46 0xd4417c836a83c3) (w 0x1c6405f89a51306 0x164c06b871d0e26 0x184c2ef850303c2 0x1dba0f0c0050326)) (q (w 0xafc29842098746 0x342107c8df07fe 0x43407a820f09a6 0x824267857b03fe) (w 0x7840cd815f0b26 0x15040c986130b2a 0x78619e853d0926 0x185c40d84c90abd))) (q (q (w 0x87c2c980d70e2e 0x6443b9877d0ea6 0x64c31881e10ec6 0x78600284930a82) (w 0x1cc107c0270261 0xdc0a787231036 0x1dbc3e180a70956 0x84624985410de2)) (q (w 0x12a425382dd1125 0x26d411483e30742 0x64c3188029004e 0xcf448984930bae) (w 0x151c2bf829a843b 0x95e246803b06fa 0x1154255842d043a 0x1c6436f871509be)))) (q (q (q (w 0x14c210ec0050e3a 0x96e05383ff0eca 0x34440d80370359 0x7fc08680f504b6) (w 0x8740af84cf0af6 0x64c2ca8211028e 0xcf429e84930a82 0x108c44b414785a2)) (q (w 0x244c02581ad84a2 0x1b4108c037067a 0x1df43bb84ab0022 0x140f081470ec6) (w 0x3420a3c1c308ca 0x14c41fb83ff0072 0x3940e880cd03fe 0x1d7c2c980d70e46))) (q (q (w 0x150439c86f10f1a 0x70e46885430926 0x4ac40d8bdb0e45 0x4ec15284810362) (w 0x119420f87390386 0xd441aa836a8363 0x26c170821d8c26 0x1ca417c872f0326)) (q (w 0x51c0d884650a06 0x2a1212fc0050e66 0x184c250866705de 0xa9423d84830326) (w 0x1ccc22a825f0276 0x140a381b1083e 0x15ec0ff8b1484bf 0x1bac38e815f099e))))) (q (q (q (q (w 0x14f41fe85950f02 0xd441b54263867a 0xbe417089a51306 0x12641b54279857e) (w 0x7fc1a883550202 0x1c4c47384cf0432 0x11543d982790eaa 0x140c2c980d704c6)) (q (w 0x16540a381b108ca 0x244c1fe86130bbe 0x9fe002825f067a 0xa1e20f80d70275) (w 0x206c02080910571 0x28da020c71d0ce6 0x1154149c4a105de 0x120c09582870082))) (q (q (w 0x4ec152847b0902 0x97c1fe861304fe 0x140a381b1083e 0x97e21180d08083) (w 0x14e424182f30941 0x132426381fd0a36 0x185c26783cb0986 0x164c06b871701de)) (q (w 0x11543b986e70ea6 0x16540a381b10eee 0x1cb41fe86310c26 0xa4a077c0050082) (w 0x3bc152847b0906 0x1ddc1fe84550c26 0x107c0d880410e5a 0x164a020c147000a)))) (q (q (q (w 0x82439c40d781ae 0x140c073870e81df 0xfdc0b740e78082 0x27c41c1838700c6) (w 0xd4420980f5036e 0xb844d282630e12 0x260c07381e1057e 0x177c06b811b01de)) (q (w 0xcf448981930c26 0x1402086fd0c06 0x1caa077c96101cf 0x1cbc370873903ea) (w 0x46e0c986310b2a 0x206c0a3c12d0919 0x1c8c05384ab00e6 0x1bc43b7879f0f86))) (q (q (w 0x76a0b7c4930a82 0x25f412881b1806e 0x244c38e894f0346 0x140c08d816f067a) (w 0x10407382d101de 0x51c06841a3800a 0x1cc046825b1036 0x25fc10c81ff01ea)) (q (w 0x57c0df84cf0af6 0x3bc08d816f0346 0x165428180e705a2 0x14f424985410326) (w 0x39e0028041067a 0xdf41c483110705 0x6dc471825313e2 0x175c3a9813915be))))))) (q (q (q (q (q (q (w 0x1b9c3bc87630926 0x12ac12881b10ee6 0x1cb43be877712fa 0x39c42c87630322) (w 0x1bf4301833d1226 0xdda073c0050082 0x27c42678351034e 0x26c38784dd1306)) (q (w 0x1ce439a894d0e52 0x177c2ca872f0dc2 0x5f42ed409b8326 0x55c0db89f10772) (w 0x1c8c20989a50652 0x1e643cf875f092e 0x3be0c985df0de2 0x26940db89f100c5))) (q (q (w 0x1c644a787091306 0x64c2ef871f0e26 0x244c22a87b30c06 0x104c11d4063867a) (w 0x864036834f011a 0x57c0df897f011b 0x3bc131845500c6 0x14f428180d70136)) (q (w 0x180c19e86251226 0xde400280410dfa 0x29dc12a406381ce 0x133c5c68355030a) (w 0x1c3c40781d9081a 0x1cbc3708739129a 0x244c0c986310b2a 0xdc103409b867a)))) (q (q (q (w 0x24418180d100da 0xf2c258830f072e 0x1c8c05a841302be 0x124c2a087990f3e) (w 0x23442a1833d0c4a 0xd544f888f6816b 0xa7c17583dd0642 0x94418282d105de)) (q (w 0x1c64332894f12fa 0x98c37e86030e3e 0x3be002833d1226 0x57c0df808d08d1) (w 0x2d4131845501de 0x18c16889610136 0x10419e86251226 0x1c22031c0e7000a))) (q (q (w 0x1df43bb808f04be 0x18c42c87790e5a 0x244c312860301ce 0x124c19e86fd0a82) (w 0x19fa020c0050082 0x53c39284cf0722 0x1bcc5c78011006e 0x16543b88ba30f22)) (q (w 0x150c24985410326 0x118c278401191a2 0x18c4320835106aa 0x13140c9822d0c26) (w 0x1ce439d873308aa 0x4ea031c72f0dc2 0x9e43b0801102d6 0x1e9c0c985df0c26))))) (q (q (q (q (w 0x18c232841f0f36 0x1c8c5ed81c28023 0x2363c682470b26 0x1c6436f835508c5) (w 0x19041d681bf045a 0x88406682630c26 0x35c26282030326 0x140318011011a)) (q (w 0x2aaa008c4650082 0x24f4347808d82a6 0x150c0dc81c5038e 0x4d446880cd0e2e) (w 0x1dfc26284550406 0x1cb43b9877d0eee 0x10400284650022 0xd3c3d584a28023))) (q (q (w 0x7403b801a811f 0x71c3b0869d007e 0x1e9c04784f505c2 0xc3c5c8403f953e) (w 0xce4258821900da 0xfc392815f037e 0x25f433d810d04a2 0x1e9c3d084130e12)) (q (w 0x244c0c986310f36 0xfba01fc33d0c4a 0x1de233848512d2 0x1bc43cc879f115e) (w 0x64c32086130f1a 0xd943768222811f 0x23c26283c30a1e 0x1654320803f0406)))) (q (q (q (w 0x10400280630326 0xc94001403f8022 0xfac1e182dd13e2 0x165431889130c06) (w 0xcf437e820307b2 0x1ddc3bf84c507fa 0x1cb437387730efa 0x4401f88590ef2)) (q (w 0x534008c0050082 0x63c0ac8618807f 0x4c2020c4930a82 0x73407b802702c6) (w 0x124c2a0818f0c32 0x42031c8d10a86 0xd3c217408f8a46 0x108c1ff80d08137))) (q (q (w 0x14c4007872511fe 0x15040ff822f0b26 0x1cec19e853d0926 0x1c9205ac6f30f22) (w 0x4405a84cf02da 0x23c0c98595007e 0xac424384a0816b 0xcac137838681cf)) (q (w 0x8bc0b28abb0a72 0x1cec0c9863103fe 0x104c4be86f30f22 0xcf4489879b0f42) (w 0x133c0e28aa081df 0x1c2407380ef019a 0x2a7c05a87a10826 0x23c3cd87910de6)))))) (q (q (q (q (q (w 0x165430989130c06 0x140c9833d0dfa 0x3c391403f807e 0x164c3c68465048e) (w 0x9b421d400f8e72 0x27c4265838708ae 0x104c272846108ce 0x181c007879f090a)) (q (w 0x80c27e853f1012 0x1e3437887990e72 0x236408684cc801f 0xd1c128830f112e) (w 0x203c2a6807b0f56 0x244c31284f10372 0xcf422a834f0c62 0x1314399822d0326))) (q (q (w 0x80c046893c811f 0x18c056800b0852 0x6fc0dc88d10a86 0x190428780cd038a) (w 0x3c26282030326 0x71c2878175090a 0x13140c980cd0c82 0x44007808f0406)) (q (w 0x1112007c03f000a 0xc0c27d805902b6 0xbe40c089a48023 0x2e340c282c4807f) (w 0x1814387880f099e 0xd3c1a8803f0e52 0x1ce4370872f06fe 0x177c2ca872b0e66)))) (q (q (q (w 0x170c2a081930c62 0x18e002800f0926 0x18c046c5230e59 0x7fc12d40639746) (w 0x165405386e5099e 0x89c157408f8326 0x28fc03d8383056e 0xffc1bf835106aa)) (q (w 0x23c26f87650dca 0x23e053876f0ed2 0x18c04785230321 0x18e00780051746) (w 0x9141cf827d1255 0xdfc1a785290a12 0x23439d87390e5e 0x1cec39981930bbe))) (q (q (w 0x14a2047c00f000a 0x2443d386bb0796 0x2f2435740b5812e 0xdd435540ef84ba) (w 0xe7c46e89a5069e 0xc742948bc90456 0x23c04b81930bbe 0x46e00780630122)) (q (w 0x25c08d831d01dd 0x3c0318091011e 0x1e6c0b3837e81df 0xf04294411b8f22) (w 0x3bc35e811b0efe 0x18c0478097016a 0x18e048800f000a 0xb3a047c07d04e9))))) (q (q (q (q (w 0x9e408c801d15ea 0x1ccc39c82f91096 0x1ca42c98667011a 0x64c30985df0e76) (w 0xdc181806d0b86 0x1cac249854101a2 0xdfc1a78604816b 0x1ccc39780b5011a)) (q (w 0x22da046c7390e76 0x3342178b8d030a 0x64c318808d101e 0x1b843978063001e) (w 0x23600287330e72 0x2d614f888b02ed 0xdc1dd834f0929 0x3be3af82f90a6a))) (q (q (w 0x46e07785230ef9 0x46a098c0430b25 0xdc29a411b92c2 0x164c021875e826b) (w 0xc0c255806d0382 0x1e9c3b7811b0e46 0x234031878d0de2 0x4e629187768237)) (q (w 0x1c5438f87f90e25 0x51e09a80d08277 0x566031814d8bc2 0x1bac38e80670ed1) (w 0x184c2ef8279057e 0xd5405840678326 0xdfc21680cd06a2 0x1d4447387550dc6)))) (q (q (q (w 0x1c5a033c0670eb2 0x1dcc0e040b18a46 0x4e422a85230f66 0x1504068833d1226) (w 0x148c3a941398926 0x7ea058c0b10272 0x124c2eb88e305f2 0x1b8c14b844a8273)) (q (w 0x4ec09c87510eaa 0x3442eb85ff061e 0x119420e84930a82 0x140ac80b100ce) (w 0x18c046811b001e 0x164c036804280cf 0x18c18180670087 0x1dc409a84aa80cf))) (q (q (w 0x1d82058c067011a 0x12ac37987910382 0x8c0bb411b8ee2 0xa7c02780510066) (w 0x19ec15b80eb0236 0x55c03886bd0d3a 0xdc03680b10e4a 0x19c3b884ab0606)) (q (w 0x8e0468063001e 0x1842019c0ef0ef9 0x1ce4399880f0136 0x13e036800f000a) (w 0x18e400f82a30839 0xf2c268831d0a22 0x55c03886bb0d36 0x7a028c06d0e46)))))))) (q (q (q (q (q (q (w 0x20341518473046e 0x10740c6822503fa 0x14443088939099e 0x13c028831d009a) (w 0x64c2ca800f0046 0x140ac830300da 0x37c0bf401f80c6 0x14443088939083a)) (q (w 0x1c435e869d063a 0x7c39d872502ae 0x140ac830300da 0x7e0118063001e) (w 0x72a011c6911149 0x5e4000404f82ce 0xa642aa885b080a 0x29c10187b90c36))) (q (q (w 0x29c0b680328003 0xce16887390ede 0x146391810f0199 0x101427f80591495) (w 0x15542a9885b0b2a 0x34401b814e80c7 0xcc3af800100c6 0x66c3c6800f08ca)) (q (w 0x80c3b780a700a2 0x33a000c01f0e72 0x5b40c8403386ce 0x2842ef803300a3) (w 0x1b843958193014a 0x92c33540638e5e 0xadc1b480ed081e 0xcc346819100f6)))) (q (q (q (w 0x64c06685df038e 0x28c04f86e50eca 0x1540318203014e 0x1812019c3d105a2) (w 0x237c39580510586 0x157c11a40338066 0x1d9446880cd038a 0xcc10180a70146)) (q (w 0x164a019c19b08ca 0xcc0a64051807a 0xce007801f0002 0x1b8439583a712bd) (w 0xf0c26f89230e5e 0x1c3a02ac1930b2a 0xf0c39786e106e2 0x18e00f81930b2a))) (q (q (w 0x80c49182f50a3d 0xf0c232803900c6 0x34418181930b2a 0x124c2a0800100aa) (w 0x1cb2031c01f0066 0xba4177827b0116 0x1a1c15b81770542 0x964395870f00e2)) (q (w 0x1d2033c06d0096 0x71c36f8059004e 0x13fc49184fb0a3e 0x18c1a680670406) (w 0x15418180d1006e 0x64c24985950a82 0x3c00f85030066 0x251423c40018002))))) (q (q (q (q (w 0xf0c39a872f090a 0x29439c81930b2a 0x2bb433340338e56 0x1154250859305de) (w 0x1ce401988df090a 0x64c30987350e66 0x8a41d4820c8067 0xe414883ed06fa)) (q (w 0x124c2a080d10bae 0x154108872880ab 0xcc18180d100da 0x124c37e85410c06) (w 0x1ce4399872b0e6a 0x400f80050dc2 0x20a42c94001801e 0x1a3402ac07b0067))) (q (q (w 0x1dbc06681b9038e 0x80c1728203014e 0x14a031c01f0002 0x19e1d28335069e) (w 0x1d626f80a7124d 0x9c246838b0e29 0x34408780f900b2 0x1d418184fb0a3e)) (q (w 0x80c27f856700fe 0x165424985410002 0x6031801f0326 0x3c0008091011d) (w 0x1662498541028e 0x18e21584290a1d 0xce416f805d0151 0x1b8428183e50166)))) (q (q (q (w 0x176394806d0e1e 0x9442ca87b70819 0x2044478509099e 0x99c0ca805d0782) (w 0x14a449d8411083a 0x1418e851104ea 0x41bc801f0a06 0x203c3878739001e)) (q (w 0x176181809100b2 0x102c31c83c90d4d 0xda40bf872d0546 0x1c43088687069e) (w 0x144420e805d00da 0x400f800f000a 0x17602c880f0e1e 0x43c048807904e9))) (q (q (w 0x159c10180cd009a 0x16402e8203019a 0x6007801f0002 0x1b402582b7008d) (w 0x2e8c5c780b9006e 0x5fc4868176801f 0xb8410e83dc803f 0x1c00040478326)) (q (w 0x8fc15a836a8003 0x16610287168097 0x1d8a02ec5210001 0x1b9c3b9875300b2) (w 0xacc1dc40598e5a 0xff430940758bb6 0x22c39d407b857e 0x160414e407f8e56)))))) (w 0x15fc120826f04ee 0x13fc2298a28811b 0x23e10183d308c2 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,3689727158896883564578),(2,136354945515551),(3,33),(4,15503843417),(5,123707273224246),(7,389324902861498689486504998939078905036831),(8,284756434395002848873172688922),(15,954876934147481750),(16,126458870415393),(17,120408805597298),(21,1414163272303001611),(24,9298276034512545062967),(25,12349530262),(26,1008909132612509726),(31,3925385819705525377156455075451391926396510235),(32,32040223834343382504955933),(33,1695767),(34,12214255649),(35,2515318404382648894076136465227808),(36,37782510941178462122278938),(37,7464233779847474707332665858228301),(38,120408737988662),(39,12987494178888591466528),(40,1187983),(41,7969407821038171185178),(42,12349530265),(43,1117021915707818015),(44,554663031657915688405856157727),(46,16980066335),(47,3925095868224296973498571404080281983113224215),(48,1116992772810178592),(49,208915598712892),(51,4612122917621169643546),(52,119309226369078),(53,7969714101555081429128),(55,76170960720874311200276522),(58,67793143044010040792688822061474480142),(59,7464236251496202215465123137732640),(61,55531847409723),(63,76170370253860637745037344),(64,123709890978009),(65,8301926628362580910103),(66,579418202529857622785921572895),(68,6456608151267786874902),(69,563003285842821152),(70,534985032062155693550524029840168015487052),(71,792356888744470835226753851424),(73,1012721392360838498943123038222),(74,37782879903088682245521440),(78,11409866894),(86,1277980),(90,954876934147416206),(91,2028481148540296019733353320390682),(93,15975668589028874379286),(94,1892578),(95,1008919578443186230),(96,15503843530),(97,8523382166934332498065),(98,940943845724080294949532033122),(99,12550774955),(100,9150427329908933083256),(101,1695910),(102,4026990624),(104,1288047087694594062),(105,1585320401323098144),(107,12483747955),(108,1135009372893020214),(109,1504313881341321286),(110,846779545558401138),(113,12415631392),(114,247611886318976961277103169558),(115,13578434000146190319693),(116,136901748514988),(121,563013182521401386),(126,37480390031619712922959900),(127,1925307),(128,30226724573093378321186850),(129,13873068562593222656030),(130,1892519),(131,8302021237500062253198),(132,1695895),(133,12081004712),(135,18136064266755552825303066),(136,15705366643),(138,12987070831176561827872),(139,30226724577590380878643229),(142,127007821758663),(143,12765561280206480253002),(144,123313975794438577060413468),(145,76170591758964634859864094),(146,127008761307289),(147,1117019716349010086),(148,16644907145),(151,163831125205002),(152,1695894),(153,562982392705581081),(155,7139717695721933848829895180025881),(157,856725237389638863758578597914),(158,7858763388694756229154),(159,8744810645413869043827),(160,2535548817784198423390265721225241),(161,16913375373),(162,579425459663894030720105799722),(165,1392782),(168,113811198918822),(170,199018853261347),(171,265742616732360733),(176,1526775254897754184),(179,14697775193),(180,71032509456153477731557530),(181,129207314800815),(182,15772426423),(184,102816619585650),(185,995411529951715485),(187,14228750536),(192,30512035821975053840924863109280808301809214152731),(193,124259512238194),(195,450388552321220618),(196,7969808679346279465096),(197,102816485294234),(201,413),(203,1135043461982617789),(204,15571148975),(210,792357794184438939187734347808),(212,1396146124410372118),(213,12282388631),(214,1612398076126617615),(215,15503917263),(217,15033630753),(224,247611886318976961277103169551),(229,1585320401054588960),(232,94904920068321883453857847),(233,16711885004),(234,56523849355593576647745559),(235,1135043460707532914),(237,1053962173465280654),(238,9150404769024338821150),(243,66196436693304502038814734),(244,1414163272303001626),(245,76170591758904708926013470),(246,8486430071511235362848),(263,477405202283118607),(265,986402131404865678),(268,544988887131815968),(269,53332220125216),(271,10551947481160811274251),(276,1558295504352788506),(280,138553498501153),(281,1013393482733314071),(282,1072090532096617398152890499104),(284,8264825944945488822298),(285,7505377983706775189520537713655858),(286,1135036313882026191),(291,37783175091530654948974624),(294,842273747646120104),(295,136904701501644),(299,2150160746651084544872894632681482),(304,309521281802273096545469743136),(305,69519949787682791498407968),(312,124258908258418),(316,7464798281412636621283651444400160),(320,623992510224960954011648221216),(321,623989487689073497204001603614),(322,76170591704893951540723742),(324,579412160151347907671460593696),(326,109417084888092659004588074),(332,18136064199188913963876374),(334,827043686533867342118183862342),(339,1053962164874338334),(340,14228775057),(341,9150638968851158327395),(347,117108257243250),(348,1058466322848104590),(350,8523350638987691802726),(351,202316918300751),(352,309521281802273096545536852000),(355,767553655654936990042514931746),(358,127005606723698),(359,12322906976431257542726),(361,94904366458811549051338762),(362,1193225997186932651774779505996663598293901322),(367,17594266599438),(368,53332220174368),(369,57128644878783260614418486),(371,856730678146176996341057290266),(373,53332220182560),(374,109412029908202684592807978),(383,1135036313881780394),(384,896344759403363218228358414410),(385,17594266632214),(390,129208119345175),(393,1522266157712302098),(396,14295916658),(397,120410819158130),(398,14698569842),(406,123708346933398),(407,960673812940915499691307376719),(410,563003285842886688),(413,29319698112917294823981078),(414,420),(415,73752592536779443454320793),(427,218255339962378),(435,224852409729034),(440,30225174866419711819833354),(443,307039356319764441765379637276),(445,1824012830304206920),(446,409868250168680467),(449,1747451636638908488),(451,1837523629186318408),(452,213857293451274),(454,63140865398124028221031242144504447048),(455,1116992767172804638),(461,986403780672307293),(462,4612176956971091918882),(471,15052993577442286829597),(475,583966414772609378673503750622413647503383),(477,1769615),(478,14020966716625668972576),(483,1842004685469507611),(486,31888723034122),(489,68726658236496),(491,517972787932479526),(494,53332488618016),(495,15503917231),(496,100957333674368742474727496),(499,14942425704640249831496),(500,68727262249052),(503,15053106169082507141192),(507,14351814606019314769930),(508,1842040973782655010),(509,1135035763991093344),(510,3383355),(511,1751932692922097691),(512,68723436568618),(513,517972787932512298),(514,11585118278274758623263),(522,194620672491619),(525,129208120270962),(526,15705358563),(527,15436898419),(528,15705333875),(534,436899196801646618),(535,66527366414392),(536,68727262240860),(537,563003285641101341),(542,1134965936949428254),(547,15503581329),(556,36271464338120168576712728),(558,1116976276981882910),(563,15089999661078417784864),(564,2176968032515577339926),(565,134155586650226),(566,69521277926230652866912298),(568,58830449360938),(570,927841585306673206),(571,130305953980587),(572,486447589735653418),(580,134155586912370),(581,563003285104230429),(582,351299463840653322),(583,63779392602162),(584,136903895752818),(585,428),(587,9150593980134220038176),(594,309521281802277600145097261090),(597,409860003831472142),(602,136355885244595),(603,563003285909757984),(605,136905641074802),(606,18438295717155610491609113),(607,563003285037121565),(608,37782621648672199597858850),(615,1441218405239021600),(618,13724918087124272185396),(619,7626493056676983223133020365422626),(622,8265069188805604884512),(624,14630903923),(625,124259109585010),(629,517973337956999210),(631,70729761325728686972256298),(635,136904701657289),(637,32989308665882),(638,3473467),(639,1441220604195176480),(646,563008783870550058),(648,1017933924792713330),(649,68726725247035),(652,1139532214310420634),(660,120960977158258),(661,896300930824261719805153918986),(662,15772115086),(663,1499303),(664,213311967100962),(665,1384593),(667,15503655095),(668,224856839192610),(669,990912328102273181),(672,3514655),(673,3547451),(677,517946946456313882),(680,10201333784),(684,1117015865104793657),(685,3547423),(687,477436539572674570),(689,3187015),(696,3186987),(701,1396182408629731366),(706,9298276030114096889970),(707,3547447),(709,113256207884318),(711,14698610802),(713,174),(716,128657893703713),(717,424),(718,3547457),(722,134155586986098),(725,981897974974726225),(729,9298086821201158496334),(736,10552181678238582693913),(737,3514703),(740,15772115115),(747,3514715),(750,1630431714076123171),(754,12323397901226233946126),(769,3416427),(771,3481963),(774,123157785034785),(776,120411019985010),(779,113648177664786774172270688),(786,3449203),(795,623989487689438335505612931102),(798,846779546565034098),(799,12550856818),(804,842273197286178931),(806,1058459725644292241),(809,113811668459574),(812,1121523315976560841),(827,119861331779699),(844,1053962723153625202),(849,1950152650922614810),(852,129205167054999),(864,127001244287006),(887,70730646877534465519370282),(891,14497136807),(894,416),(898,170),(900,13208413755560050876454),(981,118760544854169),(985,196819561537571),(990,1117019166458323040),(991,9150621011629736509529),(994,1058459725644046478),(1000,12987070831177367224352),(1006,1695887),(1011,8486484160886587252763),(1014,7343088965789655503642497999257626),(1018,93460636098586),(1028,3481959),(1037,517946396431958042),(1048,15033663521),(1050,15503917209),(1052,1504255607157899278),(1055,15033565217),(1056,3357573164031870754841),(1057,1139531115805499549),(1060,927843784329928762),(1065,3514721),(1066,3481935),(1068,8634112177563386011744),(1069,3416379),(1070,111230473617514603169456158),(1075,1139531116141191322),(1079,916146359274931756155043266610),(1096,1121505171148685462),(1102,1053905541636317214),(1106,12282355854),(1111,1711436585058926652),(1112,13892706334),(1113,1657391190574424144),(1116,1121523865061097589),(1120,102816082665614),(1123,54429315383306),(1126,1135043453391888414),(1127,1139531114798792861),(1128,432),(1130,1117021357562339383),(1131,104576695564619044209549341),(1132,13651153631026661179442),(1134,53332488683552),(1136,1630371791766306890),(1138,15503646887),(1140,9298212975317508284491),(1144,96218408665131),(1146,8265132240304329556001),(1150,136351656124446),(1151,11437499272096421175334),(1154,113648177664776878567620686),(1156,1360014),(1157,151),(1161,3449191),(1164,1720487),(1181,120410617782426),(1182,94904587999884968685109298),(1183,15100510238),(1186,450391852064268298),(1190,8634112156672665083962),(1191,8634112154473641828406),(1198,1135033557250302054),(1199,222108060123170),(1200,1695927),(1204,1657384043413250121),(1205,13872514559911175979064),(1211,13651113095330943262770),(1213,13892722831),(1214,1612355193965133894),(1217,12987052816778052313120),(1218,13651396827605965365330),(1223,4427691511732232421410),(1234,1585320401323024416),(1247,1769682),(1254,15503999151),(1264,1135026962529263709),(1268,15503917206),(1298,921139219441970303187357958226),(1299,1121530463204868153),(1304,76473708738656327737770163),(1306,102816753819818),(1316,1053962723422486682),(1318,114363101986891),(1322,12282380463),(1333,128651249950750),(1342,53330340937759),(1347,1013423729169260689),(1350,11437499272096421175318),(1351,129208119345182),(1362,1117021365884239977),(1366,100615447625752),(1374,61057653792573688533327926),(1381,120410617364555),(1391,8265123242997524987979),(1396,1008905284121591904),(1398,109415461452999943349174379),(1403,1441184869798633497),(1408,11745435790),(1414,127008761307311),(1439,108211921663782136115421222),(1444,1012729857055509386751004598306),(1471,1053955570891857998),(1475,9298212975316300472413),(1479,86447494243346117275418638),(1486,1135035762783133774),(1487,114857251076358489888112700),(1489,9298140900131283918875),(1500,9298212923639857995875),(1508,1139531116342124698),(1509,34458075586179676921987095),(1512,203417369329699),(1513,120410617757789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x46445280131121 0x26e000859300fa 0x286424852100fd 0x702054c0670ec1) (w 0x12439287910de6 0x148405480a70956 0x1792024c0a1014e 0xd3c2e1806d0382)) (q (w 0x1c54175849301ca 0x1b943b285ab0ea2 0x26c00080a10092 0xb82024c09b00b2) (w 0x111c2c9405982ce 0x35c01185928137 0x91c3d040238092 0xf1c06840a98f0a))) (q (q (w 0x2c624985410382 0x704058832900e9 0x177c03d82e1134a 0x66203ac1570326) (w 0x1a8a059c17708be 0x1a9423f85e9012e 0xe7c0b982cb134a 0x23c414c40b98e26)) (q (w 0x27a40368015007a 0xa8c05c83990122 0x80c4df83170166 0x1c3c03486650e4a) (w 0x1242c989cd0842 0x56000802300ba 0x11a201ec09b0ccd 0xd140368443144e)))) (q (q (q (w 0xa8c5e940b3868e 0x2cc1a781d301a6 0x12b425884c3061e 0x18940c985df02be) (w 0xf42108411067a 0x540008049017a 0xf63798074802b 0x3ec376850d0de5)) (q (w 0x2440b4407581ee 0xd740ad826b09f6 0x173c09b871f0392 0x23c352839f0b12) (w 0x12dc08a83ad011a 0x36423a8203097e 0x1b7c0348725017e 0x139c38987190e1e))) (q (q (w 0x184c2ef859506f2 0x1a624985c30326 0x120c038896908b1 0xe4c048847b0606) (w 0x64c30989bf02d2 0x50422c408d869e 0x23439a40b38652 0x2cc135845707a6)) (q (w 0x2694353839f0652 0x137442484bf022a 0x1cbc37087330e76 0x1a40c985df09ce) (w 0x23c123408d883e 0xd3c01e81930b2a 0x23417c807b05c2 0x12da01ec06906f2))))) (q (q (q (q (w 0x1b8c3b0824700ee 0xf43ac87550e52 0xf60c9861300d2 0x124000805d002a) (w 0x24419d40158046 0x74c343893b00e2 0x21242c7834f06de 0x702034c04d063a)) (q (w 0x184c0f38075057e 0x106c290831d0326 0x1d84130875a80e3 0x1a403887550dc6) (w 0x13428885210836 0x54011804909ce 0xc5c08e40698002 0xaf2038c3470696))) (q (q (w 0x1de21a81af06c2 0x12c4457830f0735 0x23840f281e30516 0x24438e894f01e6) (w 0x16c0c2818680f7 0x18940f484b1095a 0x16e4688543067a 0x22bc18983b102c1)) (q (w 0x21bc25881e3064e 0x19040af841301e6 0x1d9404f833d0c4a 0x184c2428969014e) (w 0x19c3cd408d8326 0x10ac02d408f8ed2 0x206c209812d095a 0xc0c19e862502be)))) (q (q (q (w 0xfbc4d2803a80b7 0xee1ab83670a92 0xec014802708dd 0x121403389690eca) (w 0x180c0c986130bbe 0x124c2a080d10dfa 0xbec02583dc8077 0x1cc07b820e8097)) (q (w 0xd5410d409f9036 0x64c309804a814f 0x34401688388097 0x42400f402d8072) (w 0xdec19188dc803f 0x12b420a85ed07ce 0x1b644c188cd11b2 0x45419e86250d9e))) (q (q (w 0xe624988530db6 0x1d643af85b312ed 0xcbc2b183e08173 0x124c2e186cb054e) (w 0x13c36540cf8d9e 0xf740238853074a 0x1b0436986cf0926 0x20d436940d388ca)) (q (w 0xd3c36786d9008e 0x11942c586c905c2 0x2b2c23840478a06 0xcf431284b1061e) (w 0xe137800281b3 0x57c546806d0475 0x244c4688587113a 0x164a06fc33d0c4a)))))) (q (q (q (q (q (w 0x5242c940eb8226 0x3de326859281df 0x164a07dca550b25 0x2af42c94113950e) (w 0x46e57685928233 0x164a08ecb010b25 0xf7c2c9412d9182 0x4de0cc8592826b)) (q (w 0x164a09cc1510b25 0x3242c941418d52 0x51e0b585928193 0x164a0a4cb0d0b25) (w 0x2ec2c94035806a 0x22604485928177 0x257a061c0c30b25 0x133c025837b030a))) (q (q (w 0x1c1a8835509e2 0xff421785950c62 0x115436786bf0d8a 0x1b4c0cd88fd0a06) (w 0x119400086cd0db2 0x80c00380cc8097 0x23f402586c50db6 0x135a025c0010336)) (q (w 0x64c066863103fe 0x80c066414d837e 0x7e15b801e829f 0x12c291814f0db5) (w 0x66c00088fd0d8a 0x27c068404b800e 0x546290804a829f 0x56621584250959)))) (q (q (q (w 0x25ec03f813d0169 0x82c333814701ee 0x1cec39786e114fa 0x1cac17d8256827b) (w 0x24401282b900fe 0x68416f8303006e 0x56e16886e108ca 0x10fc24784531171)) (q (w 0xd2c1a38251061e 0x23442c381a900da 0x11620b0c33d1226 0x3dc05a83350642) (w 0x199c39582fd05f6 0xdc04882b900fe 0x5840cf82df0606 0x6f4343836f02b6))) (q (q (w 0x1b1400a813d0372 0x1cec396872f09ce 0x2d6399804b02a2 0x7fc29883ff029d) (w 0x23442ad8a7d08d2 0x57c19e862502b2 0x1b6c379877f03a2 0x150c3128159048e)) (q (w 0x54423288d1067a 0x23d205ac0b502be 0x120c0a18513073e 0x4ac048847d05fe) (w 0x8c410184010a96 0x107c0a8860d02be 0x27c18140b5816a 0x91c36d8b8f1746))))) (q (q (q (q (w 0xcf42ad862502b2 0x2d204fc15f11a2 0x47a05ac04b0a4a 0xba41c6839d0516) (w 0xbbc17e82fb077a 0x25ec0458335074a 0x139c0a386670e56 0x175c39786e1016a)) (q (w 0x19040a8873b0926 0x47e02581930b2a 0x47c394804f0141 0x12c396849310a6) (w 0x1f1400f40a1816a 0x2104036867b0d3a 0x2e8c3b880370606 0x2d40a886db171e))) (q (q (w 0x123200fc8d10ab6 0x80c16f810f004a 0x960c9859509fe 0x57401282830d99) (w 0x6ec49e80f9033e 0x7c10184ff00c6 0x54423282d1028e 0x64c32085950142)) (q (w 0x1d8200fc8d10a86 0x64c2ef877f009e 0x18c072848c804b 0x43c05182df0c82) (w 0x80c0c9859509fe 0x24f40ae819f01f2 0x13fc46885430376 0x64c32080630b2a)))) (q (q (q (w 0x13c364411f8406 0x1194012811f0d9a 0x1b32012c1930bbe 0x94027c0490246) (w 0x28405a8151003e 0x7c292804a803f 0x12f457b401f800e 0x165436d869d037a)) (q (w 0x77436640258326 0x66c0d7834f0097 0x1b12050c01f00ae 0x11c22e40b580ae) (w 0x1b34364804b0072 0x15c21a84650336 0x28405a815f003e 0x91c49f4039803e))) (q (q (w 0x15c23286c50d9e 0xb1a01cc039003e 0x33447f81ff01ea 0x18940ac88d10b0e) (w 0x744023c15f067a 0xcf42a1862502b2 0xe2050c15f11a2 0x15c5474039800e)) (q (w 0x148401cc039003e 0x2d605e801e80af 0x2f639680150d89 0xc3c28084430689) (w 0x12b425881b90986 0x161c208815f151a 0x2f419e862511a2 0x1b41278007016a))))))) (q (q (q (q (q (q (w 0x7c01c81d300e2 0x2d630680bc80e3 0x7c03882a30181 0x15c232809e80e3) (w 0x199c07b824e80af 0x15a04fc039003e 0xa7202bc09f00e2 0x1c62dd838704de)) (q (w 0x10d405e84650141 0x1494003801f00ae 0x106c0a440578072 0x1cb204fc01f00ae) (w 0x7043a940a180d2 0x1a416f86e70ee6 0x1b0404f80a1061a 0x149400f805708ca))) (q (q (w 0x37a00fc0070072 0x23f4025834f08aa 0x436c86d30d8a 0x4c201cc01f0336) (w 0x6ec4a240578212 0x2862908038813f 0x12c414783250241 0x216418085130162)) (q (w 0x1b9c1fd877f0ea6 0x180c0cd803d02ae 0x57c0ac83790dfa 0xf600f833d0c4a) (w 0xb8408a84570165 0x1b2436d885d096e 0xf436986cd0d7e 0x139c0c986130bbe)))) (q (q (q (w 0x57c0ac80a10072 0x7c05a833d0c4a 0x15c05a80a10152 0xbbc526403d803e) (w 0x199c03f88e112f6 0x1cd439685210e76 0x7c37e8603129a 0x2e8a01cc03d0072)) (q (w 0x7c03a805b011a 0x16c3f3808e80b7 0x1dfc202876280b7 0x23442a180a900b6) (w 0xe40af803d003e 0x7ac366405b8142 0xf401c80a100b6 0xe4050804e8073))) (q (q (w 0x1e5201cc007007a 0x1de43cf875b04f2 0xf60c986130bbe 0x1b12027c2630f31) (w 0x82c4a2405b80ba 0x17404f80cc80bb 0x1cec07988e1005e 0x1ccc4a6873500b6)) (q (w 0x7c37e86030e5e 0x1fe2918038805f 0x13e0cd8525009d 0x12b429280011199) (w 0x57c19e86250826 0x1fc0548039009e 0xbe003802f003e 0xe601780050d89))))) (q (q (q (q (w 0x49403b85c10d0d 0xbc21086c5017a 0x1cb400f88d10ab6 0xe62908038809f) (w 0x11c0cd800511f9 0x25ec32d4005886a 0x1fe27b812500ee 0xbc01c85210009)) (q (w 0x19640274039800e 0x400f8421016a 0x2027c02f0d8a 0x1b14027808d8a4a) (w 0x27e13b83ee809f 0x80c072802b06e1 0x1a4373877f0ea6 0x5644688543005e))) (q (q (w 0x28619e862502be 0x1b2442e898f0395 0x10d405086cd0d7e 0x64c30985df005e) (w 0x1fc0dd81bf003e 0x6f401c801f0842 0x13c0028435008e 0x13c0028525005e)) (q (w 0x2343624005805e 0x1c002402f8c1a 0xe600086c4800b 0x10c446e832b09a9) (w 0xbac13b83d2808f 0x18b402384c105fa 0x139c160820b07f2 0x1cbc370872d0072)))) (q (q (q (w 0x1cd400280390a4a 0xbc02d873b003e 0x1b3c22a814c805f 0xbc36986d90d7e) (w 0x1c00080050a06 0x40402c80ce8073 0xd440ff86c90b16 0x1afc36780a70012)) (q (w 0x1b54025838f0db2 0x4017801f0d9a 0x140cd8039086a 0xdbc0d74009800e) (w 0x2629080088073 0x165401884ff0db5 0x2429340318326 0xdcc18d833e808f))) (q (q (w 0x13e06184bb078a 0x14c12482a913c1 0xdbc5d18771001e 0x14023819b0a22) (w 0x94468855b083a 0x3e00f8009005e 0x66c00785110091 0x3e00f841d000a)) (q (w 0x1d4130855f05a5 0x80c03188d10a86 0x165427f81bb0c82 0x43c05180538326) (w 0x14007820309fe 0x165402384e7005e 0x3e00f80090326 0x3e00780090db5)))))) (q (q (q (q (q (w 0x17bc3ca819d167d 0x14e4130802b0936 0x150c03a8053094a 0x18c19e891311a2) (w 0x13fc0dd86410406 0x1400781930b2a 0x139c00f8009005e 0xe4012400f808e)) (q (w 0x3c023802f00d2 0x9600486db0012 0xbac027807116fd 0x2e1c35b86970cea) (w 0xeb41d283b1093a 0x129429c8261076a 0x170c2738075096e 0x64c32080630926))) (q (q (w 0x4cc06681bb0406 0x11c00f8009000a 0xbc0128203001e 0x2401780050502) (w 0x1c02384e7003e 0xc2004c523000b 0x7c004802f0002 0x2429280048013)) (q (w 0x1afc3678260800b 0x12004c6db0daa 0x25843614005800e 0x12da007c001000a) (w 0x1c5c3928715074a 0x242200fc0050e1e 0x148411e40259162 0xac290801e8057)))) (q (q (q (w 0xae4b0841f001e 0x42017c521001d 0x1c9400f820300f6 0x1c6436f86c3005e) (w 0x1c3c1fe86410e3e 0x180c19e8625000a 0xae4b0802b0dfa 0xbc015804d003d)) (q (w 0x1da00fc961000a 0x7c329824f0486 0x1c92007c005001e 0x4ac11a401f8512) (w 0x1c4b0800e8057 0x3340bc8040801f 0x119404b820109f6 0x2c35287190e1e))) (q (q (w 0x143618005001e 0xc6007816d005f 0xc201cc1130cbd 0xbbc08d4031800e) (w 0x29ac1e986030cbe 0x1b4c36d86fd08aa 0xc400086d90daa 0x3c292800f0a46)) (q (w 0x1b7c008870e8063 0x7a008c0050e32 0x25c27380110a46 0x1a9410086c30002) (w 0xbc387800f0016 0x40124011800a 0xc4008801f91ca 0x7a008c00f0a4a))))) (q (q (q (q (w 0x44022800f0a4a 0x1b0a007c031000a 0x46002800101ae 0xbe4069401f8a42) (w 0x436c86c90d9a 0x96290801f001e 0x1436180150e2d 0x2d240384015801e)) (q (w 0x215442d83290762 0x1bf417583dd0116 0x1b6c10182f909fa 0x1afc36786c90d9a) (w 0x119400780bd0046 0x122017c015004a 0x3c00286c3009a 0x3c02c86c88063))) (q (q (w 0x3c01186cd0246 0x96012802f0062 0xb8421e8467013d 0x1b6c17c86cf0d7e) (w 0x7c36d8203012a 0x1b3436486d5017a 0x5400780250046 0xc40078022802b)) (q (w 0xb3c365401f802a 0x2ab43d5861104a2 0x170c1a7835908ba 0x1b6417c849305c2) (w 0x9436a80150062 0x7c366800f0d92 0x139c2908008801f 0x9400f86c5001e)))) (q (q (q (w 0x14940084009802a 0xac0a5400f8012 0x14429186db0406 0x234436786c5000a) (w 0x3c00480010cbe 0x429280088003 0x10cc3b04001800e 0x2002c7530d56)) (q (w 0x3fc000400983be 0x463ee814a801f 0x146a00ac0010b92 0x2f2443384b5027e) (w 0x2ac10b88cf0796 0x24c1d7401f8002 0x2692011c9a505ae 0x1d642678983022e))) (q (q (w 0x2f2423b8a30804b 0x85c42188cf0796 0xe62015c0010156 0x36414581530a32) (w 0x1e62017c00108e2 0x10944a78413004a 0x29241878bd1005e 0x18940c985df0b2a)) (q (w 0x754181402f867a 0xc600087130d92 0xb841a783bb1211 0x2024384810d0062) (w 0x7541eb40318b36 0x1c8c068830305ae 0x23442ad875f0db2 0x104c23880310002)))))))) (q (q (q (q (q (q (q (w 0x1bac3c080248063 0x7cc018871d0f32 0x177c2ca802f0122 0xac056812b0326) (w 0x131c00140258002 0x10bc073843b0992 0x15643de88590c2e 0x1df43bb87730dce)) (q (w 0x184c02b803d004a 0x181c40481930c62 0xe00785030b36 0xc418801f0055) (w 0x1e9a001c705001e 0x25aa00fc79901e6 0x1e7c3d08aa511aa 0x960c986310e3e))) (q (q (w 0x1c9436d86f30045 0xa34238897d0852 0x177c20984eb01e6 0x2024468855b0326) (w 0x8e053859b0c0e 0x8c3cd84bf0eb1 0x1ddc1fd84ea8047 0xe00185268057)) (q (w 0x3cc3ac84bf0d69 0x28941fb8628805f 0xe54048830f0606 0xca4238828b0732) (w 0x26940168413073e 0x1bcc3b0879b05c2 0x156c0c985df0e4a 0x18942cd885511a2)))) (q (q (q (w 0xbe0178031867a 0xa020c6490001 0x3cc36d40458a42 0x1e6a024c6d3008f) (w 0xac3bc404f8826 0x14e2e480008057 0x202dc0ab0001 0x7e4000406383e6)) (q (w 0x1c60fb800080d3 0x4ba03ac2170001 0x5c400040778012 0x1fe063800080f7) (w 0x2046c1ef0001 0x7c40004093842a 0x25e1718000812b 0x204fc0090799))) (q (q (w 0x93400040a1946a 0x2a608c80008147 0x3f2055c0091289 0x4b400040ad8012) (w 0x2d606e80008163 0x205ec53b0001 0x14b400040c18c7a 0x31e31f80008187)) (q (w 0x2067c1410001 0x32400040c5818a 0x34e0c580008193 0x201ac0350001) (w 0x210c00040d781d2 0x37e004852a81bb 0x172000c1d50001 0x94c06d40098012))))) (q (q (q (q (w 0x45435b80b3017a 0xe7c29087a10916 0x1e1417089a505f2 0x1de4376875b0f2a) (w 0x21540c985df0e3e 0xc273800f0b36 0xe7c05e405d80ae 0x1bbc23789a50516)) (q (w 0x177c0178031090a 0x1242cd86070326 0x3c02e80450056 0x15c095800309ce) (w 0xa2c06e82308057 0x20c4010840301e6 0x3c095802b0b32 0x9e013809e8057))) (q (q (w 0x104017c0910fe9 0xc414286cc8063 0x148402b804100b6 0x312015c0030056) (w 0x84118805b0826 0x148401585991062 0x166c32086070006 0x1a62001c00f0326)) (q (w 0x75a010c18300c6 0x16430b402b863a 0x130c0c98631120a 0x3c20e85a50a42) (w 0x12018c0570006 0x12441a7823905c2 0x1a64048805b0b1e 0x3c20e804d0056)))) (q (q (q (w 0x1c01880570006 0x104c3df81ec8007 0x54c05184b1039e 0x3ec03e830f036a) (w 0x1894297807f1492 0x18c07d4005867a 0xf44c2879e8057 0x292400280fb061e)) (q (w 0x84015833d0c4a 0x18c06c4005883a 0x4ac42c80fb02a6 0x258400280210ef2) (w 0x16001800f083a 0x7f403e80e30369 0x34432f402b80d2 0x156c01b80510063))) (q (q (w 0x244022c09d11a2 0xc002852f0056 0x1403f80d6800b 0x3ec00140058006) (w 0x3340dc80328057 0xce0d5806903fa 0x116048852f0089 0xc01580050066)) (q (w 0x15640664003800e 0xae1558798800b 0xac2628bb90f35 0x32c00c81da8057) (w 0x2462024c7dd0067 0x242400c86f70cee 0x1c7200cc00309c2 0x1c92026c7090af6)))))) (q (q (q (q (q (w 0x1e6a028c71d01e6 0xaec242837705da 0x2694053846d06a2 0x177c0ac80b905c2) (w 0x18942cd86070326 0x2b202cc01f067a 0x1640bd80f9090a 0x23442ce8023034a)) (q (w 0x940a28429003e 0x6940fe80688047 0x25c04c80b680b3 0x1b7c38c87150d4a) (w 0x7f403a84cf071e 0x12202ec8d10b3a 0x14cc05a407d80a6 0x1fe418883f00ea))) (q (q (w 0x42a03ec00300f9 0x1a409c809301d6 0x2ea03ec07d01a6 0x19ac337866900be) (w 0x14cc32f86610cca 0x3ac0c985df11a2 0xc053805d016a 0xc0a02fc07d0032)) (q (w 0xb401f89a505aa 0x1c8c24b875f0ede 0x17c3c686f10db2 0xf42ad85df0b86) (w 0xc46881930926 0x1c029807d0a06 0xdf40c288c6807f 0x23442ad8005043e)))) (q (q (q (w 0x18c430b807f00bf 0x1d8c56f84710326 0xfc36687530ef2 0x64001812b00a6) (w 0x174064403f80fa 0x1a400180751062 0x1d44188005007e 0x149c01f806903fa)) (q (w 0xfe15f8754800b 0x11d438a808b0e49 0x117403c813080eb 0x10c181404b8096) (w 0x14048804b0087 0xbb4389404b800e 0x146a03cc71d0e2a 0x13c41ee84c3073e))) (q (q (w 0x64c318849b093a 0x1dba03ec1bf0906 0x1f43cc875f05da 0x140c01e814500f2) (w 0x4ac02980950046 0xc2cd8607000a 0xe0a011c7050096 0xd441fb848d051e)) (q (w 0x55423782190052 0x181c03e81bf00e6 0x1cc01380a70b36 0xd442168bca804f) (w 0x9c05f87150276 0x23442ad830301a2 0x184c01f84930bae 0x22ca013c0a70326))))) (q (q (q (q (w 0x1b0c369858b00fa 0x140c01e805d004e 0xb52013c1930c26 0x1dbc18189a5005a) (w 0x1b6439184970ebe 0x170c01f80270de2 0xf42ad85df0c26 0x140c46881930926)) (q (w 0x24400780230096 0xb9a011c003000a 0xec3b88761076e 0x124c2eb84550f66) (w 0xc0c039859b1012 0x1bc401d87a6804f 0x9e1818073004e 0x9c3cf80850ed5))) (q (q (w 0x8c0918075011e 0x140488003001e 0x76a011c0070096 0x34401b80c3035a) (w 0x23442cd855b1012 0x1df436680910006 0x1601180050eee 0x14c06780a1010d)) (q (w 0x5c1a78188804f 0x19401381db085e 0x2c400e853315d2 0x20c441f855912f6) (w 0x1406a877d0366 0x1600180230eee 0x87c30b805f01bd 0xdf42ad86310c0e)))) (q (q (q (w 0x2b7c46881930b36 0x3c3a987630ef2 0x8c3668005000e 0x17740c040058006) (w 0x156c17c82e1134a 0x170c0c985df11a2 0xfc2cd86070926 0x1200bc1930c26)) (q (w 0xdf406f40238a42 0x1d844748413005a 0x3c3b8879b0f42 0x124c2e188d10ab6) (w 0x1da013c59b0c0e 0xeb44b483830ae2 0x269401680f3090a 0x1d943b4876b022a))) (q (q (w 0x177c468855b0ea2 0x124c2e181930c26 0xb65ce86ee8053 0x614055403b85f2) (w 0x5c5ce8b9f07d2 0x1904309800f007e 0x19c05283a50326 0x9c014808b0076)) (q (w 0x2ca00bc123001e 0x269408a848512d2 0x1da43b5877105c2 0x177c27387510dca) (w 0x9e0c98613007e 0x26941be8389065d 0x1d8447482e1043e 0x23442ad86f30f42))))))) (q (q (q (q (q (q (w 0x64c309803f0bbe 0xbec5ce838c8053 0x22c1d2827305f2 0xfc01380290fa2) (w 0x190430985df09ce 0x18dc00780750326 0xc0118057002e 0x38401a4017800a)) (q (w 0x241604017802e 0x2164290877f00de 0x2b7c10f837d01be 0x156c30380570ea6) (w 0x3c3bc88d10b36 0x1dcc366800509ce 0xc00b87630dce 0x640634003800e))) (q (q (w 0x100c4ae40038006 0x166c303802508de 0x84c095828b0a46 0xc00a87dd0082) (w 0x36446c804e800b 0x6940fe807102a6 0x16540958025003e 0xc3c00185230326)) (q (w 0x14c524833d0c4a 0x26fa002c0050082 0xc18e85290102 0x560cb846a8013) (w 0xa002c0050011 0x11c36a40178a46 0x3cc3b540198da6 0x122011c7690ee2)))) (q (q (q (w 0x2572013c005001e 0x8c012814505da 0x181c00b812b005a 0x1400780270b36) (w 0x1b2417686ca804f 0x92014c6d30daa 0x64c2ca801700b2 0x9e01380c9001e)) (q (w 0x12201ac0a909dd 0x1c9201dc053000a 0x5201ac715006a 0x4c0414015811a) (w 0xc485811d0112 0x2d40388153006a 0x4ac0eb8319002a 0x107400b803b055a))) (q (q (w 0x4e002802700a6 0x1b243658a6b08f1 0xec00986d50db6 0x14c0958005002e) (w 0x1c9446b87128027 0x1c54005871f0d4a 0x16540088003099e 0x7f424985d70326)) (q (w 0x3c291838f00d2 0x7f406480050006 0x1c7a002c01300d2 0x41c1a4401180a2) (w 0x1b4119836904ca 0x148c00880190606 0x1404880030fba 0xc2009c0530256))))) (q (q (q (q (w 0xca013c03712f6 0x150404880d1006e 0x5c00c80530926 0x14c09580050026) (w 0x19d407986728027 0x3c403540318cf6 0x8cc1b48031003a 0x4400c830300da)) (q (w 0x244001805b0a46 0x4602980050256 0x13200cc0790e3d 0x9400f87ed0002) (w 0x161c2918023005a 0x124c2eb880911a2 0xa404883030032 0x4c008859b0c0e))) (q (q (w 0xc095805300c6 0x52a000c705000a 0x2442498541004e 0x2440214011800a) (w 0x11bc14580388027 0x4c36a86db14d6 0xc2cd86070a46 0x4400780050256)) (q (w 0x4e26181028023 0x3c20e80010041 0x161200cc7050022 0x3b400685230312) (w 0x1b41198369065a 0xa9c114400d8606 0x2c00686c90d96 0x175c13880af061e)))) (q (q (q (w 0x107403180910926 0x4400780190002 0x12005c003000a 0x1222005c00b005e) (w 0xa9c114830f0026 0x400586c90d96 0x18c424985d7083a 0x1404880190326)) (q (w 0x14940038011001e 0x149400140018006 0x40b68002800b 0x364b080008017) (w 0x54c258802b091d 0x148c52480fb061e 0x2419e86250006 0x1542a840098002))) (q (q (w 0x7f406681b9038e 0x34004400f80d2 0x138448440098016 0x2600480010a5e) (w 0x1ec06084e30029 0x2c20e80010012 0x1c0074009802e 0xc1f980090192)) (q (w 0x2001c0050002 0x114001806301f6 0x600380010006 0x1c40fe809b00c1) (w 0x442001c0070002 0xb32002c00100a6 0xc00080051216 0x26c32f40038e0a)))))) (q (q (w 0x34401b801a800b 0x124c181854100da 0x4dc1348129000a 0x40018091020a) (w 0x49c29b4003800e 0x14c077400591ca 0xc00288e50842 0xe00180c70002)) (w 0xc09b84f90269 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h67 h79 h95 h107 h111 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456094 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u32 Z1503 32),(R Z2460 u64 64),Z3801⟩,⟨Z572,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨(R u82 Z907 82),Z2041,(R Z3121 u123 123),(R Z4026 u23 23)⟩,⟨(R u18 Z1302 18),Z2285,Z3572,Z4141⟩⟩,⟨⟨(R u67 Z176 67),(R u63 (R u32 Z1563 32) 63),(R (R Z2539 u81 81) u97 97),Z3833⟩,⟨Z631,Z1881,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3941⟩,⟨(R u82 Z998 82),Z2117,(R u128 (R u127 Z3291 127) 128),Z4047⟩,⟨Z1349,Z2330,Z3632,Z4161⟩⟩,⟨⟨Z336,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z720,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z1120 82),(R u107 Z2198 107),Z3337,Z4085⟩,⟨Z1404,Z2359,Z3684,Z1404⟩⟩,⟨⟨(R u1 Z426 1),(R u107 (R u67 Z1781 67) 107),Z2682,(R Z3898 u8 8)⟩,⟨(R u32 Z787 32),Z1985,Z2997,Z3985⟩,⟨Z1251,(R u107 Z2252 107),Z3491,Z4113⟩,⟨Z1453,Z2379,Z3759,Z1453⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u32 Z1512 32),(R u128 Z2477 128),Z3808⟩,⟨Z613,Z1850,(R u56 Z2767 56),Z3926⟩,⟨(R u82 Z914 82),Z2052,Z3196,(R Z4031 u23 23)⟩,⟨(R u82 Z1316 82),(R Z2300 u61 61),Z3582,Z4147⟩⟩,⟨⟨(R u1 Z207 1),(R u32 (R u24 Z1608 24) 32),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z643,(R (R Z1901 u69 69) u97 97),Z2932,Z3947⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),Z3317,Z4053⟩,⟨(R Z1367 u59 59),Z2335,Z3641,(R Z1367 u59 59)⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3877⟩,⟨Z725,(R u98 Z1944 98),Z2969,(R Z3969 u79 79)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R u107 Z2220 107) u123 123),Z3385,Z4093⟩,⟨(R Z1418 u20 20),Z2364,Z3704,(R Z1418 u20 20)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u107 (R u67 Z1792 67) 107),Z2719,(R Z3906 u8 8)⟩,⟨(R u32 Z796 32),(R (R Z2008 u111 111) u119 119),Z3085,Z4002⟩,⟨Z1260,(R u107 Z2256 107),Z3498,Z4127⟩,⟨(R Z1470 u61 61),(R u63 Z2390 63),Z3764,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1532,Z2488,Z3823⟩,⟨Z618,Z1866,(R Z2800 u120 120),Z3932⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z2070,(R (R Z3200 u61 61) u64 64),Z4036⟩,⟨(R u82 Z1325 82),Z2311,Z3602,Z4151⟩⟩,⟨⟨Z287,(R u32 (R u24 Z1620 24) 32),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨(R (R Z1046 u22 22) u23 23),(R u98 Z2145 98),Z3323,Z4058⟩,⟨(R (R Z1390 u95 95) u123 123),Z2343,Z3651,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z404 u88 88),Z1746,(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z748,Z1958,Z2978,(R Z3974 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2235,Z3456,Z4104⟩,⟨Z1429,Z2369,Z3733,Z1429⟩⟩,⟨⟨Z518,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),(R Z3911 u8 8)⟩,⟨Z821,Z2013,(R (R Z3093 u59 59) u64 64),Z4013⟩,⟨Z1274,Z2262,Z3517,Z4132⟩,⟨Z1481,(R u63 Z2402 63),Z3784,Z1481⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1545,Z2513,Z3829⟩,⟨Z622,Z1874,(R u56 Z2871 56),Z3937⟩,⟨(R u67 Z960 67),(R u107 Z2093 107),(R u128 Z3219 128),Z4042⟩,⟨Z1337,(R (R Z2326 u111 111) u125 125),Z3616,Z4156⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1666 1) 34),Z2598,Z3863⟩,⟨Z704,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z3958⟩,⟨Z1064,(R u98 Z2154 98),Z3328,Z4063⟩,⟨Z1394,Z2354,Z3668,Z1394⟩⟩,⟨⟨(R u1 Z420 1),(R u107 Z1777 107),Z2655,Z3886⟩,⟨(R u32 Z780 32),(R Z1979 u55 55),Z2991,(R Z3979 u79 79)⟩,⟨Z1241,Z2242,Z3465,Z4108⟩,⟨(R Z1441 u96 96),Z2375,Z3745,(R Z1441 u96 96)⟩⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R u98 Z1826 98),Z2745,(R Z3916 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u56 Z2019 56),(R u128 Z3114 128),(R Z4020 u23 23)⟩,⟨(R u18 Z1290 18),Z2276,Z3525,Z4136⟩,⟨(R (R Z1497 u95 95) u125 125),Z2450,Z3791,(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1504 32),Z2472,Z3803⟩,⟨Z606,(R u98 Z1837 98),Z2753,(R Z3922 u23 23)⟩,⟨(R u82 Z909 82),Z2042,Z3177,(R Z4027 u23 23)⟩,⟨(R u18 Z1303 18),Z2294,Z3574,Z4142⟩⟩,⟨⟨Z185,(R u63 Z1566 63),Z2541,Z3835⟩,⟨Z632,Z1886,Z2912,(R Z3943 u23 23)⟩,⟨(R u82 Z999 82),(R u34 Z2119 34),(R u128 (R u127 Z3293 127) 128),Z4048⟩,⟨(R Z1363 u59 59),Z2331,Z3633,Z4165⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z1735 98),Z2623,Z3874⟩,⟨Z721,(R u98 Z1938 98),Z2965,(R Z3964 u79 79)⟩,⟨(R u82 Z1121 82),(R u107 Z2200 107),Z3339,Z4087⟩,⟨(R u32 Z1406 32),Z2361,Z3686,(R u32 Z1406 32)⟩⟩,⟨⟨Z469,(R u107 Z1789 107),(R Z2699 u120 120),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u32 Z789 32),Z1988,Z3015,Z3993⟩,⟨Z1254,(R u107 Z2253 107),Z3493,Z4124⟩,⟨Z1455,Z2380,Z3760,Z1455⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u32 Z1513 32),(R u128 Z2478 128),Z3809⟩,⟨Z614,Z1852,(R Z2778 u22 22),Z3928⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2055,Z3197,(R Z4032 u23 23)⟩,⟨(R u82 Z1319 82),(R Z2302 u61 61),Z3589,Z4148⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1612 32),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z654,(R (R Z1903 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3949⟩,⟨Z1023,(R u34 Z2131 34),Z3318,Z4055⟩,⟨Z1370,Z2339,Z3642,Z1370⟩⟩,⟨⟨Z401,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨Z729,(R u98 Z1948 98),Z2971,(R Z3971 u79 79)⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3424,Z4097⟩,⟨Z1423,Z2365,Z3706,Z1423⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1799,(R (R Z2721 u55 55) u61 61),(R Z3908 u8 8)⟩,⟨Z814,(R (R Z2009 u111 111) u119 119),Z3087,Z4005⟩,⟨Z1262,(R u107 Z2257 107),Z3500,Z4128⟩,⟨(R Z1471 u61 61),(R u63 Z2392 63),Z3765,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1534,Z2499,Z3826⟩,⟨Z619,Z1867,(R Z2801 u120 120),Z3933⟩,⟨(R u67 Z949 67),(R Z2086 u43 43),(R (R Z3201 u61 61) u64 64),Z4038⟩,⟨(R u82 Z1328 82),Z2320,Z3613,Z4152⟩⟩,⟨⟨Z288,(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z671,(R u34 Z1910 34),Z2946,Z3954⟩,⟨Z1051,(R u98 Z2148 98),Z3324,Z4059⟩,⟨(R Z1391 u123 123),Z2344,Z3661,(R Z1391 u123 123)⟩⟩,⟨⟨(R Z405 u88 88),Z1752,Z2647,Z3883⟩,⟨Z749,Z1959,Z2981,(R Z3975 u79 79)⟩,⟨Z1235,Z2236,Z3460,Z4105⟩,⟨Z1430,Z2370,Z3735,Z1430⟩⟩,⟨⟨Z524,(R u34 Z1810 34),Z2732,(R Z3912 u8 8)⟩,⟨(R (R Z828 u79 79) u96 96),(R u56 Z2014 56),(R (R Z3094 u59 59) u64 64),Z4015⟩,⟨(R (R Z1282 u73 73) u81 81),Z2265,Z3519,Z4133⟩,⟨Z1490,Z2435,Z3786,Z1490⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1546,Z2525,Z3830⟩,⟨Z625,Z1875,(R u56 (R u24 Z2872 24) 56),Z3938⟩,⟨Z961,Z2096,(R Z3228 u125 125),Z4043⟩,⟨Z1341,(R Z2327 u125 125),Z3618,Z4157⟩⟩,⟨⟨(R (R (R Z323 u3 3) u8 8) u23 23),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z707,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),Z3959⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2157 98),Z3331,Z4064⟩,⟨(R u32 Z1395 32),Z2356,Z3670,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z421 1),Z1778,(R u56 Z2664 56),(R Z3895 u8 8)⟩,⟨Z781,(R Z1982 u55 55),Z2992,(R Z3980 u79 79)⟩,⟨Z1242,(R Z2245 u43 43),Z3467,Z4109⟩,⟨(R Z1442 u96 96),Z2376,Z3749,(R Z1442 u96 96)⟩⟩,⟨⟨(R u107 Z548 107),(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),(R Z3917 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2025 56),(R u128 Z3115 128),(R Z4022 u23 23)⟩,⟨(R u18 Z1293 18),Z2278,Z3553,Z4138⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2456 u64 64),Z3792,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1507,(R u128 Z2473 128),Z3805⟩,⟨Z607,(R u98 Z1839 98),(R u56 Z2755 56),Z3923⟩,⟨(R u82 Z910 82),Z2044,Z3194,(R Z4028 u23 23)⟩,⟨(R u18 Z1306 18),(R Z2297 u61 61),Z3575,Z4143⟩⟩,⟨⟨(R u1 Z205 1),(R u63 Z1569 63),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z633,Z1892,Z2921,Z3944⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),(R u128 (R u127 Z3296 127) 128),Z4049⟩,⟨(R Z1364 u59 59),Z2332,Z3635,Z4166⟩⟩,⟨⟨Z383,(R u98 Z1736 98),Z2624,Z3875⟩,⟨Z722,(R u98 Z1942 98),Z2966,(R Z3965 u79 79)⟩,⟨(R Z1126 u88 88),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3341,Z4088⟩,⟨(R u32 Z1407 32),Z2362,Z3688,(R u32 Z1407 32)⟩⟩,⟨⟨Z497,(R u107 (R u67 Z1790 67) 107),Z2700,(R Z3901 u8 8)⟩,⟨Z790,(R (R Z2005 u111 111) u119 119),Z3017,Z3997⟩,⟨Z1256,(R u107 Z2254 107),Z3495,Z4125⟩,⟨Z1464,Z2381,Z3762,Z1464⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u32 Z1516 32),(R u128 Z2480 128),Z3810⟩,⟨Z616,Z1854,Z2787,Z3930⟩,⟨Z917,(R Z2063 u120 120),(R (R Z3198 u61 61) u64 64),(R Z4033 u23 23)⟩,⟨(R u82 Z1322 82),Z2307,Z3591,Z4149⟩⟩,⟨⟨(R u1 Z212 1),(R u32 (R u24 Z1614 24) 32),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z1904 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨Z1043,(R u34 Z2132 34),Z3319,Z4056⟩,⟨Z1381,Z2341,Z3644,Z1381⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1742 98),(R Z2644 u123 123),Z3880⟩,⟨Z735,(R u98 Z1949 98),Z2972,(R Z3972 u79 79)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3445,Z4099⟩,⟨Z1424,Z2367,Z3725,Z1424⟩⟩,⟨⟨Z512,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),(R Z3909 u8 8)⟩,⟨Z816,(R (R Z2010 u111 111) u119 119),Z3091,Z4007⟩,⟨Z1265,(R u107 Z2258 107),Z3505,Z4130⟩,⟨(R Z1473 u61 61),(R u63 Z2396 63),Z3773,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1535,Z2511,Z3827⟩,⟨Z620,Z1868,(R Z2802 u120 120),Z3934⟩,⟨(R u67 Z951 67),(R Z2088 u43 43),(R u128 Z3215 128),Z4040⟩,⟨(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3614,Z4153⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u32 Z1629 32) u64 64),Z2594,Z3860⟩,⟨Z694,(R u34 Z1916 34),Z2948,Z3955⟩,⟨Z1053,(R u98 Z2151 98),Z3325,Z4060⟩,⟨(R (R Z1392 u95 95) u123 123),Z2345,Z3663,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1768 u3 3) u43 43),(R u56 Z2652 56),Z3884⟩,⟨Z777,Z1962,Z2989,(R Z3976 u79 79)⟩,⟨Z1236,Z2240,Z3462,Z4106⟩,⟨Z1436,Z2371,Z3738,Z1436⟩⟩,⟨⟨(R (R Z536 u3 3) u43 43),(R u34 Z1811 34),Z2733,(R Z3913 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,(R (R Z3096 u59 59) u64 64),(R Z4017 u23 23)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2267,Z3521,Z4134⟩,⟨(R (R Z1495 u95 95) u125 125),Z2446,Z3787,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u63 (R u32 Z1557 32) 63),(R (R Z2537 u81 81) u97 97),Z3831⟩,⟨Z628,Z1877,(R u56 (R u24 Z2875 24) 56),Z3939⟩,⟨(R u67 Z962 67),(R u107 Z2102 107),(R u63 Z3246 63),Z4044⟩,⟨Z1343,(R (R Z2328 u111 111) u125 125),Z3619,Z4159⟩⟩,⟨⟨(R u67 Z332 67),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z715,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3333,Z4079⟩,⟨(R u32 Z1400 32),Z2357,Z3680,(R u32 Z1400 32)⟩⟩,⟨⟨(R u1 Z423 1),(R u67 Z1779 67),(R Z2671 u20 20),(R Z3896 u8 8)⟩,⟨(R u32 Z783 32),(R Z1983 u55 55),Z2994,(R Z3981 u23 23)⟩,⟨Z1247,(R Z2247 u43 43),Z3488,Z4111⟩,⟨(R Z1446 u96 96),Z2377,Z3756,(R Z1446 u96 96)⟩⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u56 Z2028 56),(R u128 Z3116 128),(R Z4024 u23 23)⟩,⟨(R u18 Z1297 18),Z2281,Z3559,Z4139⟩,⟨Z1500,(R Z2458 u64 64),Z3799,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1510,(R u128 Z2475 128),Z3806⟩,⟨Z612,(R u98 Z1841 98),(R u56 Z2756 56),Z3924⟩,⟨(R u82 Z912 82),Z2046,Z3195,(R Z4029 u23 23)⟩,⟨Z1311,(R Z2299 u61 61),Z3579,Z4144⟩⟩,⟨⟨(R u1 Z206 1),(R u63 Z1572 63),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨Z634,(R (R Z1900 u69 69) u97 97),Z2922,Z3945⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4051⟩,⟨(R Z1366 u59 59),Z2333,Z3639,Z4167⟩⟩,⟨⟨Z392,(R u98 Z1737 98),Z2636,Z3876⟩,⟨Z723,(R u98 Z1943 98),Z2968,(R Z3967 u79 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3384,Z4091⟩,⟨(R u32 Z1413 32),Z2363,Z3697,(R u32 Z1413 32)⟩⟩,⟨⟨Z498,(R u67 Z1791 67),Z2706,(R Z3902 u8 8)⟩,⟨(R u32 Z793 32),(R Z2007 u119 119),Z3071,Z3999⟩,⟨Z1259,(R u107 Z2255 107),Z3496,Z4126⟩,⟨(R Z1469 u61 61),(R u63 Z2385 63),Z3763,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1525 u22 22),(R Z2483 u111 111),Z3813⟩,⟨Z617,Z1855,Z2789,Z3931⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z2064,(R (R Z3199 u61 61) u64 64),Z4034⟩,⟨(R u82 Z1323 82),Z2309,Z3596,Z4150⟩⟩,⟨⟨(R u1 Z213 1),(R u32 (R u24 Z1617 24) 32),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1905,(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R (R Z1044 u22 22) u23 23),(R u34 Z2134 34),Z3321,Z4057⟩,⟨(R (R Z1389 u95 95) u123 123),Z2342,Z3649,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z403 u88 88),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z747,(R u98 Z1950 98),Z2977,(R Z3973 u79 79)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2223,Z3452,Z4101⟩,⟨Z1428,Z2368,Z3726,Z1428⟩⟩,⟨⟨Z513,(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),(R Z3910 u8 8)⟩,⟨Z818,Z2011,(R (R Z3092 u59 59) u64 64),Z4011⟩,⟨Z1268,(R u107 Z2259 107),Z3506,Z4131⟩,⟨Z1478,(R u63 Z2398 63),Z3774,Z1478⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1536,Z2512,Z3828⟩,⟨Z621,Z1872,(R Z2805 u120 120),Z3935⟩,⟨Z952,(R u107 Z2091 107),(R u128 Z3217 128),Z4041⟩,⟨(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3615,Z4155⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),Z2597,Z3861⟩,⟨Z695,(R u34 Z1917 34),Z2958,Z3956⟩,⟨Z1058,(R u98 Z2152 98),Z3327,Z4062⟩,⟨(R (R Z1393 u95 95) u123 123),Z2351,Z3665,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1770 u3 3) u43 43),(R u56 Z2653 56),Z3885⟩,⟨Z778,Z1971,Z2990,(R Z3978 u79 79)⟩,⟨Z1239,Z2241,Z3463,Z4107⟩,⟨Z1440,Z2374,Z3739,Z1440⟩⟩,⟨⟨(R u67 Z546 67),(R u34 Z1813 34),Z2736,(R Z3915 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u56 Z2017 56),(R u128 Z3108 128),(R Z4018 u23 23)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2275,Z3524,Z4135⟩,⟨(R (R Z1496 u95 95) u125 125),Z2448,Z3789,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u63 (R u32 Z1560 32) 63),(R (R Z2538 u81 81) u97 97),Z3832⟩,⟨Z630,Z1880,(R u56 (R u24 Z2878 24) 56),(R Z3940 u79 79)⟩,⟨(R u67 Z963 67),(R (R Z2115 u73 73) u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩,⟨Z1344,Z2329,Z3620,Z4160⟩⟩,⟨⟨(R u67 Z333 67),(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z719,(R u98 Z1936 98),(R Z2962 u123 123),(R Z3961 u79 79)⟩,⟨(R u82 Z1109 82),Z2166,Z3335,Z4083⟩,⟨(R u32 Z1401 32),Z2358,Z3683,(R u32 Z1401 32)⟩⟩,⟨⟨(R u1 Z424 1),(R u107 Z1780 107),Z2681,(R (R Z3897 u8 8) u79 79)⟩,⟨Z784,(R Z1984 u55 55),Z2995,Z3983⟩,⟨Z1248,(R u107 Z2250 107),Z3489,Z4112⟩,⟨Z1447,Z2378,Z3758,Z1447⟩⟩,⟨⟨Z565,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R u82 Z906 82),Z2039,Z3117,(R Z4025 u23 23)⟩,⟨(R u18 Z1299 18),Z2283,Z3564,Z4140⟩,⟨(R u32 Z1501 32),(R Z2459 u64 64),Z3800,(R u32 Z1501 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
