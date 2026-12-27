import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2424878 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664593936) (lf 90119) (lf 90119)) (lf 4094009387) (lf 15638012103) (lf 1099011914909499570)) (node (node (lf 1171595) (lf 16912769148) (lf 1171595) (lf 1171595)) (lf 8929061900174174208146) (lf 133605092925651) (lf 8658034753)) (node (node (lf 48932092846101) (lf 14362165334) (lf 48932092846101) (lf 48932092846101)) (lf 101717107875993) (lf 51133398278219) (lf 3473723)) (node (lf 105563586494608) (lf 139100905906333) (lf 56631493189671) (lf 3539303))) (node (node (node (lf 4765048839) (lf 10201382936) (lf 4765048839) (lf 4765048839)) (lf 11879669903) (lf 13691871370) (lf 136905641320629)) (node (node (lf 3422773267) (lf 12482797626) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 5973385237) (lf 3547567)) (node (node (lf 50029725442059) (lf 1876074) (lf 50029725442059) (lf 50029725442059)) (lf 1531963) (lf 68725718605853) (lf 3227973)) (node (lf 1482921) (lf 11806492703664705568816) (lf 108807751488355205353373736) (lf 3506545))) (node (node (node (lf 900812294652502150) (lf 15369207836) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695639569) (lf 8707854109071898132620) (lf 13872528070709319761976)) (node (node (lf 46731190542357) (lf 12885729344) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957927) (lf 12617996333166656897046) (lf 3178789)) (node (node (lf 120409073868939) (lf 16643981418) (lf 120409073868939) (lf 120409073868939)) (lf 103366643761306) (lf 1135028616360984732) (lf 3277139)) (node (lf 1384489) (lf 1745097) (lf 62129722712109) (lf 3449251))) (node (node (node (lf 13624369291) (lf 14362001443) (lf 13624369291) (lf 13624369291)) (lf 63225610002451) (lf 7583965201) (lf 139104664395965)) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (lf 66524279136297) (lf 8120901717) (lf 3309873)) (node (lf 14832607389) (lf 68723570745373) (lf 63229100089443) (lf 3318163)) (node (lf 15637749897) (lf 98531217821732469624815622) (lf 13577380161132188991536) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 15638012041) (lf 66528306159701)) (node (node (lf 26939175854093) (lf 12214452278) (lf 26939175854093) (lf 26939175854093)) (lf 4094074931) (lf 133605092909203) (lf 3162371)) (node (node (lf 10330573028832560971784) (lf 138552827412566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 136902151184565) (lf 12765570287405265141786) (lf 3326269)) (node (lf 417827) (lf 9298010295745849426076) (lf 1612345298024710182) (lf 3359083))) (node (node (node (lf 13355835527) (lf 136349643374616) (lf 13355835527) (lf 13355835527)) (lf 1450127) (lf 6241755211) (lf 139104933028021)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 14832804051) (lf 3375377)) (node (node (lf 10537361547) (lf 16242221170) (lf 10537361547) (lf 10537361547)) (lf 11584834534455804051498) (lf 6241755165) (lf 3211591)) (node (lf 1876149) (lf 12953559217) (lf 128108407095464) (lf 3424627))) (node (node (node (lf 2885804043) (lf 133051376877596) (lf 2885804043) (lf 2885804043)) (lf 12953460909) (lf 12322848423588720590862) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 12885819456) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352135846) (lf 119311441748119) (lf 3309861)) (node (node (lf 51131384569869) (lf 16912449648) (lf 51131384569869) (lf 51131384569869)) (lf 35738222026797) (lf 6376087639) (lf 3424599)) (node (lf 3825606697) (lf 1876181) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 24740957888523) (lf 1876003) (lf 24740957888523) (lf 24740957888523)) (lf 92487031319405306755432466) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 118207768879239) (lf 827470) (lf 118207768879239) (lf 118207768879239)) (lf 66524279119897) (lf 8120901657) (lf 3391797)) (node (lf 1237135) (lf 106115557187757) (lf 15302680738) (lf 3473761)) (node (lf 58826892337163) (lf 14362927238) (lf 64329148555347) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 58829174317131) (lf 68727597867093)) (node (node (lf 10035389090457605734408) (lf 15369420854) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7852204085) (lf 1089988771796639890) (lf 3260675)) (node (node (lf 12416393365) (lf 14630600794) (lf 12416393365) (lf 12416393365)) (lf 136902151184537) (lf 120960977551514) (lf 3375425)) (node (lf 1466531) (lf 4228341815) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368207) (lf 5436448781) (lf 9298276040562678857908)) (node (node (lf 12013723795) (lf 12483166266) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 16443449557) (lf 3522835)) (node (node (lf 102814874558603) (lf 16913309820) (lf 102814874558603) (lf 102814874558603)) (lf 11584834533905444192282) (lf 139103053766861) (lf 3440973)) (node (lf 56628540137479) (lf 614467) (lf 58830516477995) (lf 3178869))) (node (node (node (lf 5033517067) (lf 12215148598) (lf 5033517067) (lf 5033517067)) (lf 12953460881) (lf 5436465225) (lf 1121530463204868280)) (node (node (lf 30238247673863) (lf 639043) (lf 30238247673863) (lf 30238247673863)) (lf 1515577) (lf 118761685827734) (lf 3309863)) (node (lf 10478164998020038606860) (lf 68723570860085) (lf 6241853521) (lf 3211609)) (node (lf 11879653543) (lf 56630151028807) (lf 139104127393965) (lf 3506557))) (node (node (node (lf 918828892453732493) (lf 1335402) (lf 918828892453732493) (lf 918828892453732493)) (lf 133603213615283) (lf 63227623530515) (lf 778303)) (node (node (lf 118209782145171) (lf 917582) (lf 118209782145171) (lf 118209782145171)) (lf 66524279021593) (lf 136903762043081) (lf 3473719)) (node (lf 1581213) (lf 103916399599773) (lf 893029) (lf 3162467)) (node (lf 10994736873683535806474) (lf 7047028807) (lf 1666395641519816754) (lf 9664225296)))) (node (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 58829174300683) (lf 112434676543674628493180980)) (node (node (lf 5570207763) (lf 133053121708086) (lf 5570207763) (lf 5570207763)) (lf 12416622771) (lf 7852433491) (lf 3350935)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 9150449853405433594008) (lf 6241869909) (lf 3522881)) (node (lf 1384611) (lf 35738222010417) (lf 66528037642313) (lf 3408241))) (node (node (node (lf 92918464454791) (lf 10469621788) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446957) (lf 14832738507) (lf 66527500640313)) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (lf 11437260579666835947542) (lf 1761367) (lf 3522841)) (node (node (lf 12550627467) (lf 16643981414) (lf 12550627467) (lf 12550627467)) (lf 102816351084699) (lf 1135028616763703500) (lf 3457359)) (node (lf 11342766215) (lf 696393) (lf 1630361895557480490) (lf 3252619))) (node (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (lf 63225610018867) (lf 62127843434513) (lf 14020102025498824900668)) (node (node (lf 10256632912558071889926) (lf 835651) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 35737953558569) (lf 5973401673) (lf 3309867)) (node (lf 14832345243) (lf 68723839311925) (lf 1585337443887579216) (lf 3473755)) (node (lf 12416589993) (lf 47834057990151) (lf 62129722695729) (lf 3408255))) (node (node (node (lf 1215980696489771014) (lf 16241680498) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 133603213598867) (lf 63228026183699) (lf 1056893)) (node (node (lf 118209782145159) (lf 119861129461846) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297269) (lf 1117012018962530456) (lf 3277113)) (node (lf 10537345169) (lf 106115557073053) (lf 1941733) (lf 3408231)) (node (lf 12550758539) (lf 7047028745) (lf 133605898215603) (lf 9664503824))))) (node (node (node (node (node (lf 286727) (lf 133050571571216) (lf 286727) (lf 286727)) (lf 4094042157) (lf 13490512009) (lf 133605831098546)) (node (node (lf 1171591) (lf 102266795671606) (lf 1171591) (lf 1171591)) (lf 8929061901273685835922) (lf 133605361361107) (lf 1056881)) (node (node (lf 10330573011789929414664) (lf 14362214486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297257) (lf 12765570287955625001034) (lf 3506491)) (node (lf 1335331) (lf 7084401006900703232156) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 13355786375) (lf 10201415704) (lf 13355786375) (lf 13355786375)) (lf 1450155) (lf 14631395466) (lf 139104664576213)) (node (node (lf 5570256915) (lf 12482887738) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 7852499029) (lf 3383707)) (node (node (lf 50031738724379) (lf 917605) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 8389369941) (lf 3260741)) (node (lf 1876137) (lf 11806492703664571351088) (lf 136904835670185) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 10469818396) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446929) (lf 44535523139655) (lf 136905641238745)) (node (node (lf 10182981059645284720658) (lf 15369502784) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957911) (lf 12617996333166656798742) (lf 3195173)) (node (node (lf 8043618171440365453450) (lf 16912449642) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 102816283967642) (lf 778331) (lf 3342675)) (node (lf 3288670247) (lf 1876169) (lf 68726792478797) (lf 3473785))) (node (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 14027423888) (lf 139104597410012)) (node (node (lf 12282175639) (lf 16912449603) (lf 12282175639) (lf 12282175639)) (lf 66524279136281) (lf 5973385241) (lf 3162419)) (node (lf 8117414155484147122316) (lf 95507501207548606221221916) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 8560118009301034123400) (lf 118210990497927) (lf 13577380161132188794928) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651596) (lf 8560262142083443769480) (lf 66528306159669)) (node (node (lf 26939175837705) (lf 117659958689846) (lf 26939175837705) (lf 26939175837705)) (lf 7852171315) (lf 133605361344659) (lf 3187075)) (node (node (lf 12416393367) (lf 14630559834) (lf 12416393367) (lf 12416393367)) (lf 136901614280857) (lf 121510733439131) (lf 3162431)) (node (lf 811043) (lf 9298023808193998979228) (lf 1908841) (lf 3391851))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (lf 11476983951) (lf 7315497035) (lf 9298276040563618513076)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 16443416787) (lf 3457297)) (node (node (lf 12550643867) (lf 16643981413) (lf 12550643867) (lf 12550643867)) (lf 11584834534455804051482) (lf 8389369885) (lf 3424585)) (node (lf 1026919682631073954) (lf 12953526449) (lf 59930565173323) (lf 3473779))) (node (node (node (lf 5033287691) (lf 136349911810076) (lf 5033287691) (lf 5033287691)) (lf 11879686289) (lf 12322848423038629232654) (lf 136905573990584)) (node (node (lf 1237015) (lf 133053792796736) (lf 1237015) (lf 1237015)) (lf 101167352135830) (lf 118761685926086) (lf 3326245)) (node (node (lf 10478020865789331144716) (lf 136355683172466) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738222026781) (lf 6376087631) (lf 3473751)) (node (lf 7046832169) (lf 125358554317000) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 835619) (lf 24740957921293) (lf 24740957921293)) (lf 102816619602099) (lf 63227757764691) (lf 1139544861982818492)) (node (node (lf 118209782161559) (lf 1876046) (lf 118209782161559) (lf 118209782161559)) (lf 35737953443865) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 10335993998) (lf 106115557187741) (lf 1876069) (lf 3490145)) (node (lf 58827831861259) (lf 1646665) (lf 64329148555315) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 43435877294091) (lf 68727597867061)) (node (node (lf 11879456909) (lf 12214648886) (lf 11879456909) (lf 11879456909)) (lf 7852236853) (lf 1089990970819895442) (lf 3285391)) (node (node (lf 14564139161) (lf 14630649946) (lf 14564139161) (lf 14564139161)) (lf 136901614182553) (lf 990912328639266970) (lf 3408193)) (node (lf 1859747) (lf 1432179870104240182) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 13745036271623) (lf 102265050841116) (lf 13745036271623) (lf 13745036271623)) (lf 96768433111182) (lf 7315628109) (lf 2039929)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 34638307680279) (lf 14564368533) (lf 3277077)) (node (node (lf 120409073885339) (lf 868454) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 139103053766813) (lf 3359055)) (node (lf 10846928731713944436742) (lf 680003) (lf 1630362445917470794) (lf 3277173))) (node (node (node (lf 80396297311661228071944203) (lf 12482723875) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 864788446778294416) (lf 62127843434569) (lf 2072701)) (node (node (lf 47830433718279) (lf 14362001475) (lf 47830433718279) (lf 47830433718279)) (lf 35737953558581) (lf 118211594469526) (lf 3326247)) (node (lf 10478164998020038557708) (lf 68723570860077) (lf 12987084340327049003088) (lf 3359067)) (node (lf 12416524455) (lf 56630687899719) (lf 138554371768492) (lf 3539325))) (node (node (node (lf 1171471) (lf 917539) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 63228026216531) (lf 210015311609918)) (node (node (lf 12282159239) (lf 16241279054) (lf 12282159239) (lf 12282159239)) (lf 94298575369917379513745432) (lf 119311441666201) (lf 3506487)) (node (lf 1253521) (lf 139100906021037) (lf 958565) (lf 3309923)) (node (lf 12550774955) (lf 5973352521) (lf 1666395641519685682) (lf 9664315408)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 99740291233316286277107722) (lf 112434676557187076642734132)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 5704933397) (lf 3449251)) (node (node (lf 32437539397651) (lf 835685) (lf 32437539397651) (lf 32437539397651)) (lf 9150418326558640242840) (lf 6241869901) (lf 3547567)) (node (lf 1417379) (lf 96718788228421268288241712) (lf 66528037642281) (lf 3441009))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 62125695672337) (lf 15906480331) (lf 13872528070710125199448)) (node (node (lf 7748434236364146507923) (lf 12885540928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437233557518980268054) (lf 48934106587159) (lf 3244315)) (node (node (lf 14698111115) (lf 16912449638) (lf 14698111115) (lf 14698111115)) (lf 846779546229620890) (lf 995415378645057692) (lf 3490127)) (node (lf 100616656707719) (lf 696397) (lf 1941613) (lf 3375481))) (node (node (node (lf 11476787339) (lf 1335363) (lf 11476787339) (lf 11476787339)) (lf 63225878454323) (lf 7583965261) (lf 14020102025498824769596)) (node (node (lf 10268893331) (lf 868419) (lf 10268893331) (lf 10268893331)) (lf 35737953558553) (lf 8120901719) (lf 3326251)) (node (lf 121508719730843) (lf 68723839311917) (lf 1585337443887546448) (lf 3490139)) (node (lf 15637815465) (lf 56630151012359) (lf 62129722499121) (lf 3441023))) (node (node (node (lf 9731956875) (lf 16643981347) (lf 9731956875) (lf 9731956875)) (lf 6863008549520194945170) (lf 102157552558725185994768402) (lf 8658067521)) (node (node (lf 7896026202252887867526) (lf 14362124374) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719529) (lf 1117012018962432152) (lf 3359035)) (node (lf 12953297049) (lf 139101174472877) (lf 2007269) (lf 3424615)) (node (lf 837764100167843978) (lf 99135754527527676485877768) (lf 134156727894226) (lf 15369109520))))) (node (node (node (node (node (lf 548871) (lf 136349106503696) (lf 548871) (lf 548871)) (lf 3288702989) (lf 15638143177) (lf 2007157)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 133605361377491) (lf 8657969217)) (node (node (lf 10330573028832560988180) (lf 133055269191766) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614297241) (lf 12765570287955625000986) (lf 3522875)) (node (lf 319523) (lf 9298023808194401697948) (lf 1612345848116297766) (lf 3309929))) (node (node (node (lf 10134610055) (lf 10201464856) (lf 10134610055) (lf 10134610055)) (lf 11879637135) (lf 1679437) (lf 139104664576181)) (node (node (lf 5570453523) (lf 117660227125306) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 7852433429) (lf 3358987)) (node (node (lf 10404224881745549475850) (lf 1876080) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064422427) (lf 6241820701) (lf 3293509)) (node (lf 1482925) (lf 106115557171377) (lf 136355080077512) (lf 3359091))) (node (node (node (lf 1138699) (lf 10469851164) (lf 1138699) (lf 1138699)) (lf 11215908654132547092496) (lf 12322848423588720623686) (lf 136905641107641)) (node (node (lf 954848893111279762) (lf 12885737536) (lf 954848893111279762) (lf 954848893111279762)) (lf 100617327796375) (lf 12617996332616565440534) (lf 3227941)) (node (node (lf 1286173) (lf 16241279088) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 778327) (lf 3359063)) (node (lf 3825541159) (lf 1745101) (lf 68726792478765) (lf 3506553))) (node (node (node (lf 7453250302387237781643) (lf 14630469667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92484965266054652776169490) (lf 14027391120) (lf 139104597409980)) (node (node (lf 14429659287) (lf 14362001486) (lf 14429659287) (lf 14429659287)) (lf 35737953542169) (lf 8120901705) (lf 3277107)) (node (lf 1269911) (lf 95509714816837451367415836) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 1400875) (lf 14362935495) (lf 13577380161131920359472) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 1663051) (lf 68727329415253)) (node (node (lf 44533509398541) (lf 119858981978166) (lf 44533509398541) (lf 44533509398541)) (lf 4094107701) (lf 1089990970954121427) (lf 3195139)) (node (node (lf 14563877015) (lf 15369715802) (lf 14563877015) (lf 14563877015)) (lf 106115288604825) (lf 120960977617098) (lf 3277119)) (node (lf 1368227) (lf 4362592315) (lf 66528037642343) (lf 3441003))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 1400999) (lf 6241787981) (lf 9150688575524852891828)) (node (node (lf 14161191059) (lf 12483084346) (lf 14161191059) (lf 14161191059)) (lf 34638441930803) (lf 14295916693) (lf 3490065)) (node (node (lf 14698127515) (lf 16644874360) (lf 14698127515) (lf 14698127515)) (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 1368103) (lf 106115490054320) (lf 59930565173291) (lf 3506547))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 12953460905) (lf 5436465229) (lf 1121530463204868280)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 118761685926038) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 138554706460786) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 68723839311931) (lf 6376054863) (lf 3490135)) (node (lf 7046897705) (lf 1630279) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 774704907479523466) (lf 1335398) (lf 774704907479523466) (lf 774704907479523466)) (lf 100617462112403) (lf 63228026200147) (lf 1056863)) (node (node (lf 12282159251) (lf 835662) (lf 12282159251) (lf 12282159251)) (lf 66524816023593) (lf 136903762043093) (lf 3408183)) (node (lf 1286297) (lf 139101174472891) (lf 827491) (lf 3514795)) (node (lf 10994520700901422022666) (lf 5436416071) (lf 64329148424243) (lf 102264245534736)))) (node (node (node (node (lf 89070240874630) (lf 10201096216) (lf 89070240874630) (lf 89070240874630)) (lf 11879686285) (lf 58829979639883) (lf 68727329169461)) (node (node (lf 7674638247921714299016) (lf 12214681654) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 5973385299) (lf 3293443)) (node (node (lf 119309428007049) (lf 133055537627226) (lf 119309428007049) (lf 119309428007049)) (lf 7084382990303170461848) (lf 120410617757850) (lf 3473729)) (node (lf 335907) (lf 1581121) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 7315496973) (lf 66528306077785)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 16443482325) (lf 3277079)) (node (node (lf 12550627475) (lf 917606) (lf 12550627475) (lf 12550627475)) (lf 103916399648923) (lf 139103053717661) (lf 3408207)) (node (lf 10847144904496058220550) (lf 811075) (lf 1630362445917470762) (lf 3309941))) (node (node (node (lf 10403029131) (lf 12483584058) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 7583965263) (lf 68727329366109)) (node (node (lf 47832447000599) (lf 14630469699) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 1777753) (lf 3162411)) (node (lf 10537361549) (lf 68723570860061) (lf 1585318752055656528) (lf 3391835)) (node (lf 11342766217) (lf 56629748359175) (lf 130307430383788) (lf 3359103))) (node (node (node (lf 43431850270731) (lf 1335408) (lf 43431850270731) (lf 43431850270731)) (lf 133603213631667) (lf 50033618214931) (lf 8658067577)) (node (node (lf 14429642887) (lf 16643981390) (lf 14429642887) (lf 14429642887)) (lf 106115288719541) (lf 136903762043033) (lf 3522871)) (node (lf 1581209) (lf 139100906021021) (lf 1876195) (lf 3342691)) (node (lf 11611234443) (lf 7047094345) (lf 1666395090623021106) (lf 117657408552976)))) (node (node (node (node (lf 4764852231) (lf 10201374744) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 120410282221707) (lf 139104933028083)) (node (node (lf 3422740499) (lf 138550679928886) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 6241853525) (lf 3482023)) (node (node (lf 50029725442067) (lf 1876070) (lf 50029725442067) (lf 50029725442067)) (lf 9150449853405433495704) (lf 8389369947) (lf 3178821)) (node (lf 1482915) (lf 11806492703664705601592) (lf 62129453998121) (lf 3457393))) (node (node (node (lf 756688309946753158) (lf 119857237147676) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416572945) (lf 15906611405) (lf 13872528070710125199416)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579666835849238) (lf 48934106488855) (lf 3375389)) (node (node (lf 14698373275) (lf 917610) (lf 14698373275) (lf 14698373275)) (lf 103366643826858) (lf 1135028616763703452) (lf 3539279)) (node (lf 12282290311) (lf 11953940565911115726914) (lf 68727060930667) (lf 3408249))) (node (node (node (lf 13624270987) (lf 639011) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 7583965257) (lf 14020102025498287898684)) (node (node (lf 100615582834835) (lf 917571) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 5973401625) (lf 3506477)) (node (lf 12684861581) (lf 68723839311901) (lf 1585337443753328720) (lf 3539291)) (node (lf 12416524425) (lf 56630687883271) (lf 62129454063665) (lf 3473791))) (node (node (node (lf 9731956871) (lf 16644333688) (lf 9731956871) (lf 9731956871)) (lf 8929061901273753084066) (lf 102158438020455122562727954) (lf 8658034801)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 1117012018828214424) (lf 3391803)) (node (lf 12953297041) (lf 139101174472861) (lf 57731273482311) (lf 3457383)) (node (lf 1417261) (lf 14027399367) (lf 134156727894194) (lf 9664512016))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548129792016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 14564270217) (lf 68727597867123)) (node (node (lf 9346855575561) (lf 12214362166) (lf 9346855575561) (lf 9346855575561)) (lf 3825639475) (lf 120410953375891) (lf 1056833)) (node (node (lf 10330573028832560988168) (lf 136353804124246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115288703129) (lf 12765570287955624935450) (lf 3277117)) (node (lf 352291) (lf 9298023808194401632412) (lf 1612345848116068390) (lf 3342697))) (node (node (node (lf 11208351879) (lf 133051108442136) (lf 11208351879) (lf 11208351879)) (lf 1450151) (lf 5436448843) (lf 139104933028053)) (node (node (lf 82814444134824463330082835) (lf 119859250413626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443154581) (lf 14564368595) (lf 3244303)) (node (node (lf 10537361555) (lf 16241279077) (lf 10537361555) (lf 10537361555)) (lf 34638576115739) (lf 8389369933) (lf 3342661)) (node (lf 1876141) (lf 12953559225) (lf 136355080077480) (lf 3391859))) (node (node (node (lf 1812062219) (lf 10469900316) (lf 1812062219) (lf 1812062219)) (lf 11216124826914660876304) (lf 12322848423588720623630) (lf 136905574121688)) (node (node (lf 954862087250813074) (lf 12885770304) (lf 954862087250813074) (lf 954862087250813074)) (lf 828762948696850582) (lf 119311441748167) (lf 3260709)) (node (node (lf 33537051025429) (lf 16643981424) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 778319) (lf 3408215)) (node (lf 7046766631) (lf 1876173) (lf 59930564993069) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 14631067738) (lf 15944059559947) (lf 15944059559947)) (lf 92487031301390908245950482) (lf 1728595) (lf 139104597278908)) (node (node (lf 100615582834823) (lf 14630469710) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023605) (lf 5973286937) (lf 3309875)) (node (lf 1269903) (lf 106115557187765) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 58827831877675) (lf 13423403142) (lf 1990771) (lf 9663963152)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 50033081294923) (lf 68727329415221)) (node (node (lf 10035389090457605750792) (lf 12214640694) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825639445) (lf 981902380739747986) (lf 3227907)) (node (node (lf 10268876937) (lf 14630568026) (lf 10268876937) (lf 10268876937)) (lf 136902151184553) (lf 120960977617050) (lf 3350935)) (node (lf 1400995) (lf 4362592311) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 1400975) (lf 7315529805) (lf 9298262528114529304756)) (node (node (lf 10403111059) (lf 12483117114) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 14832836821) (lf 3522833)) (node (node (lf 102814874558611) (lf 16912449637) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 139103053766869) (lf 3342667)) (node (lf 56628540153895) (lf 581699) (lf 59930564976683) (lf 3539315))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 11879653521) (lf 62127843434573) (lf 136904768684216)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 100617260679318) (lf 972895731106496662) (lf 3211559)) (node (node (lf 10478164998020038606868) (lf 138555109113976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 33539064504349) (lf 6376104025) (lf 3539287)) (node (lf 7046766601) (lf 47834058006599) (lf 110016824881924623227781164) (lf 3416479))) (node (node (node (lf 918828891648401546) (lf 868387) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 50033483997203) (lf 1056831)) (node (node (lf 14429642899) (lf 868430) (lf 14429642899) (lf 14429642899)) (lf 66524816023577) (lf 119311441764505) (lf 3424567)) (node (lf 1286289) (lf 139100906021045) (lf 860261) (lf 3539297)) (node (lf 10994736881380184383522) (lf 5973286983) (lf 1666395641519816786) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 10201186328) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 50033081278475) (lf 112434528969722038816768052)) (node (node (lf 1204243) (lf 12214730806) (lf 1204243) (lf 1204243)) (lf 93091568025198314593337364) (lf 6241820755) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433594024) (lf 1810525) (lf 3506497)) (node (lf 10773348927599370633250) (lf 35738356260921) (lf 57731273269289) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 100344827939109294114947084) (lf 66528305946681)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (lf 11437260579666835947558) (lf 16443416725) (lf 3490073)) (node (node (lf 14698111123) (lf 16241279078) (lf 14698111123) (lf 14698111123)) (lf 103916399583387) (lf 139103053652125) (lf 3440975)) (node (lf 12282306727) (lf 630857) (lf 1630362445917274154) (lf 3342709))) (node (node (node (lf 11476770955) (lf 12885426211) (lf 11476770955) (lf 11476770955)) (lf 32439284441139) (lf 5436465169) (lf 14020102025498824900700)) (node (node (lf 47832446984211) (lf 1876035) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 5973401685) (lf 3244331)) (node (lf 12684861595) (lf 35738221977629) (lf 1585337443887579224) (lf 3440987)) (node (lf 15637749927) (lf 56630687948871) (lf 62129722695761) (lf 3383707))) (node (node (node (lf 43431850270727) (lf 16241279011) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 63227757748243) (lf 8658067569)) (node (node (lf 14429905047) (lf 16912449614) (lf 14429905047) (lf 14429905047)) (lf 101717107974297) (lf 977398781112287384) (lf 3211577)) (node (lf 1581201) (lf 139101174472885) (lf 1908965) (lf 3359079)) (node (lf 102815948431499) (lf 7047159881) (lf 134706483585203) (lf 119856431841296)))) (node (node (node (node (lf 2617434119) (lf 15369175064) (lf 2617434119) (lf 2617434119)) (lf 11879669927) (lf 14631403723) (lf 136905641320661)) (node (node (lf 5570224147) (lf 105565599039546) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 7852466261) (lf 3514795)) (node (node (lf 32437539397643) (lf 868453) (lf 32437539397643) (lf 32437539397643)) (lf 9150449853405299277976) (lf 6241869853) (lf 3195205)) (node (lf 1417385) (lf 11806492703664705601584) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446953) (lf 14832738445) (lf 13872528070710125068344)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 12617996333166656897094) (lf 3522845)) (node (node (lf 120409073868947) (lf 16241279082) (lf 120409073868947) (lf 120409073868947)) (lf 103366643826842) (lf 1135028616763637916) (lf 3162451)) (node (lf 819747502366670982) (lf 1679561) (lf 62129722712141) (lf 3424633))) (node (node (node (lf 11476885643) (lf 1335374) (lf 11476885643) (lf 11476885643)) (lf 63225878470707) (lf 5436416017) (lf 139104664527037)) (node (node (lf 118207768879251) (lf 16241279043) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 66526426882073) (lf 3211569)) (node (lf 14832345229) (lf 68723570810909) (lf 1859683) (lf 3244381)) (node (lf 15637881001) (lf 98530627489893313900199942) (lf 13577380161132188991568) (lf 3506559))) (node (node (node (lf 1187983) (lf 16912449571) (lf 1187983) (lf 1187983)) (lf 8929043885775664726162) (lf 120410953392339) (lf 1056889)) (node (node (lf 48929945346057) (lf 14362132566) (lf 48929945346057) (lf 48929945346057)) (lf 136902151184567) (lf 1794139) (lf 3440955)) (node (lf 12953264273) (lf 139100905971869) (lf 57731273482279) (lf 3506535)) (node (lf 3288703019) (lf 14564270279) (lf 134156727763122) (lf 9664544784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17324a8c4850995 0x151c22249538ae2 0x160a4abc45512ab 0x16124acc3af076a) (w 0x20124adc1850316 0x1f5c3bb495d8486 0x2586274882092bf 0x1f5c38849638b1a)) (q (w 0x251c274882492cb 0x1c66350871892cf 0x1efa4b0c9611271 0x1f043cd49698f82) (w 0x25b62f2896b8f7e 0x1d9a4b7c4f30795 0x1efe3df89718f82 0x25d631f89738ab6))) (q (q (w 0x19ca4bbc58d0c75 0x1d8a4bcc6a30faa 0x1f5c3ea497b8fae 0x25fe339876312fb) (w 0x1f5c37d49818ab6 0x24d423087fc8df7 0x1c943b086c89307 0x261e1de8985832e)) (q (w 0x16243bec69d0ef9 0x25f64be87ba9313 0xb2a4c5c9770ce6 0x1f5c3cb498d85a2) (w 0xf2a4c8c7d5131f 0x1ee43c849938882 0x17361de85cd0e42 0x25da356c76d0d59)))) (q (q (q (w 0x1634121846112da 0x244c28f88468f23 0x26563ef867292db 0x156a4cbc34b108d) (w 0x3a4268499988c2 0xe341c7888281d3 0x150c2a288f89337 0x147c0b6883a933b)) (q (w 0x136c27488f91032 0x17924cfc55b0ab2 0xe842ad89a18c72 0x268e38887630f2e) (w 0x26960c882790029 0x1b04371c7c70dc5 0x5aa133c19704ce 0xd341cd49a781ee))) (q (q (w 0x26ae15186309353 0x19d430983510cb1 0x177c4c78776935b 0x19d42de858d0b0e) (w 0x19044b585e08eef 0x25ae33a85bd0b1a 0x19924d7c29904f5 0x17fa4d8c20f0422)) (q (w 0xdac45b49b38c3a 0xc1c0d549b5919e 0xdf41ba889e936f 0x1f3c3b249b5936a) (w 0x218c00a49b98f9a 0x26f604080149377 0x22044de49bf90a2 0x270635187ca937b))))) (q (q (q (q (w 0x1daa4e1c38d073d 0x271e38b89c58eda 0x1cea39cc79f0e71 0x1a6c377473b8eda) (w 0x272e3eb87529393 0x1f3c37e49cd8ec6 0x273e343889e8dfb 0x1f2a433c8670029)) (q (w 0x220400a49d19396 0x275642c801493a7 0x1b1a42ac8550029 0x30c0cb86b30f2a) (w 0x1ace3ed86728187 0x25ba3edc30d136d 0x1f5c37544ef89de 0xaf44b7c7110dd7))) (q (q (w 0x275e34f86f2936f 0x27662bc857b0cc5 0x1d124edc7c10e91 0x214400a47458fae) (w 0x27764ed873690a3 0x22f444582dd120d 0x278629883ca93bf 0x278e44584db1135)) (q (w 0x1f324f2c7450ec5 0x1dac2ac49e78f9e 0x9340d5469f8d3e 0x229447e886306ce) (w 0x22043ed49e98426 0x27ae1b4836d1262 0x22044f6c2490355 0x1a4c37249ef9262)))) (q (q (q (w 0x27ba134c6c704d2 0x218c0d54693849a 0x1c741de486391fa 0x63c0c8833c93df) (w 0x15e42bd866493e3 0x1f6e4f887db13e7 0x220649888810355 0xc1e183830d0fb6)) (q (w 0xc360cb86990d95 0x1a661de828f1309 0x27b2365c61d0c95 0x15ec2fe47db849a) (w 0xcfa4f6c575130b 0x16c1a149f186da 0x27d609e816a80b7 0x27de0c68191059d))) (q (q (w 0x4f409c813510cd 0x27ee085816a93f3 0x4e44fec08102d5 0x22ec1c7888893ff) (w 0x27541c788509403 0x281637e86ec9407 0x1572503c2bf0656 0x18742fe4a099372)) (q (w 0x283609b80149417 0x1cca507c5450ab1 0x284e3b18a118fae 0x1f3c3aa4a158892) (w 0x161a50bc7470eab 0x18743234a198ef6 0x286634d8a189437 0x2876343867f1199)))))) (q (q (q (q (q (w 0x287e0c681910591 0x1f6c113829b0591 0x11cc48747db943e 0xd2c4264a1f926e) (w 0x25943ea4a21869a 0x22ca4b2c673073e 0x232a511c8490696 0x250a512c8bf08e6)) (q (w 0x161a513c84506ba 0x27dc00a4a298b1a 0x217e42f801493ef 0x17ea14ec29d0191) (w 0x1f7a515c5750af6 0x19fc4a347df8eda 0x9ac19e4a2d8d06 0x15ec3244a2f86ce))) (q (q (w 0x9cc1654a318aee 0x1e7251ac0dd1467 0x1f5c3c44a378d3a 0xc740d083189473) (w 0x67c0d2831a8633 0x10342338514863b 0x28f63e087a89477 0xc5a51fc7d70f49)) (q (w 0x1082520c19f034a 0x290e28785150872 0x29163d387cf0dd9 0x15723d2c9c10f49) (w 0x1eec32049c18f7e 0x3d40778014948f 0xa64150833e9493 0x1ef64f387bc9497)))) (q (q (q (w 0x1f2a526c63d0cae 0x1f1c34446eb8dd6 0x65c00386c1149f 0x294e304863e94a3) (w 0x1e9a52ac4e90c7d 0x28fc3dd4a578f9e 0x291415c4a598be2 0xafa52dc6710be2)) (q (w 0x291633885f1148a 0x1e9e3d387cf0ef1 0x297645d8175102d 0x1a52fc255058d) (w 0x16d2344c68b0d12 0x1e62345c6a30f12 0x181c2f9478993ce 0xca450282be94c3))) (q (q (w 0x12a42a04a0584be 0xb6c16e882894c7 0x299e2a388f294cb 0x23d2534c5471111) (w 0x151c47b4a6b8a8e 0x29be09e850e94db 0x29c62a1854711cd 0x29ce338825f0661)) (q (w 0x196a350c6a10e09 0x2952382c52b06aa 0x270627489c105c6 0x1f2a52ac0cb02d5) (w 0x14ac32b4a758df6 0x29e62a288e494ef 0x15762ae87bf0c81 0x1cca53dc58d0c81))))) (q (q (q (q (w 0x1a7438a4733931e 0x263e30286628d3b 0x199a34ec69d0f39 0x179253ec605068a) (w 0x14bc4f04a7f88c2 0x27862a38a788a5f 0x29e609f84870a29 0xae2540c4b10c59)) (q (w 0x263a4b7c39d12de 0x143a4c7c5ef0b76 0x1e7c3c74a83827e 0x198c152862c8f1f) (w 0x97c1954a858cd2 0x1e2e3e7878a950f 0x2062544c54710bd 0xaac4ef82e302ea))) (q (q (w 0x2a3625584909517 0x1e32547c5bb0cd1 0xca23d4c7a90f82 0x1bbc15b4a918d42) (w 0x12d4334469b8d36 0x2a4e2a388ec8ddf 0xb74171854714b9 0x1f1c39f4a5d94d6)) (q (w 0x11842c6855c8e7f 0x1cb63e3872c8abb 0x245a54ac60711ed 0x8d42f14a0d941a) (w 0x2a662de865c952f 0x233254dc5bd119d 0xac0b54a9d85c6 0x2a861ff83e6953f)))) (q (q (q (w 0x1452551c4d3099a 0x16f42f14aa5890a 0x2aa604089d4954f 0x22ea3bdc7c10ef5) (w 0xd5441a4aab8a8e 0xac01784d2955b 0xac01784d0955f 0x2ace09b816a9563)) (q (w 0xb4417182cd1109 0x2ade12a82ce956b 0x143a55cc19f063d 0xa8c31744398872) (w 0xe0a55dc6470c9e 0x83c11943838536 0x23142b088c6957b 0x2b0632588cc957f))) (q (q (w 0x16ca42cc8591491 0x1814323498f931e 0x162c3274a498b16 0x2b1614c83149587) (w 0x191c32581df0b51 0x20364068014958f 0x1a8e35187cb0cb9 0xef40038a4f0e39)) (q (w 0x2f401b80330e3b 0x293e08281070182 0x2b2612b825d14a1 0x2b2e33082a50c61) (w 0x2aea0ccc1990029 0xb3a55dc6470af6 0x162c3244acd84ea 0x2b4613a8342959f))))))) (q (q (q (q (q (q (w 0x20ea569c3690681 0xe2a56ac8f90246 0x15a256bc661054a 0x151c47745698aea) (w 0x19e434388ce95b3 0x14f41e2853e95b7 0x14fe3b687a08a7b 0x3a256ec4850999)) (q (w 0x12d42fd40e989de 0x2b86241850f15bf 0x2b8e2d184f10c8d 0x77e32381df0c95) (w 0x1452134c269032d 0x9d430144398872 0x2b9e13682ca95cb 0x25f6339897d0c7d))) (q (q (w 0x25fc2ab4ae98c0e 0x2bb63aa87d895d7 0x1474577c6730a06 0x1c72578c5430cf2) (w 0x1082579c40f082e 0x186287850d00c2 0x2bd633d835d0739 0x2bde14f85f70c59)) (q (w 0x1d4a57cc13d067d 0x154a351c5030d46 0x1d4e22a84471426 0x10257dc5bd0b65) (w 0x1060ee80230806 0x2bf626189e50ab5 0x2bfe23a84690e39 0x2c0614f82a50679)))) (q (q (q (w 0x163427489730c81 0x14144e685569607 0x17bc3b687ac960b 0x14fc3b54b078eb6) (w 0x1dae13a85fc8a7f 0x2c262c7845d0bbd 0x2c2e2ad8a130889 0x155a4ebc9d70e99)) (q (w 0x177a3a4c74912e2 0x11442ad497188aa 0x2c3e2748556961b 0x6cc34a87610da1) (w 0x16242c18007038e 0x19cc3ef874c838f 0x2c463ec86728fbf 0x2baa589c52b15d5))) (q (q (w 0x1f3c3ec4b158a3a 0x195c3ecc6730f9a 0x1c9e39383bc962f 0x1f343e787650aad) (w 0x1f544bd85528f9b 0x1d363b6874c8fab 0xcc44bdc6a10fc1 0x1f2c32b4b198ce6)) (q (w 0x1bd638d86f49637 0x2c7633982b90fc2 0xb6265802d0999 0x2c7e2ef853f0aa5) (w 0x11544ab87330bbd 0xb41f384ca9643 0x1562592c4d51647 0x27342ac4b2788aa))))) (q (q (q (q (w 0x1562595c5051653 0x1e763ce879f0ed2 0x160a4c8c9910ce5 0x276c2604b2d8b1a) (w 0xbec1644b2f8ece 0x2cce05982ca9663 0x195a390c7210779 0xb323c4c5df0f12)) (q (w 0x18743314b3585fe 0x2ce60eb85a8966f 0x181432d4b3b8c9e 0x27942a94b3d958e) (w 0x3ac27e4b3f8986 0xef25a0c4cb09a6 0x157c2fd47258e4a 0x180c14f86309687))) (q (q (w 0x81c2e64b458bf6 0x2d1e3df863a8b9b 0x15623eac7d50ce5 0x156a5a4c4471426) (w 0x1db43ad4a15942a 0x2d2e0a085148eb7 0x154a4bdc97b0ce5 0x25ec1954b4d88aa)) (q (w 0x19cc576850492f7 0x4ac1b5833e95db 0x2d461eb8444969f 0x16125a9c3d712ad) (w 0xf342244b55835a 0x2d6617f864a96af 0x15a214ec0ab0539 0x64414045698326)))) (q (q (q (w 0x18b62bd862c8503 0x9fa317c57b0c5d 0x63c0fd427f8322 0x6fe0c681be83f7) (w 0x18aa141c1910505 0x64413e462b8af6 0x9ee0c8827a84fb 0x18c24d5c57b1355)) (q (w 0x15e42ea46318af6 0x169e2bb85a68bab 0x16a22d2c5770b49 0x15e42e945a98aee) (w 0x26be0c889ae8ba7 0x2bda540c57b1501 0x12d45654af78af6 0x7c60c381f09597))) (q (q (w 0x25da0f7c18703dd 0x15cc30c49778cfa 0xf861d783e08c33 0x167a20dc3b10835) (w 0x15bc2d0459f8ade 0x186e2b9861a8b43 0x99230bc5730c2d 0x6140d942658312)) (q (w 0x173e2b885ce8367 0x11ea23ec3b308f9 0x61c0f6447b8766 0x6d60c281b483db) (w 0x15921efc3af07bd 0x62c2b145658316 0x159e0c585668ac7 0x26a24ccc6831331)))))) (q (q (q (q (q (w 0x27ac18349a9871a 0x27ae5458906860f 0x99a506c87d1419 0x1a043c842678312) (w 0x2a2e1778ab48f23 0x2c823a9c6830ea5 0x26744cf4ab58d06 0x267e1c88a06933b)) (q (w 0x2bf24e0c67f1381 0xec45794a078a8a 0x2bf62a38b0a95e7 0x2bfa585c5431629) (w 0x151459f4aff8766 0x2c7e3418b1e962b 0x2c0a582c5431609 0x1a044d14b038cfe))) (q (q (w 0x1576341855c9347 0x1a34ac695000d 0x1a3400346978d2e 0x1a3e34780068d1b) (w 0x14a003c691000d 0x1ac405340538d4a 0x1a463608196814f 0x65a352c6c3032d)) (q (w 0x1b1c0cb46b18d8a 0x65e36481968d83 0xa5a105c6dd0415 0x1c341c942978dd2) (w 0xe4e38583928d87 0xef2362c71f0779 0x1cac1fd43bd8e46 0x10de398843687f7)))) (q (q (q (w 0x19ca363c7e10ce5 0x1f3c14b46738fba 0xfee3e083fa852f 0x14a355c79f0d55) (w 0x1db435b40538fae 0x1abe38d86ae8d6f 0x1afa35cc71b0d71 0x1c6c05346bf8e36)) (q (w 0x1b263e38770814f 0x1b52366c7c70d99 0x1f1c1c946d58f8e 0x1a363e4868c8727) (w 0x1b12352c7c90d49 0x1ee434746c58f92 0x1ac63dc86b08d1f 0x1a36ec7b90e41))) (q (q (w 0x1e5436040078f2a 0xef63ca83bc8d83 0x1c9234ac7610d29 0x1c3c36946e98ec2) (w 0x1b6e38786da8da7 0x1a5a384c70f0e11 0x63400a46978e1e 0x6760ce8014831b)) (q (w 0x520c9c1930029 0x63c00a41838306 0x6460c88014831f 0x520cdc19b0029) (w 0x21b400a470b90b6 0x1c3e43c80148e1b 0x5238dc8750029 0x21f400a471f905e))))) (q (q (q (q (w 0x1c8e43880148e43 0x6aa00ac7e90029 0x440d5400d801a 0x4e00981aa8023) (w 0x158a0d5c3b50ac9 0xed42b34563876a 0x6ae2b681aa8acb 0x15922b1c56d0ac5)) (q (w 0x12ac57b45658ada 0x1c962bd8aca8acf 0x1f6a395c67b1351 0x151c3a943a5874a) (w 0x1d4e33f899c8e63 0x2d423b0c6791615 0x1d5439a476d882a 0x1e5616189ae8ee3))) (q (q (w 0x178432c83990c79 0x25e451b89e70f76 0x19623cfc6731622 0x2e42fe47b994ea) (w 0x4400681908f83 0x17ec3e0848e8f8f 0x1f261a5839c8f83 0x2bba3e7c7551621)) (q (w 0xfcc4c347d7882a 0x164c2ca89868fb7 0x1f764bc87108b27 0x1b9a3f0c9910bc5) (w 0x6b416646e78d2a 0x20be20e85108fd3 0x2b7a42dc9dd0895 0x12ac301486d8952)))) (q (q (q (w 0x285c28448718bfa 0x199c10d85d490eb 0x21f6095833e90f3 0x141a1adc35b0619) (w 0x3b40c9499d93a2 0x26442ef49a981e6 0x29d62338b429323 0x17ea565c0b3091d)) (q (w 0x157c3014adf8c0a 0x2bde3ee83a095df 0x2bba585c0f709a1 0x79c4c34aef88ce) (w 0x9dc07682ca9643 0x263612a898c967f 0x1f825a1c36d0cd1 0x119c26047e18b7a))) (q (q (w 0x2d6e233850e96a3 0x2d762f78a3d0e6d 0x2d7e03b83db0891 0x1de23b8c7710a05) (w 0x1d6c282477993ce 0x10543514b618f5a 0x1c641d146a38b7a 0x16ec54b4b638fa6)) (q (w 0x2d9606a84c0952f 0x1e125b3c6050bdd 0xf3458547858dd2 0x16cc3c7874a9617) (w 0x10541eb8561097e 0x4f42884b6988e6 0x172c2e4898696d7 0x2dbe2de85de96db)))))))) (q (q (q (q (q (q (q (w 0x189c43cc8790cc5 0x2dce23384cc96e3 0x1d5a5bac34d12c9 0x2c1c2814b77947a) (w 0x2de61e684d2960f 0x2dee23384150a05 0x154a1f0c01d07c1 0x11543ea4b7d938a)) (q (w 0x2dfe07284cc8fab 0x14dc1e54b8188ce 0x105457e4b838a6a 0x2e1e4f38656970b) (w 0x166c2f281c90c79 0x2e2e2de86569713 0x2e361e684670995 0x124a5c7c9570a06))) (q (q (w 0x2e4626884cb0166 0x11125c9c0e509a1 0x18621f0c44707c2 0x17ea5cac6410522) (w 0x18ea311c6230902 0x3ac2684b95972a 0x2e6631285fc972f 0x2e6e21684290889)) (q (w 0x1a5a5cec1b30b11 0x1124222804b0032 0x130c04f847c973f 0x2e7c3a14ba1897e) (w 0x12fc261809f08fa 0x1b743af852c88fb 0x1b764e2855a8a5b 0x11ea3a1c4551301)))) (q (q (q (w 0x1d7e2f885ef014a 0x1124222804b0835 0x179421985cc9747 0x16ca2e6c58d0bbe) (w 0x1e1a219c4330852 0x119c56f4ba5861a 0x2e9e3e6865a95bf 0x271e1ce89c70aad)) (q (w 0x26525d4c6071715 0xa7408b4bab8d3e 0x2ebe1b68340975b 0x25da597cb2f0aad) (w 0x25a423e84bf0932 0x1d8c3b38a110e8a 0x2ec61eb84550aa6 0xd045d9c29b04fd))) (q (q (w 0x4c41a04bb58686 0x2ee638883a0976f 0x2eee28880b70921 0x12fa5dec7d90cb5) (w 0x8e40cb4bbf87ae 0xbb411f839a9783 0x196c309861116da 0x17242ef439b8cba)) (q (w 0x2f1623385f29787 0xb225e3c4210a21 0x29f41ce4bc984ea 0x1b5c0f84a7d92fa) (w 0x11545d541f18d62 0x2e8c39689ee9797 0x2f363c2859e8e5b 0x19725e7c2ff0759))))) (q (q (q (q (w 0xd542ac89b99372 0x10344c74bd18a56 0x263e287851108ce 0xb3c16682990501) (w 0x2f5616883a097a7 0x5ac268807316ad 0x2f5e233850c96af 0x2f6627884ed0795)) (q (w 0xe725ddcbbb0a19 0xd344e14bdb869a 0x297e1688a5e97bb 0x2f7e31482f90c91) (w 0x199a5f0c4970e4d 0x2eea5f1c62906de 0x2d413f4be5881a 0x7b25f3c33d0682))) (q (q (w 0x17ba36ac6910daa 0x15845f4c6b3147a 0x2fb613982ce97d7 0x29242ef4bef81e2) (w 0x279c3b48a370cae 0xa943174a498eca 0x2fce3b1855897e3 0x141a5faca490ab1)) (q (w 0x2efa5fbc557139a 0x1f7e3ef8bbf88e6 0x2c7a5fcc52f166d 0x199a58fc4550b7a) (w 0x272c5c74bfb8436 0x10ec2864b8f9422 0x14c459b443b887a 0x121421d8bd897fb)))) (q (q (q (w 0x1b7636e87a097ff 0x2dba600c275067d 0x1df42c14b6f88aa 0x2f645ff8bfc9807) (w 0x2ffe09e834097fb 0x14ea602c3590739 0x187459b866506ea 0x30261b483ac980f)) (q (w 0x1922605c1db0b51 0x15842c14c0d8c0a 0x1a9436f4c0f879a 0x189c5634247848e) (w 0xa2c30d4c118782 0x2d92609c5ef0bea 0x2dc41e54b6589ba 0x3056230855896e3))) (q (q (w 0x305e30282d10c99 0x12fa60cc53f0bc5 0x181c32d4c1b8e8a 0x1efe3df8556983b) (w 0x2e4a60fc46709a5 0x1b143944c21879a 0x30961e0853a9847 0x309e11c823f0619)) (q (w 0x16562ca81af0b09 0x160a614c28704cd 0x1ed430b4c2b879a 0x32c5a84c2d8dd2) (w 0xa4c24f8c2c96a3 0x122407884cc985f 0x120430f85fa9863 0x197461786569867)))))) (q (q (q (q (q (w 0x30d624484cc985f 0xb2a61bc29b04f5 0x9e41a14c3981c6 0x1b9637282649877) (w 0x177a61ec6e90f69 0x7ac2dc46dd8dba 0x31062538492987f 0x156a621c7bb0c75)) (q (w 0x1d343d64b47968e 0x311e0198102988b 0xc32624c5910365 0xf142ea4c4b85ce) (w 0x19042ee83a0989b 0x27144b487110ab6 0x17764ca86b312f2 0x2664627c53f0bc9))) (q (q (w 0x11cc2604c5188c2 0x2e4e2778b9298a7 0x131262ac9a5067d 0xb2262bc503142e) (w 0x18a43254c5984aa 0x3176314866698b7 0x317e20a87710ed9 0x1992630c6a10659)) (q (w 0x11845e84c63842e 0xd1411a83ac98cb 0x14ac4dc855698cf 0x31ae258862e98d3) (w 0x30662308c191331 0xa02636c2a50c91 0x31be16482cd01da 0x9925d3c52b174d)))) (q (q (q (w 0x17bc2f88471055a 0x1a443ba86e30ac6 0x2db2238cb6d061a 0x11c2371c6130c22) (w 0xd7c1aa859b0b32 0x18fc31d897706c2 0x181c32d8ba90cae 0x279c3b18a3f0cde)) (q (w 0x11c63b389690eca 0x19bc2cd82f10c81 0x31ce091850498e3 0x31d601580b30319) (w 0x30a63bc1f90681 0x404250828f0132 0x53c28281c9040a 0x272c1ce89c302a2))) (q (q (w 0x1dbc3b187190d7e 0x128434c40998696 0x53c0e482050862 0xbbc44d40c382a2) (w 0x20c4096888c8203 0xa3e1aa865c840b 0x816295851d0409 0x10c62cc859b16d9)) (q (w 0x271a250c69d154d 0x301234cc4e905de 0xb941ce469d85ce 0x4f428a42e5868e) (w 0xd0414d8342938f 0x4c0088850980b 0x115c3f54c799122 0x31f628f8b0498f7))))) (q (q (q (q (w 0x17ea63cc00d18f1 0x5aa63fc4b1094e 0x123a640c13701b6 0x2dc2864c83894e) (w 0x129c5654c858a22 0x321e3a28a469597 0x32262ab89cd0a05 0x216e1eb885b177d)) (q (w 0x21d62398875177d 0x322e2848a17097d 0x2142646c2710679 0x111a647c139026a) (w 0xf0427d4c919426 0x30f45ca44f989f2 0x15343b6847c89f7 0x1d9a5cac7451422))) (q (q (w 0x30f601b855b07f6 0xcfa63cc89118f1 0x75c0df4c9384f2 0x15642958830992b) (w 0x18842fe4c9782e2 0x29d457d4c9984e2 0xd0405a833c94eb 0x222403f8c7a9937)) (q (w 0x14c4210851498f7 0x7740214c9d8a1e 0x14bc2874043822a 0x1e2c52b898e822b) (w 0x11845048a98993f 0x1e9e3d385ee9413 0x14ac5044ca18b12 0x31d42684ca386aa)))) (q (q (q (w 0x12bc2874c758996 0x3bc5594ca58796 0x19b416d896e9567 0xa6c1c5496f8ce2) (w 0x25ba654c213194f 0xb141a14cab8696 0x32be0588190995b 0x180c2fd829f04f5)) (q (w 0xc141d581809963 0x32d62e286589967 0xd2c16d89b70739 0x2a8a4dbc6710cda) (w 0x5a45448cb7890e 0x278453880810106 0x32ee24286029973 0x12142fd829f0c05))) (q (q (w 0x28dc5538a6c997b 0x17c427e87ab0c52 0x32fe33686050962 0x32fc15484b30189) (w 0x3d426984cd07c6 0xf8c29740c593c2 0x119c30284d30cce 0xaa62b085f50be2)) (q (w 0x121465e827b0c05 0xf8c08984fc8967 0x134c26684b10c8a 0xb3414084850bf6) (w 0x29b24f0c0f5059e 0x28f42da82a90b7a 0x29cc38086ff0f1e 0x299c107856104be))))))) (q (q (q (q (q (q (w 0x2a4c4788ad903f6 0xaac47585690966 0x228c08c800b0012 0x239407a816b027a) (w 0x151c53880830a8a 0xeb45554a6d83ca 0xcac16883450696 0x1ebc37a86a1056e)) (q (w 0x89c55784670bea 0x29ce12f8671035a 0x28dc2f1850b151d 0x343d58461018a) (w 0x92412682a90fe6 0x23dc0ba81770756 0xd141a583551556 0x228c00588eb0cda))) (q (q (w 0x5ac0968839027a 0x20c2a288e501ea 0x8d42b0854714e2 0x3423080c48553) (w 0xeac124824d0fe6 0x2aac0ba81770752 0x1c442fa89c308ce 0xcac37f86fb147a)) (q (w 0x29cc11982350552 0x299c141856104be 0x12cc54988f115b2 0x228c41c856914da) (w 0x5ac08c813d025a 0x19b4005808301ea 0x151c47288eb0ce2 0x3161558a710a8a)))) (q (q (q (w 0x181421c8bd90c95 0x17c41688a5d08ce 0x272451e82b90bea 0x42141ca710ce2) (w 0x2974124824d0c52 0x18146558a5b1556 0x16ec29986651072 0x103457d85b311ee)) (q (w 0x205c47885150a1e 0x32c141878d01ca 0x2acc42f813b02d6 0x158453880c51972) (w 0x15144728a9315b2 0x1fca154c54711d6 0x5dc2f286fb88c2 0xb6c3278aab0b16))) (q (q (w 0x1bd415c82d114ba 0x119c26485f50f5e 0xd1411982350552 0x19b4198832b03ca) (w 0x39440b88f10ce2 0x32c14186ff0f36 0x2acc42f813b02d6 0x158453880c51972)) (q (w 0x15144728a9315b2 0x65a52dc54711d6 0x118434a85e50476 0x5dc41c87f30236) (w 0x193c555858b02e2 0xb7c16a82db0362 0xae415f82d114ba 0x13242fa87af0dea))))) (q (q (q (q (w 0x23a4338866d08ce 0x205c065885d11a2 0x151c2a288e501ca 0x25bc1d48aaa94db) (w 0x16e411983250552 0x29b428a840d00c6 0x205c02288f114b6 0xa0c3cd878d01ca)) (q (w 0x217c09d816b0196 0x29c40628cb91566 0x23945498ad90ac2 0xa0e2a388eb0a8a) (w 0xa0a154c1f91769 0x4ec15488a304be 0x239465c8ab310be 0xaac53885450a8e))) (q (q (w 0x3292141ca67018a 0x133421c878d87fe 0x10e42104a5b89a6 0x2b5c2fd4a6d827a) (w 0x15a410983a902c2 0x1740fc82330682 0x4f4552850f14da 0x15a42594a6d890a)) (q (w 0x133256bc00f14e7 0x2a2407784d30f1a 0xaac475843915ae 0x3141418a6d090a) (w 0x15142a388e514e2 0x4ec09b8a888507 0x12845ee478d94e2 0x328c41c44a18486)))) (q (q (q (w 0x11842508aab02e2 0x2aca536c5470cda 0x151c472818d0462 0x1e341418a710a8a) (w 0x1bac54c4a89818a 0x20e412f8355057e 0x2aac539817114ce 0x118453684a10a9e)) (q (w 0x19c433687f311e2 0xaac538854511ca 0x32c0078283035a 0x1e34544808102d6) (w 0x2b642a388a3018a 0x22ec4db88388a9f 0x1572336c17702de 0x29ac52e851709d2))) (q (q (w 0x18143768649193e 0x74c12f8a45057e 0x6fc4788a670ac2 0x15a42598a93192a) (w 0x19c456c854f11ee 0x1fcc00782ab14e2 0x39440b88a30cda 0x5ac065854511ca)) (q (w 0xa0c0d68a890102 0xa0e2a380c50f1a 0x2b82038c15f00e1 0x2aac1b685410ad2) (w 0x143c21c896f02c2 0xd042428255068a 0xa0c0fc82a90686 0x5ac06580e5102e)))))) (q (q (q (q (q (w 0x1e34544800f0102 0x151c47282ab018a 0x2782062ca710a8a 0x6f416782cd0532) (w 0x2acc0b5813d0f1a 0x3dc53885691972 0x151c47280c514d2 0x3bc43340c58a8a)) (q (w 0xd9c13f415f81ea 0xa02141c3410686 0x153e16782cd05ea 0x2032336c4610fe9) (w 0x14ea375c81901de 0x1e363338665087a 0x24b24b7c5fd066a 0x308c1ef49b79462))) (q (q (w 0xbbc4b543df875e 0x295c2f9496b89d2 0x291612f82b693c3 0x29761da856d14a1) (w 0x299e202840109a1 0x17d2534c66117e1 0x2a8251dc5b91476 0x29ae26984cd0052)) (q (w 0x1692536c6070c79 0x295c2fa45a594ce 0x4dc059816a94e3 0x2a2630e85fa94e7) (w 0x2a4e07980ed1375 0x2d2c24884a90a21 0x2400780fa9557 0x199410b85d495af)))) (q (q (q (w 0x3cc6574ad9875a 0x19625a5c2cd0592 0x120c08a47bd8f7a 0xd4419444838796) (w 0x326a1a8c39104ae 0x6b455b4c2383ca 0x32562de8658956f 0x19e033806b14a1)) (q (w 0x294608e80bd029d 0x1daa64fc5610be1 0xf5c2244ca38c3a 0x32ae22a87f2994b) (w 0x1b7265cc4590bc9 0x156a36ec68308aa 0x324634184551922 0x25c265fc455088d))) (q (q (w 0x286439b49718d06 0x1b1a50cc3d716a6 0x141a548c34d1522 0x19c4337851f1652) (w 0x7b434a86d89983 0x44006870e8db3 0x9240064cc39252 0x9243e34cc5849a)) (q (w 0x83c0fd4cc7849a 0x4400688549993 0x4f41a14ccb9156 0x333e1c88854999b) (w 0x2142668c081137e 0xe444464ccf999e 0x6fc1194cd3914e 0x335e26d8b0499ab))))) (q (q (q (q (w 0x332a66cc4731609 0x10546604cdb8026 0x337e0fc818e99bb 0x4e41a04ce18682) (w 0x142c254849299c7 0x14845b18a9899cb 0x267454c4b6386ba 0x2676338866f082a)) (q (w 0x18f252cca590c79 0x27523dec66f0f7a 0x7e40068ce78026 0x339a674c8c303e6) (w 0x339e461800d0022 0x33ae0de80e7059d 0x1ef62de858d0f79 0x33b62fe88711355))) (q (q (w 0x20c4ea4cef9196 0x2b340b6838499e3 0x1ef44644cf381c6 0x33cc67ac8cb0c0e) (w 0x23341a288c50ca6 0xb046768cf499e7 0x231432982d119e6 0x233415083450ad2)) (q (w 0x5b41c54cf382ea 0xa843298cf31482 0x14744ce4a4182ea 0x232408c813d117e) (w 0x20c07088bb02d6 0x14ac5fa4cf3868a 0x232422c85bd0226 0x335403f8a010fde)))) (q (q (q (w 0x227c1b8883519e6 0x339c1c8820f0426 0x29041828313110a 0x5d4338866f0542) (w 0x1fbc22c8cc09483 0x22fc41a841502e6 0x232408c813d0256 0xe4444f88bb0682)) (q (w 0x227c6748bf5910a 0x5aa679c8850722 0x33de06d8cf5826a 0x4f455a8415117d) (w 0x384018816b079a 0x16f42c68cf7031e 0x2fd446481f9045e 0xc4c0ee88cd1176))) (q (q (w 0xe4444f8a41118a 0x293255ac175110a 0x22fc41a86070a42 0x4ac46585bd0b1a) (w 0xcfc67688c9027a 0x231432982d10cde 0x5d44668a410ad2 0x105422b8cc0949b)) (q (w 0xa641858a4c97eb 0x227c5208ab519e6 0x2ad60ba88850722 0x1eec31e858d1191) (w 0x181c2b085f1147e 0x19bc12a82771196 0xc1446688c505a2 0x38c1678175156a))))))))) (q (q (q (q (q (q (q (q (w 0x2d41674cf9956a 0x33c60408cf099f7 0x5aa67ec0e3059d 0x2d8267fc0e319e2) (w 0x22fc41a85f30a42 0x2b3409e812b1196 0x2c6a5b0c1190ce2 0x141446489cb0b7a)) (q (w 0x2f4c24288bf0a3a 0x22f45bf846716c2 0x19c433784d509b6 0x2ab258dc11901c6) (w 0x2d8646487bd02da 0x227c5668c9f1195 0x18fc3dd8a3f16c2 0x33fc071866f1636))) (q (q (w 0x20d463287ee9637 0x23242de816d02e6 0x181c4658acd113e 0x38c338866f1636) (w 0x2d860898b7e9637 0x33e467e82551635 0xb4455a8305119a 0x33b255ac175118a)) (q (w 0x232c31986530582 0x33b258dc1750c0e 0x232c58d83170532 0x15a40ba86530c0e) (w 0x2c6e3198ab503a6 0xe4414c8a4d113d 0x74c0ba8885062e 0x328218bc633156a)))) (q (q (q (w 0x2c1a526c3d708e6 0x2dfa583c6710a3a 0x134c5578aa19542 0x293445e8b0708ce) (w 0x10540d688c50ac2 0x2a8655084d2949b 0x1fbc583c12317e9 0x31960b68173106a)) (q (w 0x38c3198a4d19dd 0x2c6c55a83170582 0x293632981750ad2 0x22ea3dfc7bf0c7d) (w 0x2752526c175149a 0x32040b5813b037a 0x136c45e4ca181c6 0xd542438ba719df))) (q (q (w 0x44444f88350176 0x33c409b833b02da 0x293445f8ca10456 0x2c6c18b80e30582) (w 0x29040ba86710cde 0xc2c6794111956a 0x74c08888cd060a 0x4460ba8a41156a)) (q (w 0xc5e09a813913a9 0x2d22520c0b90a29 0x19c43378457082a 0x23141eb88bc949b) (w 0x5d408888c6956b 0x2c6e150833c8223 0x16125a4c51f0f39 0x9040cb4cf392be))))) (q (q (q (q (w 0x11cc66b4cf98dd2 0x26243ac4cd78cde 0x1cc5268a0099fb 0x34061b98be699ff) (w 0x33da681c4a9091d 0x1bbc3164d05845e 0x339c4d882110ddf 0x341413f83050602)) (q (w 0x4444678341067e 0x105445d4d0582ea 0x1d6c684c5091a0f 0x22f423985f30f5a) (w 0x18142b38a8116fe 0x2a0612a88cb0ce2 0x12bc5bf8cd71179 0x33942e8853b0a2e))) (q (q (w 0x339c54086670cca 0x9fc1828301119a 0x232c4638111119e 0x2a060ba88bf0232) (w 0x199c332843d0ba9 0x1752686c9b11a17 0xf1425a86690422 0xc4c6744d0f9a1a)) (q (w 0xcf46868d0f0c5a 0x4f409a812b1502 0x5d408888cf1a0a 0xa8c686833c9503) (w 0x4444678a810532 0x20c1194a8182ea 0x344618b83371a0b 0x22fc239851f18bd)))) (q (q (q (w 0x2a8422c8c9d117a 0x1fc06d80b90fde 0x8cc13f80830102 0x232c46386710686) (w 0x22ec19089b5106a 0xc0468888c9118a 0xdcc67381d903a6 0x2a041508111119e)) (q (w 0x3844ea4aa182ea 0x8bc0fc8cf702d6 0x74c6888aa11a27 0xa841b98ce703b2) (w 0x5d408888cf1502 0x30ec67889fa9503 0x27ee54081751a26 0x5cc3f78bf51175))) (q (q (w 0x4f409588bf106a 0x5d446389fb0232 0x2a065fd866293f7 0x25ca550c5670a16) (w 0x181445e863d09b6 0xb3c55085fb16fe 0x116409b8ca117a6 0x31940b387ef117e)) (q (w 0x19c433781730226 0x231c08888cf05a2 0x339c2b480e31176 0x23242c682f70602) (w 0x221418288cd118a 0x5d44fd889f0722 0xb3c05c8c9c92e7 0x2046788231117e)))))) (q (q (q (q (q (w 0x38c4b9816b18ca 0x227c1c888851176 0x44446788c713f6 0xf5c456411182ea) (w 0x156c3b18a110892 0x228c22b88a509b6 0x44c03987ed16fe 0x19c4337816b02e6)) (q (w 0x4441c68305116a 0xb3c13980b912e7 0xd0c1158cf693f7 0x90c22b88f09543) (w 0x1c644e283a30ab2 0x19bc32d87d30fa2 0x147c52647d38ce2 0x1ffc30387bc97f7))) (q (q (w 0x200c40288010ffa 0xf5c60d4c65900e 0x1d4c452876309b6 0x119c338848b0912) (w 0x16142b088ae8ea7 0x90c2f2879712be 0x1d4c45988b10b1a 0x22b445a866f08ae)) (q (w 0x1fc3f68973071a 0xb0455088a302d6 0x4441c689fb035a 0x20c0b54753860a) (w 0x20c04089f692e7 0x22523a9c75302d6 0xe3c0ba851f19fe 0x8bc1a149fb8222)))) (q (q (q (w 0x103428a80b91543 0x306e0398671088e 0x278c0f9831318f1 0x143c05c84870686) (w 0x1d8c2ac855b0a2e 0x22345258c1b1422 0x20c43f589bf13f6 0x5cc0418a0118f6)) (q (w 0x19c4337816b02da 0xe3c3a9888302ea 0x1d4e0858111071a 0x22224fdc2991635) (w 0x1fac08c889517ea 0x2234095883102e6 0x1d4c1c68883027a 0x8ca58dc111071e))) (q (q (w 0x18aa60dc1d903a6 0x115c47b462b8dde 0x1d8c1d1855906ba 0x19bc3ae89cb0e32) (w 0x118447846ef8ce2 0x335c4844c9d88ae 0xe8c1ae894f129a 0x32742ac876f0e32)) (q (w 0x1bbc282846716fe 0x3192377c6710cde 0x1bbe377880706ba 0x16f42c684610f11) (w 0x211c42287e50c0e 0x2134424884b1086 0x2132377c66f0dde 0x1bbc632c51d0a3e))))) (q (q (q (q (w 0x14ac30387d28ddf 0x20f43fb891506ba 0x19943778919122e 0x46409e8acd0c56) (w 0x19ac45b46ef81c6 0x18f41ae85170c0a 0x27144b483a30ab2 0x1e8c3d0879b0e32)) (q (w 0x20cc2c684610bca 0x22d445888ad0fda 0x92c0b681130dde 0x8cc11a8213042e) (w 0xb44338866f037a 0xbdc3a98111071a 0x229a335cb1b060a 0x228c3f6883317ea))) (q (q (w 0x4e409d86ef915e 0x4dc377479b8232 0x27e2377c119026a 0x217c38f885517ea) (w 0x1e6c37780150e46 0x1bbe0b681730232 0x118428f879d0bc9 0x1fb441988a70b1a)) (q (w 0x4dc45a88b1115a 0x19c43378135024e 0x2d24453479b871a 0x4a409d85e51066) (w 0x1fb442a858d08c2 0x19bc45a88b1115a 0x1e6e3cd838d0ce2 0x4441c6866b0ddd)))) (q (q (q (w 0x1634458466b8ea6 0x112c39b877b0b0e 0x22b453588a507ae 0x1cc0718671035a) (w 0x228c58d8305116a 0x10541678111071a 0x2dc45188a7115e 0x38c09a80b5026e)) (q (w 0xe343a9866b1636 0x20c040819b0222 0x1744332466b8cd6 0x6f412982328f3b) (w 0x5cc665813913ee 0xc0417b8b61016e 0x22ac00947a381c6 0x20c4fb47d3826a))) (q (q (w 0x332c09c80e30f46 0x1e8e17b83010fa6 0x2434494851f19ad 0x34566892d1082) (w 0x27dc5a4c0e3037a 0x4f409587a310c6 0x19ac3e98ccb0272 0x464088838d02ea)) (q (w 0xc0418282f70ea6 0x2d22335cb1b01c6 0x63c665813d0256 0x4641c687d310c6) (w 0xc0433581f300be 0x1d4c58d82f7060a 0x2e543b147a38222 0x11642ad88330a4a))))))) (q (q (q (q (q (q (w 0x5b43f683d70aba 0x5cc45688a309b6 0x22bc5e988b10bce 0x214c45a88a5037a) (w 0x19bc00587a31142 0x38c1c682d10ce2 0x1bbc0888b1b060a 0x446088838d0ea6)) (q (w 0xb3c017811318e9 0x17c09a8339031e 0x12140a146ef81c6 0x33ac140816d16c2) (w 0x2d823d1c2f70016 0x1bbc3d189f7016e 0x38c335805f0222 0x2a8a088c7531636))) (q (q (w 0x3dc4fb866b816e 0x2664655855a8ddf 0x17f23a9c6710cde 0x19bc63e47d38ad2) (w 0x119c5a4c4d51637 0x339a63ec8bf106a 0x13a412588cd05f2 0xff40c08b1b012a)) (q (w 0x31f4268804107ce 0x4444098835117e 0x4ec02a81290232 0x119c0e986ef00b2) (w 0x332a63ec0f71546 0x25445a824b05f2 0x204458d818109d2 0xf9c1fe88330222)))) (q (q (q (w 0x46408884d10082 0x16402a8129001e 0x3dc551846703a6 0x4ec63e838d114e) (w 0x20cc4538b490dde 0x2a8c2338c7d071a 0x1bbc09d81290232 0xf9c268404181ee)) (q (w 0xff62c686dc812b 0x212c42188471072 0x244c1fe890e9693 0x2d2458d891711ce) (w 0x2d2608c83fd8ce2 0xf0c008821d0b76 0x4a426a84a709fa 0x74c233813b00aa))) (q (q (w 0x23d263ec11100be 0x15642c68ca188aa 0x272c3be87630b0e 0x19c433785050eb2) (w 0x212c27488089957 0x32ae28f8caa99af 0x33ae48b84e91035 0x259c655ccd71956)) (q (w 0x8742dd8b4912c2 0xf341f383c30022 0x4442338c7d09a2 0x154094805f0232) (w 0xbfc0e981ad0276 0x1041d383ab05ea 0x2a8a020c0f70dde 0x106020805581ee))))) (q (q (q (q (w 0x339c10ec24b0301 0x2d8c45b4b498756 0x22c410982170cca 0x20cc4538ccb115e) (w 0x2a8c2fb8b49071a 0xa6460d8233046a 0x4ec02082cf17a6 0x3c02c805f0252)) (q (w 0x444168866f0dde 0x1164581404181ee 0x2e411882ce80b3 0x3dc04089f714d6) (w 0x2852020c041134e 0x1bbe338866f08ae 0xb3a50ac4611605 0x44418f81bd0532))) (q (q (w 0x2d8e50a88b09693 0x7ec1194c7d8fda 0x67c0ec81d30106 0xf8c27e4cff8012) (w 0x17ec26684d30962 0x5ac0a18569090a 0x5c400580090106 0x33fc5a4854f0222)) (q (w 0x6f4020800b01ee 0x13c4021454f8082 0x264a688c4d10062 0x108c0d3821108ca) (w 0x8cc2b48c3303f6 0x30cc21189929a27 0x11940d382170ad2 0xf8c129cd1304a6)))) (q (q (q (w 0x34440ac812d02aa 0x20c0b580090302 0x133432285fa9327 0x50c0b789929a2b) (w 0x5ac2b48d15090a 0xbfc0de808317a6 0x240058cff0a9e 0x10608880f70082)) (q (w 0x5bc12981d91a25 0x50c0ac815502e2 0x2404183e302d6 0x8cc1d5831482ab) (w 0x2040b5805f1836 0x19142688155199e 0x26bc08887d30546 0x19142ff41558082))) (q (q (w 0x26bc0aa8485099a 0xe4444241558082 0x2822129c99b113e 0x20c43f58355040a) (w 0xe4444b8895113a 0x1a2c3b142058cde 0x22cc4cc85610b7a 0x1fb445888af116e)) (q (w 0x7946868205115a 0xeac0bb83a70466 0x19c4535816b025a 0x33422a7c04104a6) (w 0x131c2a7468b8106 0x18ba2a7c4d50c8a 0x2b1c23f8ce50cd2 0x8440d3854f099a)))))) (q (q (q (q (q (w 0x8cc1d3830903f6 0x333c1f182530756 0x104345816b0276 0x17c0c781431a22) (w 0xeac0bb823302e2 0x1a2c129815502d6 0xe4463c41558082 0x3d40aa454f9996)) (q (w 0x92411981f5199e 0xc24187868b0a9e 0x5aa0aac04104a6 0x19ae077800b0cd6) (w 0x22544448a4d0fd5 0x22bc52687ec9327 0x264e4c983911146 0x20c2665c51f1065))) (q (q (w 0x264c66583910a3e 0x31e41c888aa9327 0x5c44c94ccf8026 0x1fc535848719a6) (w 0x554077866b00e6 0x1bba0aac04104a6 0x133426984d5079a 0x48c28f8b2a8cd7)) (q (w 0x19ac233848719a6 0x19bc0b8883118f6 0x1cc07782530ce2 0x1fac335c3911112) (w 0xe440058cd500fe 0x2f643ce82049327 0x5dc1d384d50c8a 0xbc0b584d102e2)))) (q (q (q (w 0x264c3458cd50056 0x31e4124889102aa 0x94c184830f0722 0x8160aa822d0082) (w 0x1b620dfc00b037d 0x2bec2fa805104c2 0x16f451c8a3f0b6a 0x26642b088b70ec6)) (q (w 0x135432288b30cce 0x50c26884850a16 0x2284338816b1162 0x1fb41d3888310a6) (w 0xbc00b800903fa 0x33545578467115a 0x6fc2a7822d115e 0x5c4187830902ee))) (q (q (w 0x10412983ab02aa 0x8b466a802b040a 0x94c1d58155061e 0x5560aa82310082) (w 0x1fac4498a15112d 0xe44407889b02ee 0x94c08882d10ce2 0x293a0dfc1550082)) (q (w 0x1054222420581a2 0x1e762448aa284c3 0xb443388b631159 0x55445a81111022) (w 0x306c66a4155837e 0x5540bb87ec9657 0x5560208253037e 0x20c03f80810029))))) (q (q (q (q (w 0xe3c0bb89d4837f 0xcea5b1c851002a 0xeac18a82990542 0x7e463dcc1b19aa) (w 0x3d407b816516c6 0x2d8e0df81550222 0x3302668c45519b9 0x33444644cdd88aa)) (q (w 0x20d445d88c71a23 0x334444b4d13917e 0x2224418888d112a 0x4f408c8d13071e) (w 0x6fc5b1816b0256 0x33744004d1382aa 0x1f943ff87f3082a 0x46468981770fee))) (q (q (w 0x2d8c0b5812b027a 0x1f1a66ec155037e 0x344e49087ff0496 0x24344208cd11249) (w 0x60412587c711d6 0x306c11983ab1a26 0x6f416782990672 0x4f40958cdd13ee)) (q (w 0x2d8c0b581190272 0x2d8e0aa8111037e 0x9cc167822b0685 0x3376117834099a3) (w 0x1fac1c787ef074e 0x3bc0b5807f19a2 0x2d8e0aa8b63026a 0x28ee51c8a3f1475)))) (q (q (q (w 0x119c2dc87a90be9 0x145c288850f081a 0x158451d87630ab2 0x25ca3d4c6710cde) (w 0x121c5214a3b81ea 0x7e409e8a3b031e 0x3bc117816a99a3 0x5540fc8a3b031e)) (q (w 0x208c50a893c9a27 0x225268bc9331282 0x270268cc8c7071e 0x3dc4fb49c18c0e) (w 0x34760de82ce9a37 0x2d8c04281110301 0xc24187800c9a3f 0xc420380429a43))) (q (q (w 0x135457e404389a2 0x1d542848467005a 0x19bc20a84450e6a 0x285448b4d238ce2) (w 0x206c48789131a42 0x348a692c2d1121a 0x285447a4d23993a 0x205c47688f11a42)) (q (w 0x345a693c2d111d6 0x349c69189211a42 0x8b402183cd1a4a 0x21408882d10ce2) (w 0x5546688b6303e6 0x59409a8d1f031e 0x7e4689811902ce 0x3bc501404382aa)))))))) (q (q (q (q (q (q (q (w 0x28ec11789a702d6 0x7e4021812b02e2 0xe3c4df404382aa 0x31ea4dfc08319e2) (w 0x2409c8081134e 0x306c4fd83149407 0x4440aa8043137e 0x28ec095818098f7)) (q (w 0x21463d80f713ee 0x5540218a0316c6 0x6f41194c7b8222 0x344e07b89f70106) (w 0x19bc426851d1609 0x19c0a64d179636 0x195c37480cd094a 0x279c1af81970576))) (q (q (w 0x72c2c786bf0dea 0x1b743b787651412 0x115c2ad852b1832 0x243c48989190b7a) (w 0x20f440d8911111a 0x345c46a890b10ca 0x44416886710cde 0x239c58d8838894b)) (q (w 0x7f421284a49a3f 0x345c4868d250796 0x13c4322896f1a3e 0x129c18d825504fe) (w 0x27ec19e846709aa 0x6b4557802f18ea 0x8cc08c813d0ad2 0x5c0418a3b1836)))) (q (q (q (w 0xe9c0b88b630ce2 0x280c63d83ab1a26 0xc6e021811102aa 0xc6c59581670681) (w 0x31ec1d583a71a26 0x4440aa80431406 0x4d4535816a8637 0x129618d80ef02aa)) (q (w 0x1294501c0b90685 0x554021831b026a 0x19c43b8844a8087 0x20f429589188637) (w 0x2fd440244a598ca 0x1dc647a884b1282 0x24fa535ca9511e5 0x181c4014a958c0e))) (q (q (w 0x19bc3df4b2b900e 0x18743324b638ce2 0x1d263a48c5298f7 0x2cba689c5611125) (w 0x1792597c6710cde 0x28443d0844907e2 0xdc04786a90d5a 0x1aa622c86710cde)) (q (w 0x1ab620b840f15fd 0xcf268bc22313f5 0xf5c3774d1f86de 0x23141c788929a43) (w 0x339c1c78c789a47 0x20c41c788349a4b 0x211c5fa88f09a4f 0x22341c788be9a53))))) (q (q (q (q (w 0x233c1c7889c9a57 0x1fac1c787ee9a5b 0x324c05b85fe9a5f 0x6e403e82329a63) (w 0x101459c4d33849e 0x2cea69ac6490c96 0x34d431784b10782 0xa3421687da9677)) (q (w 0x195c2ef82030392 0x1f6e33b85e10cb2 0x118e23183bf08c9 0x1782232c61d0925) (w 0x27742224d378b1a 0xdb41d649dd897e 0x1a1c1c78aea9a73 0xc3c69c4d3b818a))) (q (q (w 0x34fe20a85069a7b 0x160a6a0c1330a1d 0x2c1f347a78f4e 0x26426a1c4931722) (w 0x19a24c8c6770b7a 0xd44c34d458a2e 0x6941c34d47806e 0xbfc1644385870a)) (q (w 0x1a1c16d8af6870f 0x15844c486729a93 0x352e2398c569313 0x353645a84df1021) (w 0x22743d089c5192d 0x31e423086290bca 0x8d41268249112e 0x161264bc1770fd6)))) (q (q (q (w 0xf6c3be8d4f8366 0x2c1c3af87a70f56 0x1d0436684670ac2 0x27bc4448b23112a) (w 0xf2c44c8425077a 0x168c608861d1126 0x224463c83890382 0x1814418888f110e)) (q (w 0x192c152864f0b16 0xe44190888b02aa 0x335455882328e83 0x67c10789930d16) (w 0x162c64b83ad0e82 0x222c0aa864b0c9e 0x1fac26e84e709c6 0x19bc26a817102ee))) (q (q (w 0xc841c688850ce2 0x13a444d41558722 0x5561c8880f02aa 0x2d2a3a0c2ff0c9d) (w 0x137441447a7831a 0x13a440c499389b6 0x31e605c82809563 0x231a64bc29f0bee)) (q (w 0x23242908355133a 0x46445f88cf1176 0xa040b5813b0c3a 0xe341908cf1031a) (w 0x2d743b6499d853e 0x2d762b0867108e6 0x354609b813b0319 0x22f26a9c4670c05)))))) (q (q (q (q (q (w 0x35561c6881309ba 0x325c32584e91199 0x3dc02084cd0596 0xc8426a88131aaa) (w 0x241a6aac155071a 0xbfc6abc9931562 0x11845948c729ab3 0x19c4337884b0a3e)) (q (w 0x119c0d68caa9653 0x134426682cd079a 0x259c3b88ab10082 0x1dc626a899312c2) (w 0x196c558c4151285 0x1d944e589e70a0e 0x19c43378b270ec6 0x205c26e88e49957))) (q (q (w 0x2004694893c9ab7 0xdec2528d5b1956 0x13341d687c7068a 0x6dc11380b5053e) (w 0xb341658605192e 0x1dc417f8a3116b2 0x13540b8817702ca 0xa7c16447718232)) (q (w 0x55419087709957 0x325c16547719aaa 0x23e417f8b59099a 0x59427484dd122e) (w 0xc8426a87711036 0x241a3b8cd5502aa 0x6f4166804305fe 0x59409b813b13ee)))) (q (q (q (w 0x357627484dd1a53 0x10c17f89931031 0x4ec40681bd059a 0x35766ae8165026e) (w 0x1dc26afc7970bbd 0x1dc66aa81551aba 0xeb23d2c7a50cb1 0x10045914d5d844e)) (q (w 0x1df42c24d618996 0x121c0c64d638f56 0x28ec26682cd0102 0x10607b8041134e) (w 0x208a3bcc7790b09 0x13744134d6589ba 0x208450c88249acf 0x2f4250cc4dd1ab6))) (q (q (w 0x24244818c9d0b7a 0x286441d87f51202 0xdec10c8065081a 0x3b4152818d0022) (w 0x89c116816b075a 0x6b40db81bd0462 0x5dc0b886710cde 0x28c43a0858b16b2)) (q (w 0x5543b880411aae 0x8666aa84d50642 0x10e430e861f0a81 0xa7c64b82810a1e) (w 0x86416682c901da 0x1046ab8b5902e2 0x5546aa83210ee2 0x1046ab82ff09aa))))) (q (q (q (q (w 0x35540aa832109aa 0x10c6ac40418ee2 0x20405c89f68433 0x269c51d84cd0596) (w 0x8c4166474181ee 0x2af41c44a1982d6 0x331c1d64abd8752 0xa7c140861d157a)) (q (w 0x15a43014d59858a 0x187e30f848f1ad3 0x35726b5ca311675 0x187c6b58d5d854a) (w 0x5c45188d590592 0x286407681690642 0x1dc43a08d5716b2 0x355402081550432))) (q (q (w 0x440c6404189aa 0x89c1d6861f86f6 0xb240db80410c52 0x3b407981691ab2) (w 0x28c40b883211432 0x8643a08d5716b2 0x13540aa8d550ee2 0x9241bd83ac8083)) (q (w 0x86611382c882ab 0x22f23b8c0730465 0x193c46684db1726 0xfc1df84090806) (w 0x135416681b7037a 0x233250cc0e31186 0x12dc5bf864b19de 0x286408b829d095a)))) (q (q (q (w 0xb2c26a817302da 0x5d4088825301c6 0x106020838d0642 0x11cc6298c450be9) (w 0x4e409a89f6853b 0x193a256c0f7134e 0x28ca50cc4cb0802 0x4e40b54a3381da)) (q (w 0x281a5c9ccf5031a 0x28244784c4587ae 0x33be47788f70fe6 0x1fd44848a091205) (w 0x4d40c64cf59202 0x33f42844d558272 0x33f633884150ac2 0xf242bb84f70c8d))) (q (q (w 0x32ba6b6c3c30af6 0x35be19f834103f2 0x35c6445838f1179 0x15bc1d783cf1799) (w 0x145c54785e2979b 0x225c22a8888951f 0x2b2e2648aca9ae7 0x3392534c4b514d1)) (q (w 0x15dc59c4ce5816e 0x2a4e07b8a929673 0x2a9a5eec67b17b9 0x4c3e34aa78cee) (w 0x307633a8c1c8f8f 0x314a54cc6771531 0x3e468e4c538a92 0x153e667854e9a3b))))))) (q (q (q (q (q (q (w 0x2efa3b6c54b0ed9 0x19d434e4bbf8a96 0xb961c682e48d3b 0x297236ec5470db9) (w 0x1a0c5934a5d8316 0x333e343839c964f 0x2d1250cc4f11431 0xf246084b459456)) (q (w 0x30b62b98c2c9823 0x1f7a5b7c68316dd 0x1a1425047df8a96 0x1b660c386d88943) (w 0x2f3269aca311a69 0x19f44c54bcd87ae 0x2ba633a8ae89317 0x1f523c4c6770f11))) (q (q (w 0x19f45c447d58d06 0x2c7e2a38b1e9713 0x21d25b6c57116d9 0x19fc34c48758a96) (w 0x322e2a48c8a8d33 0x315a60cc6831831 0x15bc2184c578a92 0x35d633c8ba68863)) (q (w 0x30f2371c5710dc5 0xe345ba445f88be 0x2a461c68a9096eb 0x164a504c6831411) (w 0x15344ee45938ade 0x2d1e33f8b4693bb 0x2baa61ec38f1a91 0x19d43cf4d498d0e)))) (q (q (q (w 0x292633b8a488f3f 0x2c2204cc0410131 0x15145b24b098d06 0x32fe2a38cbe96cb) (w 0x34c2593c547164d 0x19f45d44d3184f2 0x32462a38c909753 0x1f52154c00f0551)) (q (w 0x152c3eb47d58a8e 0x2f4633c8bd08faf 0x317a42dc54d10b5 0x139c22f4c5f8a9a) (w 0x2dd633d8b7488bf 0x352a548c67b1521 0x15345b44d4b8a92 0x1e8e00487a296d3))) (q (q (w 0x2622e6c67d0b99 0xd2c4b240998246 0x99402786e69aef 0x140c04d80d30516) (w 0x314c2fa85ef0a0a 0x13e338856108e6 0x336a04dc31d1811 0x18c42fe42659156)) (q (w 0x6f45e9463190e2 0x19c4337855a8dcf 0x224a6bcc04119b7 0x33241194d7b87ae) (w 0x35f63b18d789993 0x11226bfc4731635 0xf66338807707b2 0x281c6c0c07314a9))))) (q (q (q (q (w 0x143a6c1c66f0dde 0x35ec6c14d858a2e 0x7140e685869b0f 0x21c1a786910212) (w 0x3040a6814f00d6 0x225420889ef0a4a 0x1bbc22280750d12 0x19c408c889307ae)) (q (w 0x223c42788870082 0x20c40ba880f12be 0x1dbc35f86b902e2 0x5dc3f583d91af2) (w 0xc846be8a1104a6 0x1fac0208d870722 0xc841c8825302ee 0x33c6bd84c280d7))) (q (q (w 0x1d14020867100d6 0x94c0ba880f1afa 0x141a035c3910642 0x2c1c44a40878d5a) (w 0x5dc3f581711062 0x53e1c8832104a6 0x224c2cb85611739 0x1b3c0a7847d1746)) (q (w 0x33c5cf868d0e5e 0x1bbc50383fb00ea 0xedc1dc8037079e 0x19c433783d900d6) (w 0x284442788870082 0x203c6be895f0e8a 0xe440bb87eb02ea 0xc841298d790ece)))) (q (q (q (w 0x18a4382889c806f 0x1fac335868a80d7 0xe44190825302ee 0x14a41048986829f) (w 0x2f40a6814b0a4a 0x1814035414b8236 0x224c2c6889b0c92 0x225c2a785e50b16)) (q (w 0x19bc11a8249049a 0x1da451b81711062 0x94c6bc876513ce 0xe4401b888b0086) (w 0x2abc119406b8642 0x4ec233819903f6 0x334c4c785ef1566 0x226444a8b070ac2))) (q (q (w 0x55430e86610a9e 0x18141528d75113a 0x162c2c6889b0c92 0x28fc51c80410ce2) (w 0x20c40bb87eb1afa 0x1ac1d6834502e2 0x53c19082530086 0x5361c880371116)) (q (w 0x17bc1e68165183d 0x15846698583131e 0x198444c8895160e 0x28fc51c895f0c3a) (w 0x20c40bb87eb1afa 0x10c03583ad02e2 0x2d1c44d80371116 0xc8412980410ce2)))))) (q (q (q (q (q (w 0x14bc66943b98722 0x2b8c3318895160e 0x19c45a3889b0772 0x5dc3f588910082) (w 0x153c44981711062 0x1ac1d6837702aa 0x94c01b888b0086 0x5421dcc3210722)) (q (w 0xa1c193826300ce 0x32c44c8a4f0f52 0x18c669816b154a 0x2c1c2df804500be) (w 0x22540f281fb0a2e 0x1040eb82330cc6 0x203c447884f110e 0x1ae40b8883102ea))) (q (q (w 0xd146bc876f0d7e 0x19c40bb87eb16be 0x153c2dd8d7d1422 0x1ac1d6837702aa) (w 0x94c01b888b0086 0x12ca035c3210722 0x158466988991566 0x20c40bb87eb160e)) (q (w 0xe44190825302e2 0x6cc2c288950abe 0x16417486910d9a 0x181403586491136) (w 0x257c447884f0772 0x53c0218175101e 0x19c45af80371116 0x90411d8d7d1422)))) (q (q (q (w 0x35e43b48a371972 0x16ec0bb87eb0cde 0x94c449814d0dba 0xde02083910642) (w 0x22742958b1f1129 0x104449814d006e 0xc8412981711062 0xde1c888970722)) (q (w 0x104337812319b1 0x5362b0858480d7 0xde1c880371111 0x225c22c81770fd5) (w 0xe4419082531112 0x27142ab4037806e 0x31a20a7c7c50a56 0x6ca131c6710cde))) (q (q (w 0xddc1d643278042 0x115c40343b985ea 0x115c41c43fb91ee 0xd5413144458fca) (w 0xbd41d645978082 0x1ab60768ae68cd7 0x2efc2c487750ac9 0x28443a2895f173e)) (q (w 0x19bc2a98b150ec6 0x105442d46ef8ce2 0x1cc45d8a43117e 0x5aa382c8c702d6) (w 0x2c1c48747a99aa2 0x216e49987fd1086 0x19c4091851f010d 0x20ec5e88908810f))))) (q (w 0x27dc05c8aa29567 0xa02573c0430596 0xf5c49d4b9d816a 0xa6c1654ba391ee) (w 0x35e601282cc98d3 0x2e9e338866f174d 0x6bdc3d71b05 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(22,118761685926023),(27,12214329403),(32,5973205051),(33,14429921343),(39,18582342366498421890572724843370519975576434993427417890308121),(41,124824321182498850242396171),(42,118211594346630),(44,299615645461918800783381569553),(45,842270997189091467),(48,120960977617100),(51,16616688715103144019930474951534026758),(53,34760011924705550405165085),(56,995407679378817165),(67,3858165047414299406081925823544248357399797766),(74,972895730435014790),(76,480499971768771389965455659907018444259357),(77,74960522101592658407694488),(83,130869245464505973024653331),(97,25942769225122153660684405521167855167062856146970),(98,95),(116,8412683683694915035271),(128,9150404751430072582169),(136,12416393279),(138,9335079442422691332250),(165,25942869589361757876199195588723330678209330176012),(166,13208386729564038815782),(167,13909421561055091032093),(170,139101174431917),(175,981902926401323098),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(217,1324087979945549830),(218,1324114368224616454),(223,9799065616),(227,59485042142221567771490253207658119174),(239,136905573990569),(246,1342104577746755594),(247,1342130966965354539),(248,262473513392650549699564290058),(253,102266125508746),(258,25577393810342749760629556947743772732714110763015),(261,129359047465727611898249228),(268,101167352135857),(270,864788446845304984),(291,277328793864097631546246447120),(297,105565600006207),(304,100949253964441708053258310),(305,4612172455569883889693),(306,837768498281513018),(307,282280554095039643588122443794),(308,2312442300355490579888528234397714),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,73147133372170714242826386),(327,114852675792881974466011165),(331,126034796609696959604080660),(334,284755831186615783449415794710),(340,1089973926375932043),(370,11806492703664504217625),(387,7121285487298574753916),(390,15089887040847405711394),(395,864793943195304000),(396,1116998273120780440),(397,227808473316528056540720521230),(398,1116994424628682904),(403,1324097326733918247),(424,11585118260682304167978),(429,1012672734756945604285477224482),(449,7084401006900636123292),(450,1135012671898730652),(451,1121502422369714342),(457,1751935443647545398),(461,284378990019264943820358941187833030701461579550392354),(466,1026926830597628081),(476,1139516820879220912),(478,14794739153262386675778),(492,100948516031621766676881415),(495,247614002861602096447494873094),(496,6775131975356348764950071230414920),(509,138548129792081),(510,614084151698588201781138284570),(525,12175328519691929477130),(536,2535600816102142132265419658395682),(537,1630361895557636173),(539,126941195970631135958482956),(540,120410617782426),(541,130306826453197),(546,85771571306524),(559,38689463573813967022399505),(561,1712272),(562,76473745672675772358877330),(568,3936251688831021646868733900778557884997058589),(573,12470404365078758055954),(574,31243321877580584061201579937868077580969868541986),(577,76473524235186243397812378),(592,37783101309046965024546833),(594,138553096110173),(598,968376736503939206),(601,73450582456316567458594962),(631,1026940026482163865),(636,136354006220952),(637,4192714342501109059612010883309064809450373186),(662,2515266406971510306941989988876316),(663,1139536064883155144),(670,138553297944732),(671,3023201),(679,6863008549519725232191),(686,36574175471424535953604625),(689,194620672491619),(690,194621209395299),(691,136355885244595),(692,227),(713,2454431560583041301546289728946210),(714,13208413748962376736809),(715,563009331277553693),(719,13282196222757367775272),(720,13282196226605859799080),(722,136355079970966),(723,16644907176),(724,15638003880),(742,4103505916690493054526937070523963172245274690),(743,13429788193594314162220),(745,16913375404),(746,15906472108),(750,316949224232488240312916361272),(779,13724918087124272185396),(780,13724936101522781667380),(781,13724936103172250435636),(783,5132014188719431227070031577890950),(785,1139544311555875029),(789,9150688575525389566132),(790,1117027414004367540),(791,1135041812513849524),(792,9298276039463032750258),(821,869298094457921712),(822,963849492678492241),(825,233105055793214),(836,14351864145614343323654),(837,837769596048105535),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,1135013221050491004),(842,14942159955973048975366),(843,15089733908562725388294),(844,36573474445595293937795097),(845,15532437764030356406310),(846,11806479223652350410805),(847,1932114615195107408),(848,3547451),(849,21270183513565901537836806884918157372),(850,14499591230488700059682),(852,279798327856941718981478326286),(853,3481873),(854,101167352160403),(855,3547409),(856,14647165183078376472610),(857,230906032537662),(859,3514649),(860,3547417),(863,3547421),(864,14794739135668052885538),(865,1801475039548620854),(866,14499591248083033849922),(867,237503102304318),(868,3187043),(869,1139547611231617208),(870,3186983),(873,3350823),(874,247605539200120032794440384522),(876,19949416044135956002979846),(877,3350827),(878,508966138500808783),(881,2535600817311215543840439949131810),(882,14757656497436332810258),(883,8929061901821495361671),(884,14942313105852063088706),(885,5608490317826732245016),(887,79328026303971237401526926937509882722072114858573842),(890,3547447),(893,79172421165134),(894,3416379),(898,34896129493328814694398341399326679104),(900,3350845),(901,80273610948675),(902,80273610948710),(903,1089951383434608754),(908,3547457),(909,80273610948720),(910,2028448957264014187361744988487686),(911,702641815480746012),(912,1116972981198831736),(913,80273610948714),(914,136355885326525),(915,15052993570294320398402),(917,11806479192865622130736),(918,3724368744495445259213762556098501381221564482),(920,4169378540207890579470),(921,3023183),(924,3481935),(925,3514703),(927,3187027),(928,972895729361543322),(929,4722875441310490812478),(930,3383639),(932,316947410142773538019747749910),(934,3514711),(937,1585346241255637055),(938,3416411),(941,3514715),(943,916177787583101432530488442964),(944,68725584363582),(949,1099011914909311159),(950,100949254004974105169363023),(952,96768433111055),(955,309521583996834513706021339174),(956,1715928639545819174),(957,3449191),(958,3481959),(962,13318999627365622546498),(964,37783212016548400826384464),(965,3416427),(966,9335151499467107565724),(967,3481963),(968,36574286196931021798645777),(970,837771247530205330),(973,614074480255299951474533457968),(974,1094492917018550406),(975,2535600817008984084450777093382206),(977,64986625826348284874268807),(978,13688060632172052971580),(979,828762946549137542),(980,986380137682550918),(988,11622025295916583190588),(990,2535600817008984079946625629782072),(991,38690090862203211298308152),(992,9003105606939157643476),(995,1026919683100868776),(996,96718788228421268221132829),(998,1715941833081323608),(999,190773858123838),(1001,16376553650),(1002,508957341333971006),(1003,38689574245281106435366974),(1004,209465555796030),(1005,34714767393885933500583382057903757640672481845282),(1006,176480206962750),(1007,316947410474810426097557692478),(1008,316950433158366405036788400176),(1012,101167351906343),(1030,684627416971264024),(1047,990912328303329419),(1064,819735405792378934),(1066,837749804301860922),(1068,968379483135492160),(1069,65892213201722714138075195),(1071,80273610948686),(1073,963869287847886934),(1075,981864992377716826),(1078,133605831188693),(1080,133605831123122),(1082,284757342233196325944452268058),(1084,139104597278924),(1086,103366643826845),(1088,1135006073687965820),(1192,1094495120471548102),(1193,13429788191944845393964),(1194,1504246261309063238),(1195,1504264403250921542),(1196,196819561537603),(1197,196819561537571),(1198,9150233644884560453681),(1199,3383655),(1200,136349643227225),(1201,684613671397957721),(1202,4722789856972907184176),(1203,136349643309145),(1204,3449209),(1205,309521583996834513705014525977),(1206,119857237327965),(1207,5132053817913626334644123978662043),(1208,1657386792527921231),(1209,10335993991),(1210,38690090862203211029807160),(1211,13872496542763753201752),(1212,227057741840446),(1213,38689094494810157191938074),(1214,38690090862203211029659704),(1215,194072393007166),(1216,576512435256164414),(1217,9664512081),(1218,133606032556210),(1219,2028448957264014187371642338213922),(1220,316947410622438425180156444710),(1221,36574286196931022201487422),(1222,100615380738099),(1223,7505387898412236316570225952514146),(1224,37783101309060161110409278),(1225,136349643120727),(1226,235304079048766),(1227,702623118883528763),(1228,1585329197550338065),(1229,102266795728959),(1230,338961948955291499571501325361646370512925),(1231,18136064257745605194104854),(1232,911162559004888571988586995760),(1233,1020099166546584232057572409392),(1234,1094477525801844870),(1235,118209782169742),(1236,124806851911818),(1237,1135043461982617785),(1238,14020088512500382261301),(1239,837771247731761298),(1240,139104596893867),(1241,1139547611231568050),(1242,851266649557827642),(1243,15369437304),(1244,13023977845517972111420),(1245,963850593868234838),(1246,1134987380043858044),(1247,864791193812328511),(1248,37783396492987539472703513),(1249,11806492703664571375664),(1250,3514721),(1251,120410617757883),(1252,3449143),(1253,3383643),(1254,2892123),(1255,105565599572026),(1256,3121499),(1257,1134987379708313724),(1258,864771402066083904),(1259,2810167),(1260,16980418780),(1261,3449175),(1262,26599578134329822517215302),(1263,9150548936445525671993),(1264,1878064824006098994),(1265,1117010367546597430),(1266,2892119),(1267,3416445),(1268,7896075762191498395706),(1269,1117010361103884343),(1270,16309330098),(1271,14315123807345938333762),(1272,1139516821147631770),(1273,16980418748),(1274,120409073827982),(1275,824241204979908742),(1276,102814740168794),(1277,102816753819818),(1278,10335993995),(1279,12550586507),(1280,105565330718783),(1281,950362337122140307),(1282,284744949599716521441556217878),(1283,4722762847470978908182),(1284,37783101309053563637825553),(1285,1139547611231699122),(1286,9150283194377475915866),(1287,1585337443753320528),(1288,3383631),(1289,2892111),(1290,36574175471425633317494801),(1291,2842967),(1292,1121514518809747640),(1293,1139547611231748312),(1294,16644571265),(1295,1089990963436904531),(1296,1134992872366907451),(1297,8929061886975671803965),(1298,8929206021953145167936),(1299,1134992875118403645),(1300,13208413754460270542886),(1301,16309330130),(1302,2031745),(1303,869297544702107818),(1304,16711983288),(1305,102816686727315),(1306,842274297670213779),(1307,3481969),(1308,3383659),(1309,14429667463),(1310,3449203),(1311,3383667),(1312,986399381082292371),(1313,120410617364618),(1314,93695994050526330485137446),(1315,15200693644016407478328),(1316,874060931337305936670510252112),(1317,102816753819802),(1318,32342160285471894008897550),(1319,3122240455364105195389349438561857214248787978),(1320,85837127803408787347546131),(1321,113643749955256794804297784),(1322,10335928343),(1323,3416435),(1324,316949224343263289145656016946),(1325,8412701704141543784598),(1326,29922832695026112912244742),(1327,824250001340702771),(1328,13651153631026661179442),(1329,1135028616293875868),(1330,1116976274834137143),(1331,128107534688406),(1332,134706416558269),(1333,1135040155125456974),(1334,113643749973274493660758072),(1335,120960977617083),(1336,1878064273109434418),(1337,120410684416142),(1338,896342341883292443312474710090),(1339,14020102025498824900637),(1340,986406529451647123),(1341,113643749955255696299327544),(1342,53174251825758666165099982740552925240),(1343,13577380161131920097297),(1344,139104597278893),(1345,990912328639144083),(1346,76473708765686722736128212),(1347,94904919870141509616984090),(1348,1139547611231699154),(1349,7084297404314104045593),(1350,1103514963975757970),(1351,911200340408682802216799174704),(1352,4612109392530448465962),(1353,100615448510550),(1354,1089939837421527146),(1355,13577871088677286715472),(1356,14020088508102268911676),(1357,9298023766407791861824),(1358,9150449786876590481433),(1359,91819556847751),(1360,102816283836559),(1361,118211594076294),(1362,1094495120404332698),(1363,13577366650333239574576),(1364,864771402401628224),(1365,599229175598864247485581377675),(1366,7084252354570109820987),(1367,118211594215559),(1368,1134975281925840971),(1369,623986463087051632649960030267),(1370,963875878675734592),(1371,100615380688935),(1372,9150449853405299318936),(1373,9298280542513307254996),(1374,623980117444335092766927454350),(1375,105560834596928),(1376,9002983991055238496320),(1377,136903694680169),(1378,7084382990303103352984),(1379,1121530462936432840),(1380,16616688732438838669006218255830958086),(1381,119861331779735),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1386,8043744272225300602907),(1387,963870386017198219),(1388,9335151491769251102904),(1389,16913006721),(1390,1094495120471548054),(1391,133605830336595),(1392,1094498968963555482),(1393,1121530462063894697),(1394,1094498968359362743),(1395,7932924192899550199871),(1396,37783396492988639521259576),(1397,576512435524665406),(1398,38689094629935189986885658),(1399,133602608963667),(1400,562999986703908926),(1401,2028466290842674116885172300431366),(1402,11806479192865823457309),(1403,4722789856972907151408),(1404,120409141239986),(1405,13356005721448725102666),(1406,4722762843622621134918),(1407,2028466291749516060052333485178886),(1408,134702725243050),(1409,36574175471425634928361497),(1410,4722780864069048614938),(1411,32342123337931754699989009),(1412,1657386792527913033),(1413,118761685704775),(1414,12987084340326780493897),(1415,12987084355170590228505),(1416,228707009282110),(1417,4722929484506019119133),(1418,38689020824942297481789462),(1419,38690238436163497690366014),(1420,38689094494809606832078874),(1421,3357703783266551832602),(1422,38689094494807957900247062),(1423,37783101309060160976257103),(1424,145657470096019569166547312004427082432546),(1425,118761685926088),(1426,118211594485849),(1427,193521630543951),(1428,5030423855269815266256870741336081),(1429,9298248963432396005392),(1430,13208413754460270772294),(1431,3394597274164025352214),(1432,869295345343209638),(1433,950360688727310483),(1434,1121502422369616022),(1435,1139547611231781084),(1436,15638003879),(1437,76171514204266811861926055),(1438,7707932212443940492740863344738364),(1439,133603012305043),(1440,74961333870937287085834423),(1441,1139540462862344379),(1442,9298276039463033012434),(1443,4464634540575400067152),(1444,614076294751009676923738579007),(1445,101167352037514),(1446,106390195001528678133465167),(1447,106115422896285),(1448,12618523288958145331287),(1449,12322934004626561294410),(1450,1612380482799722594),(1451,827009236169686802115452338255),(1452,1121530462130938039),(1453,120960977158227),(1454,2353044272575195520487022754652223),(1455,100949106390483070995275783),(1456,118211594363033),(1457,4464634533977927442488),(1458,1540278906819895321),(1459,1666466560019808338),(1460,284758853980834210783664201807),(1461,120960977551547),(1462,2535581007851665260734022372622370),(1463,13577366650333239771215),(1464,9335174022963339559112),(1465,118761685434451),(1466,563001634830377008),(1467,3039579),(1468,118211594076231),(1469,104579868404601372392775759),(1470,15827882927678319951952),(1471,118761685926041),(1472,118761685459027),(1473,1139536064882999453),(1474,38689574240775857406337094),(1475,15385161086953331720284),(1476,113652604392412726822567977),(1477,114852675792886373922201692),(1478,118761684885575),(1479,8377170021389043361204896317169738),(1480,8929206035155875692742),(1481,842264949606695046),(1482,4605259070036403376382635194481843891018940450),(1483,972895730301067417),(1484,1139544311555596466),(1485,12322848430735546228806),(1486,1089973376486105243),(1487,67963555842068352477073370509482319890),(1488,6937420966373282454330931436748870),(1489,138546787311687),(1490,13318999609771288756258),(1491,4612208484366902853661),(1492,114852565094406983399596124),(1493,576512435524599870),(1494,534854176828931903333271257224),(1495,1139516821147566234),(1496,11693362448919271199038892560811713239319258349602),(1497,1089975025887764626),(1498,8929066404872709161106),(1499,846779545692643467),(1500,15200693613227263066160),(1501,8929215044004330766538),(1502,38690238436155800974508092),(1503,103367400792108542938767439),(1504,1000289707586632952700958212130),(1505,111225898334040836526440525),(1506,1666447868389384242),(1507,990912328236220554),(1508,1094477526137757862),(1509,4722875441310759247934),(1510,297137346941367964621597106216),(1511,1121502422705299632),(1512,4612172458869559615517),(1513,8929061901822569136274),(1514,11806749443478283337776),(1515,120960977551443),(1516,1121521666105204940),(1517,96718788498638895332155448),(1518,1441220604597854256),(1519,1139547610493149365),(1520,123314123368387317909225538),(1521,1139547609687875765),(1522,8929215044004330766411),(1523,8929070911221921120426),(1524,38689906390261073732845630),(1525,316947713149059253364725530686),(1526,842273746773524627),(1527,968376736504135827),(1528,1135041812513849533),(1529,1855553421529808976),(1530,32342123337931752686698513),(1531,38689094629935190389637146),(1532,76473745663678469782593736),(1533,32342123337931752686624782),(1534,76473745663674071132086487),(1535,120409141239978),(1536,1094478076094898330),(1537,1914087023150121030),(1538,102816485294234),(1539,626472924476854018960980017339),(1540,869297544769175725),(1541,15638003889),(1542,136904768422005),(1543,13208765036330985783399),(1544,139104932790485),(1545,921139219441970303187357958226),(1546,12987084350772543717393),(1547,1121523865060548665),(1548,4169450601101067157521),(1549,101716235460750),(1550,14020088512500852293692),(1551,118210788769875),(1552,118761685459015),(1553,103366643572779),(1554,995415378108162204),(1555,123616834470152191827386402),(1556,282280554205729115229634494482),(1557,1612398074985767010),(1558,297140974714950986839901093940),(1559,4237315833064303522959802078134545244209348674),(1560,1094493471136735379),(1561,1121529913046393045),(1562,1094493471136465043),(1563,851282596369686674),(1564,101167352135833),(1565,1094477525197996179),(1566,423374102792110105),(1567,13355924648406880313355),(1568,1089990971155439762),(1569,15200693644017212915800),(1570,38689426653311919091998742),(1571,84628054112583101765001223),(1572,88860217178770492046499846),(1573,1012671525831125987456742391842),(1574,15906545836),(1575,13023977838920633810992),(1576,38689795660254836148273169),(1577,12618090910408166268950),(1578,8965964399367460831366),(1579,27808651550416138681237526),(1580,101167352037427),(1581,1139547609419415733),(1582,1139547609687883957),(1583,264950301641537240492568870991),(1584,15975159623998677270554),(1585,1139544858761240749),(1586,138548934844507),(1587,106115220611121),(1588,851281496925184150),(1589,1135041812513890484),(1590,1121523863249158325),(1591,8929061902373466046630),(1592,113643491664796120766554137),(1593,104575551798932480008347677),(1594,972895730300936330),(1595,103366643630219),(1596,1089987120784113843),(1597,1139547611231781052),(1598,460557220408243577193033564185),(1599,133605831155925),(1600,120406792102030),(1601,981904030141407378),(1602,120960977551507),(1603,12655042961844489355320),(1604,38689094629935190389702730),(1605,27506309415048039130251290),(1606,1094478076094881962),(1607,842273196279382070),(1608,508955141706694670),(1609,1094478076094660755),(1610,114852675792886373922201660),(1611,134704335896755),(1612,1121529913046163637),(1613,103366643761299),(1614,663569),(1615,13651113095330943262770),(1616,136347495833681),(1617,9335174031210079281335),(1618,100949106390486919353589774),(1619,9298023808193931870364),(1620,9298023808193931911324),(1621,1103483076057931942),(1622,6899906535768877908119),(1623,98416425255046),(1624,8966135548799832473746),(1625,9187311815255613735056),(1626,114852675792886373519163437),(1627,986406525961658502),(1628,111225898279992691517685777),(1629,1094498968963571890),(1630,1094498968963571893),(1631,1504264403250921486),(1632,3357667750071486357530),(1633,8929034874177625145458),(1634,1026926829993599111),(1635,8412584591307698479250),(1636,6973707026161065902218),(1637,837755298839748666),(1638,120409074057386),(1639,1441187619047702584),(1640,120410953179307),(1641,981886985562701887),(1642,6715407569834457809030),(1643,1116978479696125980),(1644,38689869393186286190911514),(1645,193519952724031),(1646,103366643630223),(1647,102815814008966),(1648,846779544618811526),(1649,103366643761291),(1650,133055739748507),(1651,864790096045736000),(1652,7084391996402309595200),(1653,1117012564556595289),(1654,9298276039463032791218),(1655,76167639874526202101874748),(1656,105562915332160),(1657,1860043827621675046),(1658,623986462644419845774100840508),(1659,102814606057614),(1660,153824246902122092289668271055942927532049),(1661,824250001677009043),(1662,19109822912278910582534009236425588762),(1663,102266997907591),(1664,76473487157030168680571050),(1665,995415378779332754),(1666,96768433111175),(1667,864749958434742336),(1668,856712539572851272602679246874),(1669,139104597016748),(1670,139104597016747),(1671,139102516641963),(1672,475401317208923957865987940378),(1673,819718361281486902),(1674,75264598406562216347639958),(1675,102816753819825),(1676,105565330948159),(1677,968374534997622918),(1678,118209782366343),(1679,1139513522210095274),(1680,31133086873890276648296462),(1681,105565330915391),(1682,7084369478404239851583),(1683,864791194482761756),(1684,66195809891357351215808575),(1685,981890284097585215),(1686,1135012671428460607),(1687,864791193677455376),(1688,1099011912359174291),(1689,93469830946951),(1690,136905573728423),(1691,111225898316026438285582384),(1692,1139516821147680944),(1693,50583440990263),(1694,9335174003719671251113),(1695,104576031423286146071388186),(1696,990912328639144093),(1697,73148055839996933675049160),(1698,139104060145757),(1699,16617053857904990317674203731435069449),(1700,423388948413816894),(1701,34760011924705551143452694),(1702,9150422813659485626426),(1703,886453928013460644045013712902),(1704,120407731691654),(1705,133605830836307),(1706,102815545647238),(1707,136353804386393),(1708,2776776291823557946308310136388623465377317006),(1709,117657945448526),(1710,1103488023927365799),(1711,15200693639618629533776),(1712,128107601912018),(1713,1670892643272114214),(1714,83569997979735),(1715,1089954680358510679),(1716,16309174450),(1717,9298280542510085734567),(1718,136904567341208),(1719,846779544618852486),(1720,963875885588070463),(1721,12214476854),(1722,4612208487667115458589),(1723,38689094508322055585660957),(1724,828762947891355783),(1725,381316665186771015496408490001),(1727,34759975017706604103704602),(1728,10334953487),(1729,381312131678022446741832851473),(1730,120410617364573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2424878,get4 s2424878 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2424878 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac165829f1739 0x8c40b482cc973b 0x1aa6bec03705fe 0x187c6b5406b8a3e) (w 0x2e7407980ed036e 0xbfc4db832118de 0x187e1528633006e 0x1d4c5cecc9d1001)) (q (w 0x361e338866f0ab6 0x130441d8ba71211 0x19c46c387630e8a 0x3dc162860308ce) (w 0x362601b80410196 0x250c1fd876d1231 0x196c67a8cef1276 0x1d8c508866f094a))) (q (q (w 0x35446c3876513ce 0x5ac1658c971546 0x2af42b481bd1b12 0x1814152861f0c3a) (w 0xdc17f80410642 0x5c40bb8d7d068a 0x31bc63f84f68c3f 0x16a416681a101ee)) (q (w 0x192420285691a6a 0x5d430f8abd96b2 0x2f3c01b82ff0642 0x21d4465461f806e) (w 0xe1445f861d082a 0x5ac08c81571aa2 0x231c4628231037a 0x2d438288ca870b)))) (q (q (q (w 0x33c404082770e0b 0x325c673820f0466 0xe1416682cf0606 0x2a8a1c2c2a5118a) (w 0xb2c1668c97037a 0x1041c288bd0086 0x187c45d8321006e 0x34d41664385871a)) (q (w 0x22fc2398cfc99df 0x17f408c8d511196 0x8c40de82c102d6 0x231c2b48037035a) (w 0x231402188bd07ae 0x1c1267ac38d1176 0x33c404082770172 0x33d416782330e0b))) (q (q (w 0xc0c45e8ce7041e 0xe14677804305f2 0x187c46280370082 0x4b445f4385871a) (w 0x16dc1aa8415106a 0x1d2c350878f065e 0x16f423384bf0e9e 0x26c414088cf0bf6)) (q (w 0x8cc08c80b503ca 0xf5c12a870502d6 0x33d445e8ce7059e 0x33bc02182f90606) (w 0x232401b80410ce2 0x231c46285691176 0x33d61c6861f0642 0x1ee633787b9065d))))) (q (q (q (q (w 0x4b445f84551709 0x16f43dc8355106a 0x8441408c7b119e 0x8cc08c80b503ca) (w 0x339c1eb870502d6 0xbe41818255117a 0x19bc16682cf0086 0x22ec46480370082)) (q (w 0x187c19088c7118a 0x33d43028385071a 0x26740948834870b 0xdc0de80b50322) (w 0x354c46547b9871a 0x22f41eb88751916 0x10543dc82cb0086 0x5ac08c8d51117e))) (q (q (w 0x33d41c28231037a 0x15a445d80370082 0xe3430f88c7118a 0x144428b8556870b) (w 0x104338866f117e 0x2d4c2068415071a 0x1d1439c876302ca 0x22f41eb84c30e96)) (q (w 0x231c1c280cb01ee 0x187c46488bb118a 0xdc1c680410ce2 0x160c2b08bb0870b) (w 0x145c25f874b0efa 0x19bc28a851108ce 0x22e442b80410ce2 0x103446283d70b1a)))) (q (q (q (w 0x22ec4638415117e 0x33fc5a4461f871a 0x27540de80f31696 0x187c3dcc13b026e) (w 0x233401b8415117e 0xe3419088c71176 0xdc1c687b88c3f 0x28445a947b98642)) (q (w 0x17ec30289770f76 0x21d464588cb08ce 0x10408c87b9117e 0x23141eb8569119a) (w 0x21d630f838d1176 0x130c3a5873916a5 0xf5c02086710196 0x26761c688bb118a))) (q (q (w 0x5ac1188705059d 0x10430f8875133a 0x187e1c688c5006e 0x119c45f8b1b1069) (w 0x2a8c08c87b90252 0x8c40de816b15ce 0x22f402180f7059a 0xe3401b80410c3e)) (q (w 0xe141c688c90c3f 0x1ee669088048e0b 0x29ec43ac8f5120e 0x19bc6c3876712d2) (w 0x2d2603983850082 0x2e16288852f1275 0x25d4206890f0c0e 0x210c2308c9100d6)))))) (q (q (q (q (q (w 0x1ff449b88ed11fe 0x19bc5a4891d1272 0x1cc1c280410ce2 0x2d260b3870502e2) (w 0x59407b8d7b1205 0x2ec622b80370082 0x2e400781371485 0x2ec41678bd31917)) (q (w 0x211c4008b071226 0xdc190817102ee 0x24f449a88f10e0a 0x2e5424c84be9923) (w 0x10c31f890307ae 0xb343a2896905a2 0x115c5d887630ece 0x19bc0bb88011b0e))) (q (q (w 0x1c1401b80410ce2 0xe144a388dd10e6 0x20c38d4cf591e2 0x32442f38cf499ff) (w 0x130a648c935127a 0x19bc1eb858d190e 0x1c843868c878ce2 0x32c0798a9310be)) (q (w 0x5267ac0370082 0x217c406872100b2 0x27143a940598e1a 0x19bc2c686410f8a) (w 0x42401a81968f8b 0x1a5419780c1069e 0x33c35c86a1172a 0x281c3b7876300ea)))) (q (q (q (w 0xf5c2308d8710ea 0x241c40289411096 0x21ec470892b1052 0xe14020866f0f8a) (w 0x205c50a87f29a43 0xe143388d2111ea 0xcbc1aa893a9a43 0x1dbc30286a11a1a)) (q (w 0x210c2308d8712ea 0x7f469089390ffa 0x8cc08c81e503f6 0x16400b808302d6) (w 0x19c43378bd30bce 0x32441c280410642 0xb440bb817502e2 0x95438283a70086))) (q (q (w 0x2d2202cc037059e 0xfa401e816b0816 0x1640058277016a 0x5dc2318c91059e) (w 0xdc17d85a705a2 0x1c140ba804309f2 0x3b467a4059870a 0xe1401b82d100b2)) (q (w 0x5a466440599922 0xc8402c82cd075a 0x360a02cc705006e 0x1fec47583d708c2) (w 0x2d263e38863123a 0x1a42622c66f1889 0x1a2436e8cf58b82 0x240408d858d05d2))))) (q (q (q (q (w 0x23ec40c883b120e 0x2d7c622886111a6 0x1302690c0410ce2 0x23942c68b4715be) (w 0x1d141978d2111ea 0x1dbc3b186a11422 0x1043388d87193a 0x1154622432f870a)) (q (w 0xcbc3f987f515bf 0x145c597432f8082 0x216c28a851108ce 0x348602088ed11fe) (w 0x1f1422a8c45120d 0x1f1453d88f48f8b 0x19bc6c3876712d2 0x2d240e0832e8f8b))) (q (q (w 0x95414d8281068a 0x1f1416882c9075a 0x5ac4d380cb1a42 0x79402f81f500c6) (w 0x3c02280810466 0x5c40ba817700b2 0xdc02083211922 0x1662b48705070a)) (q (w 0x253a0fac6ad0025 0x240a197c93b0b1a 0x1ab633888f1194a 0x1c140bb84550df5) (w 0x1bee3828177173a 0x15448183d70ddd 0x48c58d851f08ce 0x6f40d68041160e)))) (q (q (q (w 0xdc49a88dd10e6 0x2b9c03986ac8ddf 0x1bbc489813702d6 0x3c04b80ed11e2) (w 0xdc02c8935037a 0x5dc4008171108e 0x1c142ad87631422 0x1bec338866f0082)) (q (w 0x35445d8816a8d5b 0x11d402a89028f8b 0x48c58d86ef08ce 0x10447887c51226) (w 0x200401b8935037a 0x211c356871b0102 0x5c401b8059037a 0x11d637d870502ee))) (q (q (w 0x1ab6076800f15cd 0x287c09b8d8311d9 0x1d1425f8a290ffa 0x19bc2ad876312be) (w 0x181c6ba46ef8ce2 0x1f16020867106aa 0x1cc223840d170a 0x1ac487813702d6)) (q (w 0x3b448e88ed126e 0x156c3b18a11006e 0x29ee338866f0082 0x239c47b852f0cc5) (w 0x23cc2dd806b0f8a 0xf5c30285df11d6 0x1bbc53d89770b1a 0x1d9c4b48769146e))))))) (q (q (q (q (q (q (w 0x19c433780410ab6 0x2efc5068d828ddf 0x23d4402894b07ae 0x102c00786ef1272) (w 0xf42d3846307d2 0x1d1427c81b702ee 0x6f4356855b0ec6 0xdc382817508ea)) (q (w 0x1041c28059035a 0x1bbe37d86710cde 0xf5c25f8aef0b11 0x104338893911ea) (w 0x25d430287d2941b 0x2cfc13b82d1141a 0x1d8c4af87450dde 0x1640d680370ab6))) (q (q (w 0x19c43378041070a 0x104c4a946ef8df6 0x1d43c98561088e 0x2cfc52e830d120a) (w 0xb4417482070dc6 0x2d7c2c285e50bbe 0x16345148b0307a2 0x241c3fa8c7112ee)) (q (w 0x23ec40c88ff11ca 0x25a4377886111a6 0x1d9c508895f146e 0x1ab42ad87630ed2) (w 0x104338866f012e 0x1640de81ad070a 0x1c140bb8175006e 0x52a209c4750df6)))) (q (q (q (w 0x182434a8727086a 0x15cc4dd8905008a 0x124c6a889a6886b 0x134457384a70102) (w 0x1bbe0de80f71546 0x23941e88b5f0869 0x1bdc12282f30dde 0x65c18686a50dbe)) (q (w 0xf3410381c90522 0x256c2f285df0c82 0x28dc4b48a2912b2 0x15cc35f8a1112be) (w 0x1dbc3b187690ece 0x19c4337855b168e 0x6b41c8838d0082 0xe462c68037037a))) (q (q (w 0x2044d38d5110b5 0x6f438688ff11da 0x5dc0b8803700b2 0x2ca448b44358e0a) (w 0x269c69486df88ce 0x201404080f71546 0x10d41c88721120e 0xdc02c81bd070a)) (q (w 0x1bec382817702e2 0x245a1c8c41308ea 0x311403580cb0f52 0x1c8447a894b0102) (w 0xdc0de80411272 0x1a5406784c08def 0x217c0cb85e9008a 0x724148881711e6))))) (q (q (q (q (w 0xf5c1ee8573040e 0x177c320895912b6 0x28a44bb85850bca 0x1d14338866f0b1a) (w 0x1da451b876312be 0x4522f4c76712d2 0x24ec6a8816b16a2 0x20403587c5121e)) (q (w 0x17a448e870d126e 0x19bc2ad87630e8a 0x6f40d680410ce2 0x13e420586f7006e) (w 0x169c1c884b907d2 0x5d40de803d070a 0x1bec01b8059036e 0x1c140bb846308ea))) (q (q (w 0x21b43e0406b8826 0x23ac47b86630a5e 0x157c0e485bb0dc6 0x19041e983d70c0a) (w 0x256c2c285e50bbe 0x1634514897712b2 0x31ca1c8c4b90cde 0x21e338851f010e)) (q (w 0xf4e241852f105d 0xd546ba86e30b2d 0x243c6a883d31276 0x24740208671010e) (w 0x21e43588d91236 0x21c2cc83cf08bd 0x23b43fe8c7107b2 0x25a41c8870d1042)))) (q (q (q (w 0x28444e5895f146e 0x156c3b187690ece 0x6b402086710cde 0x1ac20984750df6) (w 0x169c23184f90816 0x5d40bb803d070a 0x12e41f481b70e0a 0xf601b8059037a)) (q (w 0x445e88155129d 0x1594160826f0b56 0x257c3b98a0d0b12 0x33c3b186950e8a) (w 0x31142ad801915fa 0x23d443a804507ae 0x24b449c87211052 0x12e401e887b11c2))) (q (q (w 0xe1402086710cde 0x1640de81b7035a 0x1c140bb8175006e 0x1ac2f384130df6) (w 0x2a8c24286de807b 0xdc483880501ee 0xe460aa8010810f 0x16f400881551231)) (q (w 0x2c6c1fe890d1222 0x269c233826f0232 0x3dc55182cb090a 0x6dc1c280410086) (w 0x1c140b88059037a 0x20401b806b08ea 0x2242d5844687a7 0x29743ba814b0aca)))))) (q (q (q (q (q (w 0x17941e88207061a 0x28dc5af8a290b0a 0xba435f8a1112be 0x1dbc3b1876905e2) (w 0x1fd42ad86dd1606 0x234c47d881911ca 0x19bc02283d310c2 0x5d40d680410ce2)) (q (w 0x21c2c685e70df6 0x1c140b8817700d6 0xe1401b8059037a 0x11d4209803d086a) (w 0x26ec5498ae680d7 0x6f4209803d00d6 0xe4201ec03700b2 0x1bbc42689f704de))) (q (q (w 0x1b8c07b82cb0d5a 0xf341eb83d11076 0xbc43b1895f1452 0x156c5a386dd05a2) (w 0x210c41c858d1606 0x212c41b882d1012 0x1bec23a803d1082 0x19c4337817102ea)) (q (w 0x6b438283850082 0xdc02c81bd036e 0x4240458152807b 0x1ae03a869480b3) (w 0x167a043c077011d 0x19c0a94089974a 0x2d2c0de818c8117 0x54e28f8bf68297)))) (q (q (q (w 0x1fca178c38d1175 0x118422a82f104a2 0x7d40a54385807a 0x192414f821883eb) (w 0x24dc2c6894a8433 0x24cc2c689408723 0xba61748a1487a7 0x331400880130e19)) (q (w 0xbd41ecc24d0492 0x1c821f4c91d118a 0x24b400680110026 0x92417a82ff07fb) (w 0x125c32b440b83b2 0x2e544f384bf0932 0x16f43cb87990e8a 0xf5c46388cf154e))) (q (q (w 0x2f4c45d85e718f6 0x19bc4ea81bd01e6 0xdc02083210ce2 0x22e442b8385046a) (w 0xe3401e82170426 0x148454c88c68827 0x4ec41a88bf06aa 0x10d63cc89e70252)) (q (w 0x5ac032840d1339 0x117e1c68043117a 0x31ec4658bbf1175 0x4ec21a88bf119e) (w 0x1043cb874508be 0x104c10b82150426 0x339c1068cf107d2 0xf40ec803705f2))))) (q (q (q (q (w 0x10d61c68043117a 0x2f4c4638c7b1535 0x85c1098321044e 0x76401b82f919ce) (w 0xe1421a85e3071a 0x10d6337803d046a 0x104c21a816508bd 0x10c45e8cf107d2)) (q (w 0xbe46738215041a 0xf41c681d9006e 0x89c67d816a8827 0x233420980ed0452) (w 0xf401b838d0816 0x233c30e8cee8453 0x232c2618aa70196 0x284423989db0f2e))) (q (q (w 0xf5c3b689dd0e6e 0xdc1c680410ce2 0x10541c2803d046a 0x2a8c64b8d348817) (w 0xb2c16681bd0827 0x10d601b832101ee 0x10d445e840b118d 0x23141c688bf05e2)) (q (w 0x3b40b542f1871a 0x2d2c0c682251aa2 0x894005814a844b 0x24c21f8070844b) (w 0x10340328511042a 0x5ac01e8223133a 0xdc09d89a7117a 0xbc4112838d0102)))) (q (q (q (w 0xf401b838d119a 0x16f460c40718452 0x19c43fe893b1266 0x24e01e82350082) (w 0x89c1648d591579 0x5ac071800f0642 0x4ec4db8171006e 0x8a401e80710102)) (q (w 0x24e462288f4842b 0x5ac0658215120e 0x104040813b134e 0x7d210ac385006e) (w 0x5941664225925a 0x89451881f485e3 0x8a401b821503eb 0xf4038824d0492))) (q (q (w 0x8a40fa8036842b 0xf4038824d0492 0x17942c5821883eb 0x19bc2ad8769146e) (w 0xe1411a80410ce2 0x7d45188011006e 0xf41248229049a 0x7345e6421980e2)) (q (w 0x28dc52785e511ea 0x1dbc3b4842b0d72 0x281c60c81231982 0x2ca442584691332) (w 0x245c414890702e2 0x21ec470892b100a 0x32c07180f70432 0xdc02086710cde)))))))) (q (q (q (q (q (q (q (w 0x1c41288385046a 0x7d40228215007a 0x11cc02a89068433 0x240b88b2908ce) (w 0x85448b8251100a 0x24b4008826f1296 0x1c412681f50492 0xdc10c82cb007a)) (q (w 0xa7c00842158452 0xb2c10a8a311a6a 0x9340fa8219059a 0xdc11480710492) (w 0x89c1664071807a 0xf41d5803d006e 0x7d603886330c3e 0x85603886330c3d))) (q (q (w 0x242210cc2270079 0x336a112c9050c0e 0x19bc2f287a1138a 0xe1401e82350082) (w 0x216c20e8ad88083 0x5c40b28d210126 0xb2400883a5053e 0xfa4386891d11da)) (q (w 0x3cc07680cb071a 0x94401b81f501ee 0xf410a824d0492 0x1c4020858d0432) (w 0x1c620a85b88083 0x24e338866f02a5 0x24d20a9c0430595 0x94440088f11762)))) (q (q (q (w 0x10401e838d1192 0x7d41d582cc83eb 0xdc1c682271192 0x2d8a01bc041007a) (w 0x6dc163403d89d2 0x7d6057833e8083 0x33b210ac0eb0595 0x14ac5b1421984ea)) (q (w 0x1de432c422989d2 0xe1633785bd0ac2 0x24b449486071261 0x274c3038cc2871b) (w 0x3400880130e42 0xb0419e43a5871a 0x4c0c943e98466 0x102e2ba800d0022))) (q (q (w 0x63221ac26b0f8d 0x28bc008845f8026 0x9246044469845a 0x200c22c88f288eb) (w 0x252430389448907 0x212c290891689f3 0x28bc10f83ac8abf 0x80436a459786ce)) (q (w 0x169e36087068403 0x17a6187824d0759 0xcfa30fc58d0c79 0x1b62356c13f1482) (w 0x12142fd46d983fe 0x1b8e242802c8dbf 0x3052377c6050dbd 0x2a9a37bc6710cde))))) (q (q (q (q (w 0xdc421a46fb946e 0x155a382c3430682 0x9d419e470788e2 0x6ec21a82ca8ef3) (w 0x14fc553402b8056 0x1ea661387268f33 0x2962315c62b0cc9 0x11e434447c58cde)) (q (w 0x19c43378b0e905f 0x159c672866690b7 0x24c6285848e90eb 0x342c3158c4d0c59) (w 0x13a423089748c5b 0xa8e151862c933b 0x19c6338866f1339 0x35e24cec2231a71))) (q (q (w 0x2bc1a14027804e 0x2906139833c941b 0xe16303858d0709 0x296631682170c55) (w 0x361252ec0f10595 0xccc1d64a7b88ce 0x19d43ec8c1c9537 0x11f61eb847c957b)) (q (w 0x2b663248c6b0c9d 0x17c2573c25f0571 0x12ac01647a58f4a 0xcfa317cc6b0c5e) (w 0x3d43754aef86de 0x3cc40646eb8972 0x4c4064b0781da 0x207c006881f0022)))) (q (q (q (w 0x4400687229653 0x326a5a4c9210026 0x340c74b5183e6 0x3442f4b858026) (w 0x2e5647580130022 0x16825cec61d0c91 0xdb419e47858f0a 0x2ec61b68664974b)) (q (w 0x137462989e50aa9 0x19fc5d5455581aa 0x19fc2748aea979b 0x219a5fbc0c51022) (w 0x2602604c71f0a3e 0xdc5224c158cfe 0x31360088014948b 0x44009800d0e19))) (q (q (w 0x4c6614c6b923a 0x296e2428a5a98e3 0x3246200840512a1 0x325e01b86770ce5) (w 0x2e624bdc03712f5 0x3b40a54cc384e2 0x15ec2bb864699b7 0xf5c20a893299db)) (q (w 0x2bda67dc449088e 0x28cc0a54af785ba 0x2ae60d28ab89a43 0x34a633b84590fc1) (w 0x1ba26a8c719199d 0xbbc6674d538a46 0xd6e1ac835a9ab3 0x1ba25e1c45b1785)))))) (q (q (q (q (q (w 0x1eda6bac4e109ca 0xa4c30c8d79984e 0xe74320863d09c2 0x30542df8d748527) (w 0x35d63398a370bbe 0x35ee125824f10c5 0x35f629385230e4d 0x35e61488d790c2d)) (q (w 0x354a586c4e51619 0x39c1664d538a4e 0x361e2f38c6e9b07 0xc3200fc01f0369) (w 0x2a0a0dac2e105ae 0xc9c2c242d78916 0x180a170c58d165a 0x16d2193c2771666))) (q (q (w 0x14742ac4a838f1e 0x2a64295883a9667 0x30e26c4c34506d6 0x2a0c64b4c398222) (w 0x31843634a838b7a 0x362e2c9858498c3 0x1f2c6c6c0c512f1 0x123a6c8c6591b1f)) (q (w 0x141a438c60310e2 0x65a2d7c65d0b5e 0x6b41194d939aa6 0x11842958baa9b2b) (w 0x28dc64b4d97818a 0x1884184864a9b33 0x19dc2308b329b37 0x365e33b8d969667)))) (q (q (q (w 0x240a6cec1711075 0x5c43fa883b1b2e 0x367e452803702ee 0x240c64e84a11201) (w 0x22f40b987f51b43 0xb6c3ee8cce9b47 0xdc0628da31032 0x22f41a6867b1116)) (q (w 0x218a3eecd9f114a 0x35121c0c37f0702 0x27142f185590b76 0x1c5638a8717146e) (w 0x25e26cfc45b0f51 0x1a144814da3806e 0x369e28f8c729b4b 0x1a426d4c4990c35))) (q (q (w 0x158447f46cd8d9a 0xe0e10d83829b57 0x143c5e2c6051789 0x36be30e87d29b5b) (w 0x1fd461e82431205 0x5b440c816f018a 0x178a6d8c8bd1116 0xdc5434db388c2)) (q (w 0xdc1218d76950f 0x22946d8883b1206 0x5cc3fa80c5117a 0x36de06286c69b6b) (w 0xe0c59b4db9806e 0x1c646dc43839b5e 0x36d440c82db073a 0x20ec1a580371116))))) (q (q (q (q (w 0x36c645e88a51b62 0x36d61ce8d8d0e21 0x2b5451e8dad0ccd 0xdc4bd86b30232) (w 0x36b630e866695ab 0x36966d88da51179 0x2c0a6d8cb2711c9 0x23fc4728db988aa)) (q (w 0x241c17180c51206 0x369444581751032 0x36f633e861e9b77 0x924431837718b9) (w 0x147c5d54c5d849a 0x6c415f4dbf806e 0x46c34b80d111fe 0x241412f8a87023e))) (q (q (w 0x138c29486cb0e4e 0x1bf44e484d509ce 0x2c4435989811756 0xdc43088fb11a6) (w 0x5dc40c87f508c2 0x218c41d8175061e 0xd141bb837b06fa 0x2426e0c9030d06)) (q (w 0x14a40a4834f19f2 0x3fc35584e709c6 0x19cc4c08bab15aa 0x218447d88d3163a) (w 0x118441d8683006e 0x36b4482825f1206 0x1fd4431881903fa 0x5c40ba82d10612)))) (q (q (q (w 0x37041d681770bd2 0x36ec62e888b018a 0x22943ee89091b4a 0x3fe2d186508123) (w 0x17920a4c5690bf5 0x11845d546ab959e 0x31434181770fea 0x24428b8903006e)) (q (w 0x1682048c8a51b4a 0x16862c2858907e2 0x154a2b2c5650b09 0xb445ce47dd89ca) (w 0x36a42fa4ad58b16 0x182c2f84c5d8be2 0x33e63b981970ac6 0xf041e2886d16e1))) (q (q (w 0x369605c827a96e3 0x13ae362875109d5 0xcb419480a11851 0x5bc55940a1806e) (w 0x24043fa84550b7a 0x24240628da111ca 0x1d4645e8903114a 0x2ace69a829f1675)) (q (w 0x2592614c5610be9 0xa4c1d04da1868a 0x1a1c38887bb0527 0x36ee06e89ba9b53) (w 0x8e41a386cd05c1 0xe841ce8561047e 0x1acc3888da90ef6 0x23ec47f858d12f2))))))) (q (q (q (q (q (q (w 0x244155803710c2 0xb8645289070d0e 0x1b2c5ce84051815 0x36b42028b829817) (w 0x192a6d4c6cb173a 0x2f7c31485a9080a 0x2bac22d8be097bf 0x96c26a830d1302)) (q (w 0x7f42f88be90c9e 0x18142c5858f0b22 0x6dc69a858510c6 0x23ec4698c6f035a) (w 0x295c482809110c2 0x23fc359877b1622 0x2e625f0c8a5006e 0x127c30c4dc184de))) (q (q (w 0x173a30cc63d0c82 0x14cc3e0442b8856 0x173e30e8b711b5a 0xbb41738d751781) (w 0xb8422a858d12ca 0x234c48188ff11ca 0x1a1c01b886111f6 0x268a5e0c907114a)) (q (w 0xb8422a89790732 0x1a1c01b890311ca 0x194c5e08907114a 0x3682170c0c51202) (w 0x2f0634388a5006e 0x1e5c5f086290d55 0x36a448289791b56 0xe841a582d11076)))) (q (q (q (w 0x23f45e08715073e 0x11544528687006e 0x1b742dd8bf88d57 0x1f0426a858b080a) (w 0x18745b886cb173a 0xdfc18181b718de 0x240c04888fd0702 0x36ac3148be086ff)) (q (w 0xb44482864b0703 0x145c26a839d0706 0x25e45d589810e22 0x22944808687006e) (w 0xdfc1a2890308aa 0x314170856911ca 0x24121bfc751117a 0x36b433382d10702))) (q (q (w 0x2eac3888517073a 0x2294343803712f2 0xe0e47e85ce8703 0x309c2dd8b090e4d) (w 0x12741a384330cd2 0xe043cb878b0a2e 0x36ac5888bab1302 0x23ec469890512f2)) (q (w 0x2294343803710c2 0x2b544b8438191fe 0x1da438c8a37073a 0x20ec593834b0ede) (w 0x36b41c185bb0a2e 0x1aac1bf838118f6 0x15a448188e508aa 0x240434388a5006e))))) (q (q (q (q (w 0x22f43a882e1018a 0xa6c15082c885c3 0xe061e8858286ff 0x31ba0abc1570a1d) (w 0x181c4264383836e 0x32a41a045cf9092 0x253c28e89168d57 0x1d460fc8bb68e2b)) (q (w 0xcfc1a1820f0715 0xebc1d984c495ab 0x2ede11e83a096e3 0x169c1b24bc185b2) (w 0x169e28e865a86cb 0x20e25f0c4d5022d 0x168c3274bf986ba 0x281a6d0c3cb1aeb))) (q (q (w 0xf3e1e784d908a2 0x20026e1c409007d 0x327664e87f308aa 0x155c23084db128d) (w 0x11c437b4dc58ab2 0x13744094dc78a56 0x372e22b88e69b93 0x37362ab855b0a3a)) (q (w 0x1924257840509ed 0x14743a44dcf8c96 0x2ef628e8bbc9ba3 0x4065328101101d) (w 0x29965328a9d1025 0x1f0254ec0111709 0x33cc3b147c18c3a 0x33ce5158928970b)))) (q (q (q (w 0x261a638c92918e1 0x374e26c84d70a52 0x3756593853f12e1 0x2a605484b70191) (w 0x32622a8c4f164d 0x12de4a4851d1225 0x313e403851d0fed 0x375e423835d1291)) (q (w 0x376629485250e4d 0xecc46a87d711b5 0x15cc2b7863a9bb7 0x3764625839c9bbb) (w 0x1d5421385069897 0x377e28d8b111756 0x2bba6f0c19310e1 0x35f26f1c011086a))) (q (q (w 0x4c6264de586b6 0xa7c3e34c4d801a 0x37a600483e69bcf 0xbde17b826f0429) (w 0x19626f5c3f51859 0x97c4bd4ded8522 0x1a3c35d81249bdf 0x211235dc0a3024b)) (q (w 0x11443ee4df1882a 0x28443a2847c8fbb 0xb7426d864088fb 0xf5c2c44df38d0e) (w 0x37de138833e9beb 0x37e647785bd11e1 0x37ee44482dd11e9 0x1c7a6fec2d30619)))))) (q (q (q (q (q (w 0x37fe008800d0026 0x380626c84511301 0x4400680130e35 0x35de3438d769c07) (w 0x242c43288d5130d 0x248c46e89869c0b 0x14744884e0790e6 0x2e44d74e099286)) (q (w 0x20d2705c5fb0bfa 0x30446d049b5936a 0x144e28b85129c1b 0x1c72310c6210c91) (w 0x147c41a4e0f88d6 0x384e4e886569c23 0x18b2106c20d1539 0x187c4a04e1586da))) (q (q (w 0x22d270bc933127a 0x386645688b10c3e 0x69470dc3771a15 0x1a0c33c89489c3b) (w 0x388607182cc9c3f 0x2eb60758bad0429 0x380a711c4611301 0xf5c49a4e03924a)) (q (w 0x205c27488f49c4b 0x38a627488b49c4f 0x115c40284e90fc5 0x38ae2ab85591c4e) (w 0x2e9262dc2f918b5 0x27cc21a8e2d953a 0x31363fd8c4c9c5f 0x38c641584e9129d)))) (q (q (q (w 0x212a714ce291021 0x14ac47b4e338a56 0x14741fd4e359072 0x211a1fdc55b0aae) (w 0x38c271bc9490a56 0x242271cce2b0a3a 0x253a71dc82b09ba 0x38e41fd4e339c66)) (q (w 0x389c22a896687f7 0x208271cc5570ab2 0x2ba46384e3d89ba 0x39061bf8c6e9c7f) (w 0x219448984711229 0x235448b883d1232 0x23c450a88ec88e3 0x390e40b88f50fe6))) (q (q (w 0x391647b8df90cb9 0x242448382250cb5 0x39264db87c69c8f 0x13da725c7c71415) (w 0x2e743658c7f0b46 0x13ee25184fa8b47 0x25244898dd11289 0x134c0178aa29ba3)) (q (w 0x12d40304e4d859a 0x37324d5c9ab078a 0xfec627891919d6 0x38fc1fe43fb9c56) (w 0x2ba44a24dcd9102 0x14ac1974e2b9292 0x25a44be86410b9e 0x155c7198e2b0d66))))) (q (q (q (q (w 0x117427187268b9f 0xf3460f4e3f88b6 0x393e7158946983f 0x10d41d289771239) (w 0x39461358e0307fa 0x260c4008b2b12ed 0x3422f4e53900a 0x25e4523445f8022)) (q (w 0x239c28f8838948f 0x318e6318d0a9cab 0x18743658acb0bf5 0x134c1ff84fc9caf) (w 0x187469a43ff899a 0x396e2c68a469cb3 0x31f645a8c7d1159 0x357a72ecccb114d))) (q (q (w 0x262c3ea89790caa 0x13ea32ac4550b1a 0x262c3dd845b08ba 0x16344bc8c1515d6) (w 0x28c459d8c6e89f7 0x12040ea8bac9677 0x2eb607584cd059a 0x1b041de85cb1611)) (q (w 0x184430982f30df2 0x2f0c3dd8977148e 0xbce4bc87970b1a 0x1ffc40085bd1a6d) (w 0x13e464f4611900e 0x2a5237cc945127a 0x181c64a4a958b7a 0x24d449d89371266)))) (q (q (q (w 0x357e2308aa6992b 0x260272fc5bd162d 0x14ac5d44e61993a 0x1c6c387871f0e46) (w 0x21046ff4e6393a6 0x394c2308e369bff 0x25e43dd8aeb1302 0x20ec6cb89089ccb)) (q (w 0x399426d87f51206 0x36cc4a34e678c66 0x13744814db3900a 0x2a644894e69904a) (w 0x35966b289009cd7 0x39b640884dd1149 0x388e4038e231291 0x39be40484dd1075))) (q (q (w 0x2bac4c0852b0889 0x181c4c54e239c46 0x31f663e88109ce3 0x296a5fbcbf71169) (w 0x39ce242813b1456 0x22d441986070451 0xdc40888b71166 0xff41d2803c9ceb)) (q (w 0x13c4734e779652 0x23bc479881710ba 0x130c5b88a1f07ae 0xa9c0544a1f965e) (w 0x54e07b81528153 0x2c1a153c0e50dd5 0xdc19546eb81c6 0xcb601b832c8657))))))))) (q (q (q (q (q (q (q (q (w 0xca2198c0370661 0xdc3614329806e 0xe4e01b83928d87 0x32921ecc91d07b1) (w 0x152c1304b078a9a 0x32962a18da684c3 0x2f0a0fac0b103e9 0x151c5864bc38cee)) (q (w 0x29de33c8a76961b 0x2cca69bc67d1a6d 0xe3c5e04b338a86 0x1f7633f87dc9783) (w 0x222634c2a118d1 0x61c36a40898ade 0x8060c382008dab 0x25d258cc0371631))) (q (q (w 0x1a0c62849758cfe 0x33ee2a48cfa98a3 0x2bda2aac5450aa9 0x6245644af7871e) (w 0x2ef633c8bbc9593 0x3712630c03718c1 0x150c3a445458a8a 0x2ace5188ab28e93)) (q (w 0x11f2238c90b08e1 0x1a141cd447d8a9a 0x13e01b804e8737 0x2c322a6c03715cd) (w 0x151c3ee4ae78cfe 0x169e33c85a68a8f 0x3222a5c54b1a7d 0xbd42cb40c98d06)))) (q (q (q (w 0xa762a4829c8b2f 0x1f822a4c68115ed 0x150c5de47dd8cee 0x1f8622b84468a87) (w 0x2aaa57bc457160d 0x37444814b0d80ba 0x37fc2de8a76977b 0x2d247018881074a)) (q (w 0x3cc076818e94ef 0x23b453589769a7f 0x1be449a4a6b91e2 0x118472946f9928e) (w 0x12a41e28bc69b4f 0x1f925e3ca430922 0x2a726e2c7f70a3e 0x33643874dd18422))) (q (q (w 0x4644fc8c091376 0x1f1c7164cd98272 0x22c460c87ec9c5b 0x39e62c68c509ca7) (w 0x1d144e58a3f009d 0x229c72e885b0ec6 0x22cc42988b51022 0x22bc45288a1115a)) (q (w 0x3932027cd57006e 0x385263cc2cb18f2 0xdb43158baf0422 0x35366a688a49c2b) (w 0x20ca73dca371a6d 0xcba73ec8a70a42 0x218a73fca4715d2 0x37366e68b2909be))))) (q (q (q (q (w 0x3a061b4836707f9 0xff26a0c4671a81 0x373616882f51b9a 0x314c741c3d7121d) (w 0x16f469b4e858986 0x3a2622c8b069d0f 0x8ca5b8cb7111a5 0xb341998e8b82d2)) (q (w 0x6840db8c6f0592 0x3a3617d824d075a 0x15840d68c590f49 0xe161c286070b7a) (w 0x28fc4f38a1f1c8d 0x1d8c3b287451396 0xb1419d47a59c72 0xbc61788340943f))) (q (q (w 0x6f45c98165143d 0x1cc52642f185e2 0x20c433885f0e46 0x29041788081037e) (w 0xaac02783ab0446 0x5dc732817502e2 0x5d46ab8171094a 0x219e139819085e3)) (q (w 0x2040b380830676 0x373250fc1f307d2 0x3992520c2d11cee 0xeb45208a1f009e) (w 0x3a3415582f10cd6 0x355c0b884a502ee 0x11843cc404f82ea 0x251c4a088050a8a)))) (q (q (q (w 0x22c2178c907129e 0x394c45788b70b7a 0x24ec30389368a8b 0x2d8c59584f90aba) (w 0x380c3388b288abb 0x181c1c84799874a 0x25d44b48641065e 0x29064cc84610ece)) (q (w 0x12de2ae8c4f096e 0x2ffc10f81f91695 0x8d473380370a8a 0x87e1288d5702e2) (w 0x7e409f80e71cc5 0x165c517833f058e 0x279c4b48a771ca2 0xeb412487650ece))) (q (q (w 0x266440340e782f6 0x156c222852b1292 0x8d42a280e70aae 0x39e0bd83ad04a2) (w 0x163429584610f11 0x23fc41d87f50b7a 0x89448489031202 0xeb412880e709b6)) (q (w 0xdc73340e782f6 0x3a3410f817b01ce 0x39e1d68251009e 0x38cc60c817b1325) (w 0x250440282f10b7a 0x39c483894f128e 0x39e1d6823504a2 0x87e3cc87fb1539)))))) (q (q (q (q (q (w 0x399c73a8a1f17fe 0x7cc10f42f185a2 0xdc63e81330682 0x38ac3dd8da6843f) (w 0x87c2a2c9791302 0x87e6ab82d105e2 0x220459482291bfd 0x1f40cd4229874a)) (q (w 0x7cc5a883e900f6 0xbd41688e750452 0x1d8c2e7422985fa 0x87c0be822912f2) (w 0x355c1d582f505a2 0x7cc5ff421f85fa 0x38cc0be8da68453 0x368c57589810f76))) (q (q (w 0xff411488b5006e 0xbf46ab821f128e 0x3a3402780e705ea 0x22b473c87ec809f) (w 0x2292073c0371162 0xdc073821f89b6 0xbc600386e48453 0x15765238e7f0721)) (q (w 0xe944408ba71ccd 0xd141b383691bfe 0x371c41943a59aae 0x22a445088530fda) (w 0xdc45b88b31162 0xe966ab83a51cce 0x212c73285bd04c5 0xe944a789471282)))) (q (q (q (w 0x5c40ba81771aae 0x1f6c31e43a5868a 0x13c74683a48b9f 0xe962ae8e4e809f) (w 0x157631885971791 0x1b9613a85690432 0x5f4320814f1065 0x22c44568c7d0b1a)) (q (w 0x210a0a7c8b5116e 0x2604589898302fa 0x1e6636e88a28f13 0x22bc45888b70b7a) (w 0x22b46a6858d006e 0x1b9401b88b51162 0x5dc711404f809e 0x211a372cd5702e2))) (q (q (w 0x1e2449d47fb82e2 0x13e02786e48f13 0x13a372c4db1211 0x32844c0404f82ea) (w 0x28be27d893a9327 0xf7a594cb550591 0x2cb4010c5850042 0x6f404084ac87bf)) (q (w 0x10c13982cd0296 0x29da5a5c0f702a6 0xb2c166826b036e 0x287c53b4b5588ea) (w 0xbd417d83ab074e 0x1f2c07b817116aa 0xe9e0278b4b12f2 0xf645a48e871c05))))) (q (q (q (q (w 0x287e124824d046a 0xe9c10c82750ab9 0x366450f43a78ad2 0x93413286931c06) (w 0x25843c4455d8492 0x3dc1138bd28d27 0xe9c2ae804f04da 0x287e07b82ca8f13)) (q (w 0x23d23c4c04f0f12 0x250440280371a52 0x1e244a78947116a 0x1e261d3823504a2) (w 0x22c445783851159 0x161a1c2c0371166 0x6b416280b916f2 0x29de14d8c6f0502))) (q (q (w 0x1acc3bd858d143e 0x362a5aac345070a 0x2fa41648497035a 0x17142b0825504b6) (w 0x22c455e86590b86 0x237427c893d0df2 0x32545aa894510e6 0x1acc3e58a570ef6)) (q (w 0xd141c289791622 0x1dec53b8b28870b 0x22dc2b080370d66 0x25244a1893b065e) (w 0x163c4c34497929a 0x6b42c285c38b22 0x183421981e71c82 0x196432e85b50c1e)))) (q (q (q (w 0x15843e5877d0f1e 0x25046d18c970b7a 0x24ac4a38939116a 0xe144a5887b11c2) (w 0xe9c1d68345092e 0x1b521c2c789009e 0x16d469b81c300a2 0x28e451b85850b66)) (q (w 0x1eec3e1828912be 0x1ef40fe8e190f8a 0x181c2c685bd0ac2 0x22a445788ad04ca) (w 0xdc45b88b31162 0x181c274882680a3 0x25e43dd863d074a 0x15845858b2c892f))) (q (q (w 0x163424b894d1286 0x1acc3bd82fd009e 0xbec02883a509aa 0xe1416883a705ea) (w 0x1441d2896112ce 0xbf417a82d1074e 0x261a028c38505f6 0x196421984a30c1e)) (q (w 0x1d7a24bc355051e 0x27bc0cb873f0c1e 0x138c5d584331aa6 0x20144cc8b3308c2) (w 0x163c24b884b02fa 0x24ac470887b0b22 0x1d8c0fe85610b7a 0x325c3c78da30f96))))))) (q (q (q (q (q (q (w 0x125e01b8b1114ae 0x26442c1844311e9 0x1df43c785b3092e 0xdc64b85bd0ac2) (w 0x20a445a894107fa 0x252c4a789471272 0xbd417e82fb00a2 0xe9c02784b9070a)) (q (w 0xe16714879880a3 0x197430286df1cf9 0x16341c244438cb2 0xdc45b88af0b7a) (w 0x118434f4385874e 0x110c3f687d10a56 0x5ec0bf83451066 0xe1417b855d075a))) (q (q (w 0xdc45b88af0b7a 0x1441d38569009e 0xd142528a9885ef 0x196430286df02e2) (w 0x34dc11a83ad068a 0x287a1c2c04f0b7a 0x38c427d444384de 0x1dec4ac8175125e)) (q (w 0x125e2f3858d0d66 0x208a2aec4e91625 0x26622aec55d02ea 0x5f441187ff09d2) (w 0xe142ae884502f6 0x1d8c3cb87cb092e 0x1442b482f712f2 0xe1622183d885ef)))) (q (q (q (w 0x181436f851d121d 0xeb41a28a990cb2 0x16f44bc87cb070a 0x24ec4568933006e) (w 0xe9c2b4804f05ee 0x5fc64e42f780a2 0x2c4c29589671756 0x211c45880371292)) (q (w 0xbde1d382f702e2 0xbf41688e29029d 0x335a0a7c3a705ee 0x16f40b884a5051e) (w 0x1f2c31e86050dbe 0xdc4bc8e5b0f76 0x1442b4804f029e 0x163417b82fd05a2))) (q (q (w 0xdc2748e5a829f 0xe9c0a788af1046 0x53e17b82fd05a2 0x22dc01b8e311cb5) (w 0xbf416883a7029e 0xdc349414f85ee 0xbf41d3814f115a 0x12144d5414f85ee)) (q (w 0x16bc63043858dbe 0xe1448985210246 0x1f2c49e894906aa 0xdc588875512f2) (w 0xbdc0a788b10ff6 0x1441d38569009e 0x1964377855e829f 0xbde4258355051e))))) (q (q (q (q (w 0xeb4242851702ad 0x118411a89171756 0x5f44028db31666 0x16f44bc8763128e) (w 0x251c64b8a37006e 0xe1448b4157916a 0x20144a7804f1666 0x1f2c17b815702fa)) (q (w 0xdc02789790ec6 0x251c4a085bd116a 0x15a4028814f129e 0x11845a3404f874e) (w 0x1fb4303858d09d2 0x14645988ad1022 0xeb20a7c1a10705 0x1f6a0abc3790492))) (q (q (w 0x13545b9417d96da 0xde617d814e85ef 0x38546e8816707d1 0x34e433582fb0c56) (w 0xb1a17dc36d13e6 0x10d4577859702ca 0xeac124824d14b2 0xbee1b689f305f6)) (q (w 0x1c8442f858d0db9 0x13a1c1c71b0e1a 0x2cc471742fb85f6 0x15a45cc822d03e6) (w 0xdb417d82750ef2 0x8a445a42fb809e 0xba43484385806e 0x20443f6823b0482)))) (q (q (q (w 0x22c44548853115a 0xdc1c98385116a 0xe160bb8e6085d3 0x5dc0ba8d5705d2) (w 0xba617d83950556 0xeb41138cab1a15 0x218c26d83fc8727 0x251c26d8902874f)) (q (w 0x87e10f88b487b3 0x110e11a825101cd 0x125e58184551145 0x22b4132815505a2) (w 0x5522aec811116a 0xee4132855d05fa 0x13c01b88b50886 0xf7a221c2fb06f2))) (q (q (w 0x16344bb85610c12 0xf7e6358c711692 0x182443588d9130d 0x396c2cd83910c16) (w 0x5541688a4712fa 0x115422e83df03fa 0x37745758981085a 0xf7e359877b12d2)) (q (w 0xe4a2aec51f122d 0x69417ac37705ea 0xde425c83df0727 0xba4221899305f6) (w 0x182c2c943df809e 0xb44523897d14a6 0x380a221c1fd02aa 0x1eec216844305ea)))))) (q (q (q (q (q (w 0x368c01b8aeb1302 0x251c49a89451162 0xde41ef887311ba 0x2dea17ac04f05f6) (w 0x198c2fd88a70a2e 0x1d8c30289cb0dbe 0x1b742ad8b470b76 0x22bc451858d08aa)) (q (w 0x15a401b88b5115a 0x110e07b82cc87bf 0x23442afc4fb11d9 0x264c4b48ddd0e86) (w 0xf7c2f386530d66 0x13c17d82e905ea 0x22c401b838485eb 0x17d217ac2fb05ea))) (q (q (w 0x95423381ad1ac6 0xbf410a84cd059a 0x20442b0858d01d6 0xe1645988ad115e) (w 0x13444138c0f1045 0x28a21efc0f702ea 0xb342cbc3cd035a 0x183607582fd09a2)) (q (w 0x13a426a858d07bd 0xf7e01b86b30ef6 0x5542b38e1b18d5 0x3ac17e8215099a) (w 0x13a41c283df12c2 0xba41bc82f509aa 0xef21c2c2fb009e 0x304c5d587b30a52)))) (q (q (q (w 0x119c23084e309ce 0x1334402884b1052 0x3dc0bb817102ea 0x295c49588e109aa) (w 0x2adc2c443df9622 0x134423383cd0bea 0xdc1ef4567899a 0x252c4a088b50ac2)) (q (w 0xbec32983851272 0xe1617a804f05d2 0x5ec5d6815504c9 0x353a132c81105fa) (w 0x28412285ad16be 0x1b44370863d1712 0x19a43748605068a 0x16ec2df85c10cc6))) (q (q (w 0x11544b885170bca 0x208c40e8e271c72 0x1dec51b860d12b2 0x1cec4e286a112d2) (w 0x265436386b30ce6 0x13842728265006e 0x13541ca82ab09d2 0x9162c6804f0bce)) (q (w 0x8545d681550f8d 0x24744b082fd02f6 0x78c3e3417b89aa 0x5546488403198e) (w 0x133416182c507ce 0x32ec37189511456 0x9966188dc1090a 0x11546df81711095))))) (q (q (q (q (w 0x91445a88f5122e 0x2c9c4e6854a848b 0x9121efc1230a3e 0xe146e0817b04ca) (w 0x13c174856905f6 0x25120bdc2f509aa 0x6dc4c48e031b82 0x55416683cd035a)) (q (w 0xdc07582fd09a2 0x24d449e88b112ce 0xbd40bd84d50ad2 0x13e02782e905f6) (w 0x1c1a0bdc27314b9 0x16f41c142458a56 0xba60f98a9c84cb 0xbd62c68a7f0c21))) (q (q (w 0x201c718832f18a1 0x15842b342fb9292 0x22dc02888b085fb 0x39c44594051916a) (w 0xe0e45b88b1115a 0x29b21c2c27714b9 0x259c3dd88270b1a 0x25e427489611c62)) (q (w 0x12c41ff4403874a 0x30c413b80f10bfe 0x115458345678912 0x4e40b786aa8b5b) (w 0x2754177880c8c1b 0x232c12288348c23 0x230442b88c9119e 0x39c4465462b9172)))) (q (q (q (w 0x1a4e46288c9119e 0x20ac4108e71104d 0x1a7e34982ef104a 0x243c45f896b1035) (w 0x1e9417d851d1c12 0xb141a28233046a 0x13c15583430682 0x2ef406583211aae)) (q (w 0x20409c816b0196 0x13c25b861103f2 0xbd464a42fb9aae 0x1d9411a8a3713ce) (w 0xb143a982330ed2 0x2ffc1a1816b068a 0xbd609e81f90102 0xbd43088a410029))) (q (q (w 0xbd617d8d57009e 0x20941778c9d12e9 0x13c17a88c909f2 0x307441342f59aae) (w 0xbee17783971056 0x19041128c530721 0x279c4b482fb0c7e 0x1d943b384710e8a)) (q (w 0x18ac25285570ec6 0x355c0b580cb02de 0xbee0958cd8844b 0x5ac11280cb1779) (w 0x8ca112cd5705f6 0x7e41a182c50c1a 0x52c1cbc07f02d6 0xbd403f8225027a)))))))) (q (q (q (q (q (q (w 0x2b7c45d44b7809e 0xe5c0cc831e8c1b 0x1fc112813d1496 0x89602784b705ea) (w 0x25d45958a4109f1 0xb440b5807f193a 0x89451980ed026a 0x327460a42259aae)) (q (w 0x290217ac2251aae 0x2040df871b0c22 0x6741c544b79aae 0x5bc1cb8d6f0336) (w 0x13c25b816b05ea 0xbd409e82fa85eb 0x1fc2a242f59aae 0x3b409a82d102d6))) (q (q (w 0x8946ab82f51466 0x209c3038976844b 0x1eec412882b1042 0x9140b7883285eb) (w 0x228442988b300a2 0xdc45b88b11152 0xbd2028c2251aae 0x355c201897905de)) (q (w 0x13c6ab80510d26 0x2f241168b0080a3 0x15a43e982190c62 0x146028821984ea) (w 0x22b440882ef092d 0xdc44f88b1044b 0xd346ac4245809e 0x228c47b881705eb)))) (q (q (q (w 0x1c4417dc7431176 0x13c028824512f2 0xbd441243979aae 0xbd646489491162) (w 0x9144bc8711072e 0x1465a5804f00a2 0x1f6a1cbc69f0805 0x256c40e88230b7a)) (q (w 0x2584718896712b2 0x18e431b84e909c2 0xe5c3cb87cb0ef6 0x1444bc86b30806) (w 0x396a028c219009e 0x243c45f881b05de 0x1c4417d82f4872f 0x144122804f12f2))) (q (q (w 0x2dd434e8c2685f7 0x28dc3888bc30e4e 0x20544098c9712f2 0x259c4b1881d1016) (w 0x13842728e291c62 0x14412282fb09d2 0x2e4c1664051809e 0x91608880e30102)) (q (w 0x9144e982650e45 0x1c6a132c111146a 0x44451a8265048a 0x28cc4ff871a84cb) (w 0x14217dc11101c6 0x9144dd426584ca 0x136c0888a351696 0x29aa122c05104ca))))) (q (q (q (q (w 0x9144bc87430f76 0x244c6a08be884cb 0x1d842b08517108e 0x24d449e8aeb1626) (w 0x9944a484f9128a 0x236c5b64265848a 0x3ac4fb440390de 0x181c2de85ce892f)) (q (w 0x233c46588c70b1a 0x22e44608857118a 0x24dc3d48d36896f 0x2a545e1887711be) (w 0x13842b986350c0e 0x16f43cf454589ca 0x23fc480858d0b9f 0xe442e7893e8c57))) (q (q (w 0x309c6be8ba88b9f 0x85416883a11c2e 0x62c1da856d04aa 0x119c2e785ef0be6) (w 0x151431580eb099a 0x139426d84d50d3a 0x1f2c3dd87970e22 0x15165888a5712f2)) (q (w 0x1b944a180eb05f9 0x12dc2a2893b129a 0x1e5c27084d5009e 0x295c4bc87cb0f76) (w 0xbf6359877b1622 0x133449e846717d5 0x13e44a283d901d6 0x99426a82fd126a)))) (q (q (q (w 0x86610c8051048a 0x17cc31e81ad14bd 0x232c2c68a290c0e 0x1d02122c8c5119e) (w 0x1e44114879b09aa 0x181c0b987ed0486 0x22dc45888ad1166 0x8a601b8111113e)) (q (w 0x2dd430385db0cb1 0x99649d8937069a 0x65c613834912c9 0x262c25186e90e4e) (w 0x9942c6895912b6 0xb9c22d845d1bba 0x1eec3e5877b05da 0x1acc1d28c1515d6))) (q (q (w 0x8a4349838312f2 0x99602780510432 0x19642c9820712c9 0xb9c29385230c76) (w 0xe9455e87bb0f96 0x24d446e887312f2 0x25241a6894509f2 0x169a17ec04f0d26)) (q (w 0xbf21d2c51d0f9a 0x864114838304ca 0x2f4a132c04f00a2 0x24ea17ec2cf0172) (w 0x1dec1228a290a8a 0x2c4435987bb14ae 0x13441e6846712f2 0x135426682fd035a)))))) (q (q (q (q (w 0x13c26d82e101d6 0x13c13280510452 0x262449e42458432 0x6b41228935128a) (w 0x133426883cd05fa 0x135426d82e101d6 0x144027822904ca 0x90c07342298432)) (q (w 0x22c4073c1730fda 0x39ea122c037113e 0x396c64b85bd0392 0x233c44f88c705e6) (w 0x22e44608857118a 0x22b432a88a284cb 0xc344688d7c85e7 0xe746ee80a1030e))) (q (q (w 0x117411f82390d3a 0x2dd438887bb0d42 0x1b1c3a18aeb182a 0xd342f382ab12f2) (w 0x24bc51740a185e6 0xaac13280a111c6 0x8a412285e701fa 0x28602780510432)) (q (w 0x2c4c42381791939 0x9140508949182a 0x28610c8051009e 0x1ddc122c1731939) (w 0x22b416688af035a 0xdc08888b71162 0x99607584d1079a 0x231c28e87d71175)))) (q (q (w 0x2f52179c8cf117e 0x6b439382cd184e 0x160c5148bc30ada 0x1a742c6895912b6) (w 0xd3428e8a988707 0xe0c456890f1266 0x1c443cb87cb0ef6 0x139427089790d66)) (w 0x3ac26a84d1079a 0xe0e02784db05c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,1324114368224616471),(16,487301631484064890391735115939970007236679),(19,101167351849095),(21,68915671629080378624761991),(22,118761685926023),(27,516155),(30,4464634533976249663513),(32,828762948696875158),(33,14429921343),(39,1116998822741934174),(40,623996739952840717354916585566),(41,124824321182498850242396171),(42,118211594346630),(44,386607293668238145668766643469147292467217),(45,842270997189091467),(48,120960977617100),(51,16616688715103144019930474951534026758),(53,1002755310541218761608228102150),(56,13355924648408021327914),(67,82209907568657337390530567),(68,297137347494716228791800496162),(69,25942769225118331704216396750799578304220217090054),(72,117660227911766),(73,3357703778868505321498),(74,972895730435014790),(76,480499971768771389965455659907018444259357),(77,74960522101592658407694488),(80,623996739952759649262619050072),(83,130869245464505973024653331),(84,134700644655253),(97,25942769225122153660684405521167855167062856146970),(98,95),(100,508963938672173104),(115,3772907032505407456108246611779642),(116,8412683683694915035271),(127,9187577545777181294761),(128,1116992773347090489),(136,12416393279),(138,9335079442422691332250),(146,163425615864559321056148537350),(164,16376553682),(165,101167351873674),(166,13208386729564038815782),(167,1089973376754573481),(169,118209782366271),(170,139101174431917),(171,106115221528733),(175,981902926401323098),(189,968376736571383955),(190,2329668603827925542803029412029136331589442111276283396130),(193,80273610948643),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(217,1324087979945549830),(218,123617129618052973334986786),(223,9799065616),(227,59485042142221567771490253207658119174),(239,136905573990569),(246,1342104577746755594),(247,1342130966965354539),(248,262473513392650549699564290058),(250,103366643605651),(253,102266125508746),(256,30225396254380090508771338),(258,25577393810342749760629556947743772732714110763015),(261,129359047465727611898249228),(262,1026919682966642856),(266,968375087236792473),(268,623996740100554281533041483870),(270,864788446845304984),(271,1117010367815032890),(274,56220658967276347955093562),(276,623996742129696129641092161630),(290,1253457),(291,277328793864097631546246447120),(297,105565600006207),(304,12322906976431257542726),(305,4612172455569883889693),(306,623987069727028570365973438527),(307,282280554095039643588122443794),(308,2312442300355490579888528234397714),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(321,73147133372170714242826386),(327,114852675792881974466011165),(329,34348856770753160829398245299835047990856245510178),(331,126034796609696959604080660),(334,34760233285634986286137366),(337,76473708779200817468481708),(339,118207634554904),(340,1089973926375932043),(363,1094495670428459155),(368,117660630597718),(370,11806492703664504217625),(372,1026923531458666664),(376,1338782651207984607975840436797446),(377,76170370280899278073757758),(378,792357794553666574979609526334),(379,118207567044691),(381,6899906526420814135359),(382,8929174493463661822102),(387,7121285487298574753916),(390,15089887040847405711394),(395,864793943195304000),(396,1116998273120780440),(397,227808473316528056540720521230),(398,1116994424628682904),(403,1094498966614499475),(404,1414163272303001642),(405,1414163272303001626),(406,1414163272302936090),(407,1135043453861634153),(408,1414162721943142426),(424,11585118260682304167978),(429,123617277192009961460531234),(434,2515266397298923014271456770277404),(444,1089977225179488425),(447,103916131229862),(448,13208337187768711635017),(449,22655706413056125253186958859896604187554524700734),(450,1094492919300546707),(451,1121502422369714342),(454,1135043461781430389),(456,1117025756146180201),(457,139101174423733),(459,36225357484155320690954436246502047806),(461,34714232176001999533105540104646632769758310137890),(466,38690238436155800907612220),(467,9150548929847785488473),(476,1139516820879220912),(478,14794739153262386675778),(487,576508586361430038),(489,136347026014313),(492,136353804058713),(495,4169446095851568455709),(496,6775131975356348764950071230414920),(500,56826413437437686773530766),(509,871585959134110364018242748510),(510,1116991675178483832),(511,9150553451042148909206),(513,309519165997616817812470661160),(517,124806650757288),(521,616559126189941219386792788102),(525,12175328519691929477130),(533,13429788193594314154028),(536,2535600816102142132265419658395682),(537,1630361895557636173),(538,8412557571359201657000),(539,126941195970631135958482956),(540,120410617782426),(541,130306826453197),(545,118209849516198),(546,85771571306524),(559,1026919682631073959),(561,1712272),(562,76473745672675772358877330),(564,564558995484836348080136970374),(568,58657297095320940653945650920039317567),(570,106115422945453),(573,12470404365078758055954),(574,562165413741641321675455296180960576946210),(577,1089950282312196177),(587,7932924194549354545286),(592,37783101309046965024546833),(594,138553096110173),(598,968376736503939206),(601,73450582456316567458594962),(629,2434136767347830231678982132613144),(631,1026940026482163865),(637,174245177351909006016041879818898118295614),(649,986403780672307293),(662,2515266406971510306941989988876316),(663,1139536064883155144),(670,138553297944732),(671,3023201),(673,563013731203137596),(675,1585333595462557769),(676,544987236320862256),(677,12765628834750780792858),(678,11437499272096421175318),(679,6863008549519725232191),(682,34760011924705551545983001),(686,1117012562409136157),(687,174245177351909006015931172329558890790974),(689,194620672491619),(690,108211921663782136115421222),(691,9150679553479170785427),(692,227),(713,2454431560583041301546289728946210),(714,13208413748962376736809),(715,13208765064919227703399),(719,13282196222757367775272),(720,891425031574052344718489354278),(721,626472924476808980763803721880),(722,136355079970966),(723,1711436585662898236),(724,15638003880),(726,12322934004626561294350),(727,517286689427102108695301729244003095109658),(737,18777475348516194467834805788690710562),(742,4103505916690493054526937070523963172245274690),(745,16913375404),(746,15906472108),(750,316949224232488240312916361272),(756,136902151209129),(774,475403131040415782619876679702),(776,58034047809302028981575737),(779,13724918087124272185396),(780,7627107077052457967525339045756980),(781,13724936103172250435636),(783,113643749955257346237980728),(784,1121529913448792245),(785,1139544311555875029),(790,9335169527058145902764),(791,9298262528113656627335),(792,9298276039463032750258),(821,869298094457921712),(822,963849492678492241),(824,36574286196909029418278929),(825,233105055793214),(836,14351864145614343323654),(837,837769596048105535),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(842,14942159955973048975366),(843,15089733908562725388294),(844,36573474445595293937795097),(845,15532437764030356406310),(848,3547451),(849,21270183513565901537836806884918157372),(850,14499591230488700059682),(852,279798327856941718981478326286),(854,986399381686542483),(855,3547409),(856,14647165183078376472610),(857,230906032537662),(859,3514649),(860,3547417),(861,205517995937372217347250667526),(863,3547421),(864,14794739135668052885538),(865,219906621038646),(866,14499591248083033849922),(867,237503102304318),(868,3187043),(869,1139547611231617208),(870,10884029392041627942946),(873,3350823),(876,19949416066653954139832326),(877,3350827),(878,508966138500808783),(879,1099011914909573335),(881,1094495120471548039),(882,1135024762164027481),(883,8929061901821495361671),(884,14942313105852063088706),(885,100615448510488),(890,3547447),(891,1585329197415915537),(892,13651725658006848667698),(893,15680295474736128458800),(894,3416379),(898,68915671624569631903293594),(900,3350845),(901,80273610948675),(902,80273610948710),(903,1089951383434608754),(906,1135043460169924701),(908,3547457),(909,80273610948720),(910,2028448957264014187361744988487686),(911,702641815480746012),(912,1116972981198831736),(913,80273610948714),(914,136355885326525),(915,15052993570294320398402),(917,11806479192865622130736),(918,3724368744495445259213762556098501381221564482),(920,4169378540207890579470),(921,3023183),(924,3481935),(925,3514703),(927,3187027),(928,972895729361543322),(929,4722875441310490812478),(930,3383639),(932,38689869393186286190911510),(934,3514711),(936,103366643654795),(938,3416411),(941,3514715),(943,916177787583101432530488442964),(944,68725584363582),(949,1099011914909311159),(950,100949254004974105169363023),(952,96768433111055),(956,1094478076094898346),(957,3449191),(958,3481959),(962,2434166482744992868098160277864488),(965,3416427),(966,9335151499467107565724),(967,3481963),(970,837771247530205330),(973,614074480255299951474533457968),(974,1094492917018550406),(977,64986625826348284874268807),(979,828762946549137542),(980,18777373889419200718953653516160606242),(988,5030394144708503468740749942054926),(991,38690090862203211298308152),(992,76473745663672971553325268),(995,1026919683100868776),(996,96718788228421268221132829),(998,1715941833081323608),(999,190773858123838),(1001,16376553650),(1002,508957341333971006),(1003,38689574245281106435366974),(1004,209465555796030),(1006,37783101309054662612598832),(1007,316947410474810426097557692478),(1008,12322848423038628798478),(1012,101167351906343),(1030,684627416971264024),(1047,963152110539021030930667094022),(1064,819735405792378934),(1066,837749804301860922),(1068,968379483135492160),(1069,1585333595462426649),(1071,80273610948686),(1073,963869287847886934),(1075,842273747645841542),(1078,133605831188693),(1080,8966135553199758000274),(1082,76473708765672976156090523),(1084,139104597278924),(1086,103366643826845),(1088,1135006073687965820),(1176,8154424767462272884882),(1192,1094495120471548102),(1193,13429788191944845393964),(1194,1504246261309063238),(1195,1504264403250921542),(1196,196819561537603),(1197,196819561537571),(1198,9150233644884560453681),(1199,3383655),(1200,136349643227225),(1202,4722789856972907184176),(1203,136349643309145),(1204,3449209),(1206,119857237327965),(1207,5132053817913626334644123978662043),(1208,1657386792527921231),(1209,10335993991),(1210,4464634535077439209528),(1212,227057741840446),(1213,4722789854223926706202),(1214,38690090862203211029659704),(1215,194072393007166),(1216,576512435256164414),(1217,9664512081),(1218,133606032556210),(1220,316947410622438425180156444710),(1221,36574286196931022201487422),(1222,100615380738099),(1223,7505387898412236316570225952514146),(1224,37783101309060161110409278),(1226,235304079048766),(1227,702623118883528763),(1228,1585329197550338065),(1229,102266795728959),(1230,1139516821147680939),(1231,18136064257745605194104854),(1232,911162559004888571988586995760),(1233,1020099166546584232057572409392),(1234,1094477525801844870),(1235,118209782169742),(1236,124806851911818),(1238,14020088512500382261301),(1239,837771247731761298),(1240,139104596893867),(1241,1139547611231568050),(1242,7084400972808057208860),(1243,15369437304),(1244,13023977845517972111420),(1245,963850593868234838),(1246,1134987380043858044),(1247,864791193812328511),(1248,37783396492987539472703513),(1249,11806492703664571375664),(1250,3514721),(1251,120410617757883),(1252,3449143),(1253,3383643),(1254,2892123),(1255,105565599572026),(1256,3121499),(1257,1134987379708313724),(1258,864771402066083904),(1259,2810167),(1260,16980418780),(1261,3449175),(1262,26599578134329822517215302),(1263,9150548936445525671993),(1264,1878064824006098994),(1265,1117010367546597430),(1266,2892119),(1267,3416445),(1268,7896075762191498395706),(1269,1117010361103884343),(1270,16309330098),(1271,14315123807345938333762),(1272,1139516821147631770),(1273,16980418748),(1274,120409073827982),(1275,824241204979908742),(1276,102814740168794),(1277,102816753819818),(1278,10335993995),(1279,12550586507),(1280,105565330718783),(1281,950362337122140307),(1282,284744949599716521441556217878),(1283,4722762847470978908182),(1284,37783101309053563637825553),(1285,1139547611231699122),(1286,842270998262898835),(1287,1585337443753320528),(1288,3383631),(1289,2892111),(1290,36574175471425633317494801),(1291,2842967),(1292,1121514518809747640),(1293,1139547611231748312),(1294,16644571265),(1296,1134992872366907451),(1297,8929061886975671803965),(1298,8929206021953145167936),(1299,1134992875118403645),(1300,13208413754460270542886),(1301,16309330130),(1302,2031745),(1304,16711983288),(1305,102816686727315),(1306,842274297670213779),(1307,3481969),(1308,3383659),(1309,14429667463),(1310,3449203),(1311,3383667),(1313,120410617364618),(1314,11437499272096421175334),(1315,38690090808160015501213752),(1316,874060931337305936670510252112),(1317,102816753819802),(1318,32342160285471894008897550),(1319,3122240455364105195389349438561857214248787978),(1320,85837127803408787347546131),(1322,10335928343),(1323,3416435),(1324,9335169527058145902769),(1325,8966144560948835467414),(1326,968375087236792467),(1328,13651153631026661179442),(1329,1135028616293875868),(1330,1116998270905163831),(1331,128107534688406),(1332,134706416558269),(1335,120960977617083),(1336,1878064273109434418),(1337,120410684416142),(1338,896342341883292443312474710090),(1340,986406529451647123),(1341,120406858768467),(1342,53174251825758666165099982740552925240),(1344,139104597278893),(1345,37783101309056862575353898),(1346,76473708765686722736128212),(1347,11585073225236054728730),(1348,1139547611231699154),(1349,7084297404314104045593),(1350,1103514963975757970),(1351,911200340408682802216799174704),(1352,4612109392530448465962),(1353,100615448510550),(1355,13577871088677286715472),(1356,14020088508102268911676),(1357,7121285486749288890539),(1358,1026919682631098536),(1359,91819556847751),(1360,102816283836559),(1361,118211594076294),(1362,1094495120404332698),(1363,13577366650333239574576),(1364,864771402401628224),(1365,599229175598864247485581377675),(1366,7084252354570109820987),(1367,118211594215559),(1368,1134975281925840971),(1369,9298280542510085726375),(1370,963875878675734592),(1372,1116998273120706712),(1373,9298280542513307254996),(1374,37783396492988639789695036),(1375,105560834596928),(1376,9002983991055238496320),(1377,136903694680169),(1378,7084382990303103352984),(1379,1121530462936432840),(1380,2028404386284037923462673126735878),(1381,119861331779735),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1386,76169411027718040785748122),(1387,963870386017198219),(1388,9298280542513306992820),(1389,16913006721),(1390,1094495120471548054),(1391,34155954829757059619610646),(1392,1094498968963555482),(1393,1121530462063894697),(1394,1094498968359362743),(1395,193522167308361),(1396,37783396492988639521259576),(1397,576512435524665406),(1398,38689094629935189986885658),(1399,1139513522210095258),(1400,562999986703908926),(1401,2028466290842674116885172300431366),(1402,11806479192865823457309),(1403,12322888959833657188366),(1404,120409141239986),(1405,13356005721448725102666),(1406,4722762843622621134918),(1407,2028466291749516060052333485178886),(1408,134702725243050),(1409,36574175471425634928361497),(1410,4722780864069048614938),(1411,12322888959833724805134),(1412,1657386792527913033),(1414,599229175598796675348692066443),(1415,12987084355170590228505),(1416,228707009282110),(1417,4722929484506019119133),(1418,38689020824942297481789462),(1419,38690238436163497690366014),(1420,4722789853673566847002),(1421,3357703783266551832602),(1422,38689094494807957900247062),(1423,37783101309060160976257103),(1424,145657470096019569166547312004427082432546),(1425,118761685926088),(1426,118211594485849),(1427,193521630543951),(1430,13208413754460270772294),(1431,3394597274164025352214),(1433,1585335795895197713),(1434,1121502422369616022),(1435,1139547611231781084),(1436,15638003879),(1437,76171514204243722117767348),(1438,7707932212443940492740863344738364),(1439,133603012305043),(1440,74961333870937287085834423),(1441,1139540462862344379),(1442,9298276039463033012434),(1443,4464634540575400067152),(1444,98967590600810),(1445,118210050842687),(1446,106390195001528678133465167),(1447,106115422896285),(1448,103366643785875),(1449,12322934004626561294410),(1451,827009236169686802115452338255),(1452,1121530462130938039),(1453,120960977158227),(1454,2353044272575195520487022754652223),(1455,100949106390483070995275783),(1456,118211594363033),(1458,1540278906819895321),(1459,1666466560019808338),(1460,284758853980834210783664201807),(1461,120960977551547),(1462,2535581007851665260734022372622370),(1463,13577366650333239771215),(1464,1540348726613663766),(1466,563001634830377008),(1467,3039579),(1470,15827882927678319951952),(1471,118761685926041),(1472,118761685459027),(1473,1139536064882999453),(1474,1589827849979445286),(1475,15385161086953331720284),(1476,113652604392412726822567977),(1477,114852675792886373922201692),(1478,118761684885575),(1479,8377170021389043361204896317169738),(1480,8929206035155875692742),(1482,98967590600782),(1483,972895730301067417),(1485,12322848430735546228806),(1486,1139547611231748280),(1487,67963555842068352477073370509482319890),(1488,6937420966373282454330931436748870),(1489,138546787311687),(1490,1139516821147631786),(1492,114852565094406983399596124),(1493,576512435524599870),(1495,1139516821147566234),(1496,1139544861982597307),(1497,1089975025887764626),(1498,8929066404872709161106),(1499,96718788228421268019683345),(1500,15200693613227263066160),(1501,8929215044004330766538),(1503,103367400792108542938767439),(1504,11806492703664235683857),(1506,1666466566462398514),(1507,8929210537651897254026),(1509,4722875441310759247934),(1510,544987238133006398),(1511,1121502422705299632),(1512,4612172458869559615517),(1513,8929061901822569136274),(1515,120960977551443),(1516,1121521666105204940),(1517,96718788498638895332155448),(1518,1441220604597854256),(1519,9335173998771600531624),(1520,6789090952341407989849),(1521,1139547609687875765),(1522,8929215044004330766411),(1523,8929070911221921120426),(1524,38689906390261073732845630),(1526,842273746773524627),(1527,968376736504135827),(1528,1135041812513849533),(1529,1855553421529808976),(1530,32342123337931752686698513),(1531,9150422813659686748218),(1532,702630266581557309),(1533,32342123337931752686624782),(1534,76473745663674071132086487),(1535,120409141239978),(1536,1094478076094898330),(1537,1914087023150121030),(1538,102816485294234),(1539,626472924476854018960980017339),(1540,8043483057952845250653),(1541,1139547611231355057),(1542,136904768422005),(1544,139104932790485),(1545,921139219441970303187357958226),(1546,544987237864570942),(1547,1121523865060548665),(1548,4169450601101067157521),(1549,101716235460750),(1551,118207566995527),(1552,118761685459015),(1553,103366643572779),(1554,995415378108162204),(1555,123616834470152191827386402),(1556,13651108587333000773682),(1557,1612398074985767010),(1558,297140974714950986839901093940),(1559,4237315833064303522959802078134545244209348674),(1560,1094493471136735379),(1561,1121529913046393045),(1562,1094493471136465043),(1563,851282596369686674),(1564,100617260572735),(1565,1094477525197996179),(1566,423374102792110105),(1567,13355924648406880313355),(1568,1089990971155439762),(1569,15200693644017212915800),(1570,31133086873890827478229014),(1571,84628054112583101765001223),(1572,88860217178770492046499846),(1573,239464121622724994253444375838036306225504411889975325),(1574,810742502202146832),(1575,1135026962529230864),(1576,4169432586702557675537),(1577,12618090910408166268950),(1578,8965964399367460831366),(1579,27808651550416138681237526),(1581,1139547609419407541),(1582,921139219441970303187357696050),(1583,264950301641537240492568870991),(1584,4722789854223926640666),(1585,139104597016753),(1586,138548934844507),(1587,106115220611121),(1588,103916131229846),(1589,98967590600806),(1590,1121523863249158325),(1591,8929061902373466046630),(1592,1089970077414260850),(1593,104575551798932480008347677),(1594,972895730300936330),(1595,103366643630219),(1596,73147945024407458219982998),(1597,1139547611231781052),(1599,133605831155925),(1600,120406792102030),(1601,981904030141407378),(1602,120960977551507),(1603,2454451367623817491130021256298518),(1604,38689094629935190389702730),(1605,14698307731),(1606,1094478076094881962),(1607,842273196279382070),(1609,1094478076094660755),(1611,1909594969065898043),(1612,1121529913046163637),(1613,103366643761299),(1614,1179729),(1615,13651113095330943262770),(1617,9335174031210079281335),(1618,1558295504352665629),(1619,9298023808193931870364),(1620,9298023808193931911324),(1621,1103483076057931942),(1622,6899906535768877908119),(1623,98416425255046),(1624,8966135548799832473746),(1625,9187311815255613735056),(1626,114852675792886373519163437),(1627,986406525961658502),(1628,111225898279992691517685777),(1629,1094498968963571890),(1630,1094498968963571893),(1631,1504264403250921486),(1632,3357667750071486357530),(1633,1139544311555645621),(1634,1026926829993599111),(1635,8412584591307698479250),(1636,6973707026161065902218),(1637,837755298839748666),(1638,120409074057386),(1639,1441187619047702584),(1640,120410953179307),(1641,981886985562701887),(1642,6715407569834457809030),(1643,1116978479696125980),(1645,101167351914634),(1646,103366643630223),(1647,102815814008966),(1648,846779544618811526),(1649,103366643761291),(1650,133055739748507),(1651,864790096045736000),(1652,7084391996402309595200),(1653,1117012564556595289),(1654,16711983320),(1655,1121530459983372438),(1656,105562915332160),(1657,15369650290),(1658,960675626661731354803788120098),(1659,102814606057614),(1660,549957784193497929607120731413282958934050),(1661,12322834916638196359182),(1662,19109822912278910582534009236425588762),(1663,80273946525808),(1664,76473487157030168680571050),(1665,995415378779332754),(1666,96768433111175),(1667,864749958434742336),(1668,856712539572851272602679246874),(1669,139104597016748),(1670,139104597016747),(1671,139102516641963),(1672,475401317208923957865987940378),(1673,819718361281486902),(1674,75264598406562216347639958),(1675,102816753819825),(1676,105565330948159),(1677,968374534997622918),(1678,118209782366343),(1679,1139513522210095274),(1680,102816686727306),(1681,105565330915391),(1682,7084369478404239851583),(1683,864791194482761756),(1685,981890284097585215),(1686,1135012671428460607),(1687,864791193677455376),(1688,1099011912359174291),(1689,93469830946951),(1690,136905573728423),(1691,13577348635934797389872),(1692,1139516821147680944),(1693,50583440990263),(1694,9335174003719671251113),(1695,100616790794378),(1697,73148055839996933675049160),(1698,139104060145757),(1699,16617053857904990317674203731435069449),(1700,423388948413816894),(1701,34760011924705551143452694),(1702,9150548933144977547322),(1704,1950094376940568632),(1705,14942425704639981224002),(1706,102815545647238),(1707,136353804386393),(1708,11806461178467314008089),(1709,117657945448526),(1710,1103488023927365799),(1711,13577366650333239312401),(1712,128107601912018),(1714,117657945587801),(1715,1089954680358510679),(1716,16309174450),(1717,9298280542510085734567),(1718,136904567341208),(1719,846779544618852486),(1720,963875885588070463),(1721,12214476854),(1722,1121515067961442473),(1723,3468280653921995063325),(1724,19940793260981850140194676532354359330),(1725,963869288183242838),(1726,15053106169082238533698),(1727,34759975017706604103704602),(1728,10334953487),(1729,828762947891437703),(1730,120410617364573),(1731,6863017558368784269427),(1732,7707845546062093411765189583134806),(1734,27717009470),(1735,25569525822),(1736,4722929496601989201980),(1737,2535548816574497813501294384840738),(1738,96768432914471),(1739,563012079989268497),(1741,1121529912375124149),(1742,117660696887324),(1743,18777373889420711876228171802628988962),(1744,75264044959202359117283497),(1745,227057741840443),(1746,950361788171845811),(1748,76473745663674069051441309),(1749,963833549357342806),(1750,1139547611231649980),(1751,139104933011634),(1752,1585384724162642006),(1754,576496490592567352),(1755,28992077886),(1756,36574175471425634861252633),(1757,64684283546847403920375894),(1758,13872496542763753201720),(1759,4722789871267766296605),(1761,1049431081818857606),(1762,981870490338172944),(1764,864774697312247872),(1765,119852807888913),(1767,9187577548526832779416),(1768,1067478468093370536),(1769,16617236431784211581225751566692401181),(1770,508966138500841551),(1771,1134992875521056829),(1772,15052993575241854238749),(1773,8043356927472504954942),(1774,1693423836756484184),(1775,4722789871267564994586),(1776,73450287285873046319087750),(1777,626466575550026989830371754123),(1778,2535548816574497813508442351271970),(1779,1103507265045233832),(1780,13423403147),(1781,2434178864865653283477311055216692),(1782,114852675792881972318511157),(1783,38689869402176441069002778),(1784,702611574951075868),(1785,13872496536164938293303),(1786,13208332681419566997542),(1787,1094478076094881946),(1788,8389501006),(1789,1116992768381034553),(1790,1012665177679264895597375979554),(1792,4722789869068676046910),(1793,98967590600816),(1794,539769061058762446553242501160),(1795,33853022344527157685223464),(1796,138553095700573),(1797,9003105606937009922230),(1798,76473745596113478644859049),(1799,156546505898354161178027518096747805097990),(1800,864776896603971648),(1801,12802616916633994494044),(1803,13873068506513700372536),(1806,139104597057717),(1807,2064513),(1808,101167352037529),(1810,61578490273863),(1811,136349643120718),(1812,1116994972370542650),(1814,76472970675220451356410024),(1816,1135043455740772441),(1817,1135043456009175133),(1818,138548934844494),(1819,138548935000157),(1820,12987624804170586636380),(1821,1135024764043100249),(1822,83569729544279),(1823,123314603015261730619539481),(1824,8929075414271926919334),(1825,9150269686874443989048),(1826,14020660473500275425340),(1828,6789212565475876470904),(1829,626472924476817994559859818664),(1830,968389380955103382),(1834,119857237172302),(1835,76473745663672971553079447),(1836,1139547611231355047),(1837,316949224232528776009641082936),(1838,981886983817895994),(1839,316950433269073898224575283262),(1844,117657945636953),(1845,114855996206814692429742140),(1846,963872585039945786),(1847,963856092365529116),(1849,1094495120403906699),(1854,8043618171438351753274),(1856,9150454359204419666040),(1857,981834202629136455),(1858,846816877571543629023542894614),(1860,100949475365900790123339790),(1861,96768433111191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2424878 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec47b845504c1 0xe0c4a18919132a 0x13441e6846705e6 0x99407584cd090a) (w 0x28426a84db05c2 0x13c02882190452 0x19742d5858285e7 0x150c3e5877b0c6a)) (q (w 0x24f457889790d66 0x22c4489834d0a3a 0xbcc4648949126a 0x119c24283cd04ca) (w 0xb8407584cd09a2 0x8a405084d509b6 0x14602780510432 0x1dac43886610a21))) (q (q (w 0xcfc1a1856900c6 0x257c1c087268143 0x1d8c1488609061a 0x2c0c5a385bf0b82) (w 0x158422a86dd0ab6 0x10d40e088c71176 0x22e46b7834306e6 0x163442b88c11186)) (q (w 0x341c463421983f2 0x50441a88bf0126 0x86610c81190262 0x3c4114c60d1179) (w 0x866065821913aa 0x6dc5458db91175 0xd041b98de284cb 0x134c4af8c2a85e7)))) (q (q (q (w 0x22f423385610ec6 0x35fc58d88c710b6 0x50441a88bf0a3e 0x99417981190262) (w 0x9962c688c303f2 0x6dc18f822d13f5 0x27541398bed0596 0x13c409821904ca)) (q (w 0xd0c5778ce88433 0x22fc6bf883484cb 0x99408c813f025e 0x13c10c88c48703) (w 0x32c07582288433 0x15845c24229918a 0x22fc28f88c70aae 0xbcc0988141106a))) (q (q (w 0x7e446181ad036e 0x6dc1c04131859a 0x9cc0bd82c7117a 0x2314114813113aa) (w 0x23142c682190222 0xdcc43a4131809e 0x6dc674801105e6 0xb3451a826b0322)) (q (w 0x3ac26681110596 0x136c27488bd1026 0x232c09888c309aa 0x2b7c6354131809e) (w 0x8cc6bd824f172a 0xdbc1b982c50302 0x32c6b7834306ea 0x7e44ff81390102))))) (q (q (q (q (w 0x115442f42199696 0x2034308870d1606 0xe0e03f81808703 0x4d419f816b06ea) (w 0xe0413980ed096f 0x90c62842198432 0x5cc38680150b1a 0x4440718a3313fe)) (q (w 0x27fc4dd40158432 0x355c08880e31466 0x5600a8b4b09b6 0x86408882290595) (w 0x85210cc275002a 0x13a445e88130222 0x4c413a821909b6 0x56028804f002a))) (q (q (w 0x227c07380370449 0x39e0278037002a 0x5cc3f682430f35 0x38a410f81110e82) (w 0x227c073803709aa 0x5601b804f002a 0xb140c0824f0465 0x35bc1a182f306ea)) (q (w 0x1c6c0fc81390102 0x12da073c92501da 0x39c4ff871b04e6 0xdc00a88b105f6) (w 0x28200ac051009e 0x7dc6f140a184ea 0x3c05040e785e6 0xcfc139818e8143)))) (q (q (q (w 0x3ac6dd41318682 0x4d4095871e83ef 0x136c26682e08433 0x2a4c4fb422589aa) (w 0x7dc4064229826e 0x49c4b642f3815e 0x1d0c45d42fb826e 0x8cc11a89648703)) (q (w 0x35bc1a18345058a 0x314c2af44b783f2 0x1eec3a68ddd16e2 0x13e64bc89950e86) (w 0x145c1cb8b5b0981 0x265457584f90e9a 0xe0425b82e10ca6 0x269c06580e31aae))) (q (q (w 0x144027808102d6 0x39545754397802a 0x147c59344b78e86 0x25941048d3689f3) (w 0x128c3938c27061a 0x396c4c582ed05ce 0x1e5c2c6895912b6 0x1eec6ee86b30ef6)) (q (w 0xb44149420992f2 0x15b45e982cd0bce 0x256c5148b2d035a 0x1f3c65242938b1a) (w 0x150e44f8835117e 0x1c443dd877b0525 0x1562149c9790d66 0x5cc28f89830132)))))) (q (q (q (q (q (w 0x22b44b08843121e 0x150c149886b1236 0x8942688467079a 0x135426d82e101ee) (w 0x4e4094813b096e 0x82204cc00f009e 0x3054575845b08ba 0x14432980988413)) (q (w 0x22f204cc397002a 0x6dc1c084db17de 0x9964ea827304ca 0xe7400982d10081) (w 0x7dc577834506e6 0x206447e82730262 0x5ec3d340419376 0x4c41a2839d05a2))) (q (q (w 0x82426d84e90082 0x13c4bc871104ca 0x8e422e8c4a8083 0x259460a8aeb0e22) (w 0xc0410a417b92f2 0x5ec26d896111fe 0xdcc54e88430382 0xd0c577834506ea)) (q (w 0x247438682730262 0x21ac46c891b118a 0xbf2020c04f0082 0x30c411284d10b2e) (w 0x136c170817b81e2 0x1dec4ea838109aa 0x125c40641f78d66 0x13a4170817b042b)))) (q (q (q (w 0x7dc10484d509b6 0x23b20bdc6b30ef6 0x5e43fe41f78e86 0x32941d088430486) (w 0x243c388875b05a2 0x121c4bc899514ba 0x3ac11284670172 0x7dc26d896105c2)) (q (w 0x5ec462870d115a 0x144027804101d7 0xd0a020c099002a 0xc7a028c191031e) (w 0x1e9c0cc819d01fa 0xbcc4fb4179842a 0x1c3410484db09d2 0x384445f417b93aa))) (q (q (w 0x26409a817a83ef 0x3ac020804f002a 0x10602780150132 0x2664638d09117d) (w 0xf6426183d711e1 0x269c3a680cb1206 0x24d4040899502d6 0x13545ab83d881d7)) (q (w 0x32744ca8c150e76 0x3b40b5807f11e2 0x10400a80eb0e36 0x5ee5098b0681d7) (w 0x36fc35e808d02a1 0x20041a589791aee 0xd2c34c882502e6 0x22c4423891312da))))) (q (q (q (q (w 0x232409c81290276 0x894575408d8232 0x2bc05b813505f6 0x13c075808d0e36) (w 0x23d200ac041002a 0x32c0718d5715be 0x1065a589ff120e 0x6dc07387051c65)) (q (w 0x23d403d8b270466 0x1d8c11a8243100a 0xd14020897912ca 0x13c466892d0682) (w 0x7e400a89471272 0x1cc03f87b88083 0x4440b58d5711ea 0x2d2c51980ed120e))) (q (q (w 0xe741688a3280f7 0x25e43888131068a 0x1ec390804f119a 0x5449c80410e42) (w 0x125414387a88083 0x2bac6ef897b08ba 0x48c6df8ca5073a 0x1c441a5851f1aee)) (q (w 0xdc4ca875b12f2 0x146c28c85c280f7 0x23d422a8b270bca 0x21ec4b28349068e) (w 0x13c466892b11c2 0x24e44bc87970ec6 0x10445a8037128e 0x2012046c015122e)))) (q (q (q (w 0x212c046824302de 0x238443d891700f6 0x22d402788cd1256 0x23600a89470082) (w 0x1745a989a705c1 0x17628b8511081a 0x2c9a075cded0739 0x1cec04688f500ba)) (q (w 0x13c4bc89950ec6 0x22d401b89471272 0x269a02ec0150082 0x64262408d8102) (w 0x2c9c26b850115e6 0x38041eb8b0716a6 0x245c47a84550e86 0x1c8404b892b10f6))) (q (q (w 0x25e43b1890700ba 0xdc4ca874d0e76 0x251c49c8041116a 0x1cc6404151802a) (w 0x11543a18b071aae 0x265439d815111ea 0xdc4a38939120e 0x1743908041116a)) (q (w 0x13545ab4151802a 0x1cec47a84550e86 0x1c840a880f1132a 0x10445a803700ba) (w 0x4e4020c015128e 0x1ec094884a80bb 0x24ac470887b122e 0x10402e813b116a))))))) (q (q (q (q (q (q (w 0x544a3804f119a 0x17409a872080bb 0x212a094c041002a 0x238443d807b024e) (w 0x251c48b88b51256 0x174390804f119a 0x4dc00a81290082 0x10400a805d0e42)) (q (w 0x4d409c8720802b 0xf0425380948083 0x62c2fa405d8926 0x11cc61440958312) (w 0x232c4c488c68253 0x1745514151918a 0x6261768bb680bb 0x8264bc871114f9))) (q (q (w 0x4c4031800f1555 0x31dc098421597fe 0x89655a88ba8263 0x996467852b1069) (w 0x1fda0bcc1791375 0x4ec11442939b96 0x2dc30142298972 0x158403842f3816a)) (q (w 0x22fc46383819176 0x11dc70743979196 0x125e0788a5a892b 0x1c0c1ce898d0655) (w 0xcd41d644b78e2e 0x150e0fc83428a03 0x180a1e5ca190795 0xc7a2a2c2770912)))) (q (q (q (w 0x504555455f9836 0x10742864597801e 0x3c60788cb68b57 0x16a2d5c5ab00c1) (w 0x16e25682750272 0x12b608480c10e4d 0x812201c5bd0805 0x33441a140018002)) (q (w 0x170e0778c34840b 0x4122e7c35d1531 0x2fc6a34609817e 0x17f2306c105020e) (w 0x184632581df158a 0x6a40d183151461 0x240c2e789088c57 0x18022e7c83b1202))) (q (q (w 0x1c6a25ac4a9096a 0xa5a300c1350272 0x31a12bc0bf04ae 0x299444240c7815a) (w 0x19f433a8948852f 0x23dc2a589188cab 0x39ac48846939286 0x1d5434985050d33)) (q (w 0x134234ec0c513ce 0x251a012c029004a 0x1f5a014c6750cee 0x941f3469f88ce) (w 0x9607b89a709a2 0x3140b88adb0ab1 0x1b4601b8bda8d57 0x2a6236ac0c50f9d))))) (q (q (q (q (w 0x1f2c2db854b064a 0x26544bc878f0eb6 0x16f433b8037192e 0x1a62192c415018a) (w 0x1f42370c8bf069a 0x244c370845516fa 0x3d465746ef818a 0xefc1e085388e07)) (q (w 0x1d4e0628b748e0f 0x1dde45d834d1c89 0xc964648325118d 0x1b82351c0c50d45) (w 0x151c1cd46e18fb2 0x15c4437893d1282 0xbd21cdc0290cba 0x16f4233894716fe))) (q (q (w 0xd3432e839b0fae 0x27143bb8ddb064a 0x2c444ca871913ce 0xa419080370d8e) (w 0xf3413042f5818a 0x1b8428b82f48737 0x31401480370a2e 0x151e0b8853c85eb)) (q (w 0x18d44c842f585ea 0x31422a87d51cbe 0x1b1e244827a8c6b 0xdc58889e71679) (w 0x115435546e1818a 0x1b841a688bb1192 0x2c8c2548539078e 0xdc4ca89c50a2e)))) (q (q (q (w 0x31417a87070a7a 0x16f4709854a85eb 0x1b866768ac68d57 0x1c1e54c89d10a95) (w 0xbd433b867b1191 0x1e260628da285eb 0x1b1a17ac54705e9 0x192c2fd85fd0612)) (q (w 0x145c5d5479196b2 0x3145c74799818a 0xdc22a87988f37 0x2524467868511ee) (w 0x19544a742f585ea 0xbd62a382f48cab 0x1dda342c0c51755 0x1dde0628adb0f9a))) (q (q (w 0x145c3ccc0c51a91 0x1ddc19284d5006e 0x1bbc28b82f509aa 0x2b6c26a85170eee) (w 0x5644d3432585ea 0xc962a383248ddf 0x151e47384551225 0x233a3bbc41515f5)) (q (w 0x135401b85171a92 0x5c406282f5064a 0x31cc42242f58a7a 0xc9606280370fae) (w 0x170c26680f71961 0x2c443aa83248f3f 0x3a2192c0c5006e 0x2c7444240e987c6)))))) (q (q (q (q (q (w 0x13423d2c0c5052e 0x9407b81431bd2 0x25045878822804b 0x3144ca87d7138a) (w 0x3146758aea8287 0x239c65288388f53 0xc9459389128f73 0x26543aa89c50f72)) (q (w 0x15a43cf84671622 0x287419080370a2e 0x5b471c4325818a 0x145c4ca89c5018a) (w 0xc940628a1d006e 0x32c40588602864b 0xefc612479f899a 0x944d785fc8f7b))) (q (q (w 0x1b2c30e85c30ad2 0xc9419087bd004b 0x12243ca45c385ea 0x299c2b48d610bfa) (w 0x1b2c19085c31706 0xc9430e864719da 0x1a1c464432585ea 0x19f447845c38d06)) (q (w 0x19f449e479591ea 0x1b1c2fd47c39282 0x1ee2363c5690fa6 0x1f1606280370f9e) (w 0x1f140ba81430f51 0x145c5168b2308ce 0x50e3de8325006e 0x50e0a181710649)))) (q (q (q (w 0x50c30e85690f21 0x50e17a8321064a 0xc9645d8d3b1111 0x23223c8c0c515d5) (w 0xdc57547a9932e 0x135428b80c5145a 0x170c2ab47c58286 0x37c43dc47cd818a)) (q (w 0x17ec2338c730a06 0x1f343b189cb0ad2 0x50c3e2861d09aa 0x1ee6062851705ea) (w 0xbfc2b48e5719dd 0x187470e86c70f9b 0xbd419087b90d8f 0x1f5448947b98f8a))) (q (q (w 0xdc28b87b911ce 0x1d723dcc14309aa 0xdf428188c31aa2 0x119c1688415068a) (w 0x28ac518892113e6 0x1ee45c1890d11d6 0x13c417a80370a2e 0x50e06281430f8a)) (q (w 0x29d217acbf911ed 0x397c3eb878b0c0a 0x1d7606284151622 0x27da32ac0290ca9) (w 0x195a02dc0f700b6 0x1ee66fc88f10cee 0x9c613881f30f8d 0xc923e2c75118a9))))) (q (q (q (q (w 0x1dc35d43259c4e 0x111c281854b008e 0x15643b18a111396 0x1aee062841508ae) (w 0x9c61a08271067d 0x2bac3eb84d51701 0x31445188af17ee 0x17c097818e8f9f)) (q (w 0x24f23ecc7791802 0x63c19e47db88aa 0x1d443e289a5025e 0x112420a87da825f) (w 0x2dba3a8c0c50896 0x16342818759146e 0x22c445a88ad082a 0x145c45188af116e))) (q (q (w 0x4ac51d47c5818a 0x1f6c0b0812e8fb7 0x2d1423387c50ff7 0x15a443681430a7a) (w 0x2c7c0b68cea8f8b 0x244c48b890f0b1a 0x1f1447389191222 0x1d723e2c53d0a2e)) (q (w 0x6fa3aec6771336 0x51428b86ef0d76 0x1d742a288a110a6 0x228c4578517113e) (w 0x5c445b88b10cee 0x17dc37046ef8ad2 0x1fec377475d9646 0xd0a377c53d0286)))) (q (q (q (w 0x1f640ad87fb99be 0x9c20adc2751a3a 0x1f661b585e902b2 0x26444f3858f185d) (w 0x23546958b110faa 0x11542de86771216 0x15140ad47d5818a 0x1f6429c84250faa)) (q (w 0x21b429e85e70a2e 0x2464473890d0c66 0x229c48789131222 0x15a43e281430dde) (w 0x12a42578b2282b7 0x94c4e787ce8a73 0x1a7c2fd45458a2e 0x151430e88af0ad2))) (q (q (w 0x56c28b8253139e 0x94e0a188a3114e 0x13f400580df1545 0x2d3206fcb231962) (w 0x1d8c0ba88b11c52 0x37c23385031396 0x105428b85690a72 0x94c45188a7115e)) (q (w 0x1ef40a188b50cfe 0x37e1298171018a 0x94c06f86c702b5 0x94e062854881bf) (w 0x23d419282451799 0x39460f4325818a 0x2bac2338b248a8b 0x1ffa2a4c0c50fae)))))))) (q (q (q (q (q (q (q (w 0x2c0c121882302e6 0x163416e84550192 0x25044638933127a 0x15260628a1d0a92) (w 0xd5c27284e11c09 0x1c644b4839d0c82 0x1dbc3b38239047e 0x163416e8b270192)) (q (w 0x245c45f890f1226 0x1ef450e8549107a 0x15a4311853b084a 0x152628b832502b6) (w 0xc942a48bcb112d 0xc960628a1d0a2e 0x984281854509f9 0x1d8c50889cb0f36))) (q (q (w 0x31420a8455164e 0x225c1c788c88a8b 0x34ac29c8a010a8a 0x145c3de83251a32) (w 0x3144bf8e38864b 0xdd43ed812e8a8b 0xc9606f815b064a 0x15122a4c0c51c85)) (q (w 0x145c0ba8545945a 0x318c04d469f864a 0x2bb204dc36d1a16 0x26745d246c7818a) (w 0x13f459185f70086 0x15a404d86230f7a 0x56c19280df0d3e 0xc940b8832502ea)))) (q (q (q (w 0xe0e1c1816a864b 0xe0a0ecc1d91815 0x25bc37084f51596 0x37c2b486230bf6) (w 0x56c19287bd0c3a 0x1a7e2058e4a8c47 0x10f45ec87bd0dc1 0x188c1b68bb113e6)) (q (w 0x56c192861d01be 0x18440858a668c47 0x2f643238da90ad2 0x14dc30e837513e6) (w 0x18461ba89f31706 0xc246e88159175d 0x2e0c6d48ae30c22 0x14d41ba8c0713e6))) (q (q (w 0xc9430e86230a6e 0x2d0206fc15b01be 0x140c25783cd08ce 0x28444e5879b12ae) (w 0x145c4588b270ec6 0x1ef406288a3082a 0x50c45788a701be 0x1a043cd8bf2864b)) (q (w 0x31422a88b5113e 0xbbc58188ac8a6b 0x115429a84f31022 0x31444f88b51162) (w 0xc945c188af082a 0x145c45588a71146 0x1de2192c15b0286 0x5e402fcc0100be))))) (q (q (q (q (w 0x15a43b58d1d0e4a 0x37c19282750972 0x122406e8aa282f3 0x37c0bc800b0ace) (w 0x37c516804e81bb 0x9206ec0c501ba 0x17ec2338c8909aa 0x187428b87bd0ad2)) (q (w 0x228c45388af082a 0x50c0ad80dd139e 0xb0c5054025818a 0x1b2c3238a670ad2) (w 0x9429b8b8317b2 0x56c06e861d01be 0x328a012c1431156 0x1f3401241438ad2))) (q (q (w 0x37c06e861d0286 0x14e46a1402582b6 0x1efa06ec0251646 0x31425f40df818a) (w 0x56e062855a8287 0x141a0bcc0c50aad 0x3142824325818a 0x13ce0628502897f)) (q (w 0x154a281c0c50ab1 0x3142614505818a 0x131606284c48987 0x1422260c0c50981) (w 0x3144d14507818a 0x111e06284468a13 0x112a224c0c50891 0x3144cc444b818a)))) (q (q (q (w 0x14de0628ae88a6b 0x2c7229cc0c51605 0x3144be4553818a 0x156606286b28aaf) (w 0x26522adc0c51621 0x3143394567818a 0xf8606283e08c23 0x2c62311c0c5173d)) (q (w 0x3145d04673818a 0x1bbe0628b5e8d67 0x2d5a3b3c0c51735 0x3145e8479b818a) (w 0x1cb6062872c8f7b 0x26023dfc0c51831 0x31454847c5818a 0x1f3e06289908f9b))) (q (q (w 0x2fa23eac0c51311 0x3144ba47d7818a 0x202e0628a148fb3 0x262a40ec0c51879) (w 0x31458b4829818a 0x21b60628abc90b7 0x325a43ac0c51799 0x314541491d818a)) (q (w 0x16be06285ae92b3 0x25923eec0c50fb9 0x3146df495b818a 0x25960628dde92c7) (w 0x38e24b4c0c518c1 0x3146bb496b818a 0x25de0628dee92eb 0x396a27dc0c509f5)))))) (q (q (q (q (q (w 0x31472f4979818a 0x25f60628e8492f7 0xfea3f0c0c50fc1 0x31452343fb818a) (w 0x26060628b1292ff 0x13a4c3c0c516e1 0x31400a404f818a 0x5460628150802b)) (q (w 0xe9204cc0c50131 0x3143a143a5818a 0x177606285dc8e87 0x82203dc0c500f5) (w 0x3146444209818a 0x26263418944818b 0x130a4c5c2cb1131 0x119c262498d8e9a))) (q (q (w 0x264e1eb84c49323 0x265620a8cfb1201 0x34e41b6830917cd 0xc240f98862932f) (w 0x242469c8d3d132e 0xc244f982e89333 0x34e41b68d3d132e 0x138c273872685d3)) (q (w 0xbe4655864a932f 0x267656185e09337 0x268e226851b0a05 0x200a4d5ca670b51) (w 0xd6c07549cf8486 0x140a075cd7d061a 0x73404449d19426 0x38406d870e942b)))) (q (q (q (w 0x56c5098448943b 0x5bc4244a1f88aa 0x28ae101830c9453 0xe841ce81c306b5) (w 0x28d44ff814a945f 0x384251ac11101c6 0x115c3f74a4182de 0x7946d68396948f)) (q (w 0x1cd41a088cd0f16 0x1db41ba812b09b6 0x115c467883513ba 0xdc44f851d0a3e) (w 0x145c1eb84ff082a 0x294c52087ee94a7 0x50c0b98dc89483 0x2904279875713b6))) (q (q (w 0x317c52383d7082a 0x10544634a419482 0x22fc26e8093148f 0x46401b889f027a) (w 0x294c0b9881294a7 0x297626d8ac094a7 0x290a506c2731419 0x4fe09f8a5f8166)) (q (w 0x11cc532ca411189 0x17d45bb850694cf 0x29b62398a4094d7 0x63253aca67118d) (w 0xb3416581bd04e6 0x11cc52088c694ef 0x32a41194a419176 0x1eec3a284c294fb))))) (q (q (q (q (w 0x290652088c494ff 0x35a409f88cb117e 0x227c05980b1001e 0x2e1c39a4a83806e) (w 0x18144648b530b7a 0x119c20a866f0bf6 0x15a4462851d14ca 0x22fc4638a751196)) (q (w 0x29fc31f4a759176 0x1874466829709be 0x19bc55a85fb0c0a 0x38440980cb0972) (w 0x233c54189d51176 0x2994233856914ea 0x18fe45d88bf118e 0x22ec31f8a671195))) (q (q (w 0x7b231fc8c7117e 0x2bfc03885b30b8e 0x28e43b684f30356 0x1b5c3b98a111396) (w 0x283c34786950ec6 0x115c1e78077023a 0xdc20a8bfb17ea 0x179c45d851f0cde)) (q (w 0x11445c88571182 0x5b43f788350552 0x22fc31f8ad702e6 0x227c0b280cb0972) (w 0x23220f6c8c7006e 0xf3e50088c515be 0xaa45e3463f89ba 0x7b40b28a830972)))) (q (q (q (w 0x18fa532c037113e 0x275407088130196 0x29741e7463f9506 0x143c30e854094bb) (w 0x136c2fb88cd0872 0x15a41e78a5d15c2 0xd0c088816d021a 0x299431f81f915ae)) (q (w 0x59406584b903da 0x14420f6c037113e 0x284438838b02c2 0x28660082750ad2) (w 0x8061af81cb0401 0x7b40798a831551 0x158426e829c8717 0x12e42cb88bf118a))) (q (q (w 0x204c54189d50196 0x2b4446588c701c6 0x3cc18b834304aa 0xf3e01b889f03da) (w 0x77c5468a6900c1 0x23222cbc4b909aa 0x130c3a5873916a6 0x29b445f841d0b2e)) (q (w 0x32c25c88bb044a 0x10341a08a8313aa 0x2b4446588c5079e 0x7b446380f3062e) (w 0x19bc00a8037113e 0x29f21e7c1ed01e6 0xf3c162870501ce 0xe2c1a083431186))))))) (q (q (q (q (q (q (w 0x275401b889f062e 0xe2e54181ed01e6 0xe2c01b81f9113d 0x2a0c0f680f313aa) (w 0x9cc586819083db 0x4f410a820f0686 0x5ac25c80830717 0xdc44f813d03da)) (q (w 0x4f40f68972879f 0x27522cbc037113e 0xc0c165463f961a 0x9cc6348ce7002a) (w 0xf3c2cb82150c7e 0x7b40b584b90cde 0x85601b889f027a 0x854566822b15a1))) (q (q (w 0xdc44f813d02d6 0x2a840b5421583da 0x7b401b889f027a 0xf3c05c8a42879f) (w 0x8540b58081137e 0xdc44f813d03da 0x140c50987e0842b 0x22fa1e7c66f08ae)) (q (w 0x165e5208215842a 0x1fba0f6c1ed02d5 0x4ac41a8bf514a6 0x231c10a81ed0232) (w 0x1c20f6c037113e 0x28e43b9876d0356 0x11c3b186951422 0x29345078bf500ee)))) (q (q (q (w 0x115c33780370d76 0x147428f89b4808f 0x231c02381ab806e 0x4d461d8c9303ca) (w 0x1fc67887ef012e 0x227c45c885703da 0x165c4658215006e 0x105418d40479176)) (q (w 0x11c42c88bc812f 0x67c66a41ed8a86 0x14e210acca71952 0x39440988cd052e) (w 0x28044648455118a 0x165e02388bd01ee 0x18fe72b8bfd0d95 0x2824287851d117d))) (q (q (w 0x35bc1a284d50992 0x11c45e816501ea 0x1d72382c037113e 0x1fbc69287051aea) (w 0x8540b7816106e2 0x231c2cb863f119e 0xaa414d85691192 0x3d402188c31ade)) (q (w 0x1c0c0fc816902ca 0x22f407b8037113e 0x2d2c45e4165808e 0x165e01b889f008e) (w 0x103428a8a47117d 0x5ac4df8a010172 0xe5a382c59702ca 0x1e2c45f81ab1846))))) (q (q (q (q (w 0x111c28b873514de 0x115c4628705079e 0x1fc13c80b90fde 0x5ac03989bf1402) (w 0xdc44f81650b2e 0x20d408c8d1082cb 0x59409e88bf0256 0x22ec4638037113e)) (q (w 0x1aec0d5833e82cb 0x22ec33788b910ae 0x1fbc0a28165118e 0x6ae01b889f02de) (w 0x1cc03f8bfb0fdd 0x6ac41a88c71176 0x22f40b28205117e 0x11e01b889f008e))) (q (q (w 0x227c02381ed02d5 0x22ea023c165006e 0x4ac41a81191a22 0x227c023813d117e) (w 0x1b1a023c8c7006e 0x11cc283416588e6 0x7b64ed84c08357 0x12421cbc3d71271)) (q (w 0x46425f43cf94e6 0xc4c1858a9c8923 0x165e4fd8be68617 0x141a382c75b0a95) (w 0x40414b447988f2 0x15c03184408203 0xa5e1ba8dac80af 0x191a39ac2d11431)))) (q (q (q (w 0x350c246475d9ac2 0x8dc18646278c4e 0x21666c68bb890af 0x12fa45cc13901cd) (w 0x14bc33348c388e6 0x27ee23984c4936b 0x28062f88a3d0ab1 0x178a507cdfb1175)) (q (w 0x28dc4d04a418486 0x1312523c61110b2 0x26542234a4d8e9a 0x27864f0855a932b) (w 0x294e0c3818b0b71 0x5e252ec12b0681 0xa846364a658a3a 0x242414b883a94cf))) (q (q (w 0xa5e28b851d0a3e 0x1842310c3090c41 0x19dc6c84a6d8f1e 0x147c6ce4a758b7a) (w 0x29fe23086830a06 0x9fa541ce3f0a05 0x11842814a8b8172 0x5dc40587f49523)) (q (w 0xa2404e8268952b 0x1bd41ce82b7057a 0x36dc11f82390e32 0x23ec168826990b2) (w 0x170c190888b10c2 0xaf604888bd1ae2 0xc8443088fb04d1 0x2a8622a815a84d3)))))) (q (q (q (q (q (w 0x162c5b74aa989aa 0x2aa4365864f1212 0x24046c687630f2e 0xaf413489df11ca) (w 0x170c048888b120a 0x3632134c8bd1ae2 0x267215ecd710b86 0x192c30286590732)) (q (w 0xb442e189010b7a 0x1f2c3cb88bd13be 0x23924cec909057a 0x170c4ce8aa99552) (w 0x23fa4cec2bd0ec6 0x309c3c989530faa 0xfbc4b885e5040e 0x11540ad84eb07ee))) (q (q (w 0x23ec292852911ca 0xb746b888d310c2 0x2674329879705a6 0xb6c13482bd0ec6) (w 0x36c42e188bd1116 0x5b441d82bd0ec6 0x22f444582db1032 0x1564144869a857b)) (q (w 0xe84101823f06ca 0x5146c68711073a 0x194c190886111f6 0xc9628f832486cb) (w 0x12fc22e846d0dd1 0x1d5428f89650a06 0x46409e88f90ab6 0x272415b8255067e)))) (q (q (q (w 0xd5c11f81970ab2 0xe741d083450406 0x218447d87110ec6 0xaf41b2883b11a6) (w 0x170c6b888bd04d2 0x170c6c680911116 0x5bc3fa42699ae2 0x216457a82431076)) (q (w 0x9a44848d8d0e22 0x170c6b888bd057a 0xaf65a7809084d3 0x242447c836d15f1) (w 0x1fd21b2c52b0a3e 0x20ec1b28a9102ee 0x24415b8255057a 0x15644e482691116))) (q (q (w 0x241a15ec567138a 0x18a423085351342 0x93412888630fea 0xdb469c8d0b046a) (w 0x2a9a292c2d108ea 0xeb411a82510cda 0x240429289091b12 0x27143e582bd05a2)) (q (w 0x18442b38d8d146e 0xf215ec2690122 0x18a41b2890713d6 0x20ec6858605053e) (w 0xf60ba881902e2 0x14ac553853f1521 0x924431803d1212 0xc8411a824d13d2))))) (q (q (q (q (w 0x11840b8883b1202 0x165a01ec1770fea 0x17a4184886303e6 0x1d944f38ba9120e) (w 0x179c341852b1522 0x19c21b2c091075a 0x2664483809b0c0a 0xeb416883651212)) (q (w 0x20640b8883b1202 0xf40bb87f502ea 0x24444585e70d06 0x1f444e28a9086cb) (w 0xdb44848d890a56 0x20ec3fa83650a4b 0x1a0c15e817102ee 0xaf648082690122))) (q (q (w 0x4f44728bf511f1 0x241c2f482710232 0x14941d682d10a72 0x20ec40c87f508c2) (w 0xf40b8817502ee 0x240447e888b0cde 0xf6048890511fe 0x4f447c82970d09)) (q (w 0xa5e47e85e904e2 0x5d440c89eb1529 0xa5e3418297120e 0x5dc134459788c2) (w 0x165e2cb87f48cdb 0x241447f888b0cda 0x9a415e803d0122 0x24246c78d888cdb)))) (q (q (q (w 0x244341866d06da 0x9a415e803d1202 0x5dc53f87f484d3 0x1a0c1b28567138a) (w 0x24409e88f9120a 0x23fc0bb8596857b 0x222c15e85e7007a 0xa5c47f42bd8122)) (q (w 0x83214bc0911116 0x342c17485e90c52 0x365c3e289091aae 0xd040f988fd052e) (w 0x11840b8883b02ea 0xaf434181770fea 0xd9401e420d8122 0x17a454e403d841a))) (q (q (w 0x7cc685829f0c5a 0x5dc29287f4841b 0x242433b836b1076 0x2404048803d06da) (w 0x242429585ce807b 0x158462e42979076 0x2aa4365890511fe 0x1edc0b682970ca6)) (q (w 0xb4c1578c271032 0xb444ef82db05ba 0x23ec1a2839d073e 0x22f4134888b10c2) (w 0x28f43e587630e22 0xf42e18d710ab2 0x23fc3028c9e857b 0x24121b2c19f1a16))))))))) (q (q (q (q (q (q (q (q (w 0x176c28145259b56 0x19a4157851710b2 0x16d443185bb06ca 0x222c5f381e503e6) (w 0x18443c788bd04d2 0x2446b88559147a 0xd96482803d0b86 0x165e0d286291a15)) (q (w 0xd962cb852506c9 0x34c4247850b04e1 0x15a42fd8c110626 0xd943658dad0c3a) (w 0xf42e188fd1552 0x116c43a40918122 0x65c18686e91bb2 0x8e427084e506ae))) (q (q (w 0x94c2ee839d047e 0x218447d890713be 0x35c42e1888b11a6 0x1e62189c03d117a) (w 0x139c0ad43659506 0xd946ec852588ba 0x8fc11c8357061a 0x206416d881d073a)) (q (w 0x218447d83130122 0x35c42e1888b11a6 0x1d8c388803d117a 0x5bc41d4091857a) (w 0x2a3c54840918122 0x2443fa824308c2 0x1d8c01e88bd0b86 0x357a048c2bd0f2e)))) (q (q (q (w 0x149407542bd8486 0x28bc11f823906ca 0x5b440c82db103a 0x24448482970b7a) (w 0x222c469886111f6 0x22f46b885c304d2 0x1f2c3b18711007a 0xf46b885c31b1a)) (q (w 0xabc2d0403d9202 0x3ae39d85668123 0x24c201ec03d1205 0x9a619f860305e6) (w 0x12a428580b7091d 0xc4e28e8684852f 0x19721abca250131 0x136439343659b1e))) (q (q (w 0x3ac3b6452589ae 0x114c22787268b43 0x121c242827e889f 0x56c4f28c5284ff) (w 0x14ac342445389ba 0x48c19245cf8cf2 0x19b62e1895a864b 0x19c61eb898d0acd)) (q (w 0x1a6e3b68a130a09 0xd923b6c0370f89 0x181c42d4365869a 0x1cd623387348f33) (w 0x1fd61af83610d21 0x20660de86010261 0x20641b783731c05 0xa841654819836e))))) (q (q (q (q (w 0x6dc49284351c06 0x21860de860090b7 0xb2c12a8ab30df1 0x28f438c839d05a2) (w 0xe761a285591b6e 0xf5c2908473012d 0x1cc1c588f11226 0xe745a5816b1206)) (q (w 0x21845688945127a 0xdc42e188c9108e 0x6f442d8369041e 0x25e40c8949126a) (w 0x180404b81bd0261 0xda61668097837a 0x8cc1c5cbed19fd 0x25c7018213041e))) (q (q (w 0x306a1cec2a113fe 0xe2e4ff80970716 0xe741c58333059d 0xe764ff8a77012e) (w 0x24f420a856114d5 0x5ac47889350232 0x954139871b0106 0x2ffc489847313fe)) (q (w 0x25145a58903073a 0x25c1678097159a 0xce44b9871a873b 0xe7416789ff04e6) (w 0x28b4027439d812e 0x216e04b8b351033 0x29642ac8a3d0df1 0x18b4199838a90c3)))) (q (q (q (w 0xda41358925086a 0x170c2ac8a3d0df2 0x25c566839d10b6 0x2184682438b84aa) (w 0x1be41c581f306e6 0x25c5668559147a 0x1c6c1358255073a 0x216c2e189ff04e6)) (q (w 0x216411a8d048717 0x216c46485c3073a 0xc0c70181f305a2 0x1c6c13583690716) (w 0xb3c04b89ff04e6 0x18042a14097812e 0x25c07680f30e36 0x19521b4c0970586))) (q (q (w 0x521c5c04f06da 0x25c1c585c301e6 0xe2c671814a8717 0xe2e1b48097141a) (w 0x25c1c581f91a7d 0xda466d80968717 0x35ac1528d34873b 0xb140db833b01ce)) (q (w 0xe2c1b48097124a 0x7e4004860115a2 0x16ac48940e7873a 0x13545468a69053a) (w 0x380c0ed864f0c92 0x24f42b083410426 0xb24119825504d6 0x2b444a2893501ce)))))) (q (q (q (q (q (w 0x3dc30080811206 0xe2c1b480970196 0xe740fc800f0012 0x39e53685b8812f) (w 0xa7645a82dd113d 0x19ca19dc7250a1d 0xb8c402436984be 0x275c2a6438b8fc6)) (q (w 0x16cc46d439d8986 0x16a232ac3b1076a 0x128c30b485b880a 0x1f2c1a683650cb2) (w 0x19dc4a248619b1a 0x222e3c488b290eb 0x2972074c3bf01d1 0xdd443e48fb86ea))) (q (q (w 0x14e622a853890fb 0x145247eccbf11ed 0x2802498c51114c6 0x11543ee49538ac2) (w 0x23b409488e492cb 0x263647388f311de 0x276c3c88a7b0981 0x2a6c11949998ab2)) (q (w 0xf5c4fd499d998e 0x275e07988669343 0x26724efcc9f1221 0xb0c135827302d2) (w 0x23ec0c04169858a 0x1f1c0ed824f15b2 0x20411981310426 0x9ac13a816903f2)))) (q (q (q (w 0x38c00482c50586 0x19320b4c9d70272 0x15ec1e4857709ee 0x3dc16181690786) (w 0x25f4473416981c6 0x15de28f8684849f 0x192c326c4ab0925 0xc146b648fb9882)) (q (w 0x19fc06f499d9462 0x14fe29f850281bf 0x275e73484551ab5 0x22c44518adf1149) (w 0x31ba4f4c7c5006e 0x11220e8c1d103b2 0x292c54e41d988b2 0xfc42ef49eb83a6))) (q (q (w 0x35426143ed87da 0x38d429f8aa68bbf 0x2e542cb853f91ee 0x8d412682490752) (w 0x5224fdc8ef11e2 0x36b430e8271052e 0xdb41748d3d0086 0xe3c02382ab1a72)) (q (w 0x239c2aa86168293 0x7cc5b28bff0932 0x10c3d98b95007a 0xeb42f486c10612) (w 0x39143dc834506be 0x1d8c3b2874513ce 0x14fc28182410476 0x27ec0a488f71c6a))))) (q (q (q (q (w 0x23ac474866f11de 0x1fcc42e80371146 0x5d440b81711072 0xaac0bb8c9d11e2) (w 0x5261c780470c66 0x52447a82e30a91 0x11c0ba881702ee 0x18c0504149871e)) (q (w 0x5260a488888143 0x20c1188bed10bd 0x12fc6a282f484e3 0x1c643ad82170746) (w 0x1eb411a8b95008e 0xfa460d8cc50f5e 0x9ac19a8473131a 0xb3c47982550672))) (q (q (w 0x239c42f81bd159a 0x46409e81350256 0x29dc168827102d6 0x2d2c47288eb0cde) (w 0x27fc0a480371146 0x5210bc0371146 0x19bc138c34302d2 0xdc45181f90272)) (q (w 0x85c07980ed10be 0x6dc21a41498292 0x85e16682cb08ea 0x23c447b8a7511dd) (w 0x9240aa83ad068a 0x6dc302829f1c92 0x52416682cb19de 0x14fe02782ff0c66)))) (q (q (q (w 0x29d22aac2c51d15 0x15541c38d350c0a 0x23dc1a2820f11de 0x5241248155075a) (w 0x23c429f804f05fe 0xa94113866a8aab 0xbfc0db8d35172a 0x1922335c555009e)) (q (w 0xa7e4cd829f10b6 0xbfc518824d198e 0x1ee602783870162 0x15621c4c1710711) (w 0x13542fd846703da 0x18fc365861d11ca 0xdfc72085690712 0x155433587b9075a))) (q (q (w 0x13c17f8a310292 0x23c4341853f0196 0xdfe3148e1c83db 0x18841c384051671) (w 0x253229fc26f1b36 0x6f4234455590ea 0x85c0b482c9036e 0xbfc10bca3108ea)) (q (w 0x11a43ca804e88d3 0x5a4166404f83da 0x11a617f838703db 0x83c4f5840b1309) (w 0xa840e9827515a2 0x1de40fa818e8817 0x2cc2b48ae483eb 0xb3c2058c008c53))))))) (q (q (q (q (q (q (w 0xbca205c2750596 0x18a6314840b0ad2 0x102c0de81390319 0x19ae3148275059e) (w 0x4f407980f71bc1 0xdcc1b88ad50272 0x18a413a804f034a 0xa9615287d28ef3)) (q (w 0x2b440c780a115a1 0x4e409e8de08143 0x3cc07b82a50142 0x1de43148275009e) (w 0x3cc0fa40a18cd6 0x17e33580a100be 0x22f44658129117d 0x232a050c8c7118a))) (q (q (w 0x170c46388c512a6 0x81609e820483eb 0x182152c1a51a01 0x136c0bc462988fe) (w 0x7b60f682c88cd7 0x20c3bcc0f302d5 0x7b23dcc13d0f2b 0x6ee0dd885b8606)) (q (w 0x86243ac5791ba1 0x2c07842198272 0x1b4633d86d081e3 0x29924a9c6831521) (w 0x1a0c55049858cf2 0x27ae5fa81489337 0x5218dc31b0291 0x19e41d249fb8cfe)))) (q (q (q (w 0x4fe007813e874b 0x1f221e7c3cf0919 0x1a040c447c9806e 0x1aa635481488313) (w 0x522500cb5d0291 0x321c0a44a0d988a 0x25d601b89749427 0x5220a8c04702a1)) (q (w 0xd3c12b4a2595be 0xd3e33b86a284af 0xd920f8c18703e1 0x33f40a44365806e) (w 0x25ee33b897a8d47 0x12524c0c6791301 0x12d413444958766 0x7d602381f484d3))) (q (q (w 0x1e9225ac6870bb9 0x170c3c845dd8b86 0x18d633f86348f4b 0x189a000c0030001) (w 0xdc25b40038c86 0x8263408208896f 0xe7e1ca85c3073d 0x3a2313c63313f5)) (q (w 0x19f44bc40e98786 0x5462e181508787 0x287a12bc2d504ad 0x19d43cc46818d06) (w 0xd9633d83648ceb 0x385a33dc2f917bd 0x1a0c3a147998f86 0x19de33b86aa8e87))))) (q (q (q (q (w 0x22eec0470bb9 0x18740014001800a 0x16343807a8007 0x8ca03dc0e112e5) (w 0x150a343c0830372 0xd4c65a46ab8282 0x24a401286628f87 0x23e22bcc57b0af2)) (q (w 0x25ce4ca84491d06 0x25e61b689f31c59 0x68440c82ff03a1 0x392422f82c883a3) (w 0x206417f8633136e 0x15a42d183788593 0x6dc221881905fe 0x380a221c81905fe))) (q (q (w 0x5d40aa844306fe 0x110e04b881905fe 0x434202863f09ed 0x1b2c5ce8c7f059a) (w 0xb241bc81b70ad2 0xbfc31989b702aa 0x1a0c221410d9032 0x68433d44059c3e)) (q (w 0x110e37d88ae8343 0xe4e0aa83930591 0xbfc1dc8d390219 0xbfc1c9410d9032) (w 0x74608681d11032 0x4340e8822703d9 0xa7a086c81905fe 0x43417f8b3b06f2)))) (q (q (q (w 0x74640c8469070e 0x9c6628cc9179d 0x11a417f8633136e 0x1e9c40c81d10a7e) (w 0xbfc1c382cd0162 0x28444b940279032 0x74659384550ec6 0xa7e40c82ff064d)) (q (w 0xc9e22a85bd0f79 0x1c6c39188550e3e 0x55c23a829f13a6 0xbfc027853f0592) (w 0x6f40db810d1032 0x34d214fc569004e 0x9c14f8d6b1aba 0x9e40c82ff021a))) (q (q (w 0x3dc16584130599 0x9c004881905fe 0xb2634d88ac853f 0x229c4528e6d115e) (w 0x5d464e8685006e 0x101414f8171094a 0x27a2027c04f021a 0x39ba1bcc8ad1cda)) (q (w 0xe1e3e28e3b0b9e 0x5d40658379006e 0x4342028c9d13fa 0x13c14f80270276) (w 0x3ac744402782e2 0xbfc10b8026809f 0x206a013c1771032 0x140c26e8e3b0a3a)))))) (q (q (q (q (q (w 0x22d2086c4b902b6 0x155a10bc81105de 0xdd4097429f85c6 0x122413c8602825f) (w 0xde6558891885ff 0xe4e47b894911fa 0x1f1a1dcc01d0d11 0x282c6d68b370436)) (q (w 0x104e1218a46880b 0x251a14ec29d1105 0x11a644b88c905ba 0x13de3348a970759) (w 0x233440985391191 0x202a29fc8bb118a 0x1d0c4a3467b85c6 0x36b410d8b368d37))) (q (q (w 0x1c6e16e86d08df7 0x23da3d3c24312b5 0xb8c29c47bd8a3a 0x22da40cc9170f8f) (w 0x2296510883306ba 0x50a3dec7bd11cd 0x4dc4ea48fd87ae 0x389447849958276)) (q (w 0xb84013803c936f 0x224c06a882085c3 0x22ea260c8fd0982 0x13324eac8c908aa) (w 0x5bc3f649e989ea 0x287e22a88b093f7 0x1cb2204c409022d 0x10a64aa84290762)))) (q (q (q (w 0x28864cd89e511f9 0x5e40ad84511af9 0x1340ff81f0945f 0x30a0ffc32b0652) (w 0x32c2a940c387e6 0x1fa63f48586948f 0x111a52ec415127d 0x18740ef4a63882a)) (q (w 0x170c36a835694cb 0x1b56532869e86af 0x160a520c4591481 0x9c41a40218042) (w 0x29ae17182ef1062 0x162234dc69b11e9 0x1e721eec3dd0362 0x147c149479d8016))) (q (q (w 0xa4e3c887c5088a 0x1b62535ca6b1011 0x2a9c00e8121023a 0x28dc130854b0b6e) (w 0x1da450889cb1472 0x32742de8b270ec6 0x105429587f11002 0x1b645088a628db3)) (q (w 0x327459383df0ec6 0x16ca36cc52b1002 0x1612213c427085e 0x1a7a0e2c1cd038a) (w 0x1b2c5328ced0542 0x382c32542a19b5a 0x22bc2b088ac885f 0x16ce68988948b0b))))) (q (q (q (q (w 0x145c12b86051501 0x5c44248dd9061a 0x11844a985e30482 0x156c58481771006) (w 0x222c01b87630f2e 0x251441389371166 0x21dc46f89891132 0x95e0fe82a5124e)) (q (w 0xd0428581590f19 0x282c25480b9135e 0x95c37d861d1512 0x15a42dd8315063a) (w 0x86c108819f034a 0x12a4285853a833f 0x1f12108c6670bf6 0x1bec150421b89b6))) (q (q (w 0xa861b38df684af 0x370a18ac3671919 0xc146c141e183c2 0x12a6350832886cf) (w 0xbc229dc4570f89 0x1bee145869f813a 0x2322373c00b0dcd 0x102a445c7ef0a6a)) (q (w 0x2b9443880b70166 0x176c1b2495384ea 0x5f22edc7530d0a 0x5f617382ed0c72) (w 0xb9e07680f30e3d 0x1d8c28285d70ce9 0x5fc41a42ed9b1a 0x11142eb865906b6)))) (q (q (q (w 0x5fe0e6882d107e 0x19642f1828d1455 0x10c41438cf8888b 0x5fc22285bd0b96) (w 0x7342cc8d7d1aa6 0x20b441f88290c76 0x29ac2918607106e 0x36343e587bb0f2e)) (q (w 0x5fe33e8559147a 0x6d601381b51061 0x2e2422288350b96 0x13942a88d7d02fa) (w 0x1e5c3dd87cb02fe 0x20dc416883f1b1a 0x5fe29186070cfa 0x22941a981b51069))) (q (q (w 0x194c416883f1066 0xa1e29b884a836b 0x298415c809f08f5 0xc3401382891062) (w 0x1f741ad8203106a 0x28f43af856314ea 0x166c6db85590dea 0x36343dd863d0c3e)) (q (w 0x354c4f787730e7e 0x136c27285511afa 0x148c293817f050e 0x20dc416883f18ca) (w 0x212c30386530cfa 0x10c41448cf882ff 0x19f431e861f0b36 0xd8a143c5cb0c0e)))))))) (q (q (q (q (q (q (w 0x5f414681b50642 0x1c9c3748709050e 0x1f2c51e85cb0b92 0x156443686750f2e) (w 0x20dc416883f1b1a 0x1eec303897b0cfa 0x19f427084e51b1a 0x310a0bec17f1096)) (q (w 0x5fc0be8d8d05da 0x5f642586070cfa 0xd020bfc6050b4d 0x143c65886df0e4a) (w 0x90c46341b5890a 0x120459142878ffe 0x2552176c3c109da 0x30da1a9c7631422))) (q (q (w 0x187454485fd0912 0x10c6121880686c7 0x13ca1b1c3631b59 0x105c0924445939a) (w 0x31458280cf01a6 0x22ba069c4730e92 0x5bc3f6851d0d76 0x214c0a281490cde)) (q (w 0x140a23dc0371142 0x19bc28e845702f6 0x9c44fe417b8292 0x4ac337800903f2) (w 0x34e26e80d28913 0x200c3f187e70fe2 0x524337803702f6 0x744481417b8a3a)))) (q (q (q (w 0x2d2c0a2851d02f6 0x5ac039816f02da 0x13fc23d812b0816 0x14746a5417b8292) (w 0xf5c391870f082a 0x3cc4d48a9312a6 0x5240bd80cb01da 0x13fc23d84891696)) (q (w 0x1474069870e82f7 0x2a4c0c1870b12a6 0x3b407989a90dd6 0x524337803709fe) (w 0x147435d8d1883a3 0x213c443816f1a5e 0xe3c0a4866f006e 0x24da29bc145008e))) (q (q (w 0x74428e80d30816 0x23fc0a4866f006e 0x5b4410886b11b2 0x14dc5a5848902f6) (w 0x34e0a2847b0256 0x51618d8d8118ad 0xd74290834f012d 0x35520bdc149008e)) (q (w 0x5ea0e8c2cf037a 0x254c391870f08e6 0x2d2c27f89a91526 0x29f20bdc0f301da) (w 0x4e40988343058a 0xc6e079808103f2 0x194c18d817b05cd 0x1d6c279417b81a6))))) (q (q (q (q (w 0x4a423984150f5a 0x1c344dd870f0e46 0x5aa173c25504e6 0x2b5452582c70456) (w 0x52420582e70686 0xb9c0e842c79696 0x5241638d55159a 0x5ec3298b4b01a6)) (q (w 0x11cc34e42c78a42 0xe8c480893f0e26 0xb3404b82d10e0e 0x74419c8233046a) (w 0x52433784ff0232 0x11c1ae85211696 0xb1c04181bd159a 0x20c0b5865302f6))) (q (q (w 0x512163c17b058e 0xf5c32984ff094a 0x21140a4841508e6 0x2d2c41d840b1092) (w 0x183c34f41459086 0x13142f785f50092 0x276c51e844b00e2 0x1d643ab87390f1e)) (q (w 0x11cc20a85610a0e 0x6f45668849108a 0x51408c8219002e 0x20b441b883b07ae) (w 0x5ec4ff82c71086 0xe3c0a480371696 0x2c9a0a2c0d3008e 0x5ee54c87d1138a)))) (q (q (q (w 0x225c023835d0292 0x5146938521112a 0x5160698047071e 0x39f40a4817b1161) (w 0x51445284ff006e 0x34e02380d30ca6 0x16443938615032d 0x34c457417b8b1e)) (q (w 0x2cba069c145006e 0x19420a2c4dd01aa 0x1ccc65c41e183c2 0x22c422a82c8858f) (w 0x44401e851d1cda 0x22bc013866f0086 0xb260698149006e 0x1b641a289b90ded))) (q (q (w 0x20cc73e8177075a 0x19bc27f81570492 0x16f416480d30292 0x17a20abc037115e) (w 0xb9e013854f0712 0x1bda18dca670759 0x2a9c36c87a1138a 0x115418d823504a2)) (q (w 0x5c441988af0292 0x194c164815705ce 0x5c473e803701a6 0x22c4069803709fe) (w 0x39f46ea4157806e 0x162c45885bd02e2 0x34c0a484ff02ae 0x98a0abc037115e)))))) (q (q (q (q (q (w 0x5d41a288331c52 0x34c01b83ad02e2 0xdc45785bd02ae 0x5c473e86f68593) (w 0x116455387a1138a 0xb2411a82510fda 0xdc45780d309fe 0x94601b88b10292)) (q (w 0x3544588a131159 0x44401e8d4d1022 0x22d412882d10086 0x9c01b888302ae) (w 0x1674256415781a6 0x1ac44cb82df006a 0x9462b786d70db6 0x1d406680c10e39))) (q (q (w 0x167404781070212 0x23e2b78001006a 0x183435480cd00d5 0x172400081490806) (w 0x14a035c5cb032e 0x19c20b812100ea 0x30408280cd0d2a 0x4047819700d6)) (q (w 0x7bc35787630ade 0x9245a4828504a2 0x1ffc0ba8823049a 0x225443788db108a) (w 0x3243b786b90b92 0x2a9c01b85e30b96 0x12942818769146e 0x8d433784ff02e2)))) (q (q (q (w 0x9c0a48177193a 0x100a029c0d30ca6 0x17cc2b1846d0b1e 0x24fc32486050be2) (w 0x1a444a086c90c42 0xeac15682df05c6 0x28fc064858b0ade 0x22542f185cb0ec6)) (q (w 0xa140ba882310de 0x1da451b8aa71692 0x13fc0b884a50a06 0x5dc64e82350cde) (w 0x92432980270292 0x2502035c0d3049a 0x135427481ef8c9e 0x2a9c411806b00a6))) (q (q (w 0x140c2c58769146e 0x19bc11a83ab0192 0x13fc0b884a502ea 0x194c0a48177193a) (w 0x10c0f7405381a6 0x1ae26a8d6509d2 0x12405182010249 0x16dc2f1865d003a)) (q (w 0x152c2798a530caa 0x28dc4f3826114c6 0x1d9450889cb1472 0x19bc01b87630ed2) (w 0x327427f8171094a 0x15bc069865302ee 0x4962de8149082a 0x12940a481ef964e))))) (q (q (q (w 0x34c27f865302e2 0x162c0f7806a8403 0x5c425281750292 0x1ae27f80d30ca6) (w 0x5c425285bd1ba9 0x34c329814909fe 0xd7c0bf864a83df 0x1d944a0840313ce)) (q (w 0x139c6ea82410086 0x1bdc06484e909c6 0x7bc42287ff1aca 0x12940ba81770292) (w 0x13fc069865302e2 0x7ba035c06b09aa 0x19bc4118503024a 0x13fc0b884a502ea))) (w 0x34c3298177193a 0x24b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,76473745672684019098738888),(2,279804675381591002585202180125),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,136351723864192),(15,1324114368224616471),(16,59485062437019639940397353020015870024),(18,133605495619799),(19,1581239),(20,16644055165),(21,68915671629080378624761991),(22,118761685926023),(27,516155),(30,14362787926),(32,1116995522328051832),(33,14429921343),(35,12885426239),(39,316946806011882599434980302862),(40,842257802512646278),(41,797205861105360959),(42,118211594346630),(43,8707854109071897878667),(44,386607293668238145668766643469147292467217),(45,8966085996559346057350),(46,8929206034601757261958),(47,133603213631566),(48,120960977617100),(51,16616688715103144019930474951534026758),(53,4612194975219033038873),(56,13355924648408021327914),(61,10336018567),(67,82209907568657337390530567),(68,297137347494716228791800496162),(69,25942769225118331704216396750799578304220217090054),(70,118209782169739),(71,115198978678627187206745765445419148399598441491331558226209742865),(72,59822521210098784730594229708680224808),(73,3357703778868505321498),(74,203417369329699),(75,12550856816),(76,12766128789284396204058),(77,76473708774670279739097240),(80,111834567520387253479669810),(83,130869245464505973024653331),(84,134700644655253),(97,3166841946426044148030950735741819418986127386),(98,4722780864069048614986),(99,954879131560116373),(100,508963938672173104),(105,105561505620031),(110,995415378913583304),(111,544999332760977464),(115,4722848421910810181674),(116,118210990121095),(117,22482518078),(120,120410953146515),(127,9187577545777181294761),(128,1116998272919207993),(134,106394770266968807229284432),(136,12416393279),(138,9335079442422691332250),(146,563012081935704088),(148,111829881547431942942285874),(151,1139544308938154118),(152,846779546565034118),(159,120409073836179),(161,1540279456911474758),(162,3394592767814343778329),(164,639039),(165,101167351873674),(166,13208386729564038815782),(167,1089973376754573481),(168,1089976667638071334),(169,118209782366271),(170,139101174431917),(171,102262970736703),(173,193522637144144),(175,981902926401323098),(178,38689869393186286123597850),(180,1121499123834839191),(188,193522637176920),(189,4549901937576752113299368082287969705744760866),(190,74959156763271189135605788),(193,80273610948643),(196,11806461178467313852433),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(207,76473302680582231860379762),(208,139104932520117),(213,12765664862997775466522),(217,1324087979945549830),(218,5030639288877096410457339300364434),(221,1121499123834757255),(223,9799065616),(226,1612345298024603689),(227,59485042142221567771490253207658119174),(232,842273747578871958),(236,12322933991431280402446),(239,136905573990569),(240,75264635254997320633229446),(246,1121499123901980838),(247,4612194984016132923455),(248,32040223802813787805122570),(250,1089976670725079090),(251,981890282352779328),(253,102266125508746),(255,6368939089060312379133258705018920),(256,4612194984016200032319),(258,120410953179314),(260,76472675203001665288912952),(261,129359047465727611898249228),(262,626470808303073699870308458667),(264,626471413319534456980045529243),(266,5111642646223766930732129627259014),(267,9150422813657874776121),(268,102814740168732),(269,576527278596030526),(270,864788446845304984),(271,1117010367815032890),(274,117660629655616),(276,986406528176316550),(290,1253457),(291,277328793864097631546246447120),(295,103371200875430372879032342),(297,66524816007216),(299,1139547611231650008),(304,12322906976431257542726),(305,4612172455569883889693),(306,1135012669683376192),(307,282280554095039643588122443794),(308,73450582465323217091780786),(312,56524034341011500796264576),(317,837769598330101906),(318,1089973376620331187),(319,8080642294215360282803),(320,1089973376486105234),(321,73147133372170714242826386),(323,864770300876505137),(327,114852675792881974466011165),(329,8043483056852662157374),(331,121510397894811),(334,9150449853955188408377),(335,38690090862199910749888537),(336,1094480824873951386),(337,76473708779200817468481708),(338,9335142475223409205418),(339,118207634554904),(340,1089973926375932043),(350,13577366650333239451665),(355,101252260268172000826359825),(363,1094495670428459155),(368,14362820694),(370,11806492703664504217625),(372,76473745659151227903459504),(374,136905506873557),(376,1338782651207984607975840436797446),(377,133605830647955),(378,1134992873239355453),(379,118207567044691),(381,85222017073245),(382,8929174493463661822102),(383,1094498968694907027),(387,7121285487298574753916),(389,9187505471138766872729),(390,15089887040847405711394),(393,576529477887721534),(394,1094480824873951402),(395,864793943195304000),(396,1116998273120780440),(398,1116994424628682904),(402,1558295503815794717),(403,4612194984014454939677),(404,1414163272303001642),(405,1414163272303001626),(406,1414163272302936090),(407,1135043453861634153),(408,1414162721943142426),(413,9150688562879261024410),(424,11585118260682304167978),(425,1589814654229102662),(427,73148055731840163940646938),(429,123617277192009961460531234),(433,626472924476808984064419119286),(434,563009333223759931),(435,1121496923670519943),(436,4722884429266077171738),(444,1135026961186938955),(447,139104932602037),(448,896326621125189899971633610794),(449,864776900698112150),(450,1094492919300546707),(451,76170222544830299038679102),(453,9150269686871960772624),(454,1135043461781430389),(456,1117025756146180201),(457,1504340828637593614),(459,1116958684124667975),(461,12323321316393806856271),(462,284752808613717738307371589654),(463,1441187619047702576),(466,563013731203350588),(467,9150548929847785488473),(476,117570655692437422308712458),(478,14794739153262386675778),(481,4464621029226359275576),(485,75264044954698759892730040),(487,1089988771796639886),(489,136347026014313),(492,136353804058713),(494,13208332681419566800903),(495,4169446095851568455709),(496,827042477460455760500823244872),(500,56826413437437686773530766),(502,13577380161132188737607),(509,106394770402113081545195648),(510,1116991675178483832),(511,9150553451042148909206),(513,37783101318056363772248104),(514,626472924476817994562544238760),(516,70427898891316682393043092),(521,316949224232465717916732997649),(525,12175328519691929477130),(531,1630361895557537869),(532,55497419007054343473973257905663180870),(533,13429788193594314154028),(535,75264635376617605148655798),(536,9297807599673260122161),(537,1630361895557636173),(538,8412557571359201657000),(539,126941195970631135958482956),(540,120410617782426),(541,130306826453197),(545,128455231085861850963198000),(546,1589821252104241226),(547,1504246261309063182),(548,1504246261309030414),(549,1504245711217672206),(551,123314603015258981840576578),(553,38689869388680487002906646),(559,1026919682631073959),(561,1712272),(562,76473745672675772358877330),(564,1116998272918880313),(568,58657297095320940653945650920039317567),(570,106115422945453),(572,12765664862996902658067),(574,562165413741641321675455296180960576946210),(577,1089950282312196177),(584,1558330689396105298),(586,2332724718724998253256490438705158),(587,73450656243292862095245459),(592,37783101309046965024546833),(594,138553096110173),(596,1950091627960090666),(601,73450582456316567458594962),(602,4464621020978478563384),(603,1059731987519132603201716969498),(607,1558296054712647706),(608,103369872876489152425246799),(609,1540279456911376406),(610,1540278906820018198),(629,2434136767347830231678982132613144),(631,1026940026482163865),(633,1558296054712647754),(635,7464553198301734487226637532143696),(636,1585329197348937757),(637,21270163250965454835942612282177503294),(640,7121285486749288890523),(641,193522637176912),(642,1585337443753328720),(643,1558295504352788506),(644,124523824041323385426788400),(649,986403780672307293),(658,15052993573043837698114),(662,2515266406971510306941989988876316),(663,1139536064883155144),(666,193521630511121),(668,4464621029225755246617),(669,576509136117153809),(670,138553297944732),(671,1116998270905221176),(673,102816283836555),(674,136349643145278),(675,14630469713),(676,1116976280135909432),(677,12765628834750780792858),(678,11437499272096421175318),(679,6863008549519725232191),(681,4722645736836559159318),(682,138554706501746),(683,4722911482202137542712),(684,28186771518),(685,27918336062),(686,1117012562409136157),(687,74960485199096211819397262),(690,108211921663782136115421222),(691,28723642430),(692,227),(699,576510785451704349),(700,1139536614437609586),(706,102262299713594),(713,2454431560583041301546289728946210),(714,13208413748962376736809),(715,139104932561077),(719,13282196222757367775272),(720,316944992623171196288982704190),(721,626472924476808980763803721880),(722,136355079970966),(724,15638003880),(725,120960977617035),(726,12322934004626561294350),(727,63145347830456800377835441619514777626),(729,100063276458038),(737,1572993),(742,4103505916690493054526937070523963172245274690),(743,68724845953053),(745,16913375404),(746,15906472108),(749,38690238422643900768829499),(750,74960485185570012660121622),(751,12617969311017995788313),(756,136902151209129),(768,102814740168816),(772,84628054252211733247762454),(774,25577393810344079191474197003519500690074068238353),(776,28455206974),(779,13724918087124272185396),(780,7627107077052457967525339045756980),(781,13724936103172250435636),(785,8296332496021207130562548075782162),(787,12282019961),(788,990912328974901452),(789,1121522214183026840),(790,9335169527058145902764),(791,9298262528113656627335),(792,9298276039463032750258),(794,37783396483988587360673854),(799,626472924476817994562208727191),(806,1103514964244193426),(810,24294293571),(821,1585337445699518551),(822,864726866744279088),(824,38689426653311919024750614),(825,576493191252230170),(827,309520072839559989372977274906),(829,4464621029224144379921),(832,508955141706661902),(834,70374918848574),(835,96768433135751),(836,14351864145614343323654),(837,837769596048105535),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,12766281925968196763674),(842,14942159955973048975366),(843,15089733908562725388294),(844,14020507349463677485116),(845,136347495628862),(848,3547451),(849,2332742054721546701964535277076506),(850,14499591230488700059682),(853,120409074057355),(854,986399381686542483),(855,3547409),(857,846853145309220565352855535686),(859,3514649),(860,3547417),(861,21269818378194717900985311825171283985),(863,3547421),(864,14794739135668052885538),(865,219906621038646),(866,14499591248083033849922),(867,4722780864068645797914),(869,1139547611231617208),(870,10884029392041627942946),(872,1441220604597854264),(873,3350823),(874,76473745663674070930456748),(876,43525941674080270886871056),(878,508966138500808783),(879,1099011914909573335),(880,136905573990600),(881,1094495120471548039),(882,1135024762164027481),(883,1089973376687194247),(884,14942313105852063088706),(885,100615448510488),(887,12322888955985366491143),(890,3547447),(891,1585329197415915537),(892,13651725658006848667698),(893,2373205349243847972272472986828806),(894,3416379),(897,118209513709706),(898,15827788350986566361114),(902,80273610948710),(903,1089951383434608754),(906,1135043460169924701),(908,3547457),(909,11806479223652350386231),(912,1116972981198831736),(913,80273610948714),(915,15052993570294320398402),(917,11806479192865622130736),(918,454634856505781752285016908601761049657410),(920,4169378540207890579470),(922,1121514518204801081),(924,3481935),(925,3514703),(927,3187027),(928,972895729361543322),(929,62128313196606),(930,3383639),(934,3514711),(936,1504252308622983182),(937,68723839295536),(938,3416411),(941,3514715),(942,1121530462131118290),(943,916177787583101432530488442964),(944,68725584363582),(947,1504253408134668358),(949,1099011914909311159),(950,70374650413115),(952,96768433111055),(955,109412398870107956041179215),(956,100615649869959),(957,3449191),(958,3481959),(962,2434166482744992868098160277864488),(964,27717009467),(965,3416427),(966,9335151499467107565724),(967,3481963),(968,70374918914110),(970,12282183815),(972,1693489807118647352),(973,100953275899619970961244239),(974,133605092409491),(975,73450582442805770187129014),(977,64986625826348284874268807),(978,105559291002942),(979,4722875425365827223569),(980,864776897878794299),(988,120409074098311),(990,138553095594062),(991,508966137426739217),(992,76473745663672971553325268),(993,114852675792886373519155245),(994,70374650413118),(995,4464621029225755238425),(996,11806492703664504242205),(998,562985691509047338),(999,4612194984016132833342),(1001,16376553650),(1002,38689869460746876463071270),(1003,4722888963654916128830),(1004,544999332492476472),(1005,118210050629767),(1006,4612194984014522073136),(1007,316947410474810426097557692478),(1008,1504245711217238030),(1012,108205650081569638412247110),(1018,117270416639030957860732957),(1021,842270997189116038),(1029,4464621029224211488785),(1030,684627416971264024),(1036,614084150112145694543290228761),(1038,35737819283481),(1047,963152110539021030930667094022),(1064,819735405792378934),(1066,837749804301860922),(1067,1012665177679242374300435759121),(1068,576496490592534576),(1069,1121499123834757286),(1071,80273610948686),(1072,61811698261949137306118874455045791796),(1073,963869287847886934),(1075,842273747645841542),(1080,8966135553199758000274),(1082,130304208887976),(1084,139104597278924),(1086,139100771729565),(1088,1135006073687965820),(1093,1585372631615078464),(1106,1135009371148263485),(1116,9335079424828693086347),(1121,12765664863547799822362),(1149,9187568539678109270162),(1150,12618036865563303231567),(1166,233104854622267),(1176,9298145413631751454874),(1192,1094495120471548102),(1193,8966135553199758074039),(1194,1504246261309063238),(1195,1504264403250921542),(1196,4612194984015730008106),(1197,576496490592567344),(1198,9150233644884560453681),(1199,3383655),(1200,136349643227225),(1201,576510785451679773),(1202,4612194984014454964272),(1203,136349643309145),(1204,576493741612023834),(1205,1585403418477854812),(1206,119857237327965),(1207,5132053817913626334644123978662043),(1208,1657386792527921231),(1209,12323406943609860775950),(1210,35738087718941),(1211,4722884429816101527578),(1212,9334921798841533825192),(1213,4612208498113751253054),(1214,103371200875429273300230166),(1215,4722911475605067776056),(1216,68725382823965),(1217,9664512081),(1218,193522435842136),(1219,188030850195478),(1220,16241401970),(1221,8929052891873461289014),(1222,13651680605516021219378),(1223,7505387898412236316570225952514146),(1224,1540347076876484630),(1225,12618036865013211848726),(1226,986393881913376832),(1227,15052993573043099418649),(1228,66194370797584786511085590),(1229,193521630511183),(1230,136904567341239),(1231,18136064257745605194104854),(1232,103367400792108542871592982),(1233,1585337443686146125),(1234,1094477525801844870),(1235,118209782169742),(1236,124806851911818),(1237,128107534418070),(1238,14020088512500382261301),(1239,837771247731761298),(1240,139104596893867),(1241,1139547611231568050),(1242,9335151504965135564988),(1243,7516905543),(1245,963850593868234838),(1246,1134987380043858044),(1247,864791193812328511),(1248,37783396492987539472703513),(1249,11806492703664571375664),(1250,3514721),(1251,120410617757883),(1252,3449143),(1253,3383643),(1254,2892123),(1255,8928872712701510950961),(1256,184176788340816),(1257,1134987379708313724),(1258,12885565504),(1259,117657945448529),(1260,16980418780),(1261,3449175),(1262,26599578134329822517215302),(1263,111833681617250121631350834),(1264,4722888963653842223154),(1265,1117010367546597430),(1266,2892119),(1267,3416445),(1268,1121514518809354390),(1269,3948013093976497405969),(1270,16309330098),(1271,14315123807345938333762),(1272,1139516821147631770),(1273,16980418748),(1274,120409073827982),(1275,824241204979908742),(1276,102814740168794),(1277,102265117949968),(1278,10335993995),(1279,12550586507),(1280,287236849679589296934451019839),(1281,950362337122140307),(1282,284744949599716521441556217878),(1283,4722762847470978908182),(1284,37783101309053563637825553),(1285,1139547611231699122),(1286,3800425643785501270038),(1287,1116998272918601785),(1288,3383631),(1289,299615645461891783584133873686),(1290,297137347494716231541116469282),(1291,2842967),(1292,1121514518809747640),(1293,1139547611231748312),(1294,1089955232597753970),(1295,102260017848378),(1296,4169428079804328591439),(1297,8929061886975671803965),(1298,4169428079804328435734),(1299,1134992875118403645),(1300,133050638680092),(1302,2031745),(1303,1010265462251925879489613652034),(1304,16711983288),(1305,102816686727315),(1306,102816619372607),(1307,3481969),(1308,3383659),(1309,14429667463),(1310,3449203),(1311,3383667),(1312,111225898279994890541080593),(1313,120410617364618),(1314,11437499272096421175334),(1315,5571493205101207019570),(1316,874060931337305936670510252112),(1317,102816753819802),(1318,1932092074401251350),(1319,3122240455364105195389349438561857214248787978),(1320,85837127803408787347546131),(1322,10335928343),(1323,3416435),(1324,9335169527058145902769),(1325,8966144560948835467414),(1326,1089933788093997131),(1327,986372990924120202),(1329,12322906976431257542670),(1331,136904768463029),(1332,134706416558269),(1333,702645112874147868),(1335,120960977617083),(1336,1878064273109434418),(1337,120410684416142),(1338,4612208498113751007292),(1339,842274297670189194),(1340,986406529451647123),(1346,76473708765686722736128212),(1347,11585073225236054728730),(1348,1139547611231699154),(1349,1089987120515678387),(1353,100615448510550),(1356,14020088508102268911676),(1358,1026919682631098536),(1359,91819556847751),(1361,118211594076294),(1362,1094495120404332698),(1363,13577366650333239574576),(1366,7084252354570109820987),(1367,118211594215559),(1372,1116998273120706712),(1373,9298280542513307254996),(1375,105560834596928),(1377,136903694680169),(1380,2028404386284037923462673126735878),(1381,119861331779735),(1382,1094477526070509718),(1383,136905573728361),(1384,1094477526070542490),(1385,869297544030929050),(1387,963870386017198219),(1390,1094495120471548054),(1392,1094498968963555482),(1395,193522167308361),(1399,1139513522210095258),(1403,12322888959833657188366),(1405,13356005721448725102666),(1406,4722762843622621134918),(1408,134702725243050),(1410,4722780864069048614938),(1411,12322888959833724805134),(1412,1657386792527913033),(1418,38689020824942297481789462),(1421,3357703783266551832602),(1424,145657470096019569166547312004427082432546),(1425,118761685926088),(1427,193521630543951),(1430,13208413754460270772294),(1433,1585335795895197713),(1439,133603012305043),(1441,1139540462862344379),(1442,9298276039463033012434),(1444,98967590600810),(1445,118210050842687),(1447,106115422896285),(1448,103366643785875),(1449,12322934004626561294410),(1456,118211594363033),(1459,1666466560019808338),(1460,284758853980834210783664201807),(1461,120960977551547),(1462,2535581007851665260734022372622370),(1463,13577366650333239771215),(1477,114852675792886373922201692),(1478,118761684885575),(1480,8929206035155875692742),(1482,98967590600782),(1483,972895730301067417),(1489,138546787311687),(1490,1139516821147631786),(1495,1139516821147566234),(1497,1089975025887764626),(1498,8929066404872709161106),(1501,8929215044004330766538),(1503,103367400792108542938767439),(1504,11806492703664235683857),(1506,1666466566462398514),(1507,8929210537651897254026),(1513,8929061901822569136274),(1515,120960977551443),(1516,1121521666105204940),(1518,1441220604597854256),(1520,6789090952341407989849),(1521,1139547609687875765),(1522,8929215044004330766411),(1523,8929070911221921120426),(1526,842273746773524627),(1528,1135041812513849533),(1534,76473745663674071132086487),(1535,120409141239978),(1537,1914087023150121030),(1538,102816485294234),(1540,8043483057952845250653),(1542,136904768422005),(1544,139104932790485),(1545,921139219441970303187357958226),(1547,1121523865060548665),(1549,101716235460750),(1552,118761685459015),(1555,123616834470152191827386402),(1558,297140974714950986839901093940),(1561,1121529913046393045),(1563,851282596369686674),(1564,100617260572735),(1565,1094477525197996179),(1567,13355924648406880313355),(1568,1089990971155439762),(1571,84628054112583101765001223),(1572,88860217178770492046499846),(1574,810742502202146832),(1575,1135026962529230864),(1577,12618090910408166268950),(1581,1139547609419407541),(1582,921139219441970303187357696050),(1586,138548934844507),(1587,106115220611121),(1589,98967590600806),(1592,1089970077414260850),(1594,972895730300936330),(1596,73147945024407458219982998),(1597,1139547611231781052),(1599,133605831155925),(1600,120406792102030),(1601,981904030141407378),(1602,120960977551507),(1605,14698307731),(1607,842273196279382070),(1609,1094478076094660755),(1612,1121529913046163637),(1613,103366643761299),(1614,1179729),(1618,1558295504352665629),(1622,6899906535768877908119),(1623,98416425255046),(1625,9187311815255613735056),(1629,1094498968963571890),(1630,1094498968963571893),(1632,3357667750071486357530),(1633,1139544311555645621),(1634,1026926829993599111),(1635,8412584591307698479250),(1637,837755298839748666),(1638,120409074057386),(1639,1441187619047702584),(1640,120410953179307),(1641,981886985562701887),(1643,1116978479696125980),(1646,103366643630223),(1647,102815814008966),(1648,846779544618811526),(1650,133055739748507),(1651,864790096045736000),(1653,1117012564556595289),(1654,16711983320),(1655,1121530459983372438),(1656,105562915332160),(1657,15369650290),(1658,960675626661731354803788120098),(1659,102814606057614),(1665,995415378779332754),(1669,139104597016748),(1670,139104597016747),(1671,139102516641963),(1674,75264598406562216347639958),(1675,102816753819825),(1676,105565330948159),(1677,968374534997622918),(1678,118209782366343),(1679,1139513522210095274),(1680,102816686727306),(1681,105565330915391),(1682,7084369478404239851583),(1683,864791194482761756),(1685,981890284097585215),(1686,1135012671428460607),(1687,864791193677455376),(1689,93469830946951),(1692,1139516821147680944),(1695,100616790794378),(1702,9150548933144977547322),(1705,14942425704639981224002),(1707,136353804386393),(1708,11806461178467314008089),(1709,117657945448526),(1712,128107601912018),(1714,117657945587801),(1715,1089954680358510679),(1721,12214476854),(1724,19940793260981850140194676532354359330),(1726,15053106169082238533698),(1727,34759975017706604103704602),(1730,120410617364573),(1731,6863017558368784269427),(1734,27717009470),(1737,2535548816574497813501294384840738),(1738,96768432914471),(1743,18777373889420711876228171802628988962),(1744,75264044959202359117283497),(1746,950361788171845811),(1750,1139547611231649980),(1751,139104933011634),(1754,576496490592567352),(1755,28992077886),(1758,13872496542763753201720),(1762,981870490338172944),(1767,9187577548526832779416),(1769,16617236431784211581225751566692401181),(1771,1134992875521056829),(1774,1693423836756484184),(1778,2535548816574497813508442351271970),(1779,1103507265045233832),(1781,2434178864865653283477311055216692),(1785,13872496536164938293303),(1786,13208332681419566997542),(1789,1116992768381034553),(1790,1012665177679264895597375979554),(1793,98967590600816),(1795,33853022344527157685223464),(1796,138553095700573),(1798,76473745596113478644859049),(1806,139104597057717),(1807,2064513),(1808,101167352037529),(1811,136349643120718),(1812,1116994972370542650),(1816,1135043455740772441),(1818,138548934844494),(1819,138548935000157),(1821,1135024764043100249),(1822,83569729544279),(1830,968389380955103382),(1836,1139547611231355047),(1838,981886983817895994),(1844,117657945636953),(1846,963872585039945786),(1847,963856092365529116),(1849,1094495120403906699),(1856,9150454359204419666040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2424878 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34634480d1188d 0x31405181210771 0x19bc6608afd0e62 0x1dc41740c58292) (w 0xfc42cc87510c2e 0x1edc2b784990e4e 0x4740a380d082ff 0x103c20b817f1636)) (q (w 0x72c348830d018a 0x1efc32b836106be 0x52464e866f04c6 0x22542b7812500d6) (w 0x1dbc35c88db10de 0x1d944f387631422 0x5dc3ff88450dee 0x9c0b884a50402))) (q (q (w 0x31627f80d30ca6 0x167a019c033010d 0x4240bd861307f2 0x1fd416a80bf074a) (w 0x1a5434b87830d22 0x21e2b7868d0d12 0x40c23783f916d9 0x2f406684bf06be)) (q (w 0x494035811d14a2 0x1ae446d886f112a 0x1d8c4e5876f0d7e 0x5dc3ff88450dee) (w 0x9c0b884a50402 0x31427f80d30ca6 0x105c0908cc081a3 0x34404341038292)))) (q (q (q (w 0x236c437889500d6 0xcc2e485cb0d72 0x1dbc35780c50bb2 0x1ffc27f84a50dee) (w 0x8044228103024a 0x5240bb8c9d02e2 0xce06980270ca6 0x176401982df011d)) (q (w 0x1abc35c80c50b92 0x21143ff86f70ede 0x80444a886f11b6 0x327427f8171094a) (w 0x194c013814902ee 0xce092806b01a6 0x1a443fa80bf00b1 0x452780cd0d12))) (q (q (w 0x1a2437789328003 0x1a441d6834514a2 0x284400082d105aa 0x172412086b90d7e) (w 0x3243b787630b96 0x1ffc37b86dd0206 0x21bc46d891f108a 0x1ac01981ef112a)) (q (w 0x52464e8053024a 0x9c0b884a502ee 0x627f80d30ca6 0x1a4452a82d50c11) (w 0x248c3fa82630b8a 0x7408c811d0d12 0x984531854b00e6 0x12940a48103127a))))) (q (q (q (q (w 0x427f865302e2 0x272c508876f0d72 0xce06989850ec6 0x5dc0a486d90ffd) (w 0xcc44b405381a6 0x52402984570002 0x13ca019c0d3004e 0x16620a8261171a)) (q (w 0x135426e803d127a 0x1d8c4e58a110292 0x1ae013866f0a06 0x52402984570066) (w 0x13fc0b884a50002 0x21ba019c65301a6 0x21e0c3818b00e2 0x23e1d7826111b5))) (q (q (w 0x284451c80870066 0x14c22b85030ec6 0x5c425281490cde 0xce27f80d30ca6) (w 0x20dc3f286bb1089 0xb7c0834087905a 0x47400386c314aa 0x152c039801d0232)) (q (w 0x6540a4826114c6 0x40c01a8395127a 0x1ae401b8177010e 0x1d8c4e58a110ede) (w 0x12940a484570a06 0x23c33784ff02e2 0x140c03587631422 0x21c029803308ae)))) (q (q (q (w 0x5dc0a4866f006e 0x34c3298171094a 0x5d4412800109fe 0xc4a019c00101a6) (w 0x1edc43040358cf2 0x1f3461385eb00a7 0x1e3c2de83510b6a 0x29d46db86a1123a)) (q (w 0x14a035c037069a 0x1782029c037184e 0x1f3403585eb1bd6 0x1e3c51b83510b6a) (w 0x128c6db86a1123a 0x10b401b834d14ea 0x2c82035c5bd06ca 0xb64216806b07ea))) (q (q (w 0x28dc39587dd0bc2 0x128c6db8719123a 0xd9401b834d14ea 0x163c49c406b8b7a) (w 0x128c49588e10e4e 0xd9401b834d14ea 0x222043c8b50b7a 0x21c1db84330ac2)) (q (w 0x309c1b2891d0f1e 0x22d401485bd00a6 0x24ac11f887b0472 0x1f3c22788f4810f) (w 0x21ec0358c27010e 0x128c014892b11c2 0xd9401b834d14ea 0x1ae45a89410b7a)))))) (q (q (q (q (q (w 0x1c6403582d30da1 0x22d401b80291b6e 0x183424d81048053 0xd1433688ca80d7) (w 0x111c48a840d0d5a 0x170c2b3873b14c6 0x120c4798073127e 0x204041870f00fe)) (q (w 0xe8c1a28130810f 0xb44583873d0e32 0x2d2c5198937120a 0x4d4043838f1132) (w 0x1fc479870f0906 0x170c03980830102 0x1de409840879196 0x226465838f1132))) (q (q (w 0x23e17784df1425 0x5ac03f89cf010d 0xe3c35588991a7e 0xdc45983431196) (w 0x21e4a68001122a 0x24fc4828d671411 0x5dc4018cd10a56 0x21c5a7884902ea)) (q (w 0xd0c4a68001122a 0xdc459833f068a 0x6dc69f82ce810f 0x232c1c7889903f2) (w 0x21c577836d153a 0x24a419f8343041e 0x222043c0371166 0xe3c44c81310106)))) (q (q (q (w 0x83401b88b31196 0xdc45989290666 0x2043874089810e 0x23c41340c58106) (w 0x32c07180cd9296 0x31460d816b03da 0x9cc0db8905126e 0x31c41c788991696)) (q (w 0x2ebc14d83731196 0xdc45980890682 0x33449b4089810e 0x5ac06580e302d2) (w 0x2d2c1398905018a 0x22cc465838f1132 0x2f1a066c087006e 0x290c05c8bb519a2))) (q (q (w 0x245406680270552 0x21c044894d0002 0x3302000c0371166 0x3274424891514ba) (w 0x5240b88177027a 0xdc4598119010f 0x87400640898002 0x8cc52c83670376)) (q (w 0x9ac01981bd129a 0x226448a870f018a 0xe3c09e812b0272 0xce419a80891196) (w 0xdc4598929016a 0x3cc0e840898002 0x4e409a88990e1e 0xdc45988cb071e))))) (q (q (q (q (w 0x46404380890002 0x251401b88b30002 0x21e06a8a0c8003 0x1f1428c84510e4d) (w 0x27144d189970f22 0x274422340898ace 0x1454287840d0a2e 0xfdc31c8784816b)) (q (w 0x67c33440c5839a 0x200c23086850a2e 0x31c40aa831102ee 0xd142f480270b2e) (w 0x2512066c001128a 0x359c00088f30e86 0x34650e80f5120a 0x2454401851f1451))) (q (q (w 0x23cc09f87910a76 0x1c3c07789051ace 0x26240008a1d01a2 0x26241388bb481a3) (w 0x7e409c800f0012 0x2bc52f40d181a2 0x14ac54c40af8e1e 0x36343e58945129a)) (q (w 0x34e2aa8001127e 0x177a084c4550b9d 0xd54069412189be 0x34e4a688b31092) (w 0x194c2aa834d12d1 0xc840b880d2824b 0x34e09288cb0ca6 0x95406582b11315)))) (q (q (q (w 0xe442f2412585a2 0x5ee18282ca828f 0x34c4a689890199 0x90c0b78802819b) (w 0x416d885901a7 0x209a0bfc3211446 0x232c511817f02da 0xc844a28989019a)) (q (w 0x99c11f8858819b 0x4493809d024a 0x226401388cb0b86 0x9c06988ca813b) (w 0x264c48240d39132 0xb2c13380f7014a 0x34c42c82d105d6 0x276c0b68827013a))) (q (q (w 0x232c2ac83491446 0x33444c80270b86 0x251400089270512 0x24dc12a832111e6) (w 0x2744c48968813b 0x2744c48672813b 0x18b40db885a813b 0x342c19e8b01086a)) (q (w 0x23cc1cd8b90819b 0x24144a584ff1822 0x5b44138d6709d2 0x147c4a68849127e) (w 0x135430887390a3a 0x262400087c50d0a 0xbc0f2823281a7 0x4ec459870f013a))))))) (q (q (q (q (q (q (w 0x3214288811916d6 0x255c224840d00e6 0x145c3088739079a 0x24544c480010d0a) (w 0x15f44b8409d81a6 0x4962df87670866 0x46c05e825d014d 0x226405780450d12)) (q (w 0x27bc29680f701ea 0x21dc1f783db09d6 0x194c24e892711be 0x32c48288f3122a) (w 0x2ba022c0d11166 0x103428880f50276 0x132c233804512ae 0x36dc482809d09a2))) (q (q (w 0x18cc28b87c509aa 0x245449b88f3024a 0x1e3c342893f01a6 0x36343cb86110e72) (w 0x2d4a022c0011312 0x23cc02284b917ca 0x184439c89371822 0x1a1428b87c509aa)) (q (w 0x34c48a89890002 0x143423f8a84808b 0x2762dd8929081a 0x25c404e8c2112ad) (w 0x1ce46c687970722 0x1a1428b84d50c22 0x136c48280d3122a 0x1f144a584e9104e)))) (q (q (q (w 0x23cc02289890002 0x29d41488db4808b 0x18204ecc2706b6 0x191c55d83c50956) (w 0x34c48a851709aa 0x1f3c34287c50b16 0x262449f8045129a 0x25343e783910002)) (q (w 0x2514000893f008a 0x1e5c0a38944808b 0x8d44c480011b1a 0xc245614061808a) (w 0x9344a28c710bca 0x13546c687970492 0x8d44c480010f8a 0x2512053c061008a))) (q (q (w 0x8d4327858b0bca 0x29c465885905a2 0x1354022823500c2 0x26246c687970f8a) (w 0x115447940018002 0x189a000c001128a 0x1861668045837a 0x206a053c2c703b1)) (q (w 0x982057c82b0066 0x15843bb40d181d6 0x15a436f802481a7 0x4961a9850481d7) (w 0x20920a3ccbb0001 0xa8c685417f8d06 0x67e0b38cdc832b 0xc42ea83bf07c9))))) (q (q (q (q (w 0xbcc13481991686 0x330c4bc836d0672 0xe5c50341cd82d6 0x15240e680cb0fb2) (w 0x5dc5168d57193a 0x7740cf823303f2 0x25e4302861d03a6 0x194c01e83071a16)) (q (w 0x330c1b683ad05a2 0x2a220cfc0270ad2 0xc720e6cdad052e 0x7cc56981cd02ea) (w 0xeb40138569033e 0x1894685419f86da 0x67c126824912f2 0xdb4685419f86da))) (q (q (w 0x74e1118b00839b 0x7361268979039a 0x7341d682e90329 0x6560cf836d004e) (w 0x67c0ca81f30549 0x1a0c44b4195804e 0x7363418912833f 0x76641280d5112d)) (q (w 0x7761eb8457140d 0x24f20f7c67f02b5 0x15a410842018d06 0x31ec6d6843d02b2) (w 0x2ebc2cb8be70c3a 0x9c70f8a2d06da 0x15ec6f341598b86 0x2e42b48a88841f)))) (q (q (q (w 0x387c1b68c3704fa 0xa6c2e18027145a 0x87630180008423 0x211a120c6831161) (w 0x2b2419442518d06 0x98e3418e0284bb 0x24d2133c1770b85 0x1a0c47842698d06)) (q (w 0x9f63128e1c84e3 0x2142c30904c5 0xc3c14242899366 0x2f6470642858b86) (w 0x165c13142979462 0x5660f981588547 0x9c2152c1710b85 0xf411981670f36))) (q (q (w 0x291406580d5035a 0x1eac37a87390a9a 0x5fc013819f0f5e 0x9a20b3c5c302ea) (w 0x19140b385f10ac2 0x32740aa82d10c0a 0x67c12f81770492 0x1e32158c5c3004e)) (q (w 0xf427884ed136a 0x59c37a854d01aa 0x69c152819f0f5e 0x5d40bf815505a2) (w 0x28b41248c9d004e 0x26da0b3c5c302ee 0x3541ce82498d06 0x19942e88bd9007a)))))) (q (q (q (q (q (w 0x69c5168027033e 0x13542e1815505a2 0xb1e2e1817502fe 0x1bc43be82490b05) (w 0x132c01e80d50a9a 0x158420085f508ce 0x191c2c582690b52 0x97c1588167058e)) (q (w 0x904100819f0002 0x5d40bf815505a2 0x170c51680270bd2 0x9c2b4842e82cf) (w 0x26ba124c61d0b86 0x15a43e985fb0916 0x36b412484af0f1a 0xa9401381670c3a))) (q (q (w 0x59e2e18155145a 0x1534198811914a9 0x17c43d786f50d42 0x8bc13486050ac2) (w 0x31ec000825f1a1a 0xb440b381e510ea 0x67c2f481a502aa 0x28b41208201004e)) (q (w 0x28b42f482a30b86 0x56413141678b86 0x28b42f4816706fe 0x5d40bf41598b86) (w 0x19bc50241678b86 0x170c1d4815882ff 0x1ed416a861a8493 0xf4406586e90a9a)))) (q (q (q (w 0x160c1e6827109a6 0xa5c32484250b16 0x1c043be86330ca6 0x15cc1d984671392) (w 0x18140b385f50932 0x97c37f8a3d0be2 0x2a1c10082690ac2 0xd141088daf0002)) (q (w 0xdec5168263050a 0xa8e2e1815906ee 0x7ac2dc841904e1 0xb5462e87b10d12) (w 0x3544cf854d030a 0xa8c01e83dd08ee 0x28f42fa83b302ce 0x1bfc3be878f1392))) (q (q (w 0x194c0138a870e02 0x158412f8633068a 0x36bc000820104d2 0x170c0ac8a2d0422) (w 0x79c25487ae83d7 0x1a243d8869118ba 0xd1432981850362 0x158412f81c10c66)) (q (w 0x36bc000820104d2 0xddc108837b04c6 0x9440f5811b023e 0x170c0ac837d145a) (w 0x1a441ee868884e3 0x1bd40c381e70f02 0xd1413882bf02fe 0x9a42b0825f0382))))) (q (q (q (q (w 0x36bc00082010cde 0x35408d811f0422 0xdf412881eb02ce 0xddc1bd8a2d04c6) (w 0x237208dc5c302b2 0x135407f411f8d06 0x295c4c781050a5e 0x1bcc376878f0d6e)) (q (w 0xa4414a854d0de2 0x158414285730236 0x36bc000820104d2 0x73408c82110346) (w 0x59c06a811f0246 0x98c1be825103d6 0x5641bb837b145a 0x327458340ff8b86))) (q (q (w 0x8cc08d807311d2 0xca40d682d503ca 0x1a8439c82bf0a9a 0xd143d787ab0dea) (w 0x36bc134800104be 0x47c33782670422 0x564516816701aa 0x181407f411b8492)) (q (w 0x158412f811b0be2 0x36bc000820104d2 0x3fe0ac8a2d0422 0x1444243841d0331) (w 0xa5c51d85310872 0x48c0e680ff007a 0x94413181eb0232 0xdec0138a2d050a)))) (q (q (q (w 0x170c0ac837706fa 0x170c013819e81ff 0x5641b6824101fe 0xcea07fce1f0b86) (w 0x233208dc6df04fe 0x5cc0ba88050f4e 0x47e07f894715ae 0xafc740824d1b29)) (q (w 0x36dc2a986f50202 0x2b4444d811f01ca 0xd041a2834304aa 0x3fc4ff80cb0102) (w 0xcc0da8916823f 0xdb40ba894f15ae 0x27fc08f838f008e 0x2b4444d83411876))) (q (q (w 0x25744a3411f8ad2 0x1f611a823300fa 0x24b466286871d01 0x6e403e895a82b3) (w 0x3fc44d88cd071e 0x84c54f823280fb 0x1f41fe41678106 0x47c4d2815902ce)) (q (w 0xd0c6028341068a 0x1e545d9407d95a2 0x47e1a0800b00fa 0x56608f8c9b0e41) (w 0x32bc0948aa3120d 0x24e408f87210172 0x156451e807d0002 0x245a0b3c0ff04aa)))))))) (q (q (q (q (q (q (q (w 0x25040b3817f9486 0x59e08f87210172 0xdb44a7803302fd 0x5640b3838f008e) (w 0x1c8413980b91136 0x541544159823e 0x3fc03e8159023e 0x1fc0b5411f8686)) (q (w 0x59e041804082b3 0x59e0b3822f023d 0x5fe52180b91999 0x22da0cfc79d0001) (w 0xdc669815782ae 0x73607f8566836b 0x7fa0f5c3d31279 0x7260e4825f05a6))) (q (q (w 0x20ffc0ff148d 0x179c1404201890a 0x84e13780008423 0x2120c6250001) (w 0x17ec00042498bfa 0x98e2ff800084a3 0x2133c9a50001 0x3fc1d042698bf2)) (q (w 0x9c62f3849284df 0x5e20adc0ff02b5 0x1874000417981fe 0xa0607f864084ff) (w 0x2142c0ff0c79 0x179c24642958902 0xa9624580008547 0x1962158c5f70001)))) (q (q (q (w 0x3fc28142c781fe 0xb2e07f865a8593 0x213ac2750001 0x9dc000427984f2) (w 0xb9e07f85e484ef 0x2174c0ff1385 0x179c55d42eb954a 0xc1e07f879085df)) (q (w 0x2184cae10001 0x3fc57e430f968a 0xc4e07f85528623 0x2c5218dcacd0001) (w 0x3fc582431d81fe 0xcc62f38b908643 0x155a19dc0ff1b19 0x3fc6db434f81fe))) (q (q (w 0xd7607f855886a3 0x18421afc0ff0ab5 0x2cfc000436181fe 0xdde619800086cb) (w 0x21bdc9510001 0x179c5dd437d97fa 0xe4607f87de8713 0x21cac0ff0f11)) (q (w 0x3fc172439798fe 0xe6e259800085cb 0x2f4a1ceccbd0001 0x3fc3e243a18bce) (w 0xe9664c80008747 0xaa2141c5e70505 0x25bc00042a98bce 0xee62f38bf0876f))))) (q (q (q (q (w 0x21dfc5e714d1 0x179c67243d39a2a 0xf7607f87d487b7 0x1f5a1f2cc930001) (w 0x282c00043f181fe 0xff63e9800087eb 0x2200c6310001 0x1b7c000440b8dc6)) (q (w 0x105e07f8684881f 0x21c6c5e70719 0x31ec000442f8ed6 0x111e2f3862e887b) (w 0x2224ca5b0001 0x3fc2d7444f9986 0x11ee07f895a88df 0x223fc6cb0001))) (q (q (w 0x3fc30c448190e2 0x121607f89628907 0x377216bc2d70001 0x3fc5e0448981fe) (w 0x123607f896a8917 0x25da238c5e708e1 0x3fc27d449381fe 0x12a62f38c788937)) (q (w 0x1be21fdc0ff07f5 0x168c00044ad8bce 0x12ce72c8000895f 0xa3a26fc0ff12fd) (w 0x39cc000428f81fe 0x53e2f3814e89e3 0x520a8c5e702a1 0x3fc25b401581fe)))) (q (q (q (w 0xe161c28000896f 0x17217ec5e705f9 0x125c000405d8bce 0xbce1798000892f) (w 0x2012c0250001 0x16c00044fb8f3e 0x140e07f86c680b7 0x592282c0ff1345)) (q (w 0x179c5e3416581fe 0x14b62f38be68a1b 0x2297c0ff10b1 0x2a2400045378f82) (w 0x154e50d80008aa3 0xf3a2aac63f0001 0x3fc1b443cf8bce 0x155e07f87c886d3))) (q (q (w 0x19c2229c0ff08a5 0x3fc073455981fe 0x8362f3820c81cf 0x16822adc0ff0ed9) (w 0x3fc335456381fe 0x15f607f89988acf 0x2086c0ff0219 0x179c050405f80be)) (q (w 0x163e2f388fa8143 0x7d22c8c5e71319 0x3fc1f641f58bce 0xe1e07f838687db) (w 0x31022cdc5e71769 0x3fc4f0459d8bce 0x13e07f804e8b3f 0x19322d0c9ed0001)))))) (q (q (q (q (q (w 0x3fc3e145a38bce 0xa4e07f82928b4f 0x21abc5e706ad 0x1b54000412f825e) (w 0x101620280008b53 0x36d22d7c0ff0f4d 0x3fc20945b781fe 0x16e607f8a408827)) (q (w 0xa7a2dfc0ff1715 0x3fc517429f81fe 0xbfe17f80008b87 0x227bc0ff09ed) (w 0xa84000436386c6 0xc5618a80008543 0x2222e4c0ff0bb5 0x179c373408981fe))) (q (q (w 0x95e12b80008b97 0x2d22e8cadd0001 0x179c54540b581fe 0x14ee07f853a8bab) (w 0x2029c0ff00a5 0x254c00042ed85da 0x3362f380cc8bb7 0x2722bbc0ff0aed)) (q (w 0x3fc053409d81fe 0x86e07f821a814f 0x2068c0ff01a1 0x3fc09240eb81d6) (w 0x3fe07f81dc824b 0x20eec27d0001 0x1f4000411b8236 0x1f63d488b08003)))) (q (q (q (w 0x45c0ea8173007d 0xb0405880ab0016 0xfc0558408807f 0xc1462d864f0422) (w 0x22042528a08807f 0xd145a48c4d1c06 0x2ae1d684751a72 0x271405580430399)) (q (w 0x5dc18a8c9d02b6 0x2ae51d813d0fb6 0xac422f83730679 0x15a422783b70af2) (w 0xc1a0eac295045a 0x75425283211a56 0x6f408c87db0156 0x135411682270372))) (q (q (w 0x2c557859d08ce 0xbc63a8a3b027a 0xcc696402f8012 0x27cc06640ab9a56) (w 0x98412187f6819b 0x289c17a8dd70373 0x1d6c04c852f0b6e 0xb440eac1cd0e76)) (q (w 0xf3401180a9022e 0x13d407484d10dc2 0x327408c81810156 0x345ec8da08423) (w 0x174c1bb83a50882 0x11d42c78a3100da 0x2421185690016 0x89e021841680db))))) (q (q (q (q (w 0x129429e821100da 0x28ec09e80f50fb6 0x1b62338c9d08c6 0x33144bc81f30465) (w 0xdb41bf89f30bd2 0x304423286e08423 0x8440c084f501d2 0x28ec09e87db0016)) (q (w 0x602074c02f0106 0x1b2116c02706ce 0x1f6c017822d01d2 0xee40e983ac80db) (w 0x8442768645088e 0x1922074c083005e 0x74e12683ab1356 0x8cc19b82270759))) (q (q (w 0x129407a80e903a6 0x4f4041802f0422 0x1402074c7db1476 0x33cc10e83d3198a) (w 0x13d40c080e9074a 0x1f6c51d806d005a 0x1b664e856901ea 0x13f426384070061)) (q (w 0xcc1bc403187fe 0x5241fd812508e2 0x134c25283cd082e 0x12c425383970136) (w 0x9c64e84d50062 0x243c40c89128063 0x272c25f888d1036 0x3312074c48d0ec6)))) (q (q (q (w 0x276469c85a30482 0x10c07484a50136 0x1334233800b0292 0xc426883e301ba) (w 0xbc0368175004e 0x3d43ed81190ad2 0x3a651d813d0106 0x15243cc826119d5)) (q (w 0x331469c82d10526 0x276430285a30482 0x1eec39d84a50136 0x3a419d81cd082e) (w 0x13341e683e301ba 0x9c0ba803109a2 0x20c07a87db0016 0xbc51d813d0ad2))) (q (q (w 0x14ba018c06d193a 0x45c16887990372 0x25b426a84d10046 0x327430280a90526) (w 0x73439d833b0f76 0xf1413883fc8047 0x26e3338879066a 0x23b46fd8dbd11e9)) (q (w 0x135426883cd0046 0x26c302829312da 0x46400584670132 0x7343ad833b0f76) (w 0xe8a011c4a50a2e 0x3274011802d09aa 0x34aa011cc9d082e 0x34646938d2f13d6))))))) (q (q (q (q (q (q (w 0x752011c1190046 0x119c268809b079a 0xb4408983db0b46 0xb345a5831b16c2) (w 0x1b401881810046 0x4643ed800b193a 0xbc51d813d01ea 0xa6419c855e8047)) (q (w 0x2aa018c2cd1a3a 0x92c107852f1a16 0xce41198d33046a 0xdbc692406d866a) (w 0x8d4125852f0156 0x26e119833d1a66 0x343c22785a307fd 0x3760558d251a16))) (q (q (w 0x341ff8271089d 0x3a600589f31a1e 0x37407484a50a89 0xe40f140dd8016) (w 0x88c0f9833701ba 0x40429f806d0136 0x1f6c2d280310632 0xbc51d813d0ad2)) (q (w 0x3d4011817702e6 0xc26640318106 0x191401640038c86 0xfd400185a303c6) (w 0x140a001c00b1a16 0x13542a384cd08ce 0x12940558307082e 0xe41f18002805b)))) (q (q (q (w 0x165c2d1800d09a6 0xcdc0168d0b07ea 0x464005822303e6 0x299c00640038ad2) (w 0xcf4699824b1356 0x4f43ed80030466 0x5dc315802f1476 0x8c0b980310106)) (q (w 0x345c324400381ea 0x92c4d5820f001a 0xc19c82331a66 0x5cc0178a3b0c56) (w 0x20c07a802302ee 0x14bc67340038062 0xce411982350496 0x34740dd82d105f2))) (q (q (w 0xc400182cd1696 0x28ec017802302ee 0x11a001c08301ea 0xe0445f4023871e) (w 0x834133402d918a 0xdb44f989f103f2 0x3382017c003175e 0xcc44e403187ca)) (q (w 0xb8c15d4039911a 0x1dbc37a8039015e 0x32c0d6854507f6 0x2044ff84a50466) (w 0xccc133811b023e 0xea42b4840104aa 0x9c00182a10062 0x5d40bb8171005e))))) (q (q (q (q (w 0xa0c154817e80db 0xe4a04dc02719a2 0x37603981671382 0x3bc0af803313a5) (w 0x284406e816b0552 0xe405783fb0ec6 0x327404d84a50a8a 0x5c401780270006)) (q (w 0x1b6036817502ee 0x2a9a06ec4a5082d 0xcc489869918ce 0xb7c16a8cf481d3) (w 0x10944f78a4f07da 0x13545ec846d0d12 0x984279811d14aa 0x1cc03b807500b2))) (q (q (w 0x238c48c83790d26 0x201c4a4884d0726 0x524074887f125e 0x28c40ba80af0072) (w 0x28443b786b90086 0x1da451b87631396 0x374164876513ce 0x5c404d84a5004e)) (q (w 0xbc0368177193a 0x244401989428227 0x26c06e81130237 0xbc0bb8c9d02e2) (w 0x30416a808a8137 0x1a2421289ef149e 0x29541a284d517b2 0x98408e81c107a2)))) (q (q (q (w 0xc403b807500b2 0x1a4c440893b137a 0x21341c988e31232 0x3a443f892f100e) (w 0x272c51b89e70236 0x1d9435c86bf1422 0xb243b787630ed2 0xc2528039015e)) (q (w 0x32740ba8171004e 0xbfc150802f02ee 0x28c40a4809b0ad2 0x166036804308ea) (w 0x804381841d0795 0x164102844905d6 0x1b417680431462 0x150453740598136))) (q (q (w 0xbac1008191083a 0x1f2a03ac003040a 0x181416580778676 0xbfc03a80dc8117) (w 0x1640b882ed0ad2 0x1b40bb8c9d0136 0x1c140e6402f805e 0x14b202cc0330a42)) (q (w 0x6741b68027031e 0x86408c805913a6 0x4e442f872313f2 0x16601781350006) (w 0x274c30285210ced 0x337c0c88ba50492 0x1c8c42f80590c02 0x4e410c89f90326)))))) (q (q (q (q (q (w 0xc0178119026a 0x141c3aa835e805f 0x16c10e8d2508ce 0x217c20a8119005e) (w 0x6440c9872313f2 0xc0cd8199033a 0x16da02cc1350272 0x323c692805b85b6)) (q (w 0xc5c02e80f7054e 0xd1402c8199027a 0x4e40ce802f0336 0x64419e8003026a) (w 0x4e4001813519be 0x146001805100b3 0x23dc1bc87e1100d 0x8bc5018aa280db))) (q (q (w 0xc02880ef02d6 0x346c428405180b2 0x85433080ea80eb 0xc1008a6f02c2) (w 0x2341548081005e 0x1440fc83410686 0x11ec2ee409b80b2 0x11ec3b1888a81bb)) (q (w 0x37432784d50676 0x376055823503b6 0x22143f585af112d 0x6b41ae89c9057e) (w 0x4460d80dd0466 0xdc4032841f078e 0x2ac10a816f02ba 0x3940658081005e)))) (q (q (q (w 0x95404d8c0513fe 0x7e41a083450686 0xc02c8051011a 0x203c29c88968007) (w 0x16dc0a4838f1a46 0x155400081010bba 0x15e42b480111836 0xaa407280cb005e)) (q (w 0xd0c12a809b180a 0x2344ff8081068a 0x7e41a0800306e6 0xcb2000c05900a2) (w 0x48c290835508de 0x22ec22b84168007 0x28ec4fe818c8023 0x16626d891680a3))) (q (q (w 0x26e01b8157114d 0x2ae42283dd1085 0x37645783dd1159 0x300a072c3950f2d) (w 0xf5c4ee874b0bae 0x3a65b4841511fa 0x7d2075c45d1b3d 0xc42089c88504be)) (q (w 0x1d0c451411b88aa 0x1d0c44441259162 0x97c1894157912e 0x2324412889705b6) (w 0x224c2d980e882bb 0x52426a8897112a 0x5fa074c88d08e6 0x129c1e7815f845e))))) (q (q (q (q (w 0x4f41548a430a1a 0xf401b888301d2 0x3a601b88830002 0x3a607484d502ad) (w 0x314c0b0c9db06b9 0x63614582f082cf 0x105c10d855d1095 0x1e1c0488c5c831f)) (q (w 0xb64360830d0f66 0x2714164409185a6 0x47423c41998e2e 0xbe0178194823b) (w 0xada0cdc037115a 0x23f200fc2b9003e 0x1d1422a847d0932 0xbcc05884488373))) (q (q (w 0x34e2058c39b028e 0x37c1688101198e 0x13bc5ec889b061e 0x103c302839d09aa) (w 0x2244058814704f2 0x145c21c85690612 0x225a06fc2010a1e 0xd4c164414788aa)) (q (w 0xdec1e68889028e 0xbac28b840d01be 0x2c206fc2010a1e 0x15a406f8891027a) (w 0x11ac25183f081bf 0x162c60682c6828f 0x1da451b8b6f0b7a 0x22c20e9c76513ce)))) (q (q (q (w 0x22dc41988a30212 0x76e09c82a883ab 0x4920fac9cd0591 0x105442f42059cda) (w 0x4d44fc81ab0e46 0xb74667420d8232 0x27fc0ba8ad6841f 0x52422b815a8423)) (q (w 0x215210cc0370fda 0x233a111c1370276 0x2a62113c8a5155a 0x1374510407780ee) (w 0x52451a881f124a 0x15ec217847318d6 0x22ac5a588630aea 0x68c0d481a7006e))) (q (q (w 0x2674496422d921a 0x2d2c11687b90c4e 0x68c69280371156 0x33ca116c1a70352) (w 0x9060d485a11b4a 0x9f616e84db0969 0x105a141c0f90b95 0x145c145c8eb08aa)) (q (w 0xa56492822d13b2 0x16f404e8b091af9 0x8b446b88690ad6 0x6a40d18ce7047e) (w 0x2f744908925034e 0x24944558ce70b92 0x69c0d182951102 0x1c443cb822d0352))))))))) (q (q (q (q (q (q (q (q (w 0x68c63588ab072a 0x414ac1a9034e 0x309c29283a28543 0x16dc23d829101d6) (w 0x339c46b88690ad6 0xa844318925045a 0x68c44085270a46 0x145c4ec81a9034e)) (q (w 0x2494116892114ea 0x68c28b89d91102 0x58a153c1a9034e 0x5b4031806f018e) (w 0x2ffc0b78a6f16d6 0xf241e381a70352 0xa9c1a280638266 0x1474295890d1082))) (q (q (w 0xa5428b89d91102 0x1be0d181a9034e 0x6a426a8ced074d 0xc1c15081a70346) (w 0x2492037c06f045a 0x1d8c4758517164e 0x25e445589d9072a 0x68c0d481a700de)) (q (w 0x220428e828a818f 0x6a40d381a3018e 0x21041b580628267 0x243414585170a56) (w 0x31c440806f0266 0x24940d481a70346 0x844210893080c7 0x24340b88001027a)))) (q (q (q (w 0x1bc01383c70066 0x69c0d180c71102 0x364a031c0630352 0x18d44d685990b4e) (w 0x21a42b5892d071a 0x25940e587cb11ae 0x1e5c47589710a9e 0x18c12088ab072a)) (q (w 0x22042de806f004e 0x6a40d381a3018e 0x13544cd40c7924a 0x271447580c719da) (w 0x69c2a78925039a 0x9c03181a30352 0xb22031c92100de 0x29340e6406f888a))) (q (q (w 0x4ce372894e818f 0x58e11388a5113d 0x123c1e084ab0dc1 0xb220d1c0b31596) (w 0x9c401241a79492 0xa0430381328353 0x18c0094227850a 0x36031800c8027)) (q (w 0xdf2116c06317b1 0x18c08a424180c6 0x9c60318434822b 0x1122015c0630055) (w 0x18c54e428180c6 0xa5603184968517 0x22e2150c0630615 0x18c2d442a780c6))))) (q (q (q (q (w 0xade03184048563 0x35e2031c0630161 0x1dc2db847b0946 0x145c12b407794ea) (w 0xac0f640b189aa 0x83a015c1a505f2 0x14ac0a241a5869a 0x234c4718815106e)) (q (w 0x4017817502e2 0x175c32a42b98766 0x1ce43c7858312aa 0xebc1ae83610ef6) (w 0x234415dc3b50762 0x228446e88d9006e 0xaee15d88d88597 0x8a16ac8d111ba))) (q (q (w 0xae616582d50572 0x205447080cb02f5 0x276c26e84db130e 0x255c22a873713ba) (w 0x221c1d983b1075e 0x9d402f88d30572 0xaea165c2b9110e 0x234415dc8a1006e)) (q (w 0x152165c8dd0596 0x15615c88870402 0xebc20584d50235 0xb5646e82cb0762) (w 0x234416a80550595 0xb2e07b84f080ab 0x1be1d983b100dd 0x135428e825711c5)))) (q (q (q (w 0x9422a831100de 0x237446a83b1075e 0x15415c888700be 0x1bc2b485da80df) (w 0x15615c888700aa 0x2cb43bf873b12ad 0xed41d883af11b2 0x17c46e805511c2)) (q (w 0x234415d82b9110e 0x5840a1405591ba 0xd7a02fc3b3075e 0x27fc53b406f94e2) (w 0x137451a881482c3 0xae444380371142 0xaec08d88dc8577 0x5244508b4b11a6))) (q (q (w 0x221c1d883af006e 0x17e02f82bb8572 0x1541d983b500dd 0x38c0bd805584aa) (w 0x136c26e88e1102a 0xae444382bb00be 0x15615d805480bf 0xebc2c4877d06c1)) (q (w 0xb3c0d688d9076a 0x17c46980f700aa 0x15615c88870576 0xae01581bb0515) (w 0x22c202fc3571179 0x1f1c458406f812e 0x220c40888b5115a 0x12ba0ddc0370292)))))) (q (q (q (q (q (w 0x147c2a342b98ad2 0x22c215dc3070746 0x232444b8947034a 0xdc03741a59292) (w 0x197c567897080df 0x7a410542d58b76 0x1ac527823b0b82 0xab4159825900ce)) (q (w 0x18142f785f1014a 0x13dc1a282d50cc6 0x28dc21285310dde 0x8b435c8a11147e) (w 0x1dbc3b18769138a 0x214c44184d51336 0x66c0b888331152 0x1fb40a488b108aa))) (q (q (w 0x1614457881102ee 0x6ec1bf854f0382 0x554013803702ea 0x19e02a80010086) (w 0x1a2c119805703f5 0x19840eb8d61090e 0xa5c12685e90cbe 0x153c03381df0c9e)) (q (w 0x5d423181bb06fe 0x10c013815502ee 0xf1431440578002 0x5dc10c40678772) (w 0x192c26a88af03a6 0x10c01b88b10292 0x29601381ba80d7 0x29403583bf00cd)))) (q (q (q (w 0x5d401b8057116e 0x1da2033c3450002 0x20cc2958b270886 0x5dc0b88235193a) (w 0x22c40a48067075a 0xdc02b88b70086 0x5d40dd40578002 0xf440cd4067804e)) (q (w 0x132c116842513de 0xf34233846d0d12 0x98400e84f3023a 0x19c4578a63082a) (w 0x2c9c3b18a111396 0x5dc64e8ccb0206 0x6d466981711066 0xdc45888531152))) (q (q (w 0x15402b80270292 0x137404340578002 0x5dc0cd8811193a 0x654441803d02ea) (w 0x19e02b8027006e 0x22c47368a251159 0x15c01e881101aa 0x5d401380371106)) (q (w 0x21e1178a7280d7 0x4f4521850d02fe 0x15c013806b0422 0x114c506890e80d7) (w 0xe405780d509ba 0x5dc0ba8c9d00d6 0x9c02b803d00ce 0x35426e831c80af))))) (q (q (q (q (w 0x19e01c80af094a 0x119c09e82111485 0xcc2958145121e 0x2e8c44988431042) (w 0x5c40ba814907ae 0x9c000803d005e 0x56c4f284c080d7 0x16f40d340a58292)) (q (w 0x39bc71d8d650a56 0x29426a8d571cd2 0x4f41088a4308ce 0x5c40ba806b00ce) (w 0xf40bb8c9d005e 0x2832033c0270002 0x3540bb8c9d1cda 0x18c01e81751022))) (q (q (w 0x22b444180570ad2 0xdc0338027036a 0x94470e8da480d7 0x29613f856907fa) (w 0x1ac0ba80570376 0xc7a02bc02700ce 0x19e16781110532 0x5e422b89fb1cb9)) (q (w 0x2efc3a2876302b6 0xdc456814909fe 0x21407e818080d7 0x1ad4096807901b2) (w 0x1a3c003816b0d4e 0x1cc06580190096 0x1a04512811b08ee 0x1ac453806f1442)))) (q (q (q (w 0x8c441814907ae 0xdc456885300ae 0x4ec028400780aa 0x9b4166807500ba) (w 0x54c02185cb0952 0x8c01b888301ee 0xdc10f406b80ae 0x8c417e8a4280f3)) (q (w 0x172c111816b13fa 0x15c01b80231106 0x2140718e6c810b 0x220c03582e1000e) (w 0x21602b8023006e 0xc14071803f0599 0x21404d8e6d1872 0xb8400384d500f2))) (q (q (w 0x15c011888300d6 0x8d43b84007806e 0x1bc06483d70d02 0x26c428b82e11cda) (w 0x95c2c580430222 0x11fc62d82b104fe 0xdc44181490aa6 0x106a035c0570046)) (q (w 0xeec291872f0b7e 0x6e423e89e70d2e 0x1d94025809f0032 0x266c08d8a0d0ec6) (w 0xf5c22a86811442 0x3882025c0550292 0x39b40254079860a 0xdc45b885305c2))))))) (q (q (q (q (q (q (w 0x1d02025c09b09fe 0x220c021840b0452 0x21602b8023006e 0x214057c04b1161) (w 0x220c03c806b0136 0x1ae02b8023006e 0x1542042c037015d 0x288423380af8ad2)) (q (w 0x524170808500de 0x15c011888300f2 0x22b4003806b09aa 0x10c166406b806e) (w 0xdc441806b01ee 0x26a035c0570046 0xb2c13481a9056e 0xbb403a8aa30426))) (q (q (w 0x3dc0a98043070a 0x8c01b8883000e 0x88c0b5407580ae 0x2040de84b30136) (w 0x220c00383650296 0x26e02b8023006e 0x26c07184b30109 0x6f403a8007115a)) (q (w 0x15c01180371106 0x2142b483f48137 0x1d404d81110582 0x1c456806b037a) (w 0xdc02b80231106 0x8c0228882800f 0xdc00388b500ae 0x1ae0798626808b)))) (q (q (q (w 0x11403580670599 0xdc4418007116a 0x1ba003c0570046 0x85c1708d4d1426) (w 0xb3406580e301ee 0x8c4418007036e 0xdc45a8057008e 0x22d429c8148808b)) (q (w 0xb4445680371022 0x8c44183030602 0x1bc01b800700ae 0x15c01180371106) (w 0x12a022c04500cf 0x53c16680f70572 0x6dc456804500f2 0xdc441806f000e))) (q (q (w 0x1e03380570046 0x584003404593ea 0x19e69080068097 0x12c16280070a86) (w 0x1ac09c814a80d7 0x1ba035c0071466 0x2a4c375870d011e 0x28cc02381390082)) (q (w 0x15c02580f30196 0x106035800703da 0x19c0fc8627023d 0x1c03581ed0082) (w 0x832020c04b01e6 0x27e42ed89a1142e 0x52406580f31352 0x4f409c80410086))))) (q (q (q (q (w 0x33c0c6404b800e 0x4a42f780190092 0x28f42258071098a 0x1d5c39c878f13b6) (w 0x11cc20a85610eb2 0x60c4068723041a 0x4e4011803713f2 0xf5c02b8007026a)) (q (w 0x1bea00cc0550292 0x4a422585ef0092 0xdc20a856100e2 0x5241eb80570046) (w 0x359201bc05508e6 0x12602081110086 0x1ce43c78a3d006d 0x6ac0c287590eae))) (q (q (w 0x5241eb84150d46 0x1246bf403788e6 0x4ac08c8037108a 0x4440038019002e) (w 0x147c42240378082 0x1d5428384bf082a 0x11cc01b89a10e8e 0x524003812b0232)) (q (w 0x109c2e38436806f 0x1a9403484190ece 0x6cc367868d0d8a 0x2fc06080bd07f2) (w 0x4142c48583039e 0x1ce43be878f020e 0x1d3c3a589db0d72 0xf5c02b802312fa)))) (q (q (q (w 0x12602a85610292 0x10408884dd1035 0x71a033c007027a 0xc443b1841912be) (w 0x15c011814902b6 0x24442b08865002e 0x124067854700aa 0x20f440d891100ce)) (q (w 0x5c01b88651216 0x10408882d10032 0xf5c003812b027a 0x9d40e840178292) (w 0x5e003804b002e 0x243c42184150125 0x4f408c81491266 0x44471e80070256))) (q (q (w 0x32ca00bc0170082 0x8cc066831f0496 0x9ac19c83351836 0xcc18d890903a2) (w 0x2a4c47c8083037a 0x4d409580171376 0x10c0038139027a 0x5e020811100ae)) (q (w 0x5c0b540198f2a 0x3b416187fa8067 0x6400b80070066 0x2fb44dd40338082) (w 0x6401980811526 0xde0208043000e 0x20443380170685 0x10e00c80070066)))))) (q (q (q (q (q (w 0xcc021822b006d 0x10452580068067 0x23c3904037802e 0x3b4375870d0606) (w 0xa2c0b5806f0196 0x7cc0fc822f006e 0x10400380470032 0xce019801700ae)) (q (w 0xd0c16189ff10cd 0x5c00380330082 0x137451240178032 0x401e81590196) (w 0x1c6918897027a 0x6600b80570046 0x1144e380cb1321 0x2c1c4aa8073081a))) (q (q (w 0x16e43cb8a110e8a 0xf5c44b804708b2 0x401e80231a46 0x52400b800700ae) (w 0x5cc00c880e8067 0x6602b8023002e 0x1434053807319ed 0x193c23f858b03b6)) (q (w 0xf5c09e84d513c6 0x524000803d1a46 0x16f444e80470486 0x225c00c8d2f0066) (w 0x8c0888d19000e 0x11201bc01700ae 0x1a0451280730196 0x348c1eb8897006e)))) (q (q (q (w 0x15c000803d0046 0xde0a48017000e 0x27fc4fa815f137d 0x15c00b8007027a) (w 0x10f41ba81808083 0x2b5c047850d1136 0x203c02080cb027e 0x16ec2de889d006e)) (q (w 0x348c00c8d2f0066 0x11c09e8d19112e 0x15c000803d0046 0x154200cc017000e) (w 0x8c4f140338346 0x1c02b80170002 0x348c1eb811a806f 0x52468c8897082a))) (q (q (w 0x644468001007a 0x15c0118017000e 0x192a01bc0370083 0x280440786050222) (w 0x304429b845509ba 0x346444b85691a46 0x2234000803d0292 0x8c00b80190072)) (q (w 0x135401b800700ae 0x37d443540078082 0x23fa00bc1850316 0x136c0f740199c7a) (w 0xde00381cc8047 0x56a01cc00706a1 0x1c1d1404189ba 0x341388d1e8087))))) (q (q (q (q (w 0x232403e85b6808b 0x3bc1404047800e 0x39a42be4049826e 0x124481813703b2) (w 0x91420b4049800e 0x4dc024850f0a2e 0xcea024c007054a 0xd34045404b800e)) (q (w 0x9c13b88c904c6 0x22c40038949054a 0xa241ec830680af 0xa54287851700ae) (w 0xa940248277026e 0x15a410e4049800e 0xa94024800b04ce 0x1c2e74049801e))) (q (q (w 0x1cc64e80b480af 0x32bc09b816b02e6 0x23c405c800b001e 0xf7415a84c480cf) (w 0x119c2fa89b7000e 0x103453c85151206 0xd7c073874d14ae 0x225c49a8561039a)) (q (w 0x794024893d012e 0x1c09b8c8b0686 0x16e003805a80d3 0x52035ce690a75) (w 0x5b4023406f82f6 0xb22038c17500d2 0x25d411b83a31ba6 0x20044918873193a)))) (q (q (q (w 0x5cc423800700aa 0x232416982d902da 0x121c4f4407582ea 0x1c423480751206) (w 0x22c41ca87630556 0x1c606d817500d2 0x1c444b806700dd 0x102033c00b01b6)) (q (w 0x3c44818159193a 0xe543b1813701da 0x19c41280691162 0x1c626a879a80df) (w 0x32c0ec853b1206 0x5bc0ae8801193a 0x73439d88f102e2 0x1bc0338137000e))) (q (q (w 0x1d602480691162 0x25242438a190229 0x327429d85cf1cd2 0x4dc16882e3128e) (w 0x225c033882511e2 0x1e6003880100de 0x1cc64e84870169 0x15340ec8a551206)) (q (w 0x22c4478813700f2 0x124034835d1392 0x211c037889700ce 0x57203ac00700ea) (w 0x1d40ac81770196 0x12403488b1026e 0x126003806f00ce 0xb22033c6bd0185)))))))) (q (q (q (q (q (q (w 0x5b4024896d048a 0x3274583893480d3 0x5cc478816b00e6 0x1d8c508890301b6) (w 0x3274242406980d2 0x5cc458816d108e 0x1a402489130002 0xc1a037c2fb00d3)) (q (w 0x1c0b24075800e 0x25d4033857680f3 0x1f43d2833b008e 0x211c03781751192) (w 0x46430081271162 0x248c439800b00d2 0x1c02a80491226 0x1a64b6817880cf))) (q (q (w 0x1be28e81990da1 0x1aa03ece6900d1 0x215c044406b800e 0x232440e848b05ca) (w 0x1c440b781711002 0x209449188730676 0x23c4024891300ce 0x2002042c00700aa)) (q (w 0x23c4033816f00d6 0x327403883a280d7 0x73439d806b02de 0x49c042889701da) (w 0x3292035c00711e2 0x244c03e806905ee 0x39a415d4069908e 0x1d6c0344071800e)))) (q (q (q (w 0x1c19d81cd0ec6 0x1ac423807101de 0x22c2034c0670092 0x25b2035c0690002) (w 0x1d84183894910fa 0x124489827300e3 0x1ac73480691162 0x1c2042c00700ce)) (q (w 0x2140ec816704ce 0x2c03589031cd2 0x19c0248913001e 0x3e00380691162) (w 0xe7a024c00704dd 0x1c2844067800e 0x1ae00382be80d3 0xc4a038c0070ec1))) (q (q (w 0x1c1a74085800e 0x23e003835c8117 0xd82049c00706bd 0x1542e6409b800e) (w 0x2d602a83bc814f 0x27ba05ec0550dd1 0x15439340bf80aa 0x30e02a86c48183)) (q (w 0x188a064c0550d11 0x15461640cd80aa 0x36602a872c819f 0x164a07ec0070721) (w 0x1c3e7410380aa 0x41e00383dc820b 0x105a088c00707e1 0x1546a94115800e))))) (q (q (q (q (w 0x4760038d588237 0x11ea093c0551af9 0x1c24d4129800e 0x1c1e1413780aa) (w 0x526003897a828b 0x1d0a0a9c00709bd 0x1c25a4155800e 0x1602a800482b3)) (q (w 0x14ba0aec0070411 0x1c0c4415f800e 0x596003855882c3 0x29d20bcc05509d5) (w 0x154292417f800e 0x39e00380e68303 0x15f20c1c0070ac5 0x1c1c34189800e))) (q (q (w 0x656003859e831b 0xa4a027c007009d 0x1c34d4199800e 0x68e00383568337) (w 0x16da0d3c0070a89 0x1c20941a9800e 0x3ae02a80ea8357 0x170a0d9c007053d)) (q (w 0x1c2e441b580aa 0x15400380888373 0x31602a80c48113 0x14ea0bec00702f9) (w 0x1c08441bb800e 0x70600385768213 0x2720e3c00712c9 0x1546f2409d800e)))) (q (q (q (w 0x15602a825c839b 0x3420e7c00703fd 0x1c10d40d1800e 0x2ae00380aa83a3) (w 0x8120c7c007031d 0x1c13e41d3800e 0x766003820e83af 0x420eac00703a9)) (q (w 0x1c4c04011800e 0x31e00380c683bf 0x4920b3c00702cd 0x1c01a4125800e) (w 0x37600380dc806b 0x55a00fc007003d 0x1c0a34157800e 0x1de0038076828f))) (q (q (w 0x69202fc00700bd 0x15bc0624007800e 0x6960138210818b 0x1faa0f4c0010f45) (w 0x2214441889d0942 0x25020f7c897112a 0x225446388af0e36 0x1df404d41ff9286)) (q (w 0xd140d4414d829a 0x242471d80fe840b 0x242441580d501ff 0x82e39c809a8413) (w 0x10fc4e98cdf00c9 0x4f45b5807b1262 0x37f40c040659902 0x6a40218237047a)))))) (q (q (q (w 0x24bc4a189750822 0x58c45b845710fe 0x2554206837900ca 0x233c0b6884d07ae) (w 0x242422b820902ea 0x82c58340658416 0x242422b806500e6 0x320409d814a80cb)) (q (w 0x253c71d816b060a 0x24241bc81d10086 0x82c583895500e6 0xf5c22b80cb0413) (w 0x82e032889d1212 0x82c07f80e30411 0x24241eb8065113a 0x1d9c0c0406588ae))) (q (q (w 0x33606b84bd019a 0x30fa06bc0ed033d 0x13419540ed8832 0x28f4048404d8652) (w 0x57c2b083490efa 0x1d4c094809b011e 0x21cc491893d04a6 0x67e064869081ff)) (q (w 0x48641289b70241 0x2852104c4d50085 0x266c146820b87ee 0x1c443b180670092) (w 0x41b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761467),(1,940939013525403961419945697309),(2,34155844162791320274092061),(3,96723363845181756778397808),(6,98967590600839),(7,1204336),(8,105559290806289),(9,98967590600851),(10,16644497542),(11,196818420490275),(12,117657945555033),(15,93702598165047054264844328),(16,59485062437019639940397353020015870024),(17,193522167373904),(18,121510666362994),(19,1581239),(20,74960263567918360487796791),(21,9187320822454533054599),(22,109415830320294435230318634),(23,16980123835),(24,846779544618713202),(25,76473745587107379572564082),(26,8389353552),(27,428),(28,432),(30,14362787926),(31,42041886221535592520729387290466631795),(32,193519885615129),(33,720976),(34,76471457997162163891142791),(35,864793393506418744),(36,175926222979120),(37,413),(38,1414163272303001611),(39,4169428079254035374094),(40,968365739441569938),(41,170161124192880507379636556270046649131042),(42,52174227224088951577941800193437548550),(43,8389263389),(44,1117012560395837527),(45,35738154885145),(46,8043748772530420236403),(47,8043744292018456100890),(48,101167351906425),(49,8338914727845095194738),(50,9298122851646505082897),(51,175926223011888),(52,15200662114419358572592),(53,1396146124410372118),(54,12323560068200509964302),(55,4612095889978306289720),(56,8389353560),(58,753752),(59,2535598340524442599377112110956578),(60,517964540790104090),(61,10336018567),(62,12987489730268505505904),(66,30790016974870),(67,120410684612755),(68,1837523629656104985),(69,66528238829624),(70,118209782169739),(71,420),(72,276899572657911084732245871725231149004965029429477410),(73,416),(74,203417369329699),(75,12550856816),(76,12766128789284396204058),(77,424),(78,8295815047059457006203898740146210),(80,111833682058645217116422194),(82,9335174003719604191346),(83,500916249596007452945182747866694723174472),(84,134700644655253),(85,702624768486326300),(87,139104932741234),(88,1139547602573566041),(90,1805998431794724936),(94,1824012830304206920),(95,1747451636638908488),(96,1837523629186318408),(97,1769969634775760968),(98,4132543599405718667321),(99,47834259308566),(100,1751918947952836614),(102,55497297295264351977437296352259489815),(103,36272091640008665385730100),(104,481935193277063238),(105,896306371617738378730550288463),(107,118209782112370),(108,55497419007053436558229603100800909382),(110,837732757307605030),(111,986406528108871734),(114,3022907),(115,58830449360938),(116,119309226369078),(117,279804675123404139547209375778),(118,13355924648407215857675),(120,120410953146515),(126,4243215057748501389391),(127,34760749848499599419301936),(128,1116998272919207993),(129,299613227610234533879222730786),(130,563012083009781840),(131,517972787932479526),(132,68727060684829),(134,12987642854854590390352),(136,63779392733266),(137,7084369443216041705531),(138,753744),(141,1824026575273435208),(142,1441218405574606873),(143,1116995523334848632),(144,12618257560088664006711),(146,12482969658),(147,1837537374155546696),(148,4362567728),(151,1139513520599122034),(152,846779546565034118),(153,1135043459901522009),(155,37481165033591828967620696),(159,120409073836179),(161,1540279456911474758),(162,544997684231733304),(163,517967839459205205),(164,563013732679901276),(165,101167351873674),(166,517972787999858726),(167,837770698042974323),(168,864754355071877158),(169,66527433523256),(170,7584022607),(171,12214534198),(172,544997683224911928),(173,23623041104),(174,9335043359741414219832),(175,4362534960),(176,1441218405574451217),(177,1135012671697158205),(178,463919145969901590),(179,517963990832963606),(180,1121499123834839191),(188,297135835857889432578000748568),(189,1121496924475826326),(190,9150287690829002579996),(191,563013732679901244),(192,1837523629521952844),(193,3948067152569081397327),(196,986372986695770134),(198,1135024764311765072),(199,1117012564825006160),(200,98416089710726),(201,124804368777350),(202,63779392602162),(203,14905419600110310195234),(204,119857237590104),(205,16643981400),(206,99515601338502),(207,247603725516224686323537100806),(208,139104932520117),(209,8043645170493577232410),(210,117660697714827),(211,16644243548),(212,4362567736),(213,4464621021529241034769),(217,544999332492271641),(218,15054128499942016876623),(220,563012082002829371),(221,5906227217),(223,9799065616),(224,6107562013),(226,1612345298024603689),(227,563012083009577008),(228,52174531574135881825911143057186021425),(230,309515236398254127075517857826),(231,83016886444082),(232,8120885328),(233,117660227665978),(234,138550948626490),(235,544997683157803063),(236,1441218405574606903),(237,102816552149107),(238,139101174407282),(239,8389328925),(240,75264635254997320633229446),(244,7932933218241887805575),(245,16643866729),(246,1121499123901980838),(247,76169411023215538387681334),(248,32040223802813787805122570),(250,23287529552),(251,981890282352779328),(253,102266125508746),(255,96723363845181756778397802),(256,120410953375858),(258,12684107832),(260,1777744),(261,297137347494792792734781767714),(262,68457675951881792599749374562290466850),(265,100617462112370),(266,5111642646223766930732129627259014),(270,124258908258418),(274,117660629655616),(275,931007081019790585770514645048),(276,986406528176316550),(288,9335174018015335997554),(290,1253457),(291,277328793864097631546246447120),(292,134155586650226),(295,103371200875430372879032342),(297,66524816007216),(299,1139547609688113266),(304,12322906976431257542726),(306,1135012669683376192),(307,842271545871089778),(316,102816350888050),(317,837769598330101906),(319,139104933027954),(321,968376186748067955),(322,1693419988130267192),(323,864770300876505137),(325,98967590625448),(327,14020088505352482938909),(334,9150449853955188408377),(336,1121498023584948377),(337,981902380739747955),(338,120410684416114),(339,1139513522344231051),(340,842273196212314227),(347,76473745587108476802629746),(348,76473745533045489326555250),(350,13577366650333239451665),(355,1711436585663037500),(356,23623073872),(363,990912327095312498),(368,14362820694),(370,1441187618846318617),(371,1657386792259289136),(372,1441187618913476656),(375,9298280537014675341427),(382,7785363769252576936051),(388,1017933926604423282),(390,15089887040847405711394),(391,9298276030116244635762),(397,842273746773524594),(402,1558295503815794717),(403,4612194984014454939677),(407,1135043453861634153),(408,8043753311868605218931),(429,123617277192009961460531234),(433,626472923849592661209804882034),(436,517946396431958042),(444,1135026961186938955),(449,864776900698112150),(452,8117553798412569755763),(453,9150269686871960772624),(458,3383355),(464,6863013045421294633075),(489,75263971167721363864731762),(492,136353804058713),(495,4169446095851568455709),(496,827042477460455760500823244872),(500,56826413437437686773530766),(506,1139547610090455154),(512,9298276030114096889970),(513,37783101318056363772248104),(517,986407080079450226),(531,1630361895557537869),(532,55497419007054343473973257905663180870),(533,13429788193594314154028),(536,9297807599673260122161),(537,1630361895557636173),(541,130306826453197),(564,1116998272918880313),(575,1139547609419415666),(576,8338910223695174844530),(577,931043344219167655751412285492),(578,50033148256285),(580,206716307021912),(584,1558330689396105298),(585,517946946456313882),(586,2332724718724998253256490438705158),(594,138553096110173),(598,13651725657998325841970),(603,129361814882671981649944602),(609,1540279456911376406),(636,1585329197348937757),(637,68312278770055771986509938),(642,193520154042445),(646,8080637759277235257459),(649,986403780672307293),(662,6936818044912748806259),(666,193521630511121),(671,1116998270905221176),(675,14630469713),(677,12765628834750780792858),(678,11437499272096421175318),(680,1139547610090717298),(683,1441187618846343197),(685,5906235451),(690,108211921663782136115421222),(691,193522167414871),(692,227),(706,102262299713594),(712,13651572516919297294386),(714,13208413748962376736809),(715,139104932561077),(717,6899902032168378056819),(723,14020088509751536082989),(725,120960977617035),(726,12322934004626561294350),(729,100063276458038),(744,986407080079573106),(746,950359589014364275),(749,8338910223695779127410),(779,13724918087124272185396),(787,12282019961),(829,4464621029224144379921),(840,14315123789751604543522),(848,3547451),(857,846853145309220565352855535686),(870,10884029392041627942946),(872,1441220604597854264),(873,3350823),(880,136905573990600),(887,12322888955985366491143),(890,3547447),(894,3416379),(906,1135043460169924701),(908,3547457),(909,11806479223652350386231),(912,1116972981198831736),(913,80273610948714),(922,1121514518204801081),(924,3481935),(925,3514703),(927,3187027),(934,3514711),(937,68723839295536),(941,3514715),(942,1121530462131118290),(943,916177787583101432530488442964),(947,1504253408134668358),(957,3449191),(958,3481959),(965,3416427),(967,3481963),(970,12282183815),(973,100953275899619970961244239),(980,864776897878794299),(988,120409074098311),(990,138553095594062),(1012,108205650081569638412247110),(1029,4464621029224211488785),(1038,35737819283481),(1075,842273747645841542),(1084,139104597278924),(1121,12765664863547799822362),(1195,1504264403250921542),(1196,4612194984015730008106),(1200,136349643227225),(1203,136349643309145),(1206,119857237327965),(1208,1657386792527921231),(1209,12323406943609860775950),(1217,9664512081),(1218,193522435842136),(1226,986393881913376832),(1229,193521630511183),(1232,103367400792108542871592982),(1235,118209782169742),(1237,128107534418070),(1243,7516905543),(1245,963850593868234838),(1250,3514721),(1252,3449143),(1253,3383643),(1258,12885565504),(1259,117657945448529),(1261,3449175),(1263,111833681617250121631350834),(1265,1117010367546597430),(1274,120409073827982),(1275,824241204979908742),(1276,102814740168794),(1278,10335993995),(1279,12550586507),(1287,1116998272918601785),(1295,102260017848378),(1305,102816686727315),(1309,14429667463),(1310,3449203),(1313,120410617364618),(1314,11437499272096421175334),(1323,3416435),(1333,702645112874147868),(1361,118211594076294),(1372,1116998273120706712),(1375,105560834596928),(1395,193522167308361),(1399,1139513522210095258),(1403,12322888959833657188366),(1405,13356005721448725102666),(1412,1657386792527913033),(1425,118761685926088),(1427,193521630543951),(1430,13208413754460270772294),(1433,1585335795895197713),(1448,103366643785875),(1449,12322934004626561294410),(1459,1666466560019808338),(1463,13577366650333239771215),(1478,118761684885575),(1482,98967590600782),(1483,972895730301067417),(1506,1666466566462398514),(1515,120960977551443),(1520,6789090952341407989849),(1521,1139547609687875765),(1538,102816485294234),(1540,8043483057952845250653),(1544,139104932790485),(1545,921139219441970303187357958226),(1547,1121523865060548665),(1549,101716235460750),(1555,123616834470152191827386402),(1572,88860217178770492046499846),(1575,1135026962529230864),(1581,1139547609419407541),(1582,921139219441970303187357696050),(1586,138548934844507),(1601,981904030141407378),(1614,1179729),(1618,1558295504352665629),(1622,6899906535768877908119),(1623,98416425255046),(1638,120409074057386),(1643,1116978479696125980),(1647,102815814008966),(1653,1117012564556595289),(1655,1121530459983372438),(1656,105562915332160),(1665,995415378779332754),(1669,139104597016748),(1678,118209782366343),(1695,100616790794378),(1707,136353804386393),(1709,117657945448526),(1712,128107601912018),(1714,117657945587801),(1721,12214476854),(1730,120410617364573),(1731,6863017558368784269427),(1746,950361788171845811),(1762,981870490338172944),(1767,9187577548526832779416),(1785,13872496536164938293303),(1795,33853022344527157685223464),(1796,138553095700573),(1811,136349643120718),(1812,1116994972370542650),(1816,1135043455740772441),(1818,138548934844494),(1819,138548935000157),(1821,1135024764043100249),(1822,83569729544279),(1830,968389380955103382),(1844,117657945636953),(1847,963856092365529116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2424878 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x572107c57f0be1 0x13a40a9415d8a2e 0x211a0a9c8050716 0x9220bec84d02fa) (w 0x46c0cb42118c0a 0x64c0c884008237 0x85e0b184928327 0xda2014c029129d)) (q (w 0x6740c942198232 0x6760e089108327 0x255a10dc00100c5 0x17d4206806b0b02) (w 0x27f423385110196 0x362035c5ab0276 0x134442283cd0a52 0x247c51d80f5025a))) (q (q (w 0x3bc26640d989fe 0x1ac06c8723090e 0x1cec00088af04be 0x1bd40498a57006e) (w 0x115408a85170072 0x24cc49e88ef0436 0x135401388950ad2 0x208c6b284e709c6)) (q (w 0x55449e406b82ea 0x2112035c8ef00d6 0x23bc22a819d02e2 0x41a035c06b127a) (w 0x6200dc01b003a 0xd3402d401d87ae 0x223407e889281b3 0x57403a40ef9112)))) (q (q (q (w 0x4ee1a482e881eb 0x1144359873f017d 0x276c39c87670a46 0x23c04d80750086) (w 0x276c0b3824e82bb 0x356077808f01aa 0x244a077c3990391 0x50408f416783ae)) (q (w 0x24d20a0c72103f2 0x2d4a0cec8ed02aa 0x16447a8941082a 0x10a02cc4db07b2) (w 0x3bc36841c988ba 0x1bf402587110ea6 0x278c0ab40ef8126 0x87e24a80c68437))) (q (q (w 0x1da111c4db026d 0x11540c1422d869a 0x245c4a389391282 0xc9c44b422f91ea) (w 0x22244418831112a 0x2c9c2b388f48463 0x7e366801e8467 0x23da11bc4891255)) (q (w 0x228c47a88890e36 0x1184034423b9176 0xa740ac40698486 0x834173423d916a) (w 0x2e34130420d88aa 0x113429382c88497 0x8363cb820c849b 0xd241a3823f003d))))) (q (q (q (q (w 0x1c4409d820c849f 0x159c11989468277 0x15bc2b88970841b 0x93e12781d88467) (w 0x33e06785a70619 0x94623482dd0051 0x2c9c57384e1014d 0x29e119845502aa)) (q (w 0x97c12982dd049d 0x24d448d886b1126 0x23c4e4804b0e22 0x79c2e285b4849f) (w 0x4cc5cb8e3084b3 0x55447b413389aa 0x135426741338266 0x56411380cb08ce))) (q (q (w 0x97c16e80850bea 0x2cb41e68133113a 0x250c4a48561065e 0x12c3dd893b129e) (w 0x2160478a3d0ef6 0xc8c2da842b01cd 0xc343c987b718ba 0x23c51e83470692)) (q (w 0x79c10385b481cf 0x72c0e1814c8267 0x15840d4815f01ce 0x5361f780c081cf) (w 0x120a07cc0f90c4d 0x6420acc30d0f6e 0xb1a0c8c21d0b56 0x1820e5c5730ae2)))) (q (q (q (w 0x394119406181f2 0x12611f804881cb 0x12207cca1f1145 0x3044198404985b2) (w 0x1b442c58c1683cf 0x81e1a6810502fe 0xc0c0db84c90599 0x89e12b82b70aa2)) (q (w 0x6420a7c303029d 0x135428b85690816 0x6461008155164e 0x80413f82410eb9) (w 0x39c09980908483 0x3bc4a140918ac2 0x119c5b340e7923e 0x3fa077cb230dc2))) (q (q (w 0x10ec33140918122 0x17d4302846710f2 0x256443f425d8be2 0x61e0c3818b10de) (w 0x56e0ad89850a8d 0x722131c4670a25 0x2ccc45841c989ca 0x9a645387ed116e)) (q (w 0x69e0d382450229 0x2c9c1eb82330851 0x91626c84d708aa 0x492135c4db02a9) (w 0x5544a4426d9c52 0x1ef438a84db02b6 0x724010415b841a 0x15842c6851b0a32)))))) (q (q (q (q (q (w 0x23a447388f111ea 0x86047877b11da 0x119c2c581051825 0x726319875d0c8e) (w 0x1814088824b0ebd 0x2d439f87b30392 0x10cc07783eb017e 0x3e459384d5093a)) (q (w 0x22a44588585024a 0x28f401b89c50e76 0x12e4049878b011e 0x106400d821e8497) (w 0x2c9c26c80cd0ece 0x3e41eb8b530b5a 0x22a445688b1024a 0x5c01b89c50e76))) (q (q (w 0x211a092c08f0ef6 0x3e42a389490006 0x1d6c2528115164e 0xe43508037138a) (w 0x45210fc04b0f96 0x572058c1550162 0x14ac147407180e2 0x118402b415d8b7a)) (q (w 0x22c445b87ed1066 0x11840ae880684df 0x5f40848e3084e3 0x9742b089608213) (w 0x259c12f83df19d6 0x5d41368cd71c4e 0x23c51e806b02e2 0x327408a85170086)))) (q (q (q (w 0x1584476417d82ee 0x97c24288e704ba 0x1ac0b888a31072 0x45428b808f147a) (w 0x74a136c177193a 0x86428841d38496 0x1ca41f0840d0b62 0x208429484e70186)) (q (w 0x9742b08e3d1086 0x23c51e80370e76 0x30e12f849d0a2e 0x39bc13083cd03cd) (w 0x1d720f3c4d5107a 0x17d4302821988ce 0x1042b089df05c2 0x79c1ef881b121e))) (q (q (w 0x1cec0e9825f0186 0x23c51e8037138a 0x8cc02184d5022a 0x5c40ba804b0f2e) (w 0x5f40bb8c9d00d6 0x30c4b6417d84da 0x9b40be88b11246 0x10c035817102ea)) (q (w 0x30e0bb8c9d022a 0x162c07783c105dd 0x213442181050ac2 0x1ecc30281c882fb) (w 0x139c2b080b50be2 0x15c294882b1276 0x12740478a3d02fa 0x38dc084818d09aa))))) (q (q (q (q (w 0x39408a8e350086 0x75471a8e3704be 0x5c40ba81150186 0x30e0358177193a) (w 0x1fb445a867b1159 0x29ac40540e59022 0x1f9440488431096 0x10c02b8e308213)) (q (w 0x1f8c2c6815282fb 0x5f44c18461100a 0x259c0ef41538212 0x119c652417d9292) (w 0x355c03184fb19d6 0x4dc40241c989aa 0x10c29a82371306 0x1d6c4e287bb0392))) (q (q (w 0x39408480370096 0x5dc0ba8569004e 0x396061865302e2 0x251c13d82110365) (w 0x394007882512ce 0x15a4061802703ba 0x5f442340e582ea 0x5dc0b880e502a6)) (q (w 0x36942a840e582ea 0x9c052410987ea 0xb82052c0c301ca 0x20f2072c04100c6) (w 0x1f947378b3300c6 0x18c48c4153909a 0x9c4242815d031a 0x14d20bec04b0f96)))) (q (q (q (w 0x27140be87e502a6 0x18c4894153806e 0x25240ef80031cd2 0x5c41378153108e) (w 0x1a843e5817502ee 0xdc01c804b0eb6 0x30c05280270ad2 0x83c142400380d6)) (q (w 0x1ae12f8607148a 0x2252052c25f04b9 0x1d7a061c003004e 0x16cc609825d0bda) (w 0x2fc06f87b50e7e 0x145c294803d017a 0x138c27384dd09d2 0x23c0dd8115147a))) (q (q (w 0x203c0b88831111e 0x1fac444845702ea 0x13fc013800302ee 0x15c44e40bf8ca6) (w 0x115c0b88831017e 0xc0bb87eb1112 0x7d42a540bf804e 0x2fc44681230a3e)) (q (w 0x1fac061888908ae 0x220c0b881771062 0x1fb2001c0270006 0x2fe0348e2902e6) (w 0x22c4456804b028a 0xaac14e889f116a 0xd1c0ac40c38006 0x6a43dd823f0472))))))) (q (q (q (q (q (q (w 0x48e16e804b04a6 0x35820a2c3450251 0x54e327864b178a 0x5662b9856d0be1) (w 0x233c4ea8035117d 0x5b40b9826e82e3 0x99400887ee82ef 0xc32008c16d02e6)) (q (w 0xb945228349035e 0x1c4404482db00b6 0x56401c86f50096 0x16e12f808f147a) (w 0x2263a9881d1055 0x204a0b3c167122d 0x1214274883502da 0x275445d88bf02aa))) (q (q (w 0x22ea0bec8cd1192 0x63646688c904d6 0xd1c0e18185003d 0x6a40af8a450692) (w 0x28f40ac80390dea 0x46a00fc25f011e 0x92c01e411b9612 0x22bc15588a3024a)) (q (w 0x145c12e40c38186 0x28f44ea8abf022a 0x29c4994125811e 0x1d8c49e894111de) (w 0x292053c04b0f2e 0x24e2052c08f147a 0x145c0d341af849e 0x29c0d78561014a)))) (q (q (q (w 0x97c09286530556 0x21120d9c0030186 0x57c2ab828702de 0x91401e815305a2) (w 0x23bc499899b09aa 0x1e5c3b18711127a 0x28f401b873b0096 0x15320a9c4ff011e)) (q (w 0xf462e84bb0522 0x135405e875d0f6a 0x45403a842707e6 0x119c24c86050a2e) (w 0xaac2fa85f1014a 0x24c3c580390dea 0x23c51e825f02b2 0x1ff2052c6330ca6))) (q (q (w 0xb6c121882102e6 0x24d400f88ed0276 0x12c052818b0ac2 0x4940d981530c66) (w 0x30c12f82ab0006 0x181426a8218814b 0x44c050899b0bea 0x5f446488bb157e)) (q (w 0x23c51e804b0ec6 0x8e41a3819e8143 0x6a40c281b1013e 0x1bd4522854d02be) (w 0x28f412f81590072 0x12c3888049011e 0x5e41e880d0813f 0x27c31b82db122e))))) (q (q (q (q (w 0x844cd845501da 0x12640ac804b0ec6 0x23c51e85f10bea 0x24c3c5843304be) (w 0x8615581af0ac2 0x8601081d7045d 0x182c57381331c0d 0x251c07f88f10b2a)) (q (w 0x1d8c0d384330042 0x24c3c5877b0096 0x15842f885f50932 0x23c51e82ab035e) (w 0x2112010c0a704be 0x16c002882302da 0x24f447789331222 0x28f412f815910de))) (q (q (w 0x5bc64e40a7811e 0x135441c80430227 0x2174473875d000a 0x23c51e81590b22) (w 0x136405e87b4824b 0x1d74169803d18ba 0x3b426a8433013e 0x1814092899b164e)) (q (w 0x17d42f884670932 0x12c3b182ab0ac2 0x97c0ac80930f16 0x27e319808f147a) (w 0x141406885190299 0xb4c22a8b27184e 0x674476813b121e 0x1d8c04f886b003e)))) (q (q (q (w 0x28f412f81590096 0x27e0538633011e 0x1dec43980911269 0x97c0ac80930f16) (w 0x29c04f808f147a 0x29405080210c66 0x97c15580030ca6 0x4b410b40218186)) (q (w 0x98a048c0030232 0x2bec59385f5081a 0x232445d88c7157e 0x28f40258763119e) (w 0x27e049878b011e 0x2140d7806b0051 0xaac00184ad04a2 0xe437a804b0f76))) (q (q (w 0x1ae12f808f147a 0x12c3b18d85164d 0x28f42b085f508ce 0x46a042c25f011e) (w 0x9642de81b90c1e 0x15842f8808511ee 0x564049878b0f2e 0x1240478a3d04be)) (q (w 0x82a042c04b0e22 0x4ec1698b6f0472 0x7c0ce88ed1276 0x12c3cb8187010a) (w 0x1bba00fc63301ce 0x91c06481b507e6 0xc3424c80a31c0e 0x124c16982d90d22)))))) (q (q (q (q (q (w 0x9342fa85f101da 0x15841a686d10266 0x24d44a480ff11e2 0x1c44035801f10e6) (w 0xdc39d804b0ec6 0x28f40ac80930f16 0x24404f80e7011e 0x30c010800304be)) (q (w 0x16c0b6882a803f 0x24ec47b8919043e 0x5bc252405b81ce 0x16c15e81b9189e) (w 0x39c0258797030e 0x84001801f02e2 0x44c01a405b8186 0x25244788913043e))) (q (q (w 0x7c0b880e700b6 0x7e06180210006 0x22ec45f80d3118d 0x8646288cf1192) (w 0x23bc499804f0ffd 0x22d405f823c809f 0x16e0258003113e 0xfd4084829b0b2d)) (q (w 0x1ae2b4801f0556 0x21615588b100b6 0x52403a849f0c2d 0x10c1fb81048123) (w 0x1edc04881cd08ba 0x18cc03b835906b6 0x227c454885300b6 0x12c38880490006)))) (q (q (q (w 0xc44f801f0556 0x22bc4588085116e 0x16e2c681228093 0x119c0b68ca51069) (w 0x18c27d8813117e 0x4dc01e84d509d2 0x230446288cd0446 0x250203bc6530006)) (q (w 0x247c43781eb0246 0x1fe43f3805a810b 0x16e12982430ffa 0x210c66b883f026d) (w 0x155c02d817302de 0x16e025871105ba 0x20140bc82431039 0x212c068816f07a2))) (q (q (w 0x1422a85050a32 0x66c48b88f5034e 0x16c495893910f6 0x12c3b1803d00c6) (w 0xdc3ad8077010a 0x12432982ab0ad2 0x2f5c0634005803e 0x2d4c28b80cd081a)) (q (w 0x1640d3845507ae 0x24e443d819b11ea 0x1425c81d71256 0x7c02482ab00ee) (w 0xdc3ad873b0ad2 0x2b9c0b08e06800b 0x23c428d85191002 0x18c0d3816f1226))))) (q (q (q (q (w 0x11c3b18569003e 0x94c10182ab08d2 0x1c444a381d9068e 0x1446480490096) (w 0x128c08140478006 0x8c6f9808b085a 0x11c01e83d90ace 0x94c0ec8203068e)) (q (w 0x24d4464894708d2 0x124155800510e6 0x12c3dd87630e22 0x48a002c06b0006) (w 0xa4368892f065e 0x1c0c3801f04a2 0x124155804b0e22 0x2dbc11d40238006))) (q (q (w 0x231446788cd0b1a 0x1e5c00381ff0046 0x14155804b0e22 0x275407240078006) (w 0x20d40b6881302e2 0x12c3b187cb02ba 0x12400f82ab0ad2 0x1446788c71192)) (q (w 0xf542c340238006 0x100c2ec89330362 0x8b429181f100aa 0x61c0dc823900a6) (w 0x23c3bd80390d42 0x1f2c1a681cb0ea6 0x1c4436882d905a6 0x90c03340298096)))) (q (q (q (w 0x5b40b98163100e 0x10c404440478006 0x18c10f816d02de 0x8c024801f0556) (w 0x23dc4a489430ad2 0x11c71d4055800a 0x252447b815500aa 0x1402587110046)) (q (w 0x24cc1578564808f 0x8b402685d90eea 0x61c0148053184e 0x23c3bd80390d42) (w 0x1f2c1a681cb0ea6 0x12c38886d105a6 0x244c64e80348053 0x33a026c06302e6))) (q (q (w 0x1c40c084d909ae 0x934026803d07ae 0x24d449e882511e2 0xb4c16c802910e6) (w 0xd3406c86d10396 0x1c443b187cb008e 0x7c15585690096 0x1c31980050092)) (q (w 0x136c07a40058046 0x1fac23081ee800f 0x7e00288970006 0x95a011c75b096d) (w 0x262014cc831a06 0x1e6c2338119132a 0x22ec14180f71546 0x221401b875b0e76)))))))) (q (q (q (q (q (q (q (w 0x3122023c003000a 0x5442c186d30036 0xb8411281810b5a 0x231c55f8433008e) (w 0x1cec3bd878b09aa 0x23c0498155022a 0x22ec4ea88c5006e 0x1400188c11192)) (q (w 0x1fac0b9880e8037 0x12c0ab806909d2 0x6c00288971136 0x6f407983a0808f) (w 0x11e02380150016 0x309c609873502bd 0x30405a82e50f66 0x10cc07783eb02f2))) (q (q (w 0x223c42786330b66 0x12e444a80e9112e 0x220c1ca8711093a 0x24c3c5808f147a) (w 0x4543888207000a 0x220c0238157072a 0x225c6b9889501d2 0x8c2024c0050036)) (q (w 0x1444e801f02de 0x1362068388803f 0x30440c18b53111a 0x227407488971126) (w 0x1c4439d8517040e 0xb840258037022a 0x22246b988950092 0x14441889701d2)))) (q (q (q (w 0x38d2024c0470036 0x201a029cd5b02da 0x24ec415806502e6 0x210c0b68e3c80ab) (w 0x15401a8057048a 0x10c08a804100a6 0x1cec02587970ec6 0x5bc71a4035806e)) (q (w 0x3e464e88f70372 0x1d9c3f9405788aa 0x309c05580c102de 0x15b412d834b0486) (w 0x6a40af80dd07d6 0xf341f38111032a 0x193c268860505a2 0x135424e80950c8e))) (q (q (w 0x10c08a873b147a 0x2a8c2338037011e 0x8a4028405981ee 0x162028c0f701e2) (w 0x2dc4d3807f193a 0xbf40d6805100ba 0x53c00d8aa31356 0x12407b8283008e)) (q (w 0x5ec01f8d8680b3 0x316c01fc30501c6 0x45426a8d5b00a6 0x7140cb405b8086) (w 0x51c07580bd02be 0x356c40b807505ca 0x6845ca81fd02e6 0x327422e845b00ae))))) (q (q (q (q (w 0x23a4476856100b6 0x6c45188ef10ba 0x12c3888049029e 0x164170808f0ef6) (w 0x13440d405b808e 0x359400c818316a6 0x1cec0d08c11007e 0x135422a82e1006e)) (q (w 0x49c11f809c8033 0x6401a8055038e 0x8cc02084d90a2e 0x115400b8155164e) (w 0x1d8c3cb877b00b6 0x164170804b011e 0x5e02480470036 0x3dc1d0805100b9))) (q (q (w 0x39a40b240198506 0xe8400dc0cb01c6 0x26dc49e8107035a 0x6417088f1126a) (w 0x5e0248017001e 0x5cc3d4811d1049 0x14fa00cc8c902de 0x5403082d103d2)) (q (w 0x35c67889a7119a 0x140018885002e 0x5c40968264807f 0x22ec00b80b1022a) (w 0x269c01f800313aa 0xc44280d719e2 0x4201fc017000a 0x137446688130162)))) (q (q (q (w 0xfc170855b09b6 0xc44f88bb13aa 0x5bc3f54011802e 0x55c0e081ab1062) (w 0x5c06f888d1ae6 0x14008889b000a 0x942b48362807f 0xfc00f800501be)) (q (w 0x7ec60d401f802e 0x84c0f48ab9063e 0x20c51d8d1d0296 0xc06b80150012) (w 0x12940b78268807f 0x3e459381910162 0x1d8c00b80d71146 0x15c10440478096))) (q (q (w 0x3dc00882410ba2 0x12600b801f007e 0x1360d08569044d 0x255c121875306f1) (w 0x13440b783cd189e 0x45426a87bd094a 0x9402680570086 0xdc39d80470092)) (q (w 0x7c01f80f70022 0x15a41e9401f802e 0x232023c2011c9a 0x2a8c4fb84670922) (w 0x2c444e404981ee 0x226c447884f045a 0x22246b9889503a2 0x4400b80051106)))))) (q (q (q (q (q (w 0x212a028c01f05c2 0x22d4117834b025a 0x56a02cc0070352 0x1643b18163025a) (w 0x5ac168804b0352 0x2c07980830296 0x4400180150012 0x166028801f05c2)) (q (w 0xadc299850b0705 0x9fc67783050606 0xae46e782b680b7 0xa402d80e30586) (w 0x2bc2b482490172 0x204202dc27f0342 0x14c02a820702ee 0x45401a804109aa))) (q (q (w 0x15c38887630086 0x16c17080110096 0x5c00f805100b2 0x1c6400c40118006) (w 0xb840e88039193a 0x5c0018947007e 0x1400888971162 0x272c00480488033)) (q (w 0xb2416887630296 0xc9200fc51d00de 0x269c42381190046 0x7c64e807f02de) (w 0x13420a8949069a 0x3dc02380251226 0x1fa200fc8f1001e 0x1b441268305018a)))) (q (q (q (w 0x1c643b18e6909ae 0x12c4a480710efa 0x26dc00d809b0072 0x24d400f82e100b6) (w 0x22c400188c91246 0x5c002889711e2 0xe008893d0032 0x205c3f18af71041)) (q (w 0x206c4d08820800b 0xa42a84011902e 0xaa42ea8a42802f 0x660018c050686) (w 0xa00dc2670005 0x4e4001401f827a 0x9609580028047 0xa014c1350005))) (q (q (w 0xcfc00140358682 0xfe1a180028073 0xa020c1f30005 0x9e4001404383f2) (w 0x1261b98002808f 0xa026c3370005 0xc6c001405193f2 0x1565f1800280a7)) (q (w 0xa02bcaef0005 0xb5c001405996a2 0x1761f4800280b7 0xa030c1310005) (w 0x28cc001406393fe 0x19e296800280cb 0xa034c13f0005 0x25c001406b854e))))) (q (q (q (q (w 0x1c63dc800280df 0xa03bc1ed0005 0x166c001408582d2 0x22e2ed80028113) (w 0xa046c11f0005 0x4bc0014091999a 0x25666f80028127 0xa018c0310005)) (q (w 0x69400140018002 0x2660ed8002812f 0xa017c02f0005 0xac001409d90ce) (w 0x27e65680028057 0xa050c9f50005 0x5040014045808a 0x11602480448007))) (q (q (w 0x28e18181b700ed 0x2c9a052c6270e41 0x1da053c8ef1c12 0x104115828b05f2) (w 0xac04a40ab8146 0x12402c40af8082 0x21c28640138026 0x26400f8a430032)) (q (w 0x147c03c40498002 0x67407e88f080b3 0x63426d81d702ce 0xf4017822f0436) (w 0x1d8c01e815b0002 0x12602480010096 0x23d445d8a0f000d 0x355c03d8002800f)))) (q (q (q (w 0xe00f800109b6 0x66c0a181d7136d 0x16c287800308ce 0x86c0c6820d0a2e) (w 0x7c000803d005e 0x18c041819280b7 0xc0c480cb0142 0x1d8c02d830f054a)) (q (w 0xc24047804b13b6 0x7c2b48001007a 0x81401c40038092 0x73c2618255044a) (w 0x5ac6ab81010196 0x1d3401e808300f6 0x3a01cc001006e 0x24c0c7800708aa))) (q (q (w 0x401e8039012a 0x1e01780030092 0x7da02dc0010435 0x2341a2856703b2) (w 0xe400380310126 0xbc0018049007a 0x16c02587630e22 0x75c09040078002)) (q (w 0x159c0cc81f702e6 0x1d34025876309b6 0x147c2a54039806e 0x250447a884b0093) (w 0x4640128039122e 0xdc3ad805b000e 0xbc0018001007a 0xe606d8094800f))))))) (q (q (q (q (q (w 0x12c3b1815b0079 0xe0008003000e 0x1e00180710029 0x20ea00ac7950029) (w 0x240447c88e50092 0x239c02c88388093 0x16422a806e80b3 0xdc3ad8049031e)) (q (w 0x29407981bd00a6 0x46401280230052 0xc0038001002a 0x2540438a428007) (w 0x1e00f80190132 0x5b4085847f0429 0x3ec26a809102ea 0x32c0348189012a))) (q (q (w 0xc4000803d0142 0x2540484015803e 0x204521801b054a 0x7c0018007002a) (w 0x62400e8d5a800f 0x119c065803d018e 0x20c03d8a430142 0x7c00080070012)) (q (w 0x12ac0f08116800f 0x3712004c0ad0546 0xb9c164802d0486 0x162c0078c9d009e) (w 0xa2c05d810f03c6 0x5b40b5807300ae 0x25ca00ac2a103ca 0x6612a8591193a)))) (q (q (q (w 0x8841508009002a 0x402080950456 0x1fc0398003005e 0x6401f400982d6) (w 0x5b40cc84d50012 0x12c3cb8763007a 0x26c3c780370e76 0x4003808f147a)) (q (w 0x260b5807f00e6 0x1200ac4dd01a9 0x5ac004807300fe 0x1c00a80370e76) (w 0xfa004c001007a 0x32c65780110072 0xdc3a680990012 0x401e8007002a))) (q (q (w 0x129464e81148013 0x1cc03f800502da 0x5401b873b02d6 0x24000803d000e) (w 0x36c04a8088800b 0x5400280cb0022 0x401b874d007a 0x5fc0534005800e)) (q (w 0x924036800f0c0a 0x1cc03f83f50902 0x4031816b0036 0x852004c031068a) (w 0x6c04b808102da 0x406d80950902 0x11c059821c801f 0x24019800f01f6))))) (q (q (q (q (w 0x1d8c39d80050062 0x4001804b006e 0x42002c0070ad2 0x5bc6324009802a) (w 0x275c64e854700ea 0x32c0048017021a 0x2c041807b02d6 0xdc00287630e9a)) (q (w 0xf400185690096 0x230a002c0070002 0x9408c80511812 0x662005c0290046) (w 0x5cc150803b17c2 0x202427c881a801f 0x2a4007801180fa 0x942cb8d0b001a))) (q (q (w 0x36026804b0ec6 0x2606580e10011 0x46402c80410019 0x2c0048015004a) (w 0xf401b874d0eb6 0x51403340098002 0x37144b680550486 0x3664e81150a2e)) (q (w 0x1d8c00681730021 0xbc0d180090096 0x9408c80590006 0xf40038005002a) (w 0x5cc3fb40098002 0x45403c84571036 0x16400a8009094a 0x9408c8007007a)))) (q (q (q (w 0x275a004c001000a 0x45403a8c9d02e6 0x15a40048017094a 0x9400380010006) (w 0x282002c0050052 0x1e02180ab1a7e 0x24404280630139 0x272003c071000e)) (q (w 0x2bc01a803f008a 0x28c03581a10026 0x5aa004c003000a 0x1dc0df80af013e) (w 0x4a4168824300ca 0xaa006c06f0352 0xd1401a80610082 0x1e3c0138021001a))) (q (q (w 0x42b4808b0136 0x240028003000e 0x36032814a8013 0x174041800b1375) (w 0x57c3ad8345046a 0x402f80370352 0xa40118119004e 0x15a4045400b85a2)) (q (w 0xa400680af0016 0x1c00080090046 0x3000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h48 h59 h61 h79 h80 h87 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u87 Z2841 87) 119) 127)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have good : Claims4 f s2424878 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3914 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1081 18),(R u98 Z1828 98),(R Z2962 u123 123)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4016,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,Z1286,Z2093,(R u63 Z3271 63)⟩,⟨⟨Z581,(R Z4119 u117 117),Z581,Z581⟩,Z1428,Z2281,Z3594⟩,⟨(R (R u80 Z829 80) u112 112),Z1546,Z2610,Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3934 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1158 87),(R (R (R Z1901 u97 97) u103 103) u117 117),Z2995⟩,⟨⟨(R u1 Z423 1),Z4051,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),(R u34 Z2132 34),Z3339⟩,⟨⟨Z627,(R Z4144 u117 117),Z627,Z627⟩,Z1447,Z2339,Z3635⟩,⟨(R u82 Z907 82),(R Z1631 u16 16),Z2673,Z3831⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3954,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1201,Z1955,(R Z3096 u59 59)⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,Z1369,(R Z2193 u59 59),Z3488⟩,⟨⟨Z664,(R Z4160 u117 117),Z664,Z664⟩,(R (R Z1497 u95 95) u125 125),(R Z2381 u112 112),Z3703⟩,⟨Z970,(R u98 Z1736 98),Z2757,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3995,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1251,(R u48 Z2031 48),Z3222⟩,⟨⟨(R u79 Z543 79),Z4099,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1403,(R u48 Z2235 48),Z3550⟩,⟨(R u80 Z713 80),Z1520,Z2499,Z3756⟩,⟨(R u82 Z1012 82),Z1770,(R Z2881 u55 55),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R u98 Z1841 98),Z2968⟩,⟨⟨Z356,(R Z4038 u103 103),Z356,Z356⟩,(R u18 Z1293 18),Z2106,Z3317⟩,⟨⟨(R Z591 u16 16),Z4123,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1433,(R Z2302 u61 61),Z3604⟩,⟨(R u18 (R u1 Z838 1) 18),Z1551,(R (R Z2620 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 (R u87 Z1165 87) 119),(R u34 Z1910 34),Z3004⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,(R u98 Z2148 98),Z3392⟩,⟨⟨(R u79 Z646 79),Z4148,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1469 u61 61),(R u48 Z2344 48),Z3644⟩,⟨(R u82 Z914 82),(R u80 Z1646 80),(R (R Z2696 u115 115) u120 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3958,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1210 87),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4075 u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1389 u95 95) u123 123),Z2200,Z3495⟩,⟨⟨Z691,(R Z4164 u120 120),Z691,Z691⟩,Z1502,(R u63 Z2394 63),Z3719⟩,⟨(R u18 Z981 18),(R u98 Z1742 98),Z2767,Z3868⟩⟩,⟨⟨⟨Z255,Z4002,Z255,Z255⟩,Z1260,Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z547,(R Z4106 u103 103),Z547,Z547⟩,Z1410,(R u48 Z2242 48),Z3564⟩,⟨(R u80 (R u79 Z755 79) 80),Z1528,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3761⟩,⟨Z1033,(R (R (R Z1798 u97 97) u103 103) u115 115),Z2920,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3924,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z1855,Z2977⟩,⟨⟨(R Z379 u16 16),Z4043,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1303 18),(R Z2114 u97 97),Z3323⟩,⟨⟨(R u80 Z603 80),(R Z4128 u117 117),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1439,(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z1566 63),Z2654,Z3813⟩⟩,⟨⟨⟨Z139,Z3944,Z139,Z139⟩,(R u119 (R u87 Z1174 87) 119),(R u34 Z1918 34),Z3017⟩,⟨⟨(R u65 Z446 65),(R Z4061 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,(R u98 Z2157 98),Z3410⟩,⟨⟨Z652,Z4152,Z652,Z652⟩,(R Z1473 u61 61),Z2363,Z3674⟩,⟨Z937,(R u34 (R u1 Z1666 1) 34),Z2719,Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3984,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1216 87),(R u48 Z2016 48),(R Z3123 u128 128)⟩,⟨⟨Z520,(R Z4079 u103 103),Z520,Z520⟩,Z1394,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨(R Z695 u16 16),Z1507,(R u48 Z2446 48),Z3726⟩,⟨(R u82 Z997 82),Z1752,Z2799,Z3878⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4008 u117 117),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1268,Z2074,(R u63 Z3246 63)⟩,⟨⟨Z554,(R (R Z4110 u103 103) u120 120),Z554,Z554⟩,Z1414,Z2257,Z3577⟩,⟨(R u80 (R u79 Z806 79) 80),Z1534,(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R Z1046 u23 23),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z1868,Z2990⟩,⟨⟨(R u1 Z415 1),Z4047,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1316 82),(R u34 Z2125 34),Z3328⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,Z1443,(R u48 Z2330 48),Z3619⟩,⟨(R u82 Z901 82),Z1617,Z2664,Z3827⟩⟩,⟨⟨⟨Z173,(R Z3949 u103 103),Z173,Z173⟩,Z1197,(R u98 Z1936 98),Z3091⟩,⟨⟨(R u65 Z452 65),Z4065,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1364 u59 59),Z2170,Z3439⟩,⟨⟨(R u79 Z658 79),(R Z4156 u115 115),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1490,(R Z2376 u112 112),Z3684⟩,⟨(R u87 Z949 87),(R u34 Z1720 34),(R (R Z2726 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1239,Z2021,(R Z3199 u61 61)⟩,⟨⟨(R Z533 u15 15),(R Z4091 u115 115),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1399,(R u48 Z2228 48),Z3524⟩,⟨(R u80 Z701 80),Z1513,(R u48 (R Z2459 u16 16) 48),Z3738⟩,⟨(R u82 Z1007 82),Z1764,Z2872,Z3882⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z4012,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,Z1280,Z2083,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z558,Z4114,Z558,Z558⟩,Z1424,(R Z2272 u112 112),Z3585⟩,⟨(R u80 Z814 80),Z1540,(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨(R u87 Z1063 87),(R u34 Z1815 34),Z2958,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3915,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1087 18),(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4034,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,Z1287,Z2096,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z587 u16 16),(R Z4120 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1429,(R Z2297 u61 61),Z3595⟩,⟨Z830,Z1547,(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3935 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 (R u87 Z1159 87) 119),(R (R (R Z1904 u97 97) u103 103) u117 117),Z2997⟩,⟨⟨(R u1 Z424 1),(R Z4053 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u34 Z2134 34),Z3341⟩,⟨⟨Z628,(R Z4145 u120 120),Z628,Z628⟩,Z1452,(R u48 Z2341 48),Z3637⟩,⟨(R u82 Z909 82),(R Z1632 u16 16),Z2693,Z3832⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3955 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1202,Z1959,Z3111⟩,⟨⟨(R Z483 u2 2),Z4072,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1370,(R Z2195 u59 59),Z3489⟩,⟨⟨Z669,(R Z4161 u117 117),Z669,Z669⟩,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3706⟩,⟨(R u18 Z971 18),(R u98 Z1737 98),Z2761,Z3862⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3996,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z544 79),Z4101,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1404,(R u48 Z2236 48),Z3553⟩,⟨Z722,Z1521,Z2511,Z3758⟩,⟨Z1021,Z1781,(R Z2883 u55 55),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1100,Z1850,Z2969⟩,⟨⟨Z365,Z4039,Z365,Z365⟩,(R u18 Z1297 18),Z2109,Z3318⟩,⟨⟨(R u80 Z597 80),Z4125,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1436,Z2309,Z3606⟩,⟨(R u18 (R u1 Z840 1) 18),Z1552,Z2647,Z3803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1167 87),(R u34 Z1911 34),Z3013⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u98 Z2151 98),Z3395⟩,⟨⟨(R u79 Z647 79),Z4149,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1470 u61 61),(R u48 Z2345 48),Z3654⟩,⟨(R u82 (R Z916 u66 66) 82),(R u80 Z1649 80),Z2706,Z3839⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z1211 87),(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z512,Z4076,Z512,Z512⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨⟨(R Z692 u16 16),Z4165,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1503,(R u63 Z2396 63),Z3721⟩,⟨(R u18 Z983 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2768,Z3873⟩⟩,⟨⟨⟨Z261,(R Z4005 u115 115),Z261,Z261⟩,Z1262,Z2067,(R Z3229 u128 128)⟩,⟨⟨Z548,(R Z4107 u103 103),Z548,Z548⟩,Z1411,Z2247,Z3572⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1529,Z2541,Z3762⟩,⟨Z1043,Z1799,Z2921,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),Z1856,Z2978⟩,⟨⟨(R u80 Z393 80),(R Z4044 u115 115),(R u80 Z393 80),(R u80 Z393 80)⟩,(R u18 Z1306 18),(R Z2115 u97 97),Z3324⟩,⟨⟨(R u80 Z610 80),(R Z4129 u120 120),(R u80 Z610 80),(R u80 Z610 80)⟩,Z1440,(R Z2327 u125 125),Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1574 u15 15) u23 23),Z2655,Z3817⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,(R (R u87 Z1176 87) u95 95),(R u34 Z1922 34),Z3071⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1353,(R u98 Z2158 98),Z3417⟩,⟨⟨Z654,(R (R Z4153 u115 115) u117 117),Z654,Z654⟩,Z1478,Z2365,Z3680⟩,⟨(R Z938 u23 23),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z218,Z3985,Z218,Z218⟩,(R Z1234 u120 120),Z2017,Z3177⟩,⟨⟨Z521,Z4081,Z521,Z521⟩,Z1395,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨(R Z697 u16 16),Z1509,(R u48 Z2456 48),Z3733⟩,⟨(R u82 Z998 82),Z1754,(R (R Z2801 u117 117) u120 120),Z3879⟩⟩,⟨⟨⟨Z300,(R Z4009 u120 120),Z300,Z300⟩,Z1273,Z2076,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z555 79),(R Z4111 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1415,Z2258,Z3578⟩,⟨(R u80 (R u79 Z808 79) 80),Z1535,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u87 Z1051 87),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z1877,Z2991⟩,⟨⟨(R u1 Z417 1),Z4048,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),(R u34 Z2126 34),Z3333⟩,⟨⟨Z624,(R Z4141 u115 115),Z624,Z624⟩,Z1444,(R u48 Z2331 48),Z3620⟩,⟨(R u82 Z902 82),Z1628,Z2665,Z3828⟩⟩,⟨⟨⟨Z175,Z3950,Z175,Z175⟩,Z1198,(R u98 Z1937 98),(R Z3092 u59 59)⟩,⟨⟨Z455,(R Z4067 u103 103),Z455,Z455⟩,(R Z1365 u59 59),Z2174,Z3445⟩,⟨⟨(R u79 Z659 79),(R Z4157 u115 115),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1494 u95 95),(R Z2377 u112 112),Z3686⟩,⟨Z951,(R u34 Z1723 34),Z2753,Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3991,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1242,(R u48 Z2025 48),(R Z3200 u61 61)⟩,⟨⟨(R u79 Z539 79),(R Z4093 u117 117),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1400,(R u48 Z2229 48),Z3525⟩,⟨Z707,Z1515,(R u48 (R Z2460 u16 16) 48),Z3739⟩,⟨(R u82 Z1009 82),Z1765,Z2875,Z3883⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4013,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1282,Z2086,(R u63 Z3268 63)⟩,⟨⟨Z562,Z4116,Z562,Z562⟩,Z1425,(R Z2274 u112 112),Z3589⟩,⟨(R u80 Z815 80),Z1541,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R Z1074 u117 117),Z1824,(R (R Z2959 u123 123) u125 125),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1088 18),(R u98 Z1839 98),Z2965⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1288,Z2102,(R u63 Z3273 63)⟩,⟨⟨(R Z588 u16 16),Z4121,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1430,(R Z2299 u61 61),Z3596⟩,⟨(R u18 (R u1 Z833 1) 18),Z1549,(R (R Z2616 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3936 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1161 87),Z1905,Z2998⟩,⟨⟨(R u1 Z426 1),Z4054,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),(R u34 Z2137 34),Z3361⟩,⟨⟨(R Z639 u15 15),(R Z4146 u120 120),(R Z639 u15 15),(R Z639 u15 15)⟩,Z1455,(R u48 Z2342 48),Z3639⟩,⟨(R u82 Z910 82),Z1643,(R (R Z2694 u115 115) u120 120),Z3833⟩⟩,⟨⟨⟨Z194,(R Z3956 u117 117),Z194,Z194⟩,(R Z1203 u23 23),(R Z1979 u55 55),Z3113⟩,⟨⟨(R Z507 u66 66),(R Z4073 u115 115),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1381,(R Z2196 u59 59),Z3491⟩,⟨⟨Z671,(R Z4162 u120 120),Z671,Z671⟩,Z1500,(R u63 (R u48 Z2388 48) 63),Z3716⟩,⟨(R u18 Z972 18),(R u98 Z1739 98),Z2762,Z3863⟩⟩,⟨⟨⟨Z244,Z3997,Z244,Z244⟩,Z1256,(R (R (R Z2062 u103 103) u112 112) u120 120),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u79 Z545 79),(R Z4103 u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1406,(R u48 Z2240 48),Z3559⟩,⟨(R u80 (R u79 Z751 79) 80),Z1525,Z2512,Z3759⟩,⟨Z1023,(R (R (R Z1793 u97 97) u103 103) u115 115),(R Z2884 u55 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),Z1852,Z2971⟩,⟨⟨Z369,Z4040,Z369,Z369⟩,(R u18 Z1299 18),(R Z2111 u97 97),Z3319⟩,⟨⟨(R u80 Z598 80),Z4126,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1437,(R (R Z2323 u111 111) u125 125),Z3610⟩,⟨(R u82 (R u65 Z859 65) 82),(R u63 Z1557 63),Z2652,Z3805⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 (R u87 Z1168 87) 119),(R u34 Z1916 34),Z3015⟩,⟨⟨(R u65 Z441 65),(R Z4059 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1342,(R u98 Z2152 98),Z3397⟩,⟨⟨(R u79 Z648 79),Z4150,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1471 u61 61),Z2354,Z3661⟩,⟨Z917,(R (R Z1654 u95 95) u128 128),Z2707,Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1213 87),(R u48 Z2013 48),(R Z3121 u123 123)⟩,⟨⟨Z515,Z4077,Z515,Z515⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨⟨(R Z693 u16 16),Z4166,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1504,(R u63 Z2399 63),Z3722⟩,⟨(R u18 Z985 18),Z1746,Z2778,Z3874⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4006 u115 115),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1264,Z2070,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z4108 u103 103) u115 115),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1412,Z2252,Z3574⟩,⟨(R u80 (R u79 Z804 79) 80),Z1530,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R Z1044 u23 23),(R u34 Z1800 34),Z2922,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3926,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1114 82),Z1866,Z2984⟩,⟨⟨Z402,(R Z4045 u117 117),Z402,Z402⟩,(R u18 Z1308 18),(R u34 Z2119 34),Z3325⟩,⟨⟨Z611,Z4130,Z611,Z611⟩,Z1441,(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R u18 Z885 18),Z1606,Z2656,Z3823⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,Z1182,(R u34 Z1924 34),Z3085⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,(R u98 Z2160 98),Z3427⟩,⟨⟨(R u79 Z656 79),(R (R Z4154 u115 115) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1479,Z2374,Z3682⟩,⟨(R Z940 u23 23),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3986,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1235,(R u48 Z2019 48),Z3194⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,Z1397,Z2223,Z3517⟩,⟨(R u80 Z699 80),Z1510,(R u48 (R Z2457 u16 16) 48),Z3735⟩,⟨(R u82 Z999 82),Z1756,(R (R Z2802 u117 117) u120 120),Z3880⟩⟩,⟨⟨⟨Z304,(R Z4010 u120 120),Z304,Z304⟩,Z1274,Z2077,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),(R Z4112 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1421,Z2259,Z3579⟩,⟨(R u80 (R u79 Z809 79) 80),Z1536,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u87 Z1052 87),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3932,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,Z1887,Z2992⟩,⟨⟨(R u1 Z420 1),Z4049,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),(R u34 Z2128 34),Z3335⟩,⟨⟨Z625,(R Z4142 u115 115),Z625,Z625⟩,Z1445,(R u48 Z2332 48),Z3632⟩,⟨(R u82 Z903 82),(R Z1629 u16 16),Z2666,Z3829⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3951,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1199,(R u98 Z1948 98),(R Z3093 u59 59)⟩,⟨⟨Z460,Z4068,Z460,Z460⟩,(R Z1366 u59 59),Z2179,Z3451⟩,⟨⟨(R u79 Z660 79),(R (R Z4158 u117 117) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3688⟩,⟨(R u87 Z960 87),(R u34 (R Z1729 u2 2) 34),Z2755,Z3859⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3993 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R u48 Z2028 48),(R Z3201 u61 61)⟩,⟨⟨Z541,(R Z4095 u120 120),Z541,Z541⟩,Z1401,(R u48 Z2230 48),Z3533⟩,⟨(R u80 Z711 80),Z1516,(R u48 (R Z2461 u16 16) 48),Z3741⟩,⟨(R u82 Z1010 82),Z1766,Z2878,Z3884⟩⟩,⟨⟨⟨(R u87 Z332 87),Z4014,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1283,Z2089,(R u63 Z3269 63)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1426,(R Z2275 u112 112),Z3591⟩,⟨(R u80 Z817 80),Z1542,Z2597,Z3789⟩,⟨Z1076,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),(R Z3912 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3917,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R u98 Z1840 98),Z2966⟩,⟨⟨Z354,Z4036,Z354,Z354⟩,(R u18 Z1290 18),Z2103,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z590 u16 16),Z4122,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1432,(R Z2300 u61 61),Z3602⟩,⟨(R u18 (R u1 Z836 1) 18),Z1550,(R (R Z2619 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 (R u87 Z1162 87) 119),(R u34 Z1906 34),Z3003⟩,⟨⟨Z429,Z4055,Z429,Z429⟩,(R u82 Z1334 82),(R u98 Z2145 98),Z3385⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1459,(R u48 Z2343 48),Z3641⟩,⟨(R u82 Z912 82),(R u80 Z1644 80),(R (R Z2695 u115 115) u120 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3957 u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1205 u23 23),(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4074 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1388 u95 95),Z2198,Z3493⟩,⟨⟨Z677,(R Z4163 u120 120),Z677,Z677⟩,Z1501,(R u63 (R u48 Z2390 48) 63),Z3718⟩,⟨(R u18 Z974 18),(R u98 Z1740 98),Z2763,Z3866⟩⟩,⟨⟨⟨Z249,Z3998,Z249,Z249⟩,Z1259,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z546,(R Z4104 u103 103),Z546,Z546⟩,Z1407,(R u48 Z2241 48),Z3560⟩,⟨(R u80 (R u79 Z752 79) 80),Z1527,Z2513,Z3760⟩,⟨Z1032,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2912,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z1854,Z2972⟩,⟨⟨(R Z378 u16 16),Z4042,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1302 18),(R Z2112 u97 97),Z3321⟩,⟨⟨(R u80 Z602 80),(R Z4127 u115 115),(R u80 Z602 80),(R u80 Z602 80)⟩,Z1438,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z1560 63),Z2653,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 (R u87 Z1171 87) 119),(R u34 Z1917 34),Z3016⟩,⟨⟨(R u65 Z443 65),(R Z4060 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,(R u98 Z2154 98),Z3399⟩,⟨⟨Z650,Z4151,Z650,Z650⟩,(R Z1472 u61 61),Z2361,Z3670⟩,⟨Z926,(R u34 (R u1 Z1663 1) 34),Z2710,Z3841⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1214 87),Z2014,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z516,Z4078,Z516,Z516⟩,(R (R Z1393 u95 95) u123 123),(R Z2220 u123 123),Z3500⟩,⟨⟨(R Z694 u16 16),Z4167,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1506,(R u48 Z2436 48),Z3724⟩,⟨(R u18 Z986 18),Z1751,Z2779,Z3875⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4007 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,Z2071,(R u63 Z3236 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4109 u103 103) u117 117),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1413,Z2253,Z3575⟩,⟨(R u80 (R u79 Z805 79) 80),Z1533,(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R Z1045 u23 23),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3928 u103 103),Z88,Z88⟩,(R u82 Z1115 82),Z1867,Z2989⟩,⟨⟨Z406,(R Z4046 u120 120),Z406,Z406⟩,Z1311,(R u34 Z2122 34),Z3327⟩,⟨⟨Z615,Z4131,Z615,Z615⟩,Z1442,Z2329,Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),Z1607,Z2657,Z3826⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,Z1196,Z1929,Z3087⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1363 u59 59),(R u98 Z2163 98),Z3437⟩,⟨⟨(R u79 Z657 79),(R Z4155 u115 115),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1481,Z2375,Z3683⟩,⟨(R u87 Z948 87),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3987,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1236,(R u48 Z2020 48),(R Z3198 u61 61)⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,Z1398,(R u48 Z2224 48),Z3521⟩,⟨(R u80 Z700 80),Z1512,(R u48 (R Z2458 u16 16) 48),Z3737⟩,⟨(R u82 Z1000 82),Z1763,Z2871,Z3881⟩⟩,⟨⟨⟨Z307,Z4011,Z307,Z307⟩,Z1277,Z2080,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),(R Z4113 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1423,(R Z2271 u112 112),Z3582⟩,⟨(R u80 (R u79 Z811 79) 80),Z1539,(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z1057,(R u34 Z1813 34),Z2948,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1156 87),(R (R (R Z1899 u97 97) u103 103) u117 117),Z2994⟩,⟨⟨(R u1 Z421 1),Z4050,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R u34 Z2131 34),Z3337⟩,⟨⟨Z626,(R Z4143 u117 117),Z626,Z626⟩,Z1446,(R u48 Z2333 48),Z3633⟩,⟨(R u82 Z906 82),(R Z1630 u16 16),Z2671,Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1200,(R u98 Z1949 98),(R Z3094 u59 59)⟩,⟨⟨Z471,Z4069,Z471,Z471⟩,(R Z1367 u59 59),(R Z2191 u59 59),Z3458⟩,⟨⟨Z663,(R Z4159 u117 117),Z663,Z663⟩,(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3697⟩,⟨(R Z967 u115 115),(R u98 Z1735 98),Z2756,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3994 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1248,(R u48 Z2029 48),Z3221⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,Z1402,Z2233,Z3546⟩,⟨(R u80 Z712 80),Z1519,Z2488,Z3745⟩,⟨(R u82 Z1011 82),Z1768,(R Z2880 u55 55),Z3885⟩⟩,⟨⟨⟨(R u87 (R u79 Z334 79) 87),Z4015,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,Z1285,Z2091,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z574,(R Z4118 u115 115),Z574,Z574⟩,Z1427,Z2276,Z3593⟩,⟨(R u80 Z820 80),Z1545,Z2598,Z3791⟩,⟨(R u18 Z1077 18),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R Z3913 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
