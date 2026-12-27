import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (lf 6912663591) (lf 1053955576194228362) (lf 1666395090623021106)) (node (node (lf 43432789794827) (lf 128657491050586) (lf 43432789794827) (lf 43432789794827)) (lf 132503030833297) (lf 118211795902611) (lf 8658067569)) (node (lf 30238650327047) (lf 66524279136297) (lf 68725718605901) (lf 3440955)) (node (lf 8043618172539944263826) (lf 696393) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 10920940896786378440712) (lf 15906611405) (lf 13724918087124272185396)) (node (node (lf 927828394321764490) (lf 138554169589866) (lf 927828394321764490) (lf 927828394321764490)) (lf 11289920815357093109778) (lf 7852433491) (lf 3514795)) (node (lf 118209782210711) (lf 1116994424628740264) (lf 6376087639) (lf 3293509)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 129758144512170) (lf 3473779))) (node (node (node (lf 2885804043) (lf 1490998) (lf 2885804043) (lf 2885804043)) (lf 3959775243) (lf 113813078204559) (lf 2039929)) (node (lf 3422773267) (lf 12416622771) (lf 12617996333166656897094) (lf 3178789)) (node (lf 828750302635278484) (lf 846779546229620890) (lf 57731273482279) (lf 3244369)) (node (lf 10671579287) (lf 5973352521) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 132505178595473) (lf 68727329235005)) (node (lf 117108257235091) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3457327)) (node (lf 85232590957988797898440714) (lf 139100906021021) (lf 62129454243881) (lf 3162467)) (node (lf 88521357598865) (lf 58829979607051) (lf 1657395039200673872) (lf 1179664)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 6241755211) (lf 133605898215603)) (node (node (lf 5301723143) (lf 1884262) (lf 5301723143) (lf 5301723143)) (lf 131953275011216) (lf 133605361377491) (lf 1056881)) (node (lf 84023517438318590189256710) (lf 3825541145) (lf 139103053766869) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 1925227) (lf 3178861))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 44535523139655) (lf 136905641320661)) (node (node (lf 97316510998665) (lf 138555109113976) (lf 97316510998665) (lf 97316510998665)) (lf 133602810945683) (lf 14832804051) (lf 3211543)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 6376054815) (lf 3293511)) (node (lf 18144022454295) (lf 118210990497927) (lf 1941613) (lf 3277173))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 10994736881380184383498) (lf 114363102445710) (lf 13872528070710125068344)) (node (lf 10403094675) (lf 12685090997) (lf 118211661586583) (lf 3309861)) (node (lf 1269787) (lf 4094124061) (lf 1612345848116068390) (lf 3424599)) (node (lf 1318945) (lf 15638012103) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 112710479093899) (lf 131955220676686) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 941365585509941392) (lf 14020102025498287898684)) (node (lf 954862087250813074) (lf 12416639143) (lf 121510733439179) (lf 3277107)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 66528037642281) (lf 3359079)) (node (lf 88521156264080) (lf 120410416455883) (lf 132506990739664) (lf 136349106503696)))) (node (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (lf 100066833784966) (lf 7315628109) (lf 133605831098546)) (node (node (lf 113809185431691) (lf 2031736) (lf 113809185431691) (lf 113809185431691)) (lf 63225610018867) (lf 1089990970954121427) (lf 3227907)) (node (lf 87421443301511) (lf 101717107974297) (lf 139103053766813) (lf 3440961)) (node (lf 103914386186381) (lf 56630151028807) (lf 1630362445917470762) (lf 3375473))) (node (node (node (lf 110511187370119) (lf 131951999451166) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 43435743043599) (lf 139104933028053)) (node (lf 7674638247921714299016) (lf 1089971177462849682) (lf 14832803989) (lf 3359007)) (node (lf 48932092911641) (lf 1414163272302936090) (lf 194620672491619) (lf 3293515)) (node (lf 10551960966121102983190) (lf 127007486173319) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 62127843434569) (lf 136905574121656)) (node (lf 12013723795) (lf 16443220149) (lf 14430027926) (lf 3309863)) (node (lf 50031738724379) (lf 8389107765) (lf 127008828350631) (lf 3391835)) (node (lf 2214846489) (lf 15638012041) (lf 1080994218401956012) (lf 3506559))) (node (node (node (lf 918828891648401546) (lf 1753174) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 63228026216531) (lf 139104597410012)) (node (lf 30238247673875) (lf 12282290327) (lf 120960977617098) (lf 3424567)) (node (lf 120409073885339) (lf 12483739806) (lf 136905372803303) (lf 3506535)) (node (lf 1482921) (lf 120410282221707) (lf 132506722107568) (lf 100065759117336)))) (node (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 13758980237) (lf 66528306159669)) (node (node (lf 113810124955787) (lf 136354877866086) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 1089990970954113170) (lf 3326211)) (node (lf 118209782161559) (lf 136901614297241) (lf 995415378645057692) (lf 3547567)) (node (lf 121508719730837) (lf 56630151012359) (lf 130307900334251) (lf 3539313))) (node (node (node (lf 900812294115631238) (lf 102266795671606) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 12322848423038629232654) (lf 1135043461982863540)) (node (lf 1204243) (lf 4094074931) (lf 48934106587207) (lf 3490079)) (node (lf 101715631349911) (lf 12685107355) (lf 15705358563) (lf 3457359)) (node (lf 10805829787) (lf 1035945575462789254) (lf 13429788191944845393964) (lf 3506553))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 1417261) (lf 132505178595533) (lf 136905574121656)) (node (lf 14161436819) (lf 31339772796951) (lf 66526426882073) (lf 3309867)) (node (lf 50029859659787) (lf 103916399665309) (lf 127008761233574) (lf 3244381)) (node (lf 2214797329) (lf 58829979623499) (lf 13577380161132188991568) (lf 100065222246416))) (node (node (node (lf 2080514063) (lf 133055269191766) (lf 2080514063) (lf 2080514063)) (lf 20267221030) (lf 12470404365078758055954) (lf 1139544861982818492)) (node (lf 47832447000599) (lf 66524279136309) (lf 990912328639266970) (lf 3211577)) (node (lf 120409073868947) (lf 1441222253529727008) (lf 136904835915945) (lf 3309929)) (node (lf 3691323431) (lf 129206509461643) (lf 63228563054643) (lf 119856968712216))))) (node (node (node (node (node (lf 141838208024582) (lf 133051108442136) (lf 141838208024582) (lf 141838208024582)) (lf 6912532487) (lf 1053962173263995018) (lf 134706483716307)) (node (node (lf 5301723147) (lf 131956025983066) (lf 5301723147) (lf 5301723147)) (lf 132503030800529) (lf 133605361361107) (lf 1056893)) (node (lf 47830836371463) (lf 66524279136281) (lf 68725718605853) (lf 3473723)) (node (lf 8043618172539944263818) (lf 178126521466952) (lf 1080992019110232232) (lf 3457387))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 15906480269) (lf 13724936101522781667380)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 6241853525) (lf 3547567)) (node (lf 118209782145159) (lf 1531963) (lf 6376087631) (lf 3342661)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 7181131819) (lf 114363102478534) (lf 66527500640313)) (node (lf 5570256915) (lf 12685058227) (lf 12617996333166656897046) (lf 3195173)) (node (lf 828746454143238280) (lf 1548349) (lf 57731273252903) (lf 3342673)) (node (lf 10671579279) (lf 7047094345) (lf 139104127639757) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 1687630) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 132505178579089) (lf 14020102025498824900700)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3506479)) (node (lf 87421711769747) (lf 139100905971869) (lf 66527500755017) (lf 3260771)) (node (lf 88521223381137) (lf 12175256455500821782538) (lf 132507057856721) (lf 126453501706256)))) (node (node (node (node (lf 9799024774) (lf 100066027552796) (lf 9799024774) (lf 9799024774)) (lf 127005875314855) (lf 7315497035) (lf 134156727894226)) (node (node (lf 5301854223) (lf 1917034) (lf 5301854223) (lf 5301854223)) (lf 131953274978448) (lf 120410953375891) (lf 3162371)) (node (lf 87421443301523) (lf 8120639529) (lf 121510733455517) (lf 3350935)) (node (lf 121506840682651) (lf 14228750536) (lf 59930564976683) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 1294366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 44535523139599) (lf 136905641320629)) (node (lf 114910844559497) (lf 133602945163411) (lf 16443416787) (lf 3277079)) (node (lf 7896026205551422750854) (lf 32439015923739) (lf 6375989279) (lf 3342663)) (node (lf 18144022454287) (lf 127007083520135) (lf 68727060930667) (lf 3309941))) (node (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 113813011087502) (lf 13872528070709319761976)) (node (lf 12013707411) (lf 12416622741) (lf 14430126278) (lf 3326245)) (node (lf 17044376608787) (lf 8389107771) (lf 1612345298024710182) (lf 3490135)) (node (lf 18144022470673) (lf 13490512009) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 136353267253326) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 1728595) (lf 139104664527069)) (node (lf 954862087519248530) (lf 12416639127) (lf 121510733439131) (lf 3309875)) (node (lf 120407060603027) (lf 1532087) (lf 13282160193960348811304) (lf 3408231)) (node (lf 368681) (lf 129206509478091) (lf 132506990739632) (lf 138548129792016)))) (node (node (node (node (lf 4764852231) (lf 119857237147676) (lf 4764852231) (lf 4764852231)) (lf 126456052383911) (lf 14027432139) (lf 2007157)) (node (node (lf 87420906365063) (lf 2064508) (lf 87420906365063) (lf 87420906365063)) (lf 63225878454323) (lf 981902380739747986) (lf 3260675)) (node (lf 118208171548823) (lf 136901614297269) (lf 139103053717661) (lf 3473729)) (node (lf 121506572230797) (lf 56630687899719) (lf 1630362445917274154) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 133051511095326) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 12322848423588720623686) (lf 139104933028021)) (node (lf 7674638256168252850316) (lf 1089973376486105234) (lf 16443416725) (lf 3408159)) (node (lf 88520954929301) (lf 1414162721943142426) (lf 194621209362531) (lf 3342667)) (node (lf 10551960966121102983182) (lf 127008023044231) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 10403045515) (lf 1523770) (lf 10403045515) (lf 10403045515)) (lf 102266125508746) (lf 62127843434513) (lf 16712106168)) (node (lf 14161207443) (lf 16443154581) (lf 118211594469526) (lf 3457321)) (node (lf 32437673615379) (lf 8389107757) (lf 127558852821190) (lf 3440987)) (node (lf 2214846481) (lf 1044949476249747592) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 918828892453707914) (lf 126458199326806) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906218125) (lf 50033618214931) (lf 139104597409980)) (node (lf 30238650343447) (lf 828762948696850582) (lf 990912328639266970) (lf 3473719)) (node (lf 120407194820755) (lf 4094107681) (lf 132506789404873) (lf 3539303)) (node (lf 1482925) (lf 129206375243915) (lf 1085497268139327664) (lf 102264782405656)))) (node (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 14832771277) (lf 68727329415253)) (node (node (lf 113810124955783) (lf 138553901154406) (lf 113810124955783) (lf 113810124955783)) (lf 63225878437907) (lf 1744981) (lf 3350935)) (node (lf 118208171532435) (lf 136901614280857) (lf 1135028616763703452) (lf 3178821)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 3959791659) (lf 114912858300615) (lf 1117027414004367540)) (node (lf 1812127763) (lf 7852171315) (lf 48934106587159) (lf 3522847)) (node (lf 101715094462601) (lf 103916399583387) (lf 16242229475) (lf 3490127)) (node (lf 10805829783) (lf 1646665) (lf 13429788193594314162220) (lf 3187075))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 114912858316945) (lf 2072701)) (node (lf 7748434236364146507923) (lf 31339772698647) (lf 12691900403601361141784) (lf 3359023)) (node (lf 50031738740763) (lf 139100906021045) (lf 1908841) (lf 3293533)) (node (lf 10625473221738958618640) (lf 58829979639883) (lf 1657395039200706664) (lf 102264245534736))) (node (node (node (lf 43432789811215) (lf 138552827412566) (lf 43432789811215) (lf 43432789811215)) (lf 20267221006) (lf 12470512453668838203410) (lf 1056863)) (node (lf 30238650327059) (lf 3825655849) (lf 120410617757850) (lf 3309881)) (node (lf 120409073868939) (lf 175930450870304) (lf 136905372803273) (lf 3342697)) (node (lf 6912548903) (lf 129207314768011) (lf 1666395641519816786) (lf 1245208))))) (node (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 1679437) (lf 134706483716275)) (node (node (lf 2080497671) (lf 136354072559706) (lf 2080497671) (lf 2080497671)) (lf 97318323159184) (lf 120410819158163) (lf 8658034801)) (node (lf 47832447049751) (lf 3825639449) (lf 12839352759550854397980) (lf 3506491)) (node (lf 8043618172539877081226) (lf 1679561) (lf 1117020816129196200) (lf 3506539))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 8707854109071898132620) (lf 13724936103172250435636)) (node (node (lf 79724190736521) (lf 138554572243056) (lf 79724190736521) (lf 79724190736521)) (lf 102816485367955) (lf 7852466261) (lf 3383707)) (node (lf 6715326495144419672198) (lf 33539064487979) (lf 6376087583) (lf 3162439)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 129758144315562) (lf 3539315))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 7181000715) (lf 936862535504150670) (lf 13872528070710125199448)) (node (lf 5570453523) (lf 12148170901) (lf 12617996333166656798742) (lf 3227941)) (node (lf 828750302635278472) (lf 4094124085) (lf 1612345848116297798) (lf 3162451)) (node (lf 10671546511) (lf 7047159881) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 112709673787531) (lf 126457662455886) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 132505178546321) (lf 14020102025498824900668)) (node (lf 117108525703317) (lf 12416639155) (lf 12765570287955624935450) (lf 3522863)) (node (lf 87421711769739) (lf 139100905906333) (lf 66527500754985) (lf 3309923)) (node (lf 88521290514576) (lf 12175328513094859710474) (lf 132507057856689) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 6241787981) (lf 134156727894194)) (node (node (lf 81605370651179753903570950) (lf 1966192) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1466419) (lf 133605092909203) (lf 3187075)) (node (lf 100615582834835) (lf 8120639513) (lf 139103053766861) (lf 3375425)) (node (lf 86322065875085) (lf 1630279) (lf 58830516477995) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 11879653513) (lf 44535523106831) (lf 139104664576213)) (node (lf 6493974569610265067656) (lf 133603213598867) (lf 14295916693) (lf 3244315)) (node (lf 1253401) (lf 1414163272303001642) (lf 1859683) (lf 3162443)) (node (lf 18144022421519) (lf 127008023109831) (lf 62129722712141) (lf 3342709))) (node (node (node (lf 10403029131) (lf 113262180548666) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 1712209) (lf 136905641238713)) (node (lf 14161191059) (lf 16443187381) (lf 118211594469526) (lf 3162407)) (node (lf 32437673631771) (lf 68723570860077) (lf 128108608643271) (lf 3178841)) (node (lf 2214846493) (lf 15638077641) (lf 132507057627309) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 138552290541646) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 50033618231379) (lf 139104664395965)) (node (lf 1237015) (lf 12282388631) (lf 121510733373595) (lf 3359031)) (node (lf 102814874558603) (lf 1532063) (lf 13282196222757367775272) (lf 3424615)) (node (lf 160532187676712) (lf 113813212455051) (lf 1085497268139327664) (lf 85772107743256)))) (node (node (node (node (lf 2617434119) (lf 1277980) (lf 2617434119) (lf 2617434119)) (lf 126455112851590) (lf 14832738507) (lf 68727597867123)) (node (node (lf 113809185431687) (lf 128658296356966) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 1089988771796639890) (lf 3285391)) (node (lf 100615582834823) (lf 101717107875993) (lf 139103053652125) (lf 3506497)) (node (lf 121506840682645) (lf 56630687948871) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 136350046027806) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 12322848423588720623630) (lf 136905641074869)) (node (lf 7674638256168252850312) (lf 1482805) (lf 1098999269653364884) (lf 3440927)) (node (lf 84122774184073) (lf 12685107379) (lf 194621209395299) (lf 3359055)) (node (lf 10551960966121102950414) (lf 963883583378350214) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 11476787339) (lf 126456320278586) (lf 11476787339) (lf 11476787339)) (lf 128655344107691) (lf 12396576851988690042896) (lf 136905574121656)) (node (lf 12013756563) (lf 1499191) (lf 66526426882133) (lf 3162411)) (node (lf 50029859659795) (lf 8389107741) (lf 127558852821158) (lf 3490139)) (node (lf 2214830105) (lf 1663051) (lf 1135039063399170220) (lf 85771570872336))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 63227757748243) (lf 139104597278908)) (node (lf 47830836387863) (lf 1515577) (lf 120960977617050) (lf 3506487)) (node (lf 120407194820747) (lf 175925887434784) (lf 132506789404841) (lf 3178857)) (node (lf 12081004712) (lf 129207314800843) (lf 1990771) (lf 113259898847256)))) (node (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 7046766631) (lf 15906513101) (lf 68727597867093)) (node (node (lf 711647915559436422) (lf 131957099724906) (lf 711647915559436422) (lf 711647915559436422)) (lf 11289668611578937106450) (lf 5973385299) (lf 3449251)) (node (lf 118209782145171) (lf 136901614182553) (lf 1135028616763637916) (lf 3195205)) (node (lf 8117288054694580748428) (lf 12027664488512367419398) (lf 129207851638955) (lf 3391859))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 7181017131) (lf 114912858300559) (lf 1135041812513849524)) (node (lf 3422740499) (lf 4094107701) (lf 48934106488855) (lf 3178785)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 16242262243) (lf 3539279)) (node (lf 10805829775) (lf 5973286983) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 132505178595529) (lf 68727329366109)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 1794139) (lf 3408175)) (node (lf 50031738707987) (lf 103916399599773) (lf 66528037642343) (lf 3318163)) (node (lf 88521357631641) (lf 50033081278475) (lf 1657386792527921232) (lf 113259361976336))) (node (node (node (lf 5301739535) (lf 1785946) (lf 5301739535) (lf 5301739535)) (lf 20267188238) (lf 120410953392339) (lf 25636634718)) (node (lf 47830836371475) (lf 3825655833) (lf 1810525) (lf 3359035)) (node (lf 6862900449933387776138) (lf 175930450837536) (lf 136905372803241) (lf 3359083)) (node (lf 56628540153895) (lf 1053962173398221003) (lf 1666395641519816754) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 10847144912192706764806) (lf 5436448843) (lf 134706483585203)) (node (node (lf 43432789794823) (lf 138553095848026) (lf 43432789794823) (lf 43432789794823)) (lf 131953275011240) (lf 133604958691475) (lf 1056889)) (node (lf 47832446984199) (lf 8120639541) (lf 12839492372788570325020) (lf 3522875)) (node (lf 1286173) (lf 1745097) (lf 1117024664621220008) (lf 3539307))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 1695823) (lf 139104933028083)) (node (node (lf 97316511015053) (lf 138554706460786) (lf 97316511015053) (lf 97316511015053)) (lf 133603213615283) (lf 7852499029) (lf 3211535)) (node (lf 7895918115861830975622) (lf 33539064487963) (lf 6376054863) (lf 3211591)) (node (lf 1302559) (lf 127008023060679) (lf 129207784521898) (lf 3228021))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 114363102478478) (lf 13872528070710125199416)) (node (lf 10134659219) (lf 16443154611) (lf 12617996332616565440534) (lf 3260709)) (node (lf 828750302635262088) (lf 4094124077) (lf 1612345848116297766) (lf 3342675)) (node (lf 720663361889681550) (lf 14027399367) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 95118293049483) (lf 128656685744206) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 1080978823360118984) (lf 14020102025498824769596)) (node (lf 810733705035423890) (lf 101717107957911) (lf 12765570287405265141786) (lf 3162419)) (node (lf 120407194837147) (lf 851282596235411612) (lf 66528037642313) (lf 3342691)) (node (lf 88521290481808) (lf 12175328519691929477130) (lf 132506789224625) (lf 131951059927056)))) (node (node (node (node (lf 1543626759) (lf 113260167282716) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 7315529805) (lf 134156727763122)) (node (node (lf 87420906365067) (lf 1982578) (lf 87420906365067) (lf 87420906365067)) (lf 32439284441139) (lf 133605361344659) (lf 3195139)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3408193)) (node (lf 103914386186389) (lf 47834058006599) (lf 1630362445917470794) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 128653464518686) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 52232238784527) (lf 139104664576181)) (node (lf 7674566190327676371080) (lf 837769598330101906) (lf 16443482325) (lf 3391773)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 63229100089443) (lf 3244363)) (node (lf 17044242358287) (lf 118211393151111) (lf 62129722712109) (lf 3252619))) (node (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 62127843434573) (lf 16712106216)) (node (lf 10403111059) (lf 12685058197) (lf 14430126230) (lf 3211559)) (node (lf 50029859676187) (lf 68723570860061) (lf 128108608413863) (lf 3359067)) (node (lf 18144022437905) (lf 14027399305) (lf 1135039063399415980) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 119861129461846) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 63227757764691) (lf 139104127525053)) (node (lf 17044108140563) (lf 100617327796375) (lf 120410684874907) (lf 3408183)) (node (lf 120407060603019) (lf 1499295) (lf 13282196226605859799080) (lf 3457383)) (node (lf 1417385) (lf 129207314784459) (lf 132506990543024) (lf 86871619387416)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 126456052375686) (lf 15906480331) (lf 66528306159701)) (node (node (lf 113810124972175) (lf 131956831289446) (lf 113810124972175) (lf 113810124972175)) (lf 63225878470707) (lf 1089990970819895442) (lf 3293443)) (node (lf 118207768879239) (lf 136901614297257) (lf 1135028616763703500) (lf 3522881)) (node (lf 121506572181645) (lf 47834057990151) (lf 130307900334283) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 138549069316126) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 139104664330421)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 1761367) (lf 3473695)) (node (lf 101715094462613) (lf 12685107371) (lf 133606435250403) (lf 3440975)) (node (lf 10551960965571011592206) (lf 1035941177416278150) (lf 13429734148749316948012) (lf 3449251))) (node (node (node (lf 13624270987) (lf 128655343566906) (lf 13624270987) (lf 13624270987)) (lf 128654404575370) (lf 12396716465226405969936) (lf 16712007864)) (node (lf 14161240211) (lf 31339772796967) (lf 66526426882121) (lf 3244331)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3178845)) (node (lf 2214830097) (lf 50033081294923) (lf 1974385) (lf 86871082516496))) (node (node (node (lf 1140973575) (lf 131955757547606) (lf 1140973575) (lf 1140973575)) (lf 2886000655) (lf 63228026183699) (lf 139104060407996)) (node (lf 30238247673863) (lf 3825655861) (lf 120960977551514) (lf 3522871)) (node (lf 120409073901723) (lf 175930450870328) (lf 136904835915977) (lf 3211625)) (node (lf 1368103) (lf 120410416439435) (lf 64329148424243) (lf 117657945423896)))) (node (node (node (node (lf 10134610055) (lf 138548935098396) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 14027432077) (lf 68727597867061)) (node (node (lf 927820697673220230) (lf 136355146301546) (lf 927820697673220230) (lf 927820697673220230)) (lf 11289920813158069854226) (lf 6241820755) (lf 3482023)) (node (lf 118208171532423) (lf 833265998702641304) (lf 1135028616360984732) (lf 3227973)) (node (lf 8117414157133615939732) (lf 12027736546106405347334) (lf 129758144512202) (lf 3424627))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 58827831877675) (lf 114912858267791) (lf 1135043461982617780)) (node (lf 5570224147) (lf 7852204085) (lf 47834326425623) (lf 3244321)) (node (lf 720660063086346376) (lf 12550758555) (lf 1892455) (lf 3211601)) (node (lf 87421577519247) (lf 7047028807) (lf 132507057873101) (lf 3375485))) (node (node (node (lf 7453250302387237781643) (lf 117661569302606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 114912858284177) (lf 68727329366077)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 51133398278219) (lf 3440943)) (node (lf 50031738707979) (lf 139100906021037) (lf 62129454243913) (lf 3514795)) (node (lf 88521357631633) (lf 58829174300683) (lf 1657395039200706640) (lf 119856431841296))) (node (node (node (lf 2080497675) (lf 126458467762266) (lf 2080497675) (lf 2080497675)) (lf 166029074677774) (lf 133605092925651) (lf 8658067577)) (node (lf 47832446984211) (lf 8120639543) (lf 68725718605909) (lf 3391803)) (node (lf 8043492070650799079562) (lf 630857) (lf 132506789159081) (lf 3391851)) (node (lf 3691307015) (lf 981897982156300426) (lf 1666395641519685682) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a455c4890995 0x1512456c44b078e 0xe3426548af871a 0x22ce3e487689163) (w 0x1c34358c7c90d61 0x22de3db86de916b 0x152c13c88b98eda 0x22ee44c88490402)) (q (w 0x22f6444855d1121 0xdea45fc7c90e19 0x56c0d848c1916a 0x231602a809c9187) (w 0x1c5a463c45b088d 0x1a8438a47178d46 0x1ed238ac6b906fa 0x232638887b58f6e))) (q (q (w 0x214a465c37d0c8e 0x14dc2a948cd82b6 0x23463e486da919f 0x19f2469c55d0c89) (w 0x235e35088d58fa2 0x236e0da88d98d72 0x237635287c70cf9 0x1f243d848df8f62)) (q (w 0x1bf63e486fc91c3 0x7b4390875d0d91 0x237c32448e38706 0x239e34f876e91cb) (w 0x22fc36d48e98a96 0x238647086ec8db7 0x161a475c3f509e1 0x7c22448ed8452)))) (q (q (q (w 0x23c63e4879091df 0x157433e85e10f8e 0x116c22f838a91e7 0x23de212838a91eb) (w 0x1ee247cc3ed0715 0x1a8c35d47b98d42 0x1b143d7878a8d77 0x9e247dc1ed0b72)) (q (w 0x180c2cf48fd8402 0x2406468879091ff 0x240e33e86a30fa5 0x241637087970d6d) (w 0x1122483c3491035 0x45c2684909871a 0x21c4290887c9217 0x243e0ad81b2921b))) (q (q (w 0x244025828b04e9 0x20aa488c1f500aa 0x9ea489c87d0a4a 0x245e41189158486) (w 0x178248cc1d30fc1 0xab400546438c86 0x1b043dd86e69237 0xb72373c1ed053e)) (q (w 0xd2c1bb491d85fe 0x2486166863e923f 0x1342491c5690bb5 0x23c43b44925878e) (w 0xe2a493c5d90ed3 0x24a61e383b708b2 0xaba495c9050365 0x99c339492d8582))))) (q (q (q (q (w 0x1bf4386492f84ca 0x24ce36f827c9263 0x1c7a49ac5bd0bd1 0xe0c3ac89378f5e) (w 0x183a49dc5051273 0x16f42cf493d8c4e 0xdec45a81b4927f 0x250e2bd864e9283)) (q (w 0x1ce2352c6a50f7d 0x1d7c39d49458f2e 0x1bc2371c6e30e77 0x1f0c38749478d3a) (w 0x148441449498f82 0x5ac0b7800a9297 0x1d3e3e4874e929b 0x1bfa382c6a10e09))) (q (q (w 0x2546359894f8f86 0x224a382c7050ea9 0x224a4a9c85306c2 0x5b400549558d06) (w 0x110a4acc16912af 0x1f3433e495b875a 0x240e48186f68f9b 0x257628683e909ed)) (q (w 0x9f44afc69f0dc1 0x26443149618e26 0x149c43849638016 0x259e46887be92cb) (w 0x6024b4c2f505c1 0x217a0c0c1830012 0x209a0c1c8250a52 0x60e0c1852b0a4e)))) (q (q (q (w 0xb82376c7c90dd9 0x1ee4324485f91c2 0x232646486488f73 0xb84470c6ed0e19) (w 0x25b635086f492d7 0x1d224b7c6b905c2 0x25c635a87498f6e 0x1e624b9c9470d69)) (q (w 0xb8a4bac5e10d46 0x1f3a4b6c6b912da 0x1b8633e86e10f2e 0x1a8c372497784fa) (w 0x1ee63dc874a92f3 0x1f024bdc50d0715 0x1a8435c497d8f86 0x1ae617f88908d43))) (q (q (w 0x1ef4361497f9082 0x1ba237cc1ed0df2 0x1a5636382a10d2a 0x1b2a4c0c71b0705) (w 0x13d234dc1ed0d36 0x189c32946cb81a6 0x2616294882a9307 0x17a24c3c48b099d)) (q (w 0x189c30649898b92 0x263629b85a09317 0x11224c7c7c30ea1 0x1db42a449918742) (w 0x2656313864e9327 0x264a4cbc9450d6d 0x15c4439469d8d3a 0x19fc448487390ee)))))) (q (q (q (q (q (w 0x264e342889090ef 0x22424ccc5c90bdd 0x43c0a1499b8d0e 0x1bc645b86f0933b) (w 0xb3c258819901d5 0x110c02b809c8333 0x1edc39b48b78892 0x252e4a58826933f)) (q (w 0x252c294852510dd 0x26861fb84f09297 0x207a4d1c47110fd 0x1f1a40fc34b0692) (w 0x1f1e33e837b117e 0xd2440b48bf86aa 0x15742a449a590aa 0x1c5638a81b4934f))) (q (q (w 0xc3a4d4c7690bc1 0x261443846f98df2 0x26b6297882e9357 0x223c4d7c52f1115) (w 0x20540a7887c9363 0x9f448281b49367 0x14541b281a2936b 0x26e62e685e8936f)) (q (w 0x17c24ddc481099d 0x16124dec2230452 0x26fe2f785eb079a 0x22323e8c75f0fa1) (w 0x1a7c3ca49939326 0x16c2d2853c9383 0x224c281887c9387 0x15cc1e949c5902a)))) (q (q (q (w 0x16924e4c45d138f 0x17524e5c26504e2 0x1f243be49cd883a 0x27461d88448939f) (w 0xdf24e9c2430661 0x13ea4b0c67b12c2 0x1edc3cf49d588d6 0x100a4ecc70113af)) (q (w 0x15405649db8826 0x23c43be49dd809e 0x1f263e4879a8efb 0x17ac4efc41d0ba5) (w 0x278e11989e18be2 0x27960f781f30641 0x84a4f3c22b0509 0x80443f4213844a))) (q (q (w 0x8044b049e9907e 0x1e743e186ee93d7 0x199c352879a93db 0x1e6e11983d28d4b) (w 0xde23d9c97d0f65 0x148c43e49ef8e1a 0x1eec34549f190c6 0x7b400186c113e7)) (q (w 0x27de11e824513eb 0x1e724fcc6151069 0x90c13f49fb8f86 0x1e743e1876a93fb) (w 0x280617f889e93ff 0xdea4fcc9f9106d 0xd2c36dc27b0db6 0x1a2c0014a038cf6))))) (q (q (q (q (w 0xf1c1dc468b8d1a 0x281601384488d1b 0x2a503c6150bfd 0x1a342234a0982e6) (w 0x1f0c36e468d8896 0x2012506c6ff1417 0xcc2402c2fd05fe 0x90c42d49319262)) (q (w 0x28460bb84f4941f 0x1c1a509c45d0715 0x185433346a38d46 0x2856100854a8e0f) (w 0x1bca50bc6fd0f7d 0x16c2d34a198d3e 0xfd42254a1b80b2 0x15402b85a6943b))) (q (q (w 0x24341fa8862943f 0xbfc1be4a2192ca 0x28962de85a09447 0x1c4a39ac8f10e69) (w 0x14ac415469f8d3e 0x244c1fa88f190c6 0x1a7e34f8794944f 0x19d2514c29710a5)) (q (w 0x28b63098a2b8686 0x1802517c5bd0ce1 0x14244bd4a31852e 0x218a519c4f112f7) (w 0x238416f496592ca 0x1eec3604a3586f2 0x1e723a2c1ed0e8a 0x184c33a479d9416)))) (q (q (q (w 0x28de0bc84f49417 0x1c0c3c1c7970f05 0x19dc16886709473 0x1dbe50c876e9477) (w 0x164a50cc297065d 0x28e41984a3d8486 0x1dfa51cc2430b26 0x12ac24a477f8f86)) (q (w 0x290622e8448947f 0x1e02521c5a90ced 0x163c3cfc79f0f6e 0x1a8c1964a458bf6) (w 0x29262b985e8948f 0x258a480c90104f5 0x292e4f884270136 0x1512526c4af0ced))) (q (q (w 0x1eec3964a4f8ab6 0x29461fa84fa8e5b 0x19d2529c67b06f9 0x16ac3344a558c62) (w 0x29662ad864e94af 0x13ea52dc3a109a1 0x16ac2ef4a5d8912 0x1ede3db876c94bf)) (q (w 0x22e613c88b90a91 0x111a530c3ad0895 0xe842214a6380a6 0x299e06784ce94cb) (w 0x1612534c41509e9 0x29ae2f485ef045e 0x9e2536c3af09a5 0x29c61708a6f8de2))))))) (q (q (q (q (q (q (w 0x18f2539c4a90715 0x29d63278657059a 0xa2253bc1bd088d 0x133a144c28b03de) (w 0xe8427b841b14e6 0xd3c35285fe8517 0xb82352c67b052e 0x193a53cc5490ede)) (q (w 0x156c32b4a7b8c26 0xc7a53fc2f514fb 0x8cc2c14a818582 0x1522541c64f0ca6) (w 0x1da633d85e10ed2 0x1122542c7830b25 0x24042ef4a87838a 0x9ec4b386689203))) (q (q (w 0x259e33d82430b56 0x1b92544c95f04f5 0x27cc38d46e592ea 0x27d238dc3830006) (w 0x151a4bac28f052a 0x26a62ae82011352 0x19b44f9c2d10c7d 0x26a633d89a89517)) (q (w 0x19da546c52d0c19 0x29bc1714a8f8686 0xe2a537c8410402 0xe2428e4037806e) (w 0x16c225451b8a36 0x2a4604c81c70a3b 0x13da549c489099d 0x182a54ac50d07de)))) (q (q (q (w 0x120c27a8a97895e 0x2a6e1fa84429533 0x194a54ec5810c9d 0xdf254fc64f0466) (w 0x1f62470c2df11c2 0x1a540f64aa180f2 0x29a653484fa8d2b 0x2a8e29480f50361)) (q (w 0x2392552c7c30d65 0x263c3e54aa78c2a 0x2aae33e84e11553 0x2ab61eb83dd0e35) (w 0x2abe1e683c70aad 0xcc2558c5370c15 0x16c2004ab392a2 0x6d255ac4f509e2))) (q (q (w 0xde255bc2df12e6 0xde255cc68306aa 0x1802464c6871192 0x12d2195c5950656) (w 0x16ac2c74abb8992 0x741e5803a957b 0x17c2560c231157f 0x2a943a84ac38ae2)) (q (w 0xe0c49b87408ea3 0x11b438d445588aa 0x1f3c33e474188e6 0x139249bc7970f9f) (w 0x1d52552c3db029e 0x1a0455548d791ae 0x2b1e0a681b0958b 0x2dc05980190075))))) (q (q (q (q (w 0x134e1d684d28033 0x2b262248021116d 0x19f2531c05b14c5 0x1d7c3d147cb8f96) (w 0xe23d1c7550bf6 0x1c2c39942318462 0x2b2e00183e50d32 0xfac566c5c30b3d)) (q (w 0x240e48182de959f 0x1ce621c89370e71 0x1552568c8d90361 0x852569c20b0aea) (w 0x1f443a54ad58446 0x236446147d18cfa 0x2b5e3e187ca91b3 0x2b6633187c18f82))) (q (q (w 0x133a391c7230705 0x25243344adb85da 0x249e493854495bb 0x1e5256fc5e30c9d) (w 0x24de2ec8795926e 0x1d2a570ca590a89 0x1a8c3e9474b8ebe 0x19a2571c67d0666)) (q (w 0x2b961a7832f142e 0x240a37bc7190ded 0x133a38cc0f90606 0x110a573c4cb004e) (w 0x194a574c4470046 0x7c2254aeb8632 0x2bbe37b82e295db 0x2bc657383b70995)))) (q (q (q (w 0x2bce2218ae90771 0x6c257ac3170cad 0x15742a24af7820a 0x2bee172865295f3) (w 0x15e42aa82250cad 0x2bfe172860c95fb 0x2c062bc820b0aa9 0x2c0e31582a30c19)) (q (w 0xed238fc71f0705 0x154c582c5550052 0x2c261d88558960f 0x23b62a988ed0ab1) (w 0xcc437fcad70dfd 0x2c2e2b8864e95af 0x19c2586c0210891 0x272c1b34b0f8c4e))) (q (q (w 0xcce0ad83329623 0x2bca589c02f015d 0x442a54b1587d6 0x2c661148582962f) (w 0x139258dc52d0a89 0x1c841c14b1d82b6 0x1844163863e8e43 0x8742b74b1f8c16)) (q (w 0x1d5210ec5450a96 0x5ec27d47558ebe 0x2c8600283fe8ebf 0x68a591c10505bd) (w 0x39425a4b2580e2 0x1bfe37f832e964f 0xffa594c5090ce1 0x2cae2d0859f00ba)))))) (q (q (q (q (q (w 0x138a3b6c99f0ed9 0x5444cfc67d1552 0x2cb61ca84329553 0x17a2597c3ad0995) (w 0xbf41be4b318ae2 0x292e52589129667 0x234a545c4af1515 0x43c4dd48d38d0a)) (q (w 0x26de03789b6966b 0x230a4e4c3a31391 0x1a1449148c38a4a 0x22fe34188be9247) (w 0xa34bc6970005 0x1a3c00146998d32 0x1a4634880028d1f 0x7b2001c6930005))) (q (q (w 0x1b0c0f646938d82 0x1b0e36281ec8d83 0x7b2362c6c703d9 0x1b4c11041ed8d92) (w 0xe0e38e83828443 0x1aba33ec7d30cf9 0x1e5c11046af8f86 0x1b1e3dd87608443)) (q (w 0x1b32364c7bb0e49 0x1eec36a46cd8f76 0x1a3e3de868e8da7 0xe0a360c7bd0d81) (w 0x1ebc3d343838f7a 0x1a463d786908dab 0x1c7a361c7af0d85 0x1e3c3b1471d8f5e)))) (q (q (q (w 0xe3c780028e3f 0x1ca2362c78f0d89 0x1d7439847258eba 0x1cc63ae875a8e53) (w 0x1c8234bc75d0d2d 0x1c2c34c47218eba 0x1c2e341891e8d33 0x270a3adc52915ed)) (q (w 0x1354390475d80b2 0x6bc21c476189ae 0x1d244a284e7098e 0x1f2c3e687cf131e) (w 0x1e3e1ed8b2c8ec7 0x176a3cbc2e71259 0x8523d3c7cf1382 0x105422347af8036))) (q (q (w 0x1ef61a483788f77 0x1f0e24980d90c19 0x29aa3e9c4210bdd 0x2374386491f8b92) (w 0x1e563ca85de9387 0xcba57bc6970dd5 0xfc427b4b2d8696 0x2ce60a6832e966f)) (q (w 0x2a5a59dc3e915e5 0x12ac3084a978952 0x265c0d94b3d8c1a 0x15c2014b3f8872) (w 0x174a5a0c4490886 0x2d0e2f485f104da 0x2d1633a82710ba1 0x2c2a5a3c3530d35))))) (q (q (q (q (w 0xe3c38d4b498c52 0x1a7c1bd4b4b872e 0x11fc5974b4d8696 0x2d464e1837c969f) (w 0x18425a9cadd06f5 0x1a643b34b558a5a 0x2d6602a825696af 0xa345adc46b0c1d)) (q (w 0x2d7e07681c696bb 0x2d56146846b16a9 0xcc2546c28d1519 0x16a45a94a17942e) (w 0x163a5a9c5710bd2 0x16ac3ca4b618efe 0x15d413482848f2b 0x17242f485ef0cee))) (q (q (w 0x1cde4eb873696c7 0x1d543b84b658bf6 0xf6c1ca854509c2 0x270e4e183788ee3) (w 0x15c00283b90891 0x2da6579840316cf 0x17525b5c4ab0ce9 0x2dbe2d38b6d84ce)) (q (w 0xe3c5564b718b3e 0x17ea5bac39716e7 0x2caa5bbc52d0c26 0x1c843c64b798b7a) (w 0x16cc4714b7b8b6e 0x2d143384b7d8b6a 0x19c25bfc631168b 0xf542784b818c62)))) (q (q (q (w 0xfd45b84b8388d6 0x2c1e2b88b06970b 0x194a5c3c46b099d 0x2e2e17a8b898c26) (w 0x17825c6c34b0f8d 0x138a34fc37d0d3e 0x19da5c7c14f0a06 0xb4431d4b9185a2)) (q (w 0x1d4e4eb87529727 0x3a23d1c7a309c1 0x2e560d281a10192 0x19da555c3db1555) (w 0x167a5c9c6711726 0x11342f44b97882a 0x2e6e10f856a9733 0xe2a5cec113099d))) (q (q (w 0x19dc5cfc5130a2a 0x18b423f8b269743 0x132c06984969747 0x2e9e1d38ba589a2) (w 0x2ea61d385730aa5 0x154a5d5c52d0bf9 0xe145954bad874e 0xf241e385e8975f)) (q (w 0x17bc1e685ea9763 0x2ed608984d09767 0x167a5dbc537163d 0xafc3114bb98a6e) (w 0x11fc3054bbb8c96 0x2efe1058556977b 0x19125dec62d1779 0x4642684bbb9776)))))))) (q (q (q (q (q (q (q (w 0x2f0e317860c9783 0x2f162de85c91569 0x2f1e20684090865 0x19225e4c4170801) (w 0xa725cdc6451736 0x31423c42d985b2 0x167a23cc5fd0bf6 0xf9a5e5c5bf07de)) (q (w 0x2f3621b84330086 0x17825e7c419015d 0x10242c74bd18aba 0x1a6c3bd4bd38822) (w 0x2f5e1d384ca97ab 0x8da5ecc16f14b9 0xf242aa42378066 0xce433b4bdb8ab2))) (q (q (w 0x2f76335860a8673 0x14dc5dc84151655 0x2f861d984d097bf 0xb7a5f1cbb10995) (w 0x16f45f14be5851a 0x2f9e301867297c7 0x2caa5f4c0dd01b5 0x35c24a4be797ce)) (q (w 0xc2c3854beb89ee 0x2fbe0818aac97db 0xdda5f8c3950981 0x187c30e8b7d0616) (w 0x17625f9c6690cce 0x2e9a5fac44f0b66 0x15cc5a14ba7870e 0x3b45c34bf7870a)))) (q (q (q (w 0x2fee23585fe97f3 0x13da5fec3d509ed 0x125400480d70802 0x31c0754bff956a) (w 0xde2600c145028e 0xe2a516c8e5145a 0x2db2601c50f0a16 0x2db62cf85a70842)) (q (w 0x2f82602c6130ca1 0x47c2684c07823e 0x302e11586569813 0x19c2606c0290421) (w 0x30342a94c0f8b92 0xe9c2684c0d8aaa 0x304e17a86529823 0x2bf432b82e91819))) (q (q (w 0x118c2f44c158aaa 0x3f42634c178b7e 0x16fc2cf4c1988ea 0x30762bd838a9837) (w 0x169c2e3805904a5 0x15dc2a94c1f8b3e 0x2eb62bb8bac9843 0x29d2611c12317c1)) (q (w 0x15c45858c25895e 0xe1c2bd8a74984f 0x2fae5f584f09853 0x30ae2e289cb0ced) (w 0xde2616c5c30715 0x5ac27a4c2f8696 0x30ce1a5837a9863 0xbca61ac5711829))))) (q (q (q (q (w 0xc4c3284c37851a 0xfbc5664c398c66 0x30ee1ad8674959b 0x170c19c4c3d8c66) (w 0x275c2fd4339952a 0x156c2a44a958f9a 0x194a620c64f187f 0xb4431e4c438626)) (q (w 0x311e1b28676988b 0x302c2f54c498b8a 0x512625c5bd0afa 0x98c1424c4d8066) (w 0x2d365a685e0989f 0x2a0c2c181f10c79 0x1f442388bf098a3 0x2fc63158c428fa3))) (q (q (w 0x17ca621c48f0c21 0x9c433a45f38502 0x31562d4867298a7 0x354172833d055d) (w 0x105c2784c578582 0x106c1c54c598842 0x18ac153860e98b7 0x317e03580ac98bb)) (q (w 0x2c3c33983610a31 0x172c3394c618c4e 0xe2c2e48b0e98c7 0x319e241897b18cb) (w 0x2eb23e1c7c30c15 0x14dc60a4bad8a6e 0x2db41c48bea982b 0xeb42a94c69970a)))) (q (q (q (w 0x31b61f48bea98d7 0x94a637c3eb0715 0x18d43294c7184ce 0xebc47784d098e7) (w 0xe1c3188a8291df 0x31de048844a98eb 0xf9263cc2c906cd 0x23aa396c9810e5a)) (q (w 0xe2a63dc4af0956 0xe246364b7f96fe 0x25ec5c0838a98db 0x31a61fa8c689703) (w 0x2e9263ecc0309ed 0x111a63fc3870742 0xfe42d38c8180aa 0x306e1f58c1a9907))) (q (q (w 0x1462070c0e101b5 0x7f42a34c85870e 0x4140da41fd8aca 0x32261ea8446990f) (w 0x188639087ab0c41 0x111a645c54d0c9d 0x2e1c2714c8d80ea 0x323e1fc8446970f)) (q (w 0x3246246811d099d 0x11fc649c6290c15 0x325e3148a82992b 0x3266247817909f5) (w 0x17a2463c3eb118d 0xfac2214c9b882e 0x284e22c8a12993b 0xe2c22e857b1685)))))) (q (q (q (q (q (w 0x328622e8a64993f 0x3052651c48d099d 0xe1458a4c158ae2 0x3296241860a962b) (w 0x19ca653c22b0be1 0xaba654c5ef04d2 0x326c5a14cab8586 0x32b61ea844a9937)) (q (w 0x192a539c41514e5 0x1ba414e48df91be 0x1ba61468600853b 0xfa42a2855b1685) (w 0x32be2248447071a 0x13d2658c3b10895 0x83c5844cb3890a 0x30c62478c309613))) (q (q (w 0x32d610783b10aad 0xeb426880d3165d 0xe242e48b92996f 0x32ee18e86569973) (w 0xe8c6104cbd8af2 0x32fe1a483309843 0x1942660c41d0715 0x110a661c579062e)) (q (w 0xe242e84cc5882e 0x33261d28448998f 0x130a665c0e5027d 0x58c0e34ccd88e2) (w 0x334623884c0999f 0x334e1d088ef116d 0x132a382c7050661 0x19ac3274cd58742)))) (q (q (q (w 0x33662bd85e919af 0x196266dc6330ca5 0x3cc55b4cdd8c66 0x33863b7854499bf) (w 0x338e30f861d16f9 0x138a672c41900e1 0x25fc3234ce782a2 0x33ae069800a99d3)) (q (w 0xebc2684ced804a 0x1a4c369824899df 0x33ce186884899e3 0x100a67ac5370b4d) (w 0x2df267bc44b08b6 0x30ca5bec5670ad2 0x55c34c4add95ba 0xd441bc4cf982a6))) (q (q (w 0x56434b4cfb860e 0xc141bc4cfd82aa 0x118c4cc4305868a 0x2b0411a86569333) (w 0x1d46564ac1957e 0x33fe1618674995b 0x13c2680c0431595 0x2afa681c4f701ae)) (q (w 0x2afe05780b3045a 0x3260d080c90349 0x2dc11a83d10031 0x9a413686768033) (w 0x2ee429b8b6e9a0b 0xa9c315860c96df 0x342613485ee9a0f 0x342e0a785250365))))) (q (q (q (q (w 0x2574686c3a30715 0x244c2458a669a1f 0x8e450b4d119356 0x3302689c5a50cce) (w 0x345654d859f124a 0x345e100836b1081 0x17b268cc0cf0015 0x2542244d1b8ab6)) (q (w 0x25ec27a4d1d875e 0x155c0fb827c9a3f 0x474091800a9a43 0x26aa692c9ab1a47) (w 0x30943274d278996 0x299e53384f4984b 0x110a628cc5114e9 0x27fc2fd4d2988ba))) (q (q (w 0xe2c20e8c829a57 0x26ac1d783a10016 0x34b651388f10b3e 0x10744e68ca10715) (w 0x169c1338d2d1536 0x122423e853b0b3e 0x244c47889ab0916 0xe845194d2f944e)) (q (w 0x1540054d318996 0x34b468a844b003e 0x122423e853b0b4e 0x26ac5138d310916) (w 0xac268ac91311e2 0x1b0c3974d31858e 0x16bc1f182bb0e5f 0x17ec30081fb0b5a)))) (q (q (q (w 0x1f2413c85910b2a 0x1e643c88979139e 0x34d62d485de9a67 0xbd42fd89ed05c1) (w 0x27b632786570c26 0x1df62ca877d0bc1 0x34d269bccd512f5 0x34d646885a50f22)) (q (w 0x34e62658ced09a1 0x26aa69acd3504f9 0x344a69dc8f1165e 0x183c1a785390c26) (w 0x5e406a88530c22 0x300c53188150016 0x52444984fd0836 0x29a462c8a3309e2))) (q (q (w 0xebc69d867b07d2 0x26ac4788d270742 0x16a45724d139226 0x1640bd85a510a6) (w 0x2054067828d0016 0x142c267860f0292 0x31ec52e889309fa 0x19ec5138d1511d6)) (q (w 0xe2c48983af1a76 0x23c469383a11a26 0x26840054ae59356 0x2cf454b84cf01a2) (w 0x344c1c58ae50a72 0xe841d78d3b1226 0x2b964d588f11a4e 0x1dbe170876f0a95))))))) (q (q (q (q (q (q (w 0x22244d8820105fa 0x133c0768d251082 0x1fec69d8ae5071a 0x349c1d7800b166a) (w 0x2052689c9ab11e2 0x13f42858667069e 0x224c33d89a11a7b 0xe8468983f71466)) (q (w 0x25f448989ab11e2 0x26c42ad85450ed6 0x2224693838d15ca 0x2e2632b8b891a76) (w 0x534279850b1029 0x197c1984d3f8292 0x1dfc3b986a30b22 0x156c2a282430ed6))) (q (q (w 0x30944d04d419112 0xe841fb8a3315ca 0x244c4d588f11a4e 0x4dc0734d439a26) (w 0x13cc25a816f0596 0x15143b5897d1a7a 0x350c2ad864d1a82 0xe3433d8b891a7e)) (q (w 0x222457289b11116 0x28cc44980091a76 0x349c1d08d1307ee 0x133c415891311e2) (w 0x15943a240e79356 0x151423c823f0526 0x22cc3e48331065e 0x1f143df834f0d46)))) (q (q (q (w 0x19ec2858d3d102a 0x126c48984dd130a 0x39c44889a10c2a 0x224c3af88531a7e) (w 0x26c468983f71466 0x34ec44489131116 0x23c469383a1071a 0x20ac572888f1356)) (q (w 0x133c02c8d1881cf 0x39c51385a709f6 0x26ac69383af1226 0x34ec572853b11e2) (w 0x298c688800a81cf 0x13ec1d784f10836 0xe84073838b07d2 0x26ac48988f11a4e))) (q (q (w 0x11e6048800a81cf 0x13da25ac6e504f9 0x7c2b2c00b00a6 0x122c372c4d10896) (w 0x23c44d5891301ce 0x156c53a88bc8e8b 0x19ec32d85ab124e 0x244c073848908fa)) (q (w 0x274a3b5c8891356 0xd0c2fd87a50d46 0x11ac33886770c26 0x244c0738489111e) (w 0x214c3b588931356 0x26c427b814902f6 0x14ec0058d2d1116 0xe341d683af1112))))) (q (q (q (q (w 0x116420e888d0e8a 0x122424588f1089a 0x26ac073847d0716 0x159422347459226) (w 0x122c478874511de 0x15964d5891301ce 0x23c42b283a10dc9 0x244c4d580e70916)) (q (w 0x1e417e89ea8acb 0x22242688d251082 0x1f840e78d39155e 0x2c48587fb08be) (w 0xe2c1d0848b07ee 0x15941f480e708fa 0x20ac4d5891311e2 0x15941fb800b11de))) (q (q (w 0x244c073848b11e2 0x25e413e45659356 0x1d4100854b0ee6 0x22242218447071a) (w 0x159427488f112b6 0x1b964d5891301ce 0x24423a2cd151a5d 0xc5c692866b0cda)) (q (w 0x30e432b84d10c9e 0x25ec1d0855b117a 0x26ac47885651226 0x25423c476b911a) (w 0x244c073848b11e2 0x29944bd47c59356 0x39c2b284e911e2 0x280a488c9ab1226)))) (q (q (q (w 0xdac429824303a6 0x222c03a87c50fc2 0x1d144d886e51082 0x23c44ad88890912) (w 0x244c073856509d2 0x20ac48888931356 0x159427488f1088e 0x34d2372c91301ce)) (q (w 0x154c557853d03ee 0x214a3e2c3cd089a 0x25e4121827d1a2e 0x137421387991a66) (w 0x2c01e888f08d6 0x1d144d8888b0916 0x7c46287c51112 0x117c3f08079124a))) (q (q (w 0x23c41d0845d111a 0x1b9423e841b0716 0x39c244856509d2 0x19ec41589ab1226) (w 0x210410089ec9223 0x297c45e88930ed6 0x222c4d889110bc2 0x23143e288890e8a)) (q (w 0x223c235867b003e 0xe8422684e90912 0x223449280ed079a 0x117c3f0807908ba) (w 0x11f42b2841b0716 0x1b9448989ab01ce 0x13a4225882b11e2 0x159420d838b0742)))))) (q (q (q (q (q (w 0x244c4d580e708fa 0x11a2073c8f10dca 0x24c41bd45658826 0x300c4bd881e8dcb) (w 0xbf451a474593e2 0xbf4470476b8cf6 0x23864b5837c8f8b 0x2a478c11f0015)) (q (w 0x12a462d491181a2 0xaba489c4fb09ee 0x18443058927858e 0x26164ed844892d7) (w 0x18424d5c5b10cc9 0xb1c30849b18912 0x27d24edc4890c16 0xabc30849ed84b6))) (q (q (w 0x1f124edc48913b6 0x5d450447c58cf6 0x28264f880e71407 0x842470c2fd11c1) (w 0x289e2a985590452 0x14d251ac3ad09a1 0x2f414b8a6596ae 0x152c1218241001e)) (q (w 0x9e413e82e105ba 0x1c3446886ed1166 0x2b96100867b06fa 0xcc25abc24304f1) (w 0xdea506c279141a 0x5025c4c34903ae 0xbf43fd8c5b81ba 0x2fa2688c84105ea)))) (q (q (q (w 0x76444787fb091a 0xb744b0828d052e 0x1c345c488151a22 0x9f436f88d1128e) (w 0x214c1b788410cf6 0x1d4486811b06da 0x27c404b87e10386 0x32dc44441c381ce)) (q (w 0x21044f881c30402 0x70e48680e706de 0x70c0e380d7099d 0x70e073890d0236) (w 0x34744b0ca630015 0xebc0054d1188c2 0x502689c44914c6 0x1fec68acb9d095a))) (q (q (w 0x75c57282f505fa 0x2a440b2838d102a 0x11641c58cef0016 0xdbc4208d110fc2) (w 0x344c492836d10a6 0x70c52580e7038e 0x1f82688c90d13e2 0x2b941c581d708b6)) (q (w 0x195c54182f50956 0xe343b488bd0ab6 0x14fc4468201089a 0x2a440b28815099e) (w 0x344c492836d10a6 0x27c40e18a4b038e 0x39c1b78841121a 0xeb444447699a22))))) (q (q (q (q (w 0x33bc0058a910ed2 0x70c48689f101ce 0x1f840ec8a528ed3 0xe2c1f6844708b6) (w 0x1c2c63a889294a7 0x2b92548c88d117a 0x2afa688c2fd03b2 0x1f84230844700a2)) (q (w 0x15245298a911a22 0x1bcc37688e70e1a 0xe84444820105c2 0x214c4f8838d075a) (w 0x2c0768a4b06da 0x1fec17e81c3023e 0x210448687690226 0x1f82529c0e706de))) (q (q (w 0x22340ec8a9188c2 0x1e4c38b85e106fa 0x156c2ca87870efe 0x222451385570a5a) (w 0x90c53881f70402 0x11341ea83f91116 0xbf452984490896 0x47c089800b0ff6)) (q (w 0x70c525876901da 0xdbc1b6884110a6 0x39c33d89f1121a 0x22341ea877c8387) (w 0x19ec04b84610896 0x16523b4c44d01ce 0x23444e7827b195a 0x1f840ec837d0e1a)))) (q (q (q (w 0x155c296855b0ed2 0x244a3bec67b0ab2 0xeb421d8129019e 0x6fc22547938762) (w 0x1df444583f51226 0x2abc0e180e70f26 0x26c65841bf825a 0x244c0ba81730016)) (q (w 0x71a3c9c0e707ea 0x1df41d8843f1406 0x1e4c44580e7037e 0x244a0dfc1c3155e) (w 0x39c1d8843b1406 0x42c005477d8386 0xfdc21e81c70222 0x292e0e180e71226))) (q (q (w 0x20541a489311711 0x5240bb816710a6 0x6fa498c0e70cf6 0x24c452587fb05fa) (w 0x14b42ad87690fc2 0x222c3be85590aae 0x8044448aaf0f26 0x6fe0fb81c305aa)) (q (w 0x214a3b4c36f01cd 0x222c121877d86da 0x39c0df8aaf0f26 0x80444481f70386) (w 0xe2a0dfc7691082 0x13ec1d18421090a 0xfd454d85a509ee 0x24c611c82431116))))))))) (q (q (q (q (q (q (q (q (w 0x67c4498bdb12f5 0x18041a1834b0a5a 0x3344478297065a 0x294e0e1846b091e) (w 0x222c2ac852d0b29 0x13ec1ea83f50882 0x1c345c4881514a6 0x23444a7877f13f6)) (q (w 0x214c498827b0dba 0x26c3f0896306da 0x39c33d8075012e 0x22240fb84270386) (w 0x6fc3b488410402 0x223c14b876a9263 0x205440f860f03aa 0x13d468f8c03095e))) (q (q (w 0x42c06880d30ff6 0xfdc429800b0716 0x3b41d883a307d2 0x71c224844706da) (w 0x22240e180e71262 0x6fc3b488410402 0x24c604d89d08ed7 0x22240df876b1406)) (q (w 0x21040e180e70402 0x90c50641bf8ed2 0x6fc57483f51116 0x59c40a83490292) (w 0x70c501817710a6 0x2b94444476b81ce 0x112c29b82fb071a 0x223c1fa85a703da)))) (q (q (q (w 0xa3c14b888b0d2e 0x90c11d8241052a 0x1bf413c832f0472 0x19ec1bd870d11a2) (w 0x2a0c4d4889094a7 0x1e4c63d852d1112 0x90c44583f50b4e 0x2834446844d0472)) (q (w 0x118422d845f0716 0x1dac52981d70fc2 0x2054006809b0692 0x5dc0b38a0310a6) (w 0x21040e180e70292 0x195a3b5c1bf0ed2 0x1fec5258793879a 0x210417a897f05fa))) (q (q (w 0x2d7a4d4c76b0ed2 0x1bb413e82e100ea 0x4440744a0d91a2 0x12b416981c70016) (w 0x19d41fb843d019a 0x144427a84f7033e 0xd0c1a48893102a 0x283438683770e16)) (q (w 0x70c073867b1352 0x1dac0df87691082 0xd414180b49353 0x7d403885d10136) (w 0x9cc005838b01d2 0xfdc06684ad05a6 0x68433a867707ea 0x144427a84f7033e))))) (q (q (q (q (w 0xd24449881512ba 0x19ec1bb870b0686 0x26a43b581c301ce 0x292e1fb800a80e3) (w 0x71c22381110216 0x2052538c1c301ce 0x1f844b18b8918b6 0x29c404b809b038a)) (q (w 0x1c417a82fd0ff6 0x210421380e70cf6 0x1c64d4876b0ed2 0xbf403a8a710ff5) (w 0x1c344688a0d04fa 0x1da442080e700e2 0x214c4d4876b037e 0x2a038c0e706da))) (q (q (w 0x2594049808f130e 0x28c20dfc0e7038a 0x169c447846b0a5a 0x1da64b28a5d09f6) (w 0x1da402b8be1013d 0x9ec11c82431116 0x1c3444488d10f92 0xbf40ec837d13d6)) (q (w 0xdbc42089650cf6 0x71403a836d10a6 0x1dae0df87e101ce 0x242a4b1ca0b1125) (w 0x1fec4b289a98046 0x27ae0e180710ed6 0x1c2c1e48a7512fd 0x300c2888893176a)))) (q (q (q (w 0x259433d8b89102a 0x39c1b6885306de 0x2836121888a9417 0x1f2413d8a318ed2) (w 0x12a4505870d11a2 0x15452e84f709f6 0x1fec4f5809f00ae 0x1d40df87e10ed6)) (q (w 0xdbc42089650386 0x39c1b6885300e2 0x1da411c8a6e837f 0x2224297888b07f6) (w 0x27ec300852d144e 0x223c14b82df0dde 0x214c23584890992 0x46c00580ed06da))) (q (q (w 0x44c3fd82fd023e 0x39c1b7884112ca 0x1dae1d38a268ed3 0xcb429787451112) (w 0x1bbc3c1894f0b2a 0x14f414b82df0de6 0xdbc4208965111e 0xdb4429888b0486)) (q (w 0xd1c1bb46ef81ce 0xa54147869703da 0xb8416f81f903fe 0x16543c387170dee) (w 0x90c37789db0a5a 0x13d41ea83fb1116 0xbf401e876909f6 0x44c08d87fb0016)))))) (q (q (q (q (q (w 0x6fc0e380ed023e 0x21044b281c30cf6 0xdb4429807106de 0x133c4b241bf81ce) (w 0x22241d985588ddf 0x25fa3b4c1f70402 0xb7417a89eb8ca6 0x17fc29686130ed2)) (q (w 0x1c044a389d70c02 0x12244478297065e 0x20541a486ef08d6 0x5240b38a090382) (w 0xdb44208853037e 0x25940e180e706de 0x10842ea407180e2 0x169c638859e837f))) (q (q (w 0x1bbe1d685588387 0x244a380c3cf027d 0x28262258447078e 0x2aba505c3a70715) (w 0xeb45134a6f83ee 0x80c0fd89f494e3 0x1c40dc80e68407 0x19cc210851895cb)) (q (w 0x14bc2fd4b5f8cea 0xacc163865098e3 0x344614b85fe9963 0x344e1ea85a90b49) (w 0x39c68bc1bb00e1 0x111c145844a9a33 0x122c677800b07ee 0x1b4c349428b899e)))) (q (q (q (w 0x349e1b788409a4b 0x27ec2ff4d2d81ce 0x72433d88e09a5f 0x34d64bc82789a67) (w 0x80403880ed1a65 0x39c08987fb1a5a 0x34ee677800a9a67 0x88269ec29705b9)) (q (w 0x1a4c0468561005a 0x1a2c11d828f0d4e 0xb7402088530d1e 0x2344376827904fa) (w 0x3c407b870d0e26 0x19ec17e88e106fa 0x109c03881c9034e 0xb6073820106da))) (q (q (w 0x1aa417d810905c1 0xa3c347869703da 0x8ec1208077052a 0x1bf413c827d065e) (w 0x54438688d10dda 0x214c40a83491712 0x21f407381a70cf6 0x1fec0ee81e10fc2)) (q (w 0x1c4100828b005a 0x34cc1b68d2d096e 0x1342016c0e715ca 0xb444483ad1a32) (w 0xd2c33a8892805b 0x39c1b688530686 0x72433d837a81e3 0xa5c44740f780e2))))) (q (q (q (q (w 0x156c32786b905ba 0x1c3437688b30a92 0x12ac25480f101ee 0x39c1b6885308fe) (w 0x156c45c40f18402 0x105c44585e90486 0xe2c494844707d6 0x13441c683a101e2)) (q (w 0x28d44448201099e 0x21041b68cef10a6 0xb444680e706de 0xb607380710376) (w 0x244a078ca5b0715 0xf242684221924a 0xbd432b86b88517 0x23445ab888a8d53))) (q (q (w 0x14ec38682011796 0x22445a98c331112 0x224c40a86a50c2a 0x25ec3a28c030716) (w 0x27c403881c90cf6 0x13f4447836f1082 0x1c4e073836d10a6 0x1f2413c82391461)) (q (w 0x1c40dc89f111a2 0x22ce073836f1082 0x39c1b786a91081 0x14b42aa88888d53) (w 0x22e630081f70402 0xdf438687c91166 0xa5c389828b0d52 0x11f4110888d10a6)))) (q (q (q (w 0x13dc27d888f08d6 0x27c40e4867b14ba 0x210403881b906da 0x886073802d06de) (w 0x1bb43e488b905b9 0x19ec354837d0e1a 0x214c14b80710392 0x39c1b7884106da)) (q (w 0x30cc1a189628d53 0x27ec386832d0bfe 0x9e436e88d1129e 0x14f444587690486) (w 0xe2c1f883ef0016 0x72433d86a90516 0xa5c274847d08d6 0x1224447836d10a6))) (q (q (w 0x21044f88071099e 0x88436ec0e706de 0x8042984221805a 0x22cc4b386c70c02) (w 0x10bc22889810f92 0x2d34352861b0e1a 0x224c1bd8815080a 0x25ec3a28c030716)) (q (w 0x13dc2ad828b09fa 0x218c36e86a9052e 0x11f4447822110a6 0x2104267846b0912) (w 0x19ec1b7836d0372 0x27c403881c901ce 0xb44f88987005a 0x3112016c0e71a2e))))))) (q (q (q (q (q (q (w 0x8c2ac42218cda 0x6f401644058042 0x13da016c07101ce 0x186e0b3842f8a22) (w 0x4a600280090251 0x24344b28a211411 0x16bc4fa46a5805a 0xa3e01f80c1051e)) (q (w 0x39c33d8b331a4d 0x164a354c0710392 0x1aa438689cf1486 0xf541fa888b0486) (w 0x774288861b0ff6 0xd241a588151126 0x24344b2807101ce 0x3222354c343005a))) (q (q (w 0x3452946dd889a 0x222c35281491406 0x9e413e824300ea 0xb4486896501ce) (w 0x7241bd870d11a2 0x1c4e33d86a900e2 0xcb4198828f0b25 0x234437e89cf04f6)) (q (w 0x1c340ff81f90486 0xdec38983d51116 0x6f40dc8a090d4a 0x724073867b1082) (w 0xb4486896500e2 0xa3e073836f0d52 0x1252354c7b30cc9 0xa3c3be47138952)))) (q (q (q (w 0x2222147c88d01ce 0x1c341bd47458402 0x7243b4c32d0dfa 0x334592477d852e) (w 0x13d433b8a3f0b96 0x20440ef85110cea 0xd0c1a5834910f6 0x2c923bec8790efa)) (q (w 0x12ac31785cb01d2 0x19d427a86771862 0x1ece0ee81df0a22 0x1f261a183491022) (w 0x2c459c3a51481 0x184454c848f0716 0xcb42ca828d0a5a 0x3dc38686fd139e))) (q (q (w 0x1a9443a82430efa 0x28241ea83e907ee 0x214c1b7883d037a 0xa3c4b281b906da) (w 0x39c038802d121a 0x1f2443d40f78cf6 0x90c3be80f70696 0x1a941f483f710ea)) (q (w 0xa3c33d883d1412 0x214c0de836f12ca 0x39c03881b906da 0x205207bc02d121a) (w 0xd2c1a488930f66 0xfa41b688530686 0x6f41478a0907ee 0x243407380710372))))) (q (q (q (q (w 0x347a3bec02d12ca 0x13d23d9c38b0906 0x2ec4247853917ba 0x22cc224800b1a1e) (w 0x1a943d9838708ba 0xa3c50483f707d2 0x39c03881b9037a 0x1f260168965121a)) (q (w 0x11745a183c90891 0x1c5c4bf837890eb 0x165425787871616 0x120c296853909ea) (w 0x1f2443a838b1532 0xdbc0e4867b0efa 0xa3c50483e907aa 0x1a94445824312ca))) (q (q (w 0x243403881b9037a 0xb4073836d10a6 0x72433d8768805b 0x6f4352888b0486) (w 0x223c14b80710372 0x21041b68853005a 0x347a0dec0e706de 0xa3e1c3850916d6)) (q (w 0x7743fd80f90f89 0xa5c0de8349102a 0x3dc420802d111e 0x39c1b7836d10a6) (w 0x1552016c0710392 0x14bc44040718ae2 0x3de1e483b881cf 0x17a20dec52f0bf9)))) (q (q (q (w 0xd7c339467b8af6 0x24b416081f50b8a 0x182c06c8653153e 0x169a352c6270c1a) (w 0x1f5a3b4c5a1082e 0x1f723bec07d0116 0x1df63be882500f2 0x9fa3e2c395086d)) (q (w 0x22c46d46e18dc2 0x1f5e3a288408f93 0x1a041aa81051281 0x2104449881510e2) (w 0x130a45cc88d1056 0x17042d048e1820a 0x21cc3ad8830921b 0x25cc16e4873908e))) (q (q (w 0x20da439c84710e6 0x1a842ec875b0d02 0xb7437986f51382 0x202c2818ac48bb3) (w 0x2ae2494c83f1096 0x1bb443d88110e1a 0x252c49482dd0bb2 0x156422681f710e6)) (q (w 0x2c20283b10892 0xf542ad828d07f2 0xed451345d98a7e 0x1772376c3ff000a) (w 0x24a416e86f31382 0x20c40a7881a9023 0xa342ec88111106 0x11344a583d50ab6)))))) (q (q (q (q (q (w 0x15640fb84050892 0x7241fc800b0762 0x1564676801b027e 0x1bb41fc800b0762) (w 0xdb419e831f0346 0x325454b8483095a 0x11ac3528a830716 0x169c3b4890d05ea)) (q (w 0x168413982710b52 0xb040fa892d049a 0x3643278a9f0ca6 0x24622ecc60d0c16) (w 0x22e2376c1c9016e 0x28401581370346 0x22e2015c1830efa 0x2c405b807503c6))) (q (q (w 0x1bb410981830056 0xdb4005831f1056 0x2e1427784e907f6 0x182c06c892d0f86) (w 0x2292015c60d0582 0x1c54050c6830d12 0x1df4415802d0dda 0x3b409c80b719a6)) (q (w 0xbd41b6828b063e 0xf3401583cd07a2 0xe1c2bb83c907a2 0x9c4139826d0bb2) (w 0x1a943b485a70b42 0x7d4496824d121a 0x193c54f86530582 0xae306860b01b2)))) (q (q (q (w 0x19f20c1c3cd0ca9 0x17661a58213948e 0x13ae27584a9092d 0x2482354c6a90c8d) (w 0xed2408c60d167a 0x14dc2ac487397b6 0x22e629b855490f7 0x124a490c38d0ab1)) (q (w 0x293431d49298952 0x252e62986709283 0x18e24b1c5c50b41 0x16f42f546399282) (w 0x25963b385329283 0x19ca4b3c3db0865 0x14bc42149738c4e 0x174621085d093e3))) (q (q (w 0x20ba510c61316b5 0x174433a4a318b56 0x2b9c09245d18ce6 0x178c2334a41899e) (w 0x7d2521c41d079a 0x25ec28c4a4784ce 0x29362578b9f0836 0xfec529c16f09ed)) (q (w 0x2ae61c4846894b7 0x176a562c22b0bd5 0xf1c4de4ae58aba 0x2c962bf85550aa6) (w 0xa045a1c28303e9 0x2d4e01a813e969b 0xb6615b80bd05b1 0x2d5e2de8b91145d))))) (q (q (q (q (w 0x29363398a4d0ced 0x5f25adc5710bd5 0xd6c3394b6b80b6 0x17943274b918c66) (w 0x31162be8ca697bb 0x19ca629c631153d 0xf6c2724c958b7a 0x334e232838a994f)) (q (w 0x1512687c17109e9 0x34ac2a2476d8eda 0x2e9400383b69a2f 0x16ac49b4d19892e) (w 0xd8c33a49378d02 0x14dc57f802a9a57 0x34b6121859095ff 0xaa699c05d04a5))) (q (q (w 0x61269fc60d0546 0xfd42234d4180b6 0x21de43b88929a87 0x35165cf83650cf1) (w 0x23a629788e90f9d 0x1fea6a3c3cd0b0d 0xaca6a4c89109b2 0x181e163860701b2)) (q (w 0x27fe2a289ff0c01 0x2bc26a4cd4910e1 0xf926a5c4cb0792 0xbb449343e58e5e) (w 0x11fc267860b01a2 0xe1443a4927967a 0x35362be89e090eb 0x208a6a7c3c90cad)))) (q (q (q (w 0x20aa6a8c36b06de 0x170c33b49199232 0x104c20e85a49aa7 0x355e07681449aab) (w 0x20ea6acc0e3028d 0x18dc1c54d5b8116 0x357618d8d588c6f 0x357e2c283d1028d)) (q (w 0x13aa110c4af0441 0x14467244eb81ae 0x2ca63168b2899cb 0x2c72619c6831865) (w 0x1a0452f4b1d8a4a 0x358622e867a94bf 0x295a383c67f0e0d 0x14a44704a578d02))) (q (q (w 0x33362908ccc91c3 0x1e3a552c5231549 0x14945c7478f8a46 0x243e292890e971f) (w 0x33ea60cc5291831 0x14a46434cfb8cfe 0x2b963428ae48a53 0x35323e8c5230fa1)) (q (w 0x19fc5534c8783de 0x2cee1c28b3a954f 0x1d8a3b8c5270ee1 0x19fc3d347638a56) (w 0x2e8e2898ba28f4f 0x33425fac68117e9 0x1a2459945218a42 0x2aae2918aaa9667)))))))) (q (q (q (q (q (q (q (w 0x17625c6c6831719 0x143419c45d98d06 0x2f463428bd08673 0x18fe59e863f0c19) (w 0x3346002800702f9 0x148629086150f71 0x1ee646785371609 0x2822582c52f0a8d)) (q (w 0xe142e94d4d87ea 0x358e20983fe8ba7 0x16126b2c3b709a1 0x2f6c2c345d38ba6) (w 0x15744544d678aaa 0x25ec59b4d699136 0x34cc2cf4b378f66 0x2f542b64d338b42))) (q (q (w 0x1f84229886297ab 0x16843b485d49ad7 0x22542ae889e9adb 0x35c61b386749adf) (w 0x1a32439c8730ab1 0x21c26b9c00507f2 0x35d6447887d199a 0x5fa6bbc3db0b29)) (q (w 0xf4401d417f819e 0x1ce21180729af3 0x35ee2e5863918c5 0x18f26bec4e90995) (w 0x1b143844d7f8956 0x31462578c508e13 0x2b9a6c0c55d0c8d 0x5c427b4d838912)))) (q (q (q (w 0x1d7e1fd875e9b0b 0x19ca6c3c1bf0b49 0x331c31d4d898c72 0x194a31dc5d11b12) (w 0x174c4f04cc78c62 0x27861ea84fa8ba7 0x1f0633f87c10e0d 0x1efc2718a210ccd)) (q (w 0x288646a88dd0eaa 0xb7a6c5c3951049 0xc7c3294d8d852e 0x2194100883a9b1f) (w 0x364e0a688129b23 0x17f26cac1b3121e 0xa5c2978d2d0f3e 0x365e2b88c0c8f3f))) (q (q (w 0x1e762fe879d04f1 0x366643183db10f9 0x1fda6c9c15b1b25 0x29e23fbc10501e6) (w 0x90c4224a798402 0x56c4044d9b9072 0x53c4064d9d82a2 0x208c07a884e9b3f)) (q (w 0x3d441e484f8fe6 0x1ff23fbc7f70fe2 0x1f8241ec20101e6 0x241448741cf839e) (w 0x1bc469e4da184f6 0x2224121820104f2 0x223c42088531116 0x9ec37184348de3))))) (q (q (q (q (w 0x368e1ea85928dc7 0x19f26d0c0791b41 0x80444c4d359a6a 0x11842f84da59092) (w 0x36a61e488aa9b4f 0x352a6d5c3c71155 0x1534068800b07ee 0x2a5c6c188ab0c1e)) (q (w 0x29746d4838b095e 0x122427a8a691526 0x2cfe2958b3e94d3 0x360e1ca808b0871) (w 0x27b26d4c10505c1 0x36b613e82790082 0x2a326d7c911099d 0x191c48e85470c26))) (q (q (w 0x2a363da89470f6e 0x258a6d8c2a71785 0x8e413c4963849a 0x17b623085ec9b67) (w 0x175214ac29505c5 0xafc0f644238846 0x45c0054db58436 0x4926dcc10f1b6f)) (q (w 0x24002831b0626 0x2554319899a9b77 0x36fe04588629b7b 0x145a6e0c08b1369) (w 0x370e0cf819b00da 0x1c526bac74b1ae9 0x11c46884dc580f2 0x211410088949a23)))) (q (q (q (w 0xa1a6e3c27d122a 0x16ac6964dc98456 0x373600482ae9b97 0x2cc057822d050d) (w 0x374617f8b509b9f 0xc6c6e9c31d03e9 0x375e38284e49bab 0x3766139826d0165)) (q (w 0x376e0ad80790365 0x36826eec6830cd1 0x1e342db4da18486 0x2d1e1a88b468b6f) (w 0x9e413e80410491 0x9ec00882069bbf 0xbe434d4de184f2 0x2f6c1c542f98602))) (q (q (w 0x1a4c3668de09bc7 0xd7c1ad81f48d9b 0x379603a84489bc3 0x27426f3c48f146d) (w 0x1d46444de9812a 0x37ae3c185909913 0x21ca6f6c3f51a05 0xfdc6764def880a)) (q (w 0x37ce1fa8ae89be3 0x37d604883f7088d 0x19426fbc1570d15 0xc6c3294df98ae2) (w 0x37f61f585a49bf7 0x2cf42494dff8b7e 0x4043454e018c22 0x38162ba89409c07)))))) (q (q (q (q (q (w 0x3322703cbb312f5 0x189c54f4e0988be 0x128625086249c17 0x2fea706c7670a61) (w 0x184c5174bfb8c26 0x384631386749c1f 0x2862709c2970dfd 0x1a146c04e158dfa)) (q (w 0x38662968d2c9c2f 0x151c2a583bf0add 0x386e2bb86568adf 0xc0618081f905b9) (w 0x387613f81af05c5 0x380a6fbc1531bed 0x7e44ba4e0381f6 0x387e11d824103fe))) (q (q (w 0x84a710c2bb0ccd 0x17241c542138486 0x38963188a129c47 0x12862fe84a10c01) (w 0x1a6c36387ad0a62 0x14dc3524e278d26 0x38ae52c85469c53 0x2922716c5af1a59)) (q (w 0x18642fe4e2f955e 0x38c63b281ed0a62 0x38ce042807f0d2d 0xaba71ac23b04f1) (w 0x18b433a4e3781b2 0x176c1e1856c9c73 0x17ba2b6c25f0bbe 0x18b46f14e3b8b7a)))) (q (q (q (w 0x1fdc4134de38a6e 0x38f629b8872904f 0x169c50f80591411 0x2e360168b8c9c7f) (w 0x1692652c6291949 0x183a720c26304da 0xe2c314848315f6 0x17c42e68c1c95f7)) (q (w 0x118c66945cd8bde 0xcb22e6c5cd19a7 0xa040fa4e438486 0x391e03580b29c8b) (w 0x392616682c90ce5 0x2e02725c52f0c01 0x4340054e4d9796 0x394601a81429c9f))) (q (q (w 0x3b413e81f705e5 0x39561518bc29ca7 0x11945244e578a6e 0x378e2e18de29cb3) (w 0x191c32584a50c45 0x396e1ea84448c47 0x128252acb9f14a9 0x174272ec29b0f5a)) (q (w 0xbd432b4e5f8c66 0x398e72c8ba09cc3 0x165270dc3191c35 0x399629787cb0efe) (w 0x399e34d877b0add 0x164a51ec3db1479 0xc446ac4e699912 0x39b603e827a9cd7))))) (q (q (q (q (w 0xa82737c2ff1015 0x15d46d342a195ee 0x1a44356816095ef 0xa8606082a082c3) (w 0xd5a356c38d0889 0x13c0d143578e12 0x171e2e385a48e13 0x1a4a738c3951429)) (q (w 0x9a45ad4e7385ee 0x9342e34e7584e2 0x39e60428cfc9cef 0x11842be82830be1) (w 0x356e6ad88209cf7 0x1fc64028cf30fe1 0x12dc3fb80f90fdd 0x39f604581b499e7))) (q (q (w 0x1f0a73fc6331bf5 0x170c6fe47c38c4e 0x30b4637859e9bfb 0x3a062048aca985b) (w 0xe7a4bbc20112ed 0xe544744e838e4e 0xbfc3ec4e858402 0xbfc4e14e878fd2)) (q (w 0x1742cd8bc89d13 0x2f261418e048b37 0x195a3c4c68b0f11 0x3a2441a4e0593ce) (w 0x27646884e899042 0x14b473849d99432 0x3a2e14686fe9a23 0x1592746c22f0509)))) (q (q (q (w 0xca413d4e8f9766 0x3a4e2b886569d23 0x21be4378105107d 0x391a74ac1550e35) (w 0xef41cf4e478502 0x3a6603581a09d2f 0x3a6e00280070309 0x67274ec4611c8d)) (q (w 0xd9474c4e9f80da 0x10940648d409d33 0x142c072819c9d43 0x3a96071813c9d47) (w 0x3a9e0718363033d 0x3132507ca0f113d 0xd944b94c4d862a 0x38c0a04ea98b8a))) (q (q (w 0x37463438dd09d57 0x369a57bc28315ed 0x17826d3c2830afe 0x1840574b7d96fa) (w 0x3abe34487c69d5b 0x9d2490c52d1241 0x9d6035824d0b82 0x194a750cea10341)) (q (w 0x37ea758c31b0c56 0x39bc40e4eb38c26 0x20ec17f886a9cdf 0x3ade07281469d6b) (w 0x3ae618e85790ca1 0xd9475dc36303e9 0x3afe07281409d7b 0x1802760c5110ced))))))) (q (q (q (q (q (q (w 0x3ab2761c29708e2 0x89c3d74ec5806a 0xda4137819c8f5f 0x5740af869684df) (w 0x3b2603a84449d8f 0x13e2765c35f03e9 0x11bc38d44f988d6 0xcce12183329d9b)) (q (w 0x139a767c3191d25 0x7d2768c15907c2 0x3b561178ed384c6 0x1f9276bc2011609) (w 0x3b6642b882f1bb6 0x109276dc2111acd 0x2272054c0ab0152 0x20da055c8590486))) (q (q (w 0x240276ec85d121e 0x2052480c2390b52 0x3b6444041cb8396 0x3b7e1ca88969db3) (w 0x2ee2770c31319b5 0x329a133ccf504ce 0x70a771c1b30ea2 0x16f46994ee587ea)) (q (w 0x3ba650f8d729dcf 0x13dc27d860916d9 0x3bb620a805e9dd7 0x221a76ecedd110d) (w 0x1f6a777c85d02b6 0x6c403c87df02b6 0x5bc2794ef1836a 0x217412188a09de7)))) (q (q (q (w 0x31de1fc8c769deb 0x2cbc5d38df112b5 0xeb463588ed1a8e 0x9442d348ed9ace) (w 0x20340a788509be3 0x2df65be85de9def 0x204a77cc0290429 0x2b62409cac71186)) (q (w 0x8bc2aa4efb8b56 0x24ac13d4efd8416 0x2cc1e7803a9257 0x8d46bc403b815a) (w 0x1ce13980729af3 0x33ca211c2730845 0x149c3e24cf385aa 0x259e29189668f8b))) (q (q (w 0x360a768c5251da1 0x14ac6e04d838a4e 0x3bfe344837c9b83 0x35ea13ac28104e9) (w 0x74c6e24d7b83e6 0x1aa633f86a89b8b 0x1f220f5c1eb0ad9 0x149c742452b8a56)) (q (w 0x15b629187388a4f 0x32ba39cc67f16f9 0x1a245f947c99a86 0x9d61ae827496fb) (w 0x376a291c523194d 0x19fc29045258a4a 0x1e5634087948a43 0x2ae22e6c2810b99))))) (q (q (q (q (w 0x2b944414ab9870e 0x19d465c863697e7 0x54440c4ca792f6 0x362e6c5882c995f) (w 0x21fa6edc2711ad9 0xa72742c81702a2 0x174c4df429d8006 0x1f840e5882a8ba7)) (q (w 0x26fe395839c8397 0x1d3c1978b5d19cd 0x8a44764b5d8dfa 0x8a663586ef146a) (w 0x2ce2476c48909e1 0x2f5c1c54b39869e 0x1f6c03c8d0a97af 0x81a635c851101a))) (q (q (w 0x1b0437386cf0002 0x1adc4af89148003 0x21fc5f988848d9f 0x245e48b882e97e7) (w 0x148a62acc5515c9 0x31ac4114f0182a2 0x3c0e257860e98d7 0x31f2782c0911ae5)) (q (w 0x25741c54f0782de 0x2446474f098742 0x3740f1813c991f 0x3a6475d819e9e17) (w 0x3740198035173e 0x3c3623f860e9d77 0x13d2787c1e30335 0xd40574f118a22)))) (q (q (q (w 0x310e1558c429e27 0x3b446a8755170d 0xd1414f4b8795a2 0x125c1c38d649e2b) (w 0x320602e8c809acb 0x133a725c4711c95 0x247c1c54d659aca 0x28941328d7a9e2f)) (q (w 0x105c5354f199dce 0x3c6e5a08443070a 0x28b646e870d1459 0x3c7651282651dcd) (w 0x33fa703c66f1c0d 0xf2c0a14cff858e 0x15fc01b83d29e3f 0x3c865098442806f))) (q (q (w 0x3c8e02d80530d19 0x184278fcf1f0771 0xffa792c0d501ae 0x1184647443d887a) (w 0x35de2978d769e4f 0x3b32794ca970a2d 0x11846fa4ecd88ea 0x3cae14982029beb)) (q (w 0x2a6a6b8c94b1ae1 0x14ea796c3f51226 0xfd450e81c30762 0x48c6774f2f800a) (w 0x169472082529e63 0x3c3279ac5ef1e67 0x15c2244f0d8c5a 0x3ce623f84ce9e6f)))))) (q (q (q (q (q (w 0x3cee155848d0c21 0x4fa79ec3f109e1 0x5cc6594f3f895a 0xe2420b8bea82e7) (w 0x3d061e483b69967 0x112402b8cb70015 0x3cf679e8ab4996f 0x3d0e55a83fb09e1)) (q (w 0x209a3b7c2010edd 0x6c108482799e6 0x15cc2ab83d3137a 0x2c7c5398b6c937b) (w 0x31445414b1f952e 0x33ce100891c98a3 0x71a7a2c2911239 0x33cc44b4f478132))) (q (q (w 0x46c6514f49908e 0x3d360dd84ce9e97 0x3022455ca0b1155 0x2a0430643af875e) (w 0x321a540c653153e 0x365c2b885550446 0x321e23f8af08447 0x25aa7a7c5830cad)) (q (w 0x2e727a8caf10a6e 0xb2c0754f538952 0x167a7aac13f028a 0x7544064f57883a) (w 0xb446e47f38fe6 0x21b429188869eb3 0xb47444f5b9142 0x8c00f84d09d13)))) (q (q (q (w 0x19fc34088a28047 0xb40ad84e28cff 0x22427afc8d71ebb 0xb44208f619ba2) (w 0x2e1e0ad8b869ec7 0x73e3fd81cf1055 0x235a7b2c0bd0dcd 0x1fb246bc523005a)) (q (w 0x3a2c51047ed83a2 0x23c0054a21805a 0xe141c385169d17 0x16545aa84e09ecf) (w 0x1bf41ed82431c86 0x2d5601689cf0e9e 0x199c17a861313d5 0x2d5438687bf06ee))) (q (q (w 0xd2c4aa84fd1116 0x7d40898eaa93d7 0xbd430986530fe2 0x1c343df83770cce) (w 0xdbc4f54b5591ba 0x2c2a4f5c87d10c6 0x7643f04eab8c56 0x98c74641d98ff6)) (q (w 0x10842d285ef0bd2 0x3d9c2548a730a2e 0x3d467a58f509d1b 0x17bc720828316a9) (w 0x106c21084151d1a 0xdbc7a884a90a2e 0x3d9c28d832309fa 0x7241a589eb12aa))))) (q (q (q (q (w 0x27ae449802d171a 0x28825aac46b1ebd 0x8043704e8d82b6 0x108479446e1805a) (w 0x20aa794cbdf0a6e 0x25544f584fd1d1a 0x106c3e949eb8696 0x27ae4f5887c8fa7)) (q (w 0x3a3620d842114d5 0x3d4620a8e410fa5 0x2bd27b4c57d03e9 0x27ac4494af58afa) (w 0x222c2d5888c93d7 0x25f41a586691ed7 0xb433f8f6d8f96 0x269a7b7c9eb09fa))) (q (q (w 0xe447638841040a 0xf944448ce303da 0xdbc578846b09c2 0x16cc2da861f02be) (w 0x2fb40ad882b005a 0x28843348667111a 0x25f44c7867d0e2e 0xb43e687b70f96)) (q (w 0x3ca4448867f0696 0x16244f584fd1ece 0xe445e642059ede 0x2f7c0f6887f0e52) (w 0x11442d485b50c3e 0x2df4334866706fe 0x1c5c4be873b17da 0x13f433e87cb11aa)))) (q (q (q (w 0xb41a588610b12 0x81444288830cfe 0x3db2102c9eb1ede 0x3ca44f584fd005a) (w 0x184c7b38a8286ff 0x13f4102834b0cce 0x27ac1bf87cb12fa 0x3443cb4205805a)) (q (w 0x816341820486ff 0xf96327854d0c15 0x132a2daca311061 0x8c589461f87ca) (w 0x81610288928cff 0x28f2394c1cd0fd9 0x4844b547ed8b56 0x242a4f5cf4b099e))) (q (q (w 0xd2440a490b8752 0x28c6555888a9443 0x11ac431899b10fa 0x144c28a84fd17ae) (w 0x21f427e8a30947b 0x27ac23588631336 0x3c0440a49eb8a72 0xb43e5898f1116)) (q (w 0xd246eb4a319336 0x20546cc824302a2 0x218a589c02d1116 0x2052518c87d1462) (w 0x13f45184bcd82a2 0xc8c4f58205147a 0x2054552882a93d7 0xb43e5898f1116)))))))))) (q (q (q (q (q (w 0x20aa518c8631336 0x21f25ebc815039a 0x2c744154a319462 0x18425f6c88b1b32) (w 0x338e267896b01a2 0x13f43e5898f17d9 0x21f401689eb1336 0x374087813e93d7)) (q (w 0xe2c1b7876a97db 0x14dc6038421177a 0x16f45d9476b97be 0xdf41b7897e9baf) (w 0xb44cd867d0e2e 0x3c045c3882a9e03 0x2e1e01684fd1336 0x14dc2108bbd0a31))) (q (q (w 0x2d545584f0197be 0x81427e8bdf0cd6 0x2e1c43e4ab1805a 0x2e1e1c28c8496ab) (w 0x11ac0168aa91029 0x3c045c384fd15e2 0x20aa554c9eb040a 0x1dae102876b1562)) (q (w 0xddc415812112fd 0x11ac26883431eba 0x16f45f18bb117ce 0x23cc21689a69563) (w 0xdbc42089770402 0x10b601687cd0f6e 0x4641c68b1b19c5 0x11ac3fd84cf0996)))) (q (q (q (w 0x10b44158f5d03a2 0x1edc558888d117a 0x23543e6870d0eaa 0x2e7c3b5888911ba) (w 0x2aa428a88631122 0x27ac102832309fa 0x266c43e802d16aa 0x1dae589887c885b)) (q (w 0x12343cb49eb89fa 0xa2c29c8d4b0c1a 0xc8c4f58b9f0aee 0x10b4313864f1306) (w 0x189c57f4797840a 0x29cc1648b109553 0x189c1918b8716be 0x1a7a558c4a91306))) (q (q (w 0x2bfe44686891ad6 0x5940cd806103b2 0xc7c00583630596 0x2ed4090811f0376) (w 0x3d7a588c48d05ea 0x21f4446882b0d12 0xf241458b11005a 0x11ac5588b9f0af6)) (q (w 0x13f43cb8aa91a96 0x193c2ad8a9f1306 0x816102842d0c4e 0x2f6c2688025144d) (w 0xe2a216c537074e 0x1e5e2de8be717c6 0x20d44188af91059 0x2e1c7808e8c9553))))) (q (q (q (q (w 0xb40a88b5c9563 0x1f1e01687c69623 0x20224e1c02d1385 0x1ca639487ef03aa) (w 0x1fe2589c4a915e1 0x25241bd47f985fa 0x1f8c10087d89293 0x23fe47f8a829637)) (q (w 0x3b8a5aac4a91e05 0x8144294b5d805a 0x184035825697cf 0x22c4588438990b) (w 0x2514235836d1056 0x222c1ed87cf1556 0x214c4aa84fd10c6 0x22c643e8205005a))) (q (q (w 0x224a4abc9570335 0x252452b4ee39ed6 0x3c0e29681c29293 0x2a32746ce8d0a2d) (w 0x2c4c7464a8d85fe 0x3a364588f291ece 0xb74100883d1059 0xb43e689471206)) (q (w 0x38823f8c7f11082 0x20f644982a106a2 0x21dc3e5897d0fe2 0x11c41e47f1805a) (w 0x240c0d48efe907b 0xbfc01688dd0e1a 0x2aa445d883d1e92 0x1fc46dc84d1071a)))) (q (q (w 0x138c0058047001a 0x2bc4235848d09c2 0x1f2c4be898f0bea 0x21043e687b7128e) (w 0x944016823910ee 0x13f458f85a50a5a 0x145c210841506da 0x3d9c5f382051626)) (q (w 0xdac74688b11e52 0x36cc2d247f197ce 0x2bc241ec4150842 0x80441e487791fe) (w 0x20e433e897910aa 0x3ca45898517040a 0xb44aa8f671162 0x40b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,70427603630808318149271692),(17,14429577351),(21,9187577560622870315190),(22,95),(27,596751179678757247349001887889),(29,435805674616520401644369838214),(56,1121528813870399654),(57,130302598029450),(80,16913399937),(84,71334740848004539675189385),(85,1080992565912535083),(100,8117414157133615882380),(112,64383048328715367900954771),(115,8634058074443668545626),(120,968390482010407062),(123,1049465171377447046),(148,963870386017198219),(176,27202970889757340920266758),(185,990912328840241299),(191,8043492070650799120522),(192,981886983952629915),(193,1121530461661241528),(204,121508719665298),(222,13651113095330943262770),(223,1135039063399309484),(225,1058470170803519626),(229,86871888756769),(231,86871620321313),(236,10201727009),(245,911232676960712175905661231149),(246,222104838832168),(254,13208413748962376736809),(257,3800263490556664102922),(258,623995230197816030781236527286),(265,4722848419710847377458),(270,891425031574052344718489616454),(272,134706416558269),(273,76171514199766513923932342),(276,74962330121229603585056975),(280,900821639964467334),(283,70124486732194071539032209),(307,1094503917571096749),(311,5111711970866114490478215791067284),(314,8892389092256384262289),(324,16107577488),(325,128107534688406),(327,1139531116543705242),(330,11437247068317056942099),(334,17531416866987303042629638),(336,34456525915544701768908806),(364,1378133375638200343),(380,1842038771873669164),(384,1396182408629731369),(386,11806492700365566509081),(405,7505387856700126030729720984199195),(409,11585037213481465954335),(412,1139539913039519931),(427,37478951172067865624117276),(447,102266997989527),(449,216059672625224),(471,118211392823431),(498,9187577560622601748679),(514,127008760782983),(529,138554573168781),(534,8966176092743297212598),(535,1139531115805253786),(542,8043721780623295242378),(554,3099417838839076028432),(572,932325396946477190),(592,921139219441970303187357696050),(602,4722875446807511744526),(617,1040449725517127830),(629,133055739748507),(636,990912328102002771),(653,138553297944732),(654,932353984919879819),(656,309521584070549424160954171448),(657,12765628834750780792858),(658,10551947470165694996497),(659,38689869460746877604061239),(660,10551929453568162258958),(661,576504185160458262),(690,941365585442832528),(694,4722776353871411855374),(695,891425031574052344718489354278),(717,130305953980587),(730,8855491084563197567006),(731,14905473674646081077292),(739,1058458625931321514),(742,1121528812594897041),(744,9335151511563211866284),(745,623996742093032377854448730280),(748,563001634427650090),(758,8892393620597305114769),(761,8892393620597372199057),(771,134704335896755),(781,1139531115805270173),(783,9187577560622601789650),(784,36272091640008665385730100),(785,7627107077052457967525339045756980),(795,1139545409590984885),(796,9150688575525389566132),(797,626472622208523650349258932396),(799,9298276039463032750258),(801,111225898316026437010325561),(829,1121528814205796553),(830,28992077918),(831,64987437370481044064665735),(837,213856219643910),(838,8486466158039661658246),(839,216055242899462),(840,218254266155014),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,1896072624640409638),(847,4722875446807511892000),(848,3514655),(849,3547451),(850,9335174031210683580598),(852,37783396497499936803749944),(854,936862535503691847),(855,3416349),(856,3383583),(860,16643465271),(861,3547423),(864,216057524879400),(865,218256548134952),(866,220455571390504),(867,3187043),(868,3187015),(869,990912324880752787),(870,91277662759918509572309032),(871,157787099717646),(873,3186987),(874,3252597),(877,576493740471091214),(878,113808983597131),(880,576517380843585550),(881,3468348217263261040654),(882,4722636731285699297306),(883,34456378341592113233592338),(884,1666430276136091730),(886,7674638245172531699743),(887,1040455773166624934),(888,8929278100444548612152),(891,3547447),(892,36269877760486248263516184),(894,3383611),(895,4722789854223926706202),(896,7711644334306893152404),(898,1562782060006162458),(899,14020088512500852293692),(900,66497856824778177679360139),(901,175930249535544),(905,1089992620221554834),(906,38689094467773164385648654),(907,3547457),(908,38690090763120168722120729),(909,3099395317538511470598),(910,218258695880776),(911,3285347),(912,222656742391880),(913,224306009833544),(914,3318087),(916,86871888822305),(918,32039633624114613744893962),(919,181972664418344),(920,3318109),(922,3023183),(923,3039567),(924,111225787635561994417471540),(925,3514703),(928,27506272503542194532073478),(930,15435489319),(932,3449175),(933,3514711),(935,3383643),(936,2842911),(937,3039579),(938,3514715),(941,10551929453568162258970),(942,1090000867430719627),(943,1058466323049701515),(944,1824024375511933004),(945,316940156329556390618482655263),(948,129207784546474),(949,8634058124475004321851),(950,1508763056686776390),(951,3800470670434315460630),(952,2170475350252355925755882562535503),(958,113260302041103),(959,3416427),(961,3481963),(964,200662080110598),(967,100949254004974105169363023),(969,136903225057464),(970,563012083009699920),(971,42041764588989783207700376048128065724),(973,7674750867052342616200),(974,4280162592937189130278),(975,35063092006408789804146743),(977,287236849347507371761057022026),(979,4612231016111955312734),(983,15436406921),(985,9335146996416699236506),(986,3449209),(987,3449191),(988,73450914556265487358607560),(989,995409880751382670),(990,11806492700365767835677),(992,4612231017210527318076),(993,76473745663672971553325268),(994,12322888959833724805134),(995,8590426144),(996,7261726632732959085979889155498082),(997,27918336094),(998,28186771550),(999,28455207006),(1000,38689869442725882091987023),(1001,132505983885488),(1003,15436529703),(1014,109412398870107955571318843),(1016,623996742166760800759678877787),(1017,837755302798901281),(1019,963870386016215063),(1020,981868287690743863),(1026,136349642858551),(1032,9298276039463032791218),(1033,708167594684214036332414230550),(1039,138548934582331),(1043,7896026205551489114135),(1063,7896044219949998620695),(1071,1697887849535553558),(1079,8043744286519219970071),(1081,8523413693231168536710),(1082,9298244509316563935374),(1083,41377150588621748051389469775286059208),(1085,1094503917571063974),(1109,8966158071747718054092),(1110,113813011112078),(1111,1612398074985767010),(1112,76171292807305284319633614),(1113,1085481323139809415),(1114,2629919),(1115,7674777888648294695046),(1116,1094503917638443174),(1118,136354877808745),(1119,68725785231389),(1120,157788509012000),(1121,10551947470165694996502),(1122,770202407363797126),(1123,1058459725644046478),(1124,4464634531777025081376),(1125,4722911482203211235360),(1126,102260688543771),(1127,1094503917638443206),(1128,3383599),(1129,13872496542763753201752),(1130,28723642462),(1131,4722848418613416288282),(1132,38689094625413994817773590),(1133,4722789838828884639758),(1135,4722911475605470642232),(1136,12617969311018801094687),(1137,3099395317540793450536),(1138,4722911482202540408888),(1139,3481959),(1140,38689869460746878073749542),(1141,1058466873409683663),(1142,1094495670428688586),(1143,118211460325511),(1144,968361341193699466),(1145,4722911480553876996176),(1146,116562259992721),(1147,71334740879533037279838348),(1148,954876934080757899),(1149,37480722275684918531293224),(1150,166033168457770),(1152,8744526876850935955470),(1153,4722789852024635015190),(1154,2482463),(1155,1080949679992578107),(1156,114363101986887),(1157,118210990121095),(1158,1085496717980573866),(1159,10551947470165694996494),(1160,98416425255046),(1161,986403230916870298),(1162,166033436925966),(1163,11142887365098558701582),(1164,10604380193),(1165,1094477525801844870),(1166,1396182408629731366),(1167,76473708761179823231574216),(1168,127004733890631),(1169,1657391190910009385),(1170,118211527385238),(1171,1094498968695120058),(1172,995415378779332754),(1173,3468177054636011896846),(1174,837771247731761298),(1175,139104596893867),(1176,1040445877024710791),(1177,28186034190),(1178,1139543212648366288),(1179,4612194984016132948048),(1180,191870416814152),(1181,3431499767861029175324),(1182,1139547611231568050),(1183,1139543212648317130),(1184,1139543212648366256),(1185,136905574195401),(1186,3481935),(1187,3449143),(1188,38690238422652148917960736),(1189,139104597278893),(1190,120407060603014),(1191,3416379),(1192,2580767),(1193,103914385932346),(1194,2064513),(1195,465521977957035217378201403526),(1196,102814874558598),(1197,1040449725382910154),(1198,1139531116141191322),(1199,3481903),(1200,936862532349608070),(1201,1139539913509134509),(1202,224308023312483),(1203,12322906976431257542726),(1204,1396217593001721878),(1205,8966135548799832473746),(1206,1292563332980850710),(1207,1292563883072208918),(1208,2810143),(1209,1139547611231781052),(1210,17833685210871661313736710),(1211,576517383460937742),(1212,3547439),(1213,139103053766856),(1214,3416445),(1215,16644489273),(1216,213310893555784),(1217,139104933011640),(1218,70730204160228680669446282),(1219,120410952876179),(1220,1139543212446843085),(1221,1139547611231699122),(1222,1094504467595583658),(1223,3416411),(1224,968388282987126926),(1225,16644964481),(1226,139104933011688),(1227,2744607),(1228,1139543210634641553),(1229,2031745),(1230,7932928698149116207240),(1231,4722789871818260496410),(1232,990912328639307915),(1233,8486484121853924925523),(1234,1035930179346415677),(1235,13208413754460270542886),(1236,118207768813703),(1237,114852675792886373519163437),(1238,8633787858466026315806),(1239,128650578813027),(1240,1094498968963571890),(1241,119857236664347),(1242,3468159040237502382094),(1243,9334975834338937225364),(1244,1085495067505434797),(1245,118211795402899),(1246,8892371089404626256054),(1247,15052930516600733884422),(1248,3481969),(1249,70372771168288),(1250,138553096110173),(1251,8892371089404626256008),(1252,1085494517682479240),(1253,129206173802669),(1254,1135039063399211180),(1255,3383659),(1256,1040445877024571527),(1257,1414189110893436954),(1258,120410080493651),(1259,3449203),(1260,287236849089221411937397956634),(1261,73450582456316567458594962),(1262,6494024117452704669832),(1263,1135037413930442924),(1264,120410617364555),(1265,76171219020309195453202601),(1266,136351858475181),(1267,101716705247376),(1268,1035947773277192231),(1269,8634071641874312167483),(1270,18438037404183536125165574),(1271,1855553419247812640),(1272,8486321992267675230262),(1273,1135043461982617789),(1274,1918659564040838266886),(1275,3947837442596651810822),(1276,9298275992726473170974),(1277,3416435),(1278,1360145915297710094),(1279,34760454700612563551961138),(1280,1117021357562339383),(1281,120407194820742),(1282,936862532081139847),(1283,13651153631026661179442),(1284,986402131404865678),(1285,1040449725651321031),(1286,15703957547),(1287,1117021362931564587),(1288,990912328639144095),(1289,132505379938511),(1290,1612345298024710199),(1291,1715904447336759322),(1292,11585073225236054728730),(1293,129207784136843),(1294,1058466322848465038),(1295,129207784038539),(1296,10469482555),(1297,1441222257623359520),(1298,1139543212648317098),(1299,1040455772025569414),(1300,102262299353139),(1301,139104597278781),(1302,626464155521392693811075285024),(1303,1139544862318485724),(1304,74962034874231483970846812),(1305,1139531116342493384),(1306,127008023109782),(1307,990912328639144083),(1308,3984978645767349035034),(1309,139104060407989),(1310,5132063718714042004508243920535709),(1311,1103514963975757970),(1312,7933045807683017572498),(1313,130307765969102),(1314,35063092006408789468790858),(1315,130304208887976),(1316,1085497268072218825),(1317,986402131471908998),(1318,1139540462124204220),(1319,1612416766616289350),(1320,1058466323049865370),(1321,990912328102027403),(1322,9335174014715660042397),(1323,14020088508102268911676),(1324,16712106089),(1325,1058466873409249419),(1326,1094495120404332698),(1327,1657393389933256784),(1328,1040449725315760270),(1329,114363102093451),(1330,4206335084793312657414),(1331,990912328974876819),(1332,1094502817254269082),(1333,9150670557827942711496),(1334,968389382498336903),(1335,127007620407335),(1336,8523413693780991590534),(1337,121510196502728),(1338,1135044011537268948),(1339,936862535503847583),(1340,3837386676579871416342),(1341,16712007797),(1342,16711614569),(1343,16710967353),(1344,9187577560622265974936),(1345,1121530463741853896),(1346,1914089222441615402),(1347,936862535235395735),(1348,28521611278),(1349,136355885326525),(1350,1042418960044743255793500348454),(1351,139104060407869),(1352,132505178595344),(1353,133605361377430),(1354,4722888963654916227154),(1355,133605831188693),(1356,1094498968963555482),(1357,1058466322915647686),(1358,136905573867689),(1359,16712106153),(1360,819734300642762767),(1361,10551929440923711389721),(1362,104576031414278396255133725),(1363,4612231017210527285304),(1365,4722848418613416312911),(1366,27506161805062804009533446),(1367,127007620407462),(1368,344406966321081349235832932194475289714844),(1369,1292566082363932698),(1370,8634067138824709456076),(1371,232749654376493142173167042574),(1372,117112015798416),(1373,73752592532275843088703636),(1374,13356005721448725102666),(1375,62871485144761566481203340),(1376,136902553567369),(1377,1121528813870252208),(1378,1085497268139139241),(1379,86441664356061815668711446),(1380,7674777888648898789520),(1381,32039412254177976394006534),(1382,1139539913509396685),(1383,1139539913509298381),(1384,4722789838828884672534),(1385,1085494518957400233),(1386,126455716831366),(1387,4722789854223926640666),(1388,4722929496601989464156),(1389,118211594346675),(1390,38690238400125902296408096),(1391,1121530463809020113),(1392,13208990287230585815110),(1393,4722789853673566847002),(1394,1657391190910009447),(1395,14430126215),(1396,114363102478471),(1397,136905573720217),(1398,932356186828890247),(1399,1950088878576943126),(1400,1035946125889749192),(1401,8486466158589753508040),(1402,136905372393641),(1403,1085494517682217105),(1404,13208413754460270772294),(1405,9187573043827022823607),(1406,136904701657257),(1407,8855364976075640078368),(1408,1121523315976364201),(1409,1121529913046130869),(1410,13208386729564038815782),(1411,75264524642109967228846280),(1412,1040455772629557383),(1413,136905574195431),(1414,936862535235461255),(1415,1139547611231781084),(1416,1022612225890252600466699935773),(1417,8486497687635838484680),(1418,8671005660219488985293),(1419,13208332681418425622535),(1420,1080992019110232231),(1421,1035927979517337616),(1422,12765561280205473407007),(1424,981897982156300423),(1425,11437373169657520209951),(1426,1085494518957547689),(1427,9003002017000365203609),(1428,1139544312226996437),(1429,8707921672962785788108),(1430,1414199006430904346),(1431,127008023134415),(1432,1121528814205984976),(1433,1441214006856777753),(1434,118211795427475),(1435,9335146996416430424203),(1436,11585118260681968443421),(1437,8486488679886492393677),(1438,133605831123122),(1439,23879015370781403396653070),(1440,8634058125577939419334),(1441,1085466478122467473),(1442,9335151511563212128460),(1443,224858516987944),(1444,1121529914053157077),(1445,26297235985448724523532298),(1446,132503232192657),(1447,1094501717474189519),(1448,70375052869664),(1449,7416311777694326096017),(1450,133605495578802),(1451,1139543212648267957),(1452,128654404575375),(1453,1121528814205984944),(1454,264946977058585738679398121486),(1455,9335151499467107565724),(1456,1878060425422848074),(1457,76473450461721297466007696),(1458,1508769654561849426),(1459,69521130771167260804972683),(1460,579425459663930110651060027592),(1461,7490215850328657715346),(1462,9298240006267967611082),(1463,76171292834334579537576138),(1464,9298240006267967471818),(1465,225331384385924658206408327174),(1466,27506272508047443628711954),(1467,1666466567536140370),(1468,76473450479738995181469900),(1469,33853944816845430664527916),(1470,940931148534689195368192213052),(1471,76473745650166570851860680),(1472,9335174027361318961352),(1473,120960976576587),(1474,76171182131347190535807180),(1475,121510666248348),(1476,1441222253462396945),(1477,16711065657),(1478,8389091360),(1479,12765709898993713274909),(1480,1139547610761617589),(1481,9335169527061367455956),(1482,544757697290793403921059741836),(1483,1062978719844114637),(1484,132506990739537),(1485,7627077366491404415415201427030088),(1486,118211594150041),(1487,139103053611165),(1488,1139540461520126109),(1489,9335146994218279608473),(1490,1089990971021230278),(1491,1089998118048161993),(1492,1085494518957662409),(1493,1666456664482406450),(1494,9187573052624927908041),(1495,8707921672962785788105),(1496,132506990485703),(1497,132506990485680),(1498,118210788843673),(1499,76171477315286115515269330),(1500,1094504467595583690),(1501,7627107077052457967525339046019156),(1502,1139544311555875029),(1503,1044962120432017577),(1504,118210789040281),(1505,1139544311555596466),(1506,76473450488742895968469198),(1507,12322848430735546228806),(1508,9335137998015349203089),(1509,1085496717980950733),(1510,85768014356507),(1511,62871706699349633019265160),(1512,1657391190909968464),(1513,1630361895557636173),(1514,36271648864101102147436584),(1515,10604478497),(1516,8966104026352293486731),(1517,127008761258150),(1518,1121530463809020081),(1519,73450951463264434129682638),(1520,127008022642823),(1521,9335137998014275797193),(1522,1396214294534086678),(1523,8966113035201688486074),(1524,63475173277808086433841299),(1525,8929215044004330766538),(1526,7932820613957418115208),(1527,1845914700889494800027447644577810),(1528,136905506611381),(1529,111230326070596813047300186),(1530,13577366650333038239821),(1531,9298244509318174605513),(1532,14429085719),(1533,1666466566462398514),(1534,120960977158219),(1535,599233709292125307270466224332),(1536,64079857652130375701569672),(1537,121510733349021),(1538,136904768422005),(1539,127008022716551),(1540,118210788843655),(1541,136904768364713),(1542,1044962122311057576),(1543,1139544862318362829),(1544,127008023060630),(1545,16712106041),(1546,1121529914053189863),(1547,1085496718383489169),(1548,12618090908207934595091),(1549,1085496717980852429),(1550,1121528814004502732),(1551,8670987640872774353051),(1552,1121523315976560841),(1553,127008022913159),(1554,1135044011537268957),(1555,9298280542513911357661),(1556,1135044011537342665),(1557,1139539913106604205),(1558,9335110971468507898056),(1559,11806492736649853075488),(1560,1094495670428213395),(1561,175930249535520),(1562,136905372786914),(1563,828762947891413043),(1564,1139547610493149365),(1565,1139544860908806325),(1566,1139547609687875765),(1567,1612416766616059942),(1568,13208990287230585585702),(1569,1094498968963309715),(1570,1121528812326559913),(1571,1139540462862180509),(1572,1139539913106366621),(1573,1139547611097555113),(1574,6752269527285920612497),(1575,97318256050320),(1576,76171514204273412019036360),(1577,139104932765865),(1578,111230510556028852398596199),(1579,12416606363),(1580,130306826453197),(1581,6789122481387425939603),(1582,1121529911972421813),(1583,53199119357155448965939336),(1584,626472924476854018960980017339),(1585,1139544862318100653),(1586,76473745663681218024734920),(1587,76473745663681217957617864),(1588,623994928667413969166757707983),(1589,708167595791306964464969400352),(1590,8929215044004330725581),(1591,1058462474557808840),(1592,13651113095330943262802),(1593,136903493353653),(1594,1139547611030405333),(1595,1058459725174284427),(1596,851282596570955932),(1597,1103511116020621519),(1598,986399382491603098),(1599,1089990971021189321),(1600,114363102224523),(1601,1058470171206344843),(1602,1053936331586150541),(1603,8966153565948933161160),(1604,114363101437967),(1605,1121530463137849543),(1606,114363102478351),(1607,1058460275534078091),(1608,133605092679827),(1609,1121529913046376658),(1610,1139544862318485692),(1611,9187573055373639852232),(1612,1094495119531794579),(1613,9298244509318241714379),(1614,1058460275534569670),(1615,76171514199766512648708300),(1616,1085485721589465289),(1617,133605092409491),(1618,1121529913046425813),(1619,626472622208528145703354466485),(1620,9335151512113102061741),(1621,851282596369686674),(1622,113812741644303),(1623,8633778846318163615771),(1624,75264561540079722029277330),(1625,8929291605748087439565),(1626,1044962121035997319),(1627,69823399119559065517736070),(1628,9335169527061703000269),(1629,136904768299161),(1630,136904701190297),(1631,1414162721406165018),(1632,130306356682952),(1633,1121530463137489065),(1634,1067467474789310662),(1635,139104932765880),(1636,936862535436583047),(1637,7859033637662579933320),(1638,12618090910408166268950),(1639,5903674262249538740366),(1640,837756402579759239),(1641,132505379938449),(1642,118211594543305),(1643,1139547610829095133),(1644,9335174030110232281289),(1645,139104932528309),(1646,1139547610493157557),(1647,232749654376493142173167067150),(1648,1400676665629884486),(1649,8966135551550222188726),(1650,111611974123661),(1651,104575551798932480008347677),(1652,113648177448561211406712936),(1653,116008611299462),(1654,116009685147786),(1655,118211392749703),(1656,32038674276311596202786826),(1657,1396182411850997810),(1658,1094503917571096746),(1659,579421832554398342737652990090),(1660,1842004685268148230),(1661,1441220608355901472),(1662,1824007878944710662),(1663,139102986346675),(1664,32039412254177976394047494),(1665,120960977551507),(1666,139102986313901),(1667,1121529913046163637),(1668,1085497266528559277),(1669,10551947455322220896270),(1670,1040448076048335047),(1671,990912328639144093),(1672,13208891130522140008503),(1673,129204025663563),(1674,64987621946012021447401622),(1675,35063091988392191936053318),(1676,599232500292500700848365093064),(1677,1085497266528452713),(1678,968388282986668167),(1679,1139531116342476954),(1680,1360214646318481422),(1681,118209782145162),(1682,164380478373928),(1683,1302582),(1684,1085481323207401670),(1685,1139544860908757149),(1686,1630362445917470779),(1687,1878064824006098994),(1688,1103514961828012178),(1689,1062978719843827884),(1690,70375052754982),(1691,9335047917225635365071),(1692,118210788909194),(1693,968387729405657226),(1694,11437499272096421175334),(1695,9187577560622870315189),(1696,8043694749126906568850),(1697,1058466322915647630),(1698,9335151509361906786461),(1699,1117024664621293736),(1700,136353804386393),(1701,1049465171444646094),(1702,1058466322848104590),(1703,136902688170168),(1704,12281397278),(1705,1139539913106628796),(1706,129206643695786),(1707,828750302635163671),(1708,6789217058629136621704),(1709,927841589400092687),(1710,9187293788211378331784),(1711,614088687900872197106937569428),(1712,1121528814205788361),(1713,981899631557959818),(1714,599232500292500697545736077446),(1715,9150666051479267508390),(1716,9298276032309361516649),(1717,113259362263121),(1718,9298240006267967209642),(1719,9150639029324163661929),(1720,9335151500564874297500),(1721,8671005660219421343883),(1722,15828396406213748391958),(1723,109412029908202684592807978),(1724,128103306305670),(1725,9335169527061702738093),(1726,995415928602190022),(1727,1135041812513841332),(1728,113643749955257346237980728),(1729,12322888959833657655327),(1730,990912328102273181),(1731,76171182131344440615600298),(1732,9335169527061367193780),(1733,8486430102296889712670),(1734,11437499272096421175318),(1735,9187577527084074205336),(1736,1035941176207327271),(1737,981870484633411611),(1738,708167594684214036332414230542),(1739,9187564043226314096808),(1740,119860592730187),(1741,1053944579600334891),(1742,711654509138894875),(1743,6862891406993494630427),(1744,3948013091777675517969),(1745,1630414672786972714),(1746,1117019163639873575),(1747,1085481323140030609),(1748,11437373169657520111647),(1749,1094495120404390089),(1750,91276150117890668661719046),(1751,968389380619190406),(1752,1139544311555645621),(1754,1819518574713471015),(1755,968358042658816138),(1756,118207768879242),(1757,9187311814154826997899),(1758,16443154561),(1759,13824679951),(1760,355805263430934550),(1761,5111707026057354508643886771110033),(1762,4722789852023024173073),(1763,11142887389289425362958),(1764,131953811923116),(1765,13356005721448725102651),(1766,837769598330101899),(1767,72543223797119520225738892),(1768,66526762164256),(1769,1121498024121827481),(1770,136901614207129),(1771,1139543212648112304),(1772,8744693534779314937998),(1773,76171182140359338062487722),(1774,1711436585126035516),(1775,11143175551487534530598),(1776,139100906021032),(1777,76473598089726430331855014),(1778,114363102445583),(1779,1094495670428459155),(1780,1040445877024596103),(1781,1914089222441812010),(1782,1058466873409659027),(1783,8523413693231168536719),(1784,1058470170803527819),(1785,1058466322915647623),(1786,1085487920612253835),(1787,1751932692720738310),(1788,1121530463808970936),(1789,136905573703833),(1790,1139539912234213546),(1791,1085496716705767594),(1792,8966135553199758000274),(1793,1751930493697449994),(1794,1121523862443753616),(1795,9335137990317962666160),(1796,932355633516232839),(1797,139104933011625),(1798,224307486441571),(1799,1139543212648267893),(1800,1139547611231649980),(1801,38689869402176441069002778),(1802,15237528551830545948698),(1803,13872496542763753201720),(1804,1630427866926506043),(1805,1121523314298642585),(1806,767614100285683726121861111835),(1807,265742618007527463),(1809,1139543212782420168),(1810,9335174032310597722319),(1811,61479310120983581885907971940762877992),(1812,9335174031210683621558),(1813,13208990287230585815078),(1814,13355951674954057474093),(1815,1085497268072161446),(1816,8195009592078595304595239553302568),(1817,222653185146895),(1818,166030215585830),(1819,950361788171845811),(1820,1139544311153205436),(1821,1139543212648169648),(1822,73450914551752541345202310),(1823,8670987648569691422859),(1824,129206173704365),(1825,1414189110893436978),(1826,1085466478122434705),(1827,72845455256526777952116878),(1828,139104060121269),(1829,111829881547431942942285874),(1830,626472924403067052012930293960),(1831,824242854582894726),(1832,7416419864085382987921),(1833,11142662183469264855054),(1834,1139544311555612853),(1835,9335147005214604058805),(1836,1085497268072161425),(1837,936862535235256395),(1838,8276139231400080858972935762116627),(1839,76473745650166568704188588),(1840,16712007737),(1841,76473450484245341574242449),(1842,38689869460746878073782314),(1843,7261399777570449922909246547361830),(1844,109415461452963107158966287),(1845,6752323570481717518472),(1846,166031557738513),(1847,1116992773615460380),(1848,13208332681419566997559),(1849,1747427995192492072),(1850,1121528813870096557),(1851,1058458625931436205),(1852,1824007878944710671),(1853,1121528812259319953),(1854,10551960991959693385750),(1855,139104932503705),(1856,32039965665507386935296006),(1857,14462706763836066160646),(1858,8486484144393913065499),(1859,1116992772810154000),(1860,74960116142588953004081182),(1861,716152614832693382),(1863,72846488436349784127045776),(1864,1360120626530181134),(1865,136905372786872),(1866,225330477396380492665574211590),(1867,12027736552154121953286),(1868,76472675437228434505547921),(1869,981886983952621703),(1870,72845418363038630533013646),(1871,66498483964537087903039633),(1872,321263112565330333312722423503567937839244),(1873,66196547657538609962229900),(1874,55617266144289887205113992),(1875,76472675473257231524511897),(1876,9335174031210683146397),(1877,1121529914053157045),(1878,62870046285209169762017416),(1879,62128715694112),(1880,136905506594969),(1881,136901345615989),(1882,1117005969499996217),(1883,7859141725703172726920),(1884,1121530463137374361),(1885,626446022704158281875865084041),(1886,139100905865373),(1887,7859141725703172726934),(1888,1139540462795194525),(1889,111829881506892948957519927),(1890,515043810768819082324989821067),(1891,1824007880823758854),(1892,936862535504150543),(1893,1139514622124392616),(1894,34759827421229969580310534),(1895,1121528813870047385),(1896,12765628834200420605963),(1897,98967926169768),(1898,128105185681579),(1899,13208386729564038815799),(1900,5801348568476083368658189708673056),(1901,74962256293718160368271494),(1902,708177872841491411418101317646),(1903,8855473044873370263623),(1904,139104932520117),(1905,138554573144173),(1906,8670987648569691291786),(1907,9335137998015013798060),(1908,8671005666816961405067),(1909,623995230898868868974619549850),(1910,66800715464475091397607563),(1911,9298140900131283918875),(1912,708167595791243879977809338390),(1913,8117553796212875042955),(1914,1135035761441079339),(1915,8043618171433854951451),(1916,126457193234599),(1917,38690238436166247341867100),(1918,1040455771018895529),(1919,175929444204576),(1920,5132051339615880605609152222970012),(1921,1058456975589851235),(1922,8671005660219421368459),(1923,986399382491603083),(1924,76472638732920062094139546),(1925,55616380669045303061651592),(1926,1139544310817661106),(1927,56825306493165181198278796),(1928,1139531116342124698),(1929,62871558931738411075223692),(1930,92487031332919954129707026),(1931,76473708761179823500034248),(1932,76473708765689471985008826),(1933,614091105900292572028834799814),(1934,9335137998015013822650),(1935,569517102945257196904988704902),(1936,1085484072322023622),(1937,8486466158036507517062),(1938,133605830647955),(1939,1085496716705276043),(1940,76171292811814381706494158),(1941,284757341052438048398643445770),(1942,8670956116774760267930),(1943,73148683042801838890008711),(1944,118211393020039),(1945,8707921659766498533514),(1946,72846488553444473883279498),(1947,936862535571259531),(1948,133605092925590),(1949,1094498968694874259),(1950,8634067138824709456011),(1951,7859263322892843270280),(1952,1049465170840576134),(1953,8117553796213143863435),(1954,11437526324480443850790),(1955,7637672709877644050571),(1957,133605092483219),(1958,118211594166431),(1959,9187559539075186098344),(1960,1085496717645291693),(1961,995413729444356249),(1962,64078972100324597892792456),(1963,1058470171273437386),(1964,3383424),(1965,856730678146176996341057290266),(1966,12765561280206010277919),(1968,136345750528032),(1969,16644489248),(1970,34456378341592113233592343),(1971,138553297944777),(1972,1121528814004240556),(1973,131957099831405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c6e181c916a1 0x194c016895505ea 0xcfc62781f50c56 0x39dc2d2857d066e) (w 0x108420d87d30bd2 0x211a41ec517082a 0x21da45dc8970402 0x10843f8851b107a)) (q (w 0x2c4c28b8205082a 0x8164588f671e52 0x12bc62e8a9f1b1d 0xdac5f3451b8952) (w 0x1f32102c87d040a 0xa3430847cd805a 0xb44b78e7c8fe3 0x1bdc0768be4907b))) (q (q (w 0x11ac33e84cf0c22 0x21de01684fd1556 0x2f9a458c02d1ba1 0x237627e8a3106da) (w 0x81247fc36d17ad 0x1574546496f9e02 0x1c441008a8c9463 0xbfc77f8889117a)) (q (w 0x21044cd888d1122 0x81458985191562 0x23fc5c388dd12de 0xb47b0471197ce) (w 0x21f443b888a91bb 0x81451e871090ef 0x23fc29c887691ff 0x210417f88631336)))) (q (q (q (w 0x28c449948779122 0x223441582010116 0x21dc3cb842d1112 0xdb443188911082) (w 0xd842898515173e 0x814388899b17ce 0x1c46016899e885b 0x1e5e2de8a4d14d5)) (q (w 0x146c5af8e0b1bc1 0x814216862717ce 0x21de7658b5e8a37 0x10b43138be71626) (w 0x21da47fcb87040a 0xc6c47f861f0952 0x2f9c28d8983153e 0x146e102842d0c4e))) (q (q (w 0x255a30fc57d0bd1 0xa2c48581370272 0x9cc4c58a81055a 0x15ec4c185d10a72) (w 0x189c1b0864f0aee 0x6448c8afe826f 0xd041b6818b0326 0x7d4153831b1b92)) (q (w 0x4dc35285c50b32 0x156c4c182f5153a 0x189c327857b1486 0x144c6308361173e) (w 0x2f9c216851b0a2a 0x665f3836b040a 0x645788b131a31 0x62e01681b0826f))))) (q (q (q (q (w 0x13020c9c02d0369 0xb40d941b1805a 0x6d601681b68367 0x138a0dbc02d09c9) (w 0xb42704205805a 0x10b601684c4854f 0x130a260c02d098d 0xb427344c3805a)) (q (w 0x10d60168434898b 0x10ca21bc02d086d 0xb421c4433805a 0x131e01688da8873) (w 0x1c52270c02d1369 0xb445f44e3805a 0x139e0168ab689cb 0x2b1a28dc02d154d))) (q (q (w 0xb44814599805a 0x1c5601687188ba3 0x1e9a38cc02d11c9 0xb433e47a7805a) (w 0x1f2e01687ca8cfb 0x1f3a43bc02d11a9 0xb43d147cf805a 0x22fe0168ae28f47)) (q (w 0x2f1a46ac02d15a1 0xb42ec48db805a 0x23960168ce68bb3 0x23a247fc02d126d) (w 0xb454a48e9805a 0x1b8e01686e29207 0x3652499c02d15b1 0xb43e04937805a)))) (q (q (q (w 0x1bfe01686fe8f83 0x1e52109c02d0425 0xb47324795805a 0x25be0168d3492af) (w 0x2b5a4bbc02d12ed 0xb46e2499f805a 0x28c60168cde936b 0x384a51ec02d1d5d)) (q (w 0xb476c4a43805a 0x24ae016892a9503 0x204a546c02d1df5 0xb47784813805a) (w 0x237e01688de952b 0x23ca54ec02d16a1 0xb446c48f3805a 0xb60168a2c91b3))) (q (q (w 0x19c2516c57b19ad 0x1d2c2164aa795be 0x1fdc41388209553 0x209e172892c8fef) (w 0x250e313894318c9 0x1db61ca876d0871 0x2ac62e08e410bdd 0x29024b8c9710981)) (q (w 0x111c1dc84030012 0x230c6cf4ab78892 0x1ec0c94ac78316 0x2b5e03c819295a3) (w 0x2c2c74982cd1afd 0x2b66030819c859b 0x6ca571c38d086d 0x22d60a68b89116a)))))) (q (q (q (q (q (w 0x26ea57fc0910891 0x22c21b4b1f823a 0xbcc1b5860696a3 0x265c21b46078ca6) (w 0x2e26145858296bf 0x49a5e3c14d0365 0x9e25f2c0050012 0x86c4f64be78436)) (q (w 0x9ec05d8045002a 0x25e40c981b304fa 0x134a05dc2bd0d76 0x172c68449ed8916) (w 0x15d418a823698bb 0x18c458542378416 0x2cc41368ac298c3 0x339e10f8bd499bf))) (q (q (w 0x1b0a366cbe70d99 0x2ec1bd4d358612 0x181a05dc71706fa 0x133c32b83c91632) (w 0xdda58cc31909a2 0x1a5c0f682f7068a 0x7e40ff823b0482 0x1c5c4bc827d04f6)) (q (w 0x2e7c6698f129b1f 0x1aec33e4d958a26 0x1c5c3df8b7c9b3f 0x1a0c1a5867d1eb2) (w 0x37160488eac9b67 0x37461bb8f590e19 0x672709c97d0f95 0x161a710c06102ca)))) (q (q (q (w 0x90c45f4e6583e2 0xb6343802c9cfb 0x36a221ec4130879 0x13da746c6b5128e) (w 0x263c2624eaf82ee 0x26164c2844a9db3 0x1d4e30087530989 0x1cd652f87350869)) (q (w 0x1c42778c3d50989 0x118c5c04efb88e2 0x11c42624f0188ca 0x3d2672486529e53) (w 0x13127afc52f113d 0x14bc3b847518ea2 0x1e263c485ba8ee3 0x6ca7b0c41507fd))) (q (q (w 0x2b4239ec73d0d76 0x1ca03dc07b16be 0x1ce22380b100a2 0x145420a8a7703c9) (w 0x3340754a7792aa 0x7a45ce81130286 0x26dc06684ce83d3 0x26de0b181f50236)) (q (w 0x3d32568c3e90c35 0x7a44db8ad1092e 0x3744ce41e992aa 0x1bc21283ed0016) (w 0x29dc0f481e503ce 0x1be6de81f511de 0x14540d080c912c1 0x222c6d0882a83cf))))) (q (q (q (q (w 0x29041b588530fc2 0x298c4ae887d092e 0x246447789550016 0x111c20a8d0483d3) (w 0x23bc0f48009013a 0xbf437841e992aa 0x1fec1b7836d1082 0x28940f38c0103d2)) (q (w 0x98c0378c5d04d6 0x23bc1c5803903ea 0x15f42f2853b1b7a 0x3a4c3298a130af6) (w 0x1be4aa89830cae 0x172c3278dbd03e9 0x25546b0857b03cf 0xdd6510837483d3))) (q (q (w 0x1724378ce4903e9 0x255411581e90716 0x1934654899b00de 0x7a41c585c90bd2) (w 0x1bc50989550456 0x15ec711406f9336 0x284c03785f10bde 0x2232037c9551336)) (q (w 0x1be03789618d12 0x132c62e843b1395 0x3924254867303ea 0x194c54f85bd145e) (w 0x25844cd89550c62 0xc7c5ce83708877 0xd7c25484cf05d6 0x2a7c32982c903ea)))) (q (q (q (w 0x19c44aa899b0c62 0x2a7c16481f50b96 0x25844cd86310ca6 0x19d24cec95500de) (w 0x25544cd86310952 0x14bc6708d8c936f 0x2224445888f1082 0x39fc04e8ab69443)) (q (w 0xdb44bd81f51b76 0x19cc33a8c630bc6 0x2a7c4aa8a2110a6 0x194c17a864f0ab6) (w 0x2b9c1c682eb01da 0x26744db84cf0996 0x194c21d8539177a 0x25844cd863118c2))) (q (q (w 0x255403783870712 0x2e44765867280df 0x320412b443b92aa 0x18c4327499d84c6) (w 0x25542f38a13136f 0x26764cd899d0512 0xd240a8870511c9 0x1c16447881508e2)) (q (w 0x28864aa8631125d 0x29de2f5857d0875 0x18c4510825515be 0x25844aa899d1426) (w 0x100c5794a219336 0x17c464085c90af6 0x7d2568cac30bde 0x30063298b5f8592))))))) (q (q (q (q (q (q (w 0x26745108ad112c1 0x26764cd806f12aa 0x3002510c31b03e9 0x24bc3398ad1953e) (w 0xe2c5988b1498c7 0x318a58acd611426 0x1bc4cd8b150c62 0x26744aa89610b7a)) (q (w 0x179e2f3864e933b 0x2a5c44582430e09 0x21c433884fd173e 0x214c29c887d00de) (w 0x31844aa863114ee 0x11641c586310bce 0x2b7c4cd845d12aa 0x117422c838b0c62))) (q (q (w 0x1c322f3c9551336 0x7241ba88151622 0x214c0038039027e 0xb9441380d1063e) (w 0xd0c17a82c90876 0x12c46638c4b0c1e 0x293427e8b9f0952 0x28942de8a2f0a76)) (q (w 0xe2c3188c610bce 0x255422e845910fa 0x2da201cc99d1336 0x2b0c2f885c90af6) (w 0x2d7a172ce3b0bde 0x19ca1bac95518ba 0x10ee17285e50c9a 0x17a22f3cdbd0c9d)))) (q (q (q (w 0x1bc1ba843b03ce 0x266c01c8c4512aa 0x1c165168d6083cf 0x7d253bc5e50cad) (w 0x255433b8a3b18ba 0x2894201841518c7 0x2bcc29d857d16ce 0x29dc6b08b310bd2)) (q (w 0xe417281e71306 0x26744cd806f12aa 0x79e03a8e5a8073 0x25824cec29710b1) (w 0x252c5af40398072 0x29de33a8a9f0ca6 0x32a64aa86310a12 0x195a382c70512f5))) (q (q (w 0x15ec0f48ce1988a 0x250c5f583e90716 0x32a44aa8a130e0a 0xc6c32c4ca992c2) (w 0xe2765cdbd1b77 0xe6037899b1952 0x1be4cd8c4506e9 0x32a648c81b31055)) (q (w 0x32be4408e43195d 0x36f433a806f0ca5 0x39ec63185cb03ea 0x255401c899b12c2) (w 0xe4230896080df 0x266c38289549e9b 0x36f45ee4f6792c2 0x3d9c172828103ea))))) (q (q (q (q (w 0xe473d89551e9a 0x28925eec99b12c2 0x105429d840304a6 0x2e44579898316ce) (w 0x2c2c5ee8d611c92 0xb9414081f51b7a 0x3d3403789551ece 0x266c01c89611cf6)) (q (w 0x7d46de8f489723 0x3d344aa85ef0502 0x266c01c89611cf6 0x3d261a0837097bb) (w 0x24404b8b5902fe 0xc4c1608073099e 0x39fc56084a90bca 0x2d041c5864f0ca6))) (q (q (w 0x16f4337866b03ea 0x2e7c5ee85cb0b92 0x25545c881e90e0a 0x258473d8f4d00de) (w 0x218c01cc99b0072 0x11dc14d875280df 0x91c11f878882ff 0x5fe0ae817e83d3)) (q (w 0x91e313866b17fd 0x3640fa83171259 0x25544c5860b0582 0xa5c3ce40d99336) (w 0x1f43f043178402 0x214a3c4c06f0ea7 0x1a8c6548eaf13a6 0x14bc2fd87a50d76)))) (q (q (q (w 0x11ac0a483430c26 0x244c52686711116 0x10742b28bcb09e2 0x2ae4632888f08d2) (w 0x266c4aa89610072 0x3c7450683308f3b 0x214c4b089550686 0x97c12e8330925b)) (q (w 0x1e3c2978b6493a7 0x8941084a0d88e2 0x155c3c9836f1573 0x1ea1e6c3cd078e) (w 0x27c0e3407b81ea 0xbf4297876e813f 0x1fec420888b1112 0x2b066a5864e8edf))) (q (q (w 0x29345984b599616 0x2d965ac866d15e2 0x1dbe5f18ba70edd 0xe342fa895516ca) (w 0x2e7401c80ed0996 0x25525b2c4cf0242 0x132c1c685f50ede 0x279a3b7c4cf01da)) (q (w 0x3a4c5ad8e7519a6 0x19dc3b78af11662 0xe45ac8631173a 0x2d94267812112aa) (w 0x2e443b78e229723 0x2e7426786310242 0x11c44cd887116b2 0x11ac4b0803912aa)))))) (q (q (q (q (q (w 0x241ff412189ba 0x209c7a885a50edf 0x16f4517892f06da 0x183c29c82c103ea) (w 0x189c305857d0ae2 0x25544478983132a 0x4844cd892f8072 0x4864b0846b09ba)) (q (w 0x317413485cd1d1d 0x28ec33b863106ce 0x2f1401c89550ce2 0x13c427a8a1102ce) (w 0x1962508c9550072 0x2f764aa8dbd1c92 0x31964b0857b1815 0x90c444852f062d))) (q (q (w 0x223c29e888b186a 0x17f439b8434862f 0x169429683d50e6f 0x1e243098317144a) (w 0x7d413482630ce6 0x1134232829718ca 0xdbc33d8bb31082 0x2f744ca888f10a6)) (q (w 0x21f4508897b0af6 0x11ac090899b12aa 0x15ec66b836d12c2 0x266c43e8a1112f6) (w 0x25844aa846b0242 0x2554516899a8243 0x19cc3098316945b 0x210463281f504d2)))) (q (q (q (w 0x28b45ee836f1766 0x28444bd857b132a 0x214c4aa899b12c2 0x3ccc6eb4a2d82ee) (w 0x5dc0ba8a2d0b7a 0x2584508897b09f6 0x1cda0bbc9551336 0x184c14b87890a5a)) (q (w 0x98c3398853144a 0x31940fa826906da 0xdbc22684651082 0x16f449a8dd717ba) (w 0x25ec2bd8995111e 0x25544cd89611422 0x1b8a39bc17707aa 0x19ec22684650f12))) (q (q (w 0x28444bd88530486 0xf544aa89611336 0xdb439b888b02ee 0x28444bd857b19ae) (w 0x5de4cd896112aa 0x2224309852f1489 0xe1c24a8ba90c9e 0x14f4447888b0b52)) (q (w 0x241ea899b132a 0x25542de85c90802 0x26dc1c547378072 0x25544cd85c90e6e) (w 0x19d463c8658936f 0xe2c4bd86311d5e 0x28464aa861b1336 0x2102516c64f1335))))) (q (q (q (q (w 0x2bd442988890f3e 0x91c0fa8eaf1752 0x28b430986330cd6 0x14f44db8a11070e) (w 0x266c01c8995111e 0x222c2e485cb0b52 0x27fa3cfc9550b7a 0x21c44298395052e)) (q (w 0x223c61e852f1082 0x7d4444836f08fa 0x15c41c5897b18ce 0x1e7c2ad857b0afa) (w 0x172c2e485bd1116 0x25544cd812112c2 0x11c795479f82ee 0xcb42a385950182))) (q (q (w 0x1a8c4738783125a 0x17ec12187a50f42 0xd7c297825910a6 0x184c44581f50686) (w 0x2f2c51d8677111e 0x319c29d8889181e 0x15f42b88b8112f6 0x25544cd855b0af6)) (q (w 0x19dc13485ea925b 0x27fe4aa850d136f 0x193a4dbc9b712a9 0x390418b4a118cda) (w 0x184c1b78bb31082 0x26dc2748a110ce6 0x266c4ca89ff1702 0x2eca18bc85312aa)))) (q (q (q (w 0xc5c0fa897b1816 0x26de4cd895517ba 0x113466987890869 0x1e841ea89450bd2) (w 0x18c41b385ff0c36 0x26dc33886770c26 0x7d457a8841052e 0x223c5ee8853062e)) (q (w 0x5dc3cf892d132a 0x25544cd89610242 0x2ec4526417786da 0x2e9433683178bd2) (w 0x265425484910c9e 0x38121b3c9551336 0x19dc318826919a6 0x17a42f589550ce2))) (q (q (w 0x5dc4cd896106ce 0x1e2668c849086cf 0x2c3c3cfc6710c62 0x15ec0bb803912aa) (w 0x266c4b083670ae2 0x260c1ba8972925b 0x12a41c5841b0f12 0x15ec2be8571125a)) (q (w 0x258401c895506ce 0x260a1b3c1771336 0x3664cd895501b2 0x151426283991d8d) (w 0x18943db87550f56 0x163c52287810f0a 0x214c06c888f0a5e 0x18c425482b5187a)))))))) (q (q (q (q (q (q (q (w 0x7d444485390936 0x15ec2be85710716 0x25844aa865b0ab6 0x222c1ed899b0c82) (w 0x14bc53d8a4486eb 0x266c4ca888f07b6 0xe9c248462592aa 0x222463085530716)) (q (w 0xdd44ca853d0c4a 0x172c2e485bd1116 0x25844aa83670b52 0x5dc43e899b0242) (w 0x16f429e8c3486cf 0x14f41b78c0c86eb 0x2d6c2b886570456 0xd9c49785f506ea))) (q (q (w 0x25844aa899b02ee 0x3d8400283cc8923 0x12442d28677149a 0x8ac0fa826304d2) (w 0x195c1ba8b3116b6 0x255458585710c66 0xd9c49785f50072 0xdd64b081771336)) (q (w 0x104c20a861f18c5 0xe44aa859f16f2 0x346c68b43cd9336 0x184c0fa839504d2) (w 0x19dc3388a3b10e2 0x14bc09089551722 0x17d429d83cd1116 0xd9c49783751112)))) (q (q (q (w 0x12464b081771336 0x19c443886131419 0x124422687859722 0x222c444887d12aa) (w 0x17d41ba853b079a 0x5dc4cd8367125e 0x1e144aa449192c2 0xf34445888910fa)) (q (w 0x24bc2fa83750a76 0x25840bb899b06ce 0x266c248857d1732 0x29643b8449192c2) (w 0x2d943d188710c26 0xf6c297849109fa 0x21f409083cd1116 0x17d41ba853b1112))) (q (q (w 0x5dc4cd8367125e 0x2d64438449192c2 0x1e043db8545072a 0x29142c7855b0c26) (w 0x222c1ed852f0c4a 0x222424885a90b7a 0x21f41b3892f06ea 0xe44aa899b02ee)) (q (w 0x1a2a090c12112c2 0x53c40e4177807e 0x52439e843486cf 0xdd62788d1f07aa) (w 0x20aa248c5cb0cf5 0x1cf609086258116 0x17c23b8c63115bd 0x33641c547818af6))))) (q (q (q (q (w 0x266c4b0850d0a12 0x2494438478592aa 0x80441e80ed020a 0x1e4c17a81211056) (w 0xe5403d492d9336 0x25842bd85ea80f7 0x34c47a4492f9336 0x132c06982eb09d6)) (q (w 0xbae4aa866d09a2 0x4144448a6f1b81 0x24b6090882b125a 0x1fec2ab807b1111) (w 0x24b4420831905d2 0x8ac62782eb10e2 0x1e4c327866b125e 0x113423283c70fc2))) (q (q (w 0xe2c2bd89950f0a 0x1444284882b17ae 0x266c09089610a1a 0x34146eb407b92aa) (w 0x250c61c8bff03ea 0xe41c283870af6 0x266c57a807b12aa 0x27fc1c542e992c2)) (q (w 0x193c0fa86310b96 0x266c57a89551872 0x3c043ce42eb92c2 0x15c42f188890a76) (w 0xba41ba8c6705d6 0x1ec39e899b12c2 0x1134090882b12aa 0x2c2c3138a3e86eb)))) (q (q (q (w 0xf544448d0309e2 0x1adc4a284350f8a 0x11341ba88410a52 0x255439e899b12c2) (w 0x12dc090882b00f6 0x24d42e4824686eb 0x2c2c63085711662 0x13045c18438848f)) (q (w 0x1ad435b8749128a 0x2cfa35ac529020a 0x13c468f83d50292 0x24b62de8e4c8f0b) (w 0x13dc35d81490365 0x1db42a283d50ee6 0x14ec496888b0a5e 0x156c3c28c67111e))) (q (q (w 0x1ad442082e905d6 0xdd41238889072a 0x266c4b08039096e 0x20ac4aa807b0e7a) (w 0x1e7463142478242 0x28ec0fa82691332 0xe2c29d85c90cee 0x352c444847d18ce)) (q (w 0x1cf401c82eb0ae2 0x266c4b08af500f6 0x9a449742e992aa 0x30e40fa85cb0cee) (w 0x258457a82e90af6 0x21c403d89551336 0xf5421c42e9848e 0x52426884f7071a)))))) (q (q (q (q (q (w 0x25140c981b301da 0xbae3d287a10d76 0x2224297893f1115 0x25542fd852d186a) (w 0x25521bac99b12c2 0x312c4d746b594ee 0xd7c61a81f51112 0x14b44cd896112aa)) (q (w 0x139c5fc85fe8ee7 0x11ac51b8a4089cf 0x1dcc0fa85fb063a 0x139c14b885306be) (w 0xbac174884105ea 0x184c39e81211056 0x1ad4313888f0c66 0x255403d824710e2))) (q (q (w 0x31c444542e99336 0x222429d892d08d6 0x195c749857b1a96 0x20ac17589610072) (w 0x223c309873d0242 0x91c43886b50c4e 0x139e4cd895500f6 0xe2c235873706e9)) (q (w 0xba433b85c9178a 0x189c44784e70c9a 0xbac35a86130c62 0x258401c824710e2) (w 0x255403d873d1336 0x311a123c1211056 0x7443fd42e98b96 0x15f465d42eb9056)))) (q (q (q (w 0x7d46de8d2a86eb 0x2f5c17482eb06ea 0x266c0908961048e 0x210203dc07b12aa) (w 0x20ac57a873d0a52 0x91e4cd89610242 0x24d443e83db1115 0x25143e28439089a)) (q (w 0x25541ca82470d6e 0x25842be807b0e7a 0x312c29e42479336 0x139e2be899515fa) (w 0x139c43882471111 0x91e4aa89611336 0xf6c0c989970871 0x21f4420888b01e6))) (q (q (w 0xc745d287fb071a 0x312c54f86570c62 0x2bd403d873d048e 0x15f44ca81211056) (w 0x91e4aa899b12c2 0x4844b0837505d5 0x17c2123c2471336 0x15ec2328ecb1c8a)) (q (w 0x266c4b08955173e 0xbac5eb8919048e 0xba40fa46b58242 0xba473f81f48e6f) (w 0x25545eb82eb0d6a 0x91c4cd812112c2 0x1acc2978b608d6b 0xf6c487888f0b52))))) (q (q (q (q (w 0x222c4298e110cf2 0x36f45ab8c3d06c6 0x15c4174888903ea 0x1cf44cd896112aa) (w 0x48441586b5048e 0x1cda3b9c07b10fa 0x25844aa87730bce 0x7a22f3c2471336)) (q (w 0x5fc2c7859517a6 0x2cfc297877f0732 0x56c44786b316ba 0x214c1ed80d9126e) (w 0x2d5c61e888b0a72 0x255432d81f31b7a 0x20ac35a873d0bae 0x179c03d887d0242))) (q (q (w 0x266c4b085711112 0x21c43cf8af081b3 0x222c1ed852f0eda 0x2c3c447853b079a) (w 0x222406c81f50b96 0x25542ad857b0ae2 0x1cf44cd89610072 0xe603d887d048e)) (q (w 0x3662388ba510e1 0x21f459f838d098a 0x266c01c8995111e 0x6cc359898f12aa) (w 0x1cf403d85e71366 0x5fe090882b0d6a 0xf541ed8c2b1115 0x2554327863102fe)))) (q (q (q (w 0xe403d887d1336 0xbd414b8a3082ff 0x19643fd884110a6 0x36f47658c39187a) (w 0x2654447817f03ea 0x1cf44cd89550072 0x48441586b5048e 0xf544e58ad08073)) (q (w 0x263c2de81b70ce6 0x6cc5ae86b31116 0x28b42bd8b9f1366 0x1cf44cd896112aa) (w 0x21f4090882b0d6a 0x5fe01c84fd00f6 0x26cc7a88b5d1115 0x1cf44b08b9f0716))) (q (q (w 0x21f4090882b0d6a 0xe431884fd00f6 0x266c0bf863303ea 0x1e8a090c24712aa) (w 0x390429683d501b2 0x21f44a083cd1762 0x18c430984fd00f6 0x18cc0fa80390cd6)) (q (w 0x5fc313888f048e 0x266c090857b12aa 0xc5c5d240d992c2 0x14bc3d1847110e2) (w 0x18c43098c351112 0x15ec447866d0cd6 0x189c29e89610242 0xf6c4cd895502fe))))))) (q (q (q (q (q (q (w 0xe427e80d91116 0xe6037807b10fa 0x218c5098cdf03e9 0x2c2c63084e70c66) (w 0x311431981f480df 0x17a432b864f0b96 0x15f42e581f480f7 0x3da403d40d980f6)) (q (w 0x19e47a9831e8243 0xdbc1c586310ca6 0x2642238b6707da 0xbd448c8a9c82ff) (w 0x245454042478072 0xd04350895f18d6 0x17c03a88770f9e 0x298c18bc3ed12ba))) (q (q (w 0xfb42128b9f1232 0x91c32986310716 0x9ac14080390562 0x98c4b9853b144a) (w 0x48462e817f0bde 0x1ec2bd857d01b2 0xdac1598316863f 0x10945cf891914c6)) (q (w 0xe4318838b07da 0x1e40d9431792e6 0xc5c12386528733 0x28941358281063e) (w 0x17bc13189730a76 0x48462e800b02fe 0x1ec2bd857d01b2 0x105404e844682ff)))) (q (q (q (w 0x18c41c5836f048f 0x242bd86730cee 0x21544bb8838862f 0x1eec1c5431f9b8e) (w 0x1d433986770c62 0xe43e7895f063e 0xa040bf83170af6 0x25cc29d8a2500f6)) (q (w 0x17bc090826318ba 0x91c1c5431781b2 0x19cc33b863106da 0x15ec0bf8009062e) (w 0x31742f7828100f6 0x2ba20bfc0d90242 0x18c41c58247882a 0x1ec2bd86730cee))) (q (q (w 0x3640908c5d02fe 0x486238820481b3 0x1ca455b8075098d 0xdf20bfc0391056) (w 0x1cc7ac870d03b2 0x133c076817f038a 0x1c145cf84a905ca 0xb2417a80390cea)) (q (w 0x179431986530626 0x16f42bd85c90716 0x1ec06c8e7f1af2 0x5fe4bd867480e7) (w 0x10ec47780731c91 0x18cc32982c902fe 0x1ce03d857b01b2 0x130203dc039098d))))) (q (q (q (q (w 0x25ec0b940d988e2 0x1d403d41738716 0x1be0378072840b 0x2464039c0391385) (w 0xb9603784610686 0xb9417a8cc71425 0x1ef440a42e580de 0x3d6218bc03910a6)) (q (w 0x172c52643cd8072 0x1dc4509443b88ba 0x7d22f3c45d149a 0x2954509443b8876) (w 0xb9421d46b588ba 0x314c50942e580de 0x2352172c06f05ca 0x2b1c428443b9366))) (q (q (w 0x18cc16486528e0b 0x1c1640987048e53 0x10ec07684cf0fed 0x194c254831b0626) (w 0x1ca435a817f0cea 0xb94319882b1426 0x118448c845d0072 0xd0c03942e580de)) (q (w 0x15f456286588877 0x1ad6337866d1802 0x27ba394ca43111d 0x1ca44c182f51622) (w 0x25ec0eb887d02a2 0x1f84420881510a6 0x1ad41b2835f0072 0xdbc22e83430cda)))) (q (q (q (w 0x29322f3c5e708c2 0x3894553466d8b7a 0x1ad22f3c5e70d6b 0x1bc17285e709fa) (w 0x167c2098b2a80df 0x3d4413286768bcf 0x218a35ac5cb144a 0x3d643c8472980de)) (q (w 0xe4c2a2473d8bc2 0x2a744e086428edb 0xe445f46438f9e 0x1dce01c87ca8ee3) (w 0xe443b478593f6 0x1e7e01c85d08f3b 0x74455147a1852e 0x1e963a584c08f47))) (q (q (w 0x240a3ddce130cc9 0x1d2c3ce47f78072 0x6d425f84389027 0x34bc3e5492d8e76) (w 0x13147688e94925f 0xe3c4c7850109fe 0x1d8c3e58aab072e 0x6d21c7c47107b6)) (q (w 0x10c426047638116 0x1f1a4a1c4c5036a 0xf6c39a49558072 0x25764a287ce8e6b) (w 0x1f3a4b0c4610bdd 0x1a843ce4997950a 0x17c24dbc18b1337 0x118c05b49ef8aea)))))) (q (q (q (q (q (w 0x3740ce49ff80da 0x284601383d2941b 0xa1a516c0d70015 0x1f3a143c1f103e6) (w 0x1a043dd4a318f06 0x239c3e747bb8b56 0xe44bb4a378a8e 0x11241f48d0c92ef)) (q (w 0x2a72520c8f5088e 0x7cc72f4a458d12 0x29be16b856e94ab 0x232e2f4855b1195) (w 0x7c42de84e71b11 0x3a4a53bc53d0a76 0x25c2244a7b93ce 0x265e1ed8996950b))) (q (q (w 0x3612553cd9f0365 0xe433e4ab787de 0x2b1e1ed84c4958b 0x110a568ce130cd1) (w 0x8fc4fa4adf882a 0x6cc1988041001e 0x253c43b86a111aa 0x25743c74b118f96)) (q (w 0x11442278722967f 0x122c24482b096b3 0x2d861a4895496bb 0x2aa443b4b6583ae) (w 0xe43e64aa9872a 0x2b461a58ad08f9b 0x13d25b3c7410361 0x16525b5c4f116d6)))) (q (q (q (w 0xbfc42d4a319462 0x2e4601c8a9c9707 0x2e66441815b10b1 0x28c2577caef0cf9) (w 0x2f161218a318072 0x22fa5e9c0390425 0x254459c4bdd852e 0x2ce6340887692a3)) (q (w 0x25ba5fcc46b0989 0x127423d4bff8072 0x2c52216c42d0982 0x9942d0447b8b7e) (w 0x367c487449d8cee 0xcbc1a28692921f 0x39ca58ac1af1c06 0x2c5446a85d11bee))) (q (q (w 0xe433e86a312ea 0x30062d58da2962b 0x284c4bd8c7b145d 0xfd471f4c0b88ba) (w 0x2f3e2098bce981f 0x1342365c0cf0d95 0xc40a14ae395c6 0x2d4e0f18b529857)) (q (w 0x30f671d822f1269 0x10f2622c1151c9d 0x5a40cd443d80ae 0x312e22689d0988f) (w 0x1382627c08b0871 0xc6c66e4c5380f2 0x2b5e0e98ad698c7 0xa26136867b0511))))) (q (q (q (q (w 0x14aa33dc0391551 0x26bc444452b8072 0x3661ca80d8935f 0x176a0dec1bd1031) (w 0x2aa601c888d1dc6 0x194c632c4ab092d 0x31ae1f985a498cf 0x2b62638ca3d1061)) (q (w 0x7245eb891902da 0x31ee045882c98f3 0x2462654cd6b1119 0x14f265dc1c9015a) (w 0x331e3778a6107f2 0xee00280630075 0x69c3f081cf18a5 0x56c36781b280c7))) (q (q (w 0x335e5a485cc8d9f 0x37e266cc3c319cd 0x195a189c3130c56 0x147914cdd8632) (w 0x112c209844899cf 0x345e270882a9a0b 0x2c324a8c9510b31 0x3742586c2151df2)) (q (w 0xc646154d198072 0x31b62868c6c9857 0x5fe1c3863102fd 0x346e1c3847d1a3d) (w 0x22ca037c42700dd 0x3c445eb4d2f812a 0x35ae313860a9a63 0x32e2486c24d1219)))) (q (q (q (w 0x1a0c6174d9f8a1a 0x368e344837a985f 0x388211bc283046d 0x10846594dbd83be) (w 0x37064d08f3c9967 0xea4d0c9a11e85 0xe1c64b403b83de 0x2c4e1c38b12992f)) (q (w 0x22d24a4c6811291 0x1a0454648b5839a 0x1a26344869e8d03 0xda342c68511e5) (w 0x172433b4037870e 0x23ce0f18d948d3f 0xdea343c6871195 0x1ac4386837b8072))) (q (q (w 0x1a0c56848cb8326 0xde23280368d07 0x2c62546c1151855 0x23040d94ad18232) (w 0x31c09548c180f2 0x2b0c66b89de818f 0xbfc41049df96b6 0x2c665fe84349587)) (q (w 0x34725fec543073d 0x1469c4c2b91ea 0x335e53886ef075a 0x33064568cc1088d) (w 0xff21a6c34d1355 0x26bc51b49ab8826 0x244a51bc889111e 0x183a69cc05300ae))))))))) (q (q (q (q (q (q (q (q (w 0x18a41f2437f86fe 0x19a650b866887cb 0x17a250bc5d51655 0x16fc2f385ef1daa) (w 0x1340d245e78ed2 0x67a0c0c1850302 0x56c426426f84de 0x2b1a6cac82510c2)) (q (w 0x37341294ac782b6 0x24dc77b81b29b8f 0x12341568610926f 0x23de1e988f69b9b) (w 0x265a6e8c0530309 0x21f4431888b1dc6 0xadc15040a18142 0x2f5a150c2e305c2))) (q (q (w 0x33a24cbc1c90342 0x264c4468891117a 0x33a656188349327 0x228a5c1cb831071) (w 0x20d26fcc84705fe 0x2de26c0c82d1b02 0x1df44954e058bce 0x38441388b0e9257)) (q (w 0x388617f8c2e9c27 0x21a26dfcdbf1055 0x36a711c8310116 0xd5442e4e3f821e) (w 0x34aa40fc81f101a 0x6040cf4e4d8c5e 0x393e1ca81b08303 0x1c4e27b871309f5)))) (q (q (q (w 0x169a56ec34b15b9 0x3c1a72fc59f148e 0xe45ee4e7387ee 0x3abe1b789189d1f) (w 0x21a2765cd490985 0x4144164ed59dbe 0x75c3f04edf9086 0xfec5ec41d7902a)) (q (w 0x14dc57e8e5e97b3 0x187e2df861e9def 0x4fa69fc62b1a7d 0x397a0f0c02f03c2) (w 0x3cdc6504ef99a7e 0xe2a780c3a11426 0x24ea34fcb9f0d3e 0x3746234f238822))) (q (q (w 0x3cae07685d0988f 0x1dca799c8131999 0x153c3034f3792fa 0x46418c84d1099e) (w 0xe540828a788a9f 0x2114511889e9e7b 0x3d0e01c8aaa9447 0x1f3a77dc0391df5)) (q (w 0x3d364738f498072 0x4fa7a8c3db0869 0x2032165c1450596 0x364c428814f1b3a) (w 0x2036350892c829f 0x1092496c243133d 0x382c0fa4d9d80ae 0xde46d18df89ea7))))) (q (q (q (q (w 0x73440d4f678072 0x203476c4f699062 0x22c1ed87730f3a 0x3b6622985de901b) (w 0xd2423587f10dfd 0x21dc3aa815111ca 0x23bc65b895a8fe3 0x23be52e801891cb)) (q (w 0x1a4a614c5f51851 0x32de17b82fb1c6a 0x3db612080830dc1 0x163a14ac0ff0529) (w 0x151a7b7c407081e 0x127210dc21f0436 0xe2423d449d8b8a 0xe2c509878088f7))) (q (q (w 0x183c62b86528f03 0x284c48986290906 0x2d7a62bc3f508ba 0x2d7e70889831c16) (w 0x2cf27b8c5371e49 0x38e26d7c47f1b5e 0x2f2c2f34e398a26 0x1c3416b870a8bcf)) (q (w 0x90c7ac821312de 0x75440a42138696 0x14bc42a41d58ff6 0x27c4422496f90ae) (w 0x3dce12188fc93e3 0x6ca4aec03912b9 0x2f1a7bac1491336 0x2f1e01c867d0d76)))) (q (q (q (w 0x2d7a7bbc99b0369 0x2e5c5bc4b5f9c26 0x12f41704b978b7a 0x14d43b382f911be) (w 0x1bdc3e788e70a8e 0x24042d342f98cfa 0x74c41844bd8b3e 0x19b449a49018fce)) (q (w 0x159420d84f09ef3 0x11a66d5848908d2 0x18407482cf0341 0x3d446c40e98012) (w 0x22be2ad88ae8acb 0x3dee238815b0989 0x102c12f872f07c5 0x3df603c80ba8e5f))) (q (q (w 0x20cc43c87a31005 0x226c1aa88168f47 0x20ce4fc8d809007 0x21e63f380791061) (w 0x1cf26bacd7510ed 0x36064468039117a 0x1c73f89830565 0x3e065c688929eff)) (q (w 0x56c45f4f8390a6 0x2e3477a8887106e 0x3e161f581c2917f 0x7bc1b489971f05) (w 0x24647c145838b06 0x160e2c185ef169a 0x160a7c3cf7d0cf9 0x105c20984191d36)))))) (q (q (q (q (q (w 0x21622c1c38507d2 0x284c48c88bf0e7a 0x2ba4278844d08b6 0x18145848f850b06) (w 0x195c32986070ab6 0x141b780390546 0x4541798f7f051a 0x160e1c4836b0632)) (q (w 0x160c15982c70ca5 0xc6408a82f3000e 0x7247c1458386d6 0x18a41c583d1028a) (w 0x195c32982c70566 0xbcc7bf80070b06 0x160e1b58319022a 0x512123c41b048d))) (q (q (w 0x147c1e88a8d032a 0x12bc18c81150716 0x160c12386570ca6 0x4541b582f31efe) (w 0x12cc1c541958632 0x50c2c1c7930ca6 0xc6408a8b0d1a0a 0xa4104820f0042)) (q (w 0x214a010c1950036 0x37dc551414386d6 0x6541b7882a832b 0xc2451e83470d26) (w 0xe43fd888d060a 0x21c40a18b91001a 0x1c5c3ce86a10042 0x32d20cac0390cfa)))) (q (q (q (w 0xbd454e42098ae2 0x18a430743058072 0xbb4682838b0906 0x32d42bb83b1003e) (w 0xbd4344888c85db 0x182401082eb05e6 0xfa457484f1089a 0x2c241768afb048e)) (q (w 0x83c2ad82090aee 0x138a123ccb506de 0x200448082f501ea 0x1cf43298aeb1062) (w 0xe40038871147e 0x2a6c22680750ab6 0x300c47580950412 0x287404d8f2d19a2))) (q (q (w 0x32d42bb836b0762 0x2f8458482470a7a 0x91c29e8a1d003e 0x224a123cb090762) (w 0x1c5c0a182ed9866 0x156c01c85e10f32 0x223401082eb196a 0xc26104836f1306)) (q (w 0x1a22303c36f05d5 0x32d42ad830905ea 0xbca184c0210c0e 0x2744329801f0c0a) (w 0xc22302cb09041e 0x90c42746899896 0x9ec48b81931502 0x23443448075012a))))) (q (q (q (q (w 0xbd477f870d0d62 0xc2422689310c0a 0xec4107887b06d6 0x91c61180210c0e) (w 0x2232184c209111a 0x3b461b46058e7a 0x19043d1818b0942 0x364c5d08eee8d13)) (q (w 0x34d43f746898d12 0x16e43c586d50d12 0x176c1a385a9081e 0x1e444fd81431866) (w 0xd0c15e86a10e2e 0x3d643e58a9d060a 0x15dc51e879d0cfa 0x2c2429e85890a5a))) (q (q (w 0xdbc01082eb0c0a 0x308c1b5820f0612 0x82465a855b048e 0x826104888d0072) (w 0x201c41b8eef1545 0xc2621382e4848f 0x279c17989831961 0x34bc1448ac9003e)) (q (w 0x1e041d2857b1166 0xdac0038c9f0716 0x82457483f51676 0x3bd44ab88a08513) (w 0x28122dcc89b114e 0x30cc0a14605803e 0xe42dc867d0e2e 0xf54010860706d6)))) (q (q (q (w 0xc241048ae907ea 0xfd41448539194a 0x50e1b7820915d2 0x221c41b8565100d) (w 0x8241a587c68413 0x50c1b7830910a6 0xdac43880210c0e 0x2e420a1cf310072)) (q (w 0x1942144c0210c0e 0x2e7c71286790bc6 0x2e3440a83431126 0x214c3f08b650f8e) (w 0xa2417a845d08c2 0x50c1b580210c0e 0x3cc40ca41438072 0x8430341438286))) (q (q (w 0xc4475240218286 0x2bc66588f48287 0x31340fa419580d6 0xdbc5eb8143032a) (w 0x7247578095005e 0x284c78d4195822a 0xe9401883d28513 0x48e0918a6c8063)) (q (w 0x16920cac1950c0d 0x29422b2c3f91902 0x17a2dcc0d3019e 0x298c1f680651902) (w 0x8cc6b340658122 0x8d42c345e38aaa 0x128c33143d187a2 0x2d1c391861d0e32))))))) (q (q (q (q (q (q (w 0x3d643df870d06ee 0x3d643c885db0ace 0x187623086048c0f 0x183a328cddb0b41) (w 0x71a331ccab1516 0xe2a33cc165011e 0xeb4472467d9a0a 0x284a3c0c0190d13)) (q (w 0x1e0600c8781169e 0x18a4267837f0ca5 0x2ac4129437f88fe 0x1e2e22c8dff07d6) (w 0x321a3ccc57d19c1 0x77c33c47a3870e 0x11fc1d6867c8f97 0x322c26543ad965e))) (q (q (w 0x132c2a68ce28cfb 0x20042a68dcc9003 0xa8c70048018996 0x222c46b8862900f) (w 0x13fc2368aaa909f 0x22fe6078ee4914f 0x1f3c26387831cd1 0x1f3e2888d84898f)) (q (w 0x23461af85cb0ced 0x55446a80bf0989 0x3e1a43bc8770eaa 0x103c47d48d78072) (w 0x166e2cd867691f7 0x19b2480ce07145d 0xe44cf49179bae 0x11cc07e89429263)))) (q (q (q (w 0x267e48b8e3a9287 0x259a4e8c3a31a51 0xc9c2e84a0592ba 0x174601c88d51386) (w 0xb2216c7470859 0x247a016c30d09b2 0xe446f430d870a 0x1d1e0ad81b489b3)) (q (w 0x11ac27b83d50655 0x1eea195cf110a22 0xe1c78047bb8c2a 0x237e1a18c5491ab) (w 0x386248fc70d1b45 0x21ec44749c38b52 0x3a60748dbc90f7 0x2afa536c37f0715))) (q (q (w 0x116c6828a8180da 0xe2c1d08a849517 0x1a944474a8591ea 0x2a362d486828d4b) (w 0x21c24d8c9b1111d 0xe3472d4a9d88e2 0x1846308888e9547 0x16141c383c90511)) (q (w 0x17bc5d98a4c8b0b 0x14b42fc86109557 0x275c71345f988d6 0x2b265ef888e957f) (w 0x1d1a49ec93d111d 0x6458747478116 0x2bee37b8ac495d7 0x328c4474b0d85c6))))) (q (q (q (q (w 0x241c7b487c6961f 0x7d23e3c03910b2 0x51a483ccdf1d56 0x2d3e1e885870466) (w 0x1e442b384510bc1 0x2a9a228c0391eb2 0x1fea553c0390116 0xc6c63940f981f2)) (q (w 0xdde01c837696cb 0x2e5239ec0390e79 0x163a135c26b04d2 0x35bc44e465f8cbe) (w 0x11c430a89029743 0x56c59649038072 0x14042d98932965b 0xf7426245b38072))) (q (q (w 0x5544a143dd82b2 0x250e5ba84349267 0x2dd61fb8c031de5 0x2bba5efc0391e55) (w 0xe45ee829704ee 0x26364c6888e95df 0x195a5eec5371a7d 0x12244474c23987e)) (q (w 0xace2fa82b28913 0x223a151c2a3111d 0x18ac44742a98552 0x18be317888e8c57) (w 0x223a306c60d111d 0x183c447460b8c16 0x14de29b888e8c1f 0x223a31ec5f50c79)))) (q (q (q (w 0x17d429e491b9236 0x1826304888e8a7b 0xdf2301c603111d 0x17d4158437d8072) (w 0x125e2fa84968563 0x223a313c627111d 0xe4324462d8c5a 0x192e01c864a8c93)) (q (w 0x191a322c0390c89 0x11fc44746478072 0x120e241888e88ff 0x1252243c487111d) (w 0x17d424c44958bea 0x123e247888e8933 0x177a246c48d111d 0xe42ed45df8072))) (q (q (w 0x199601c86648bb7 0x223a333c0390ccd 0xab444746298c52 0xaae155888e855b) (w 0x17821bcc03906f1 0xe427145e18072 0x1d762fa875c89c7 0x28fa52eca5d111d)) (q (w 0x17d429d4a3f8bea 0x29d62fa8a748a77 0x1c5254cca99111d 0x2edc44747158072) (w 0x2e4e2fa8b92976f 0x223a5d2c5f51749 0x2ef44474b499692 0x233e467888e977b)))))) (q (q (q (q (q (w 0x2e6a38cc0390e31 0x2e8c4474b9b8072 0x2eee01c8bba9747 0x223a54bca97111d) (w 0x2ca44474b3d967a 0x309e2fa8c269653 0x223a5d6cbad111d 0x2ee44474c15982a)) (q (w 0x2e9e2fa8ba69773 0x223a5f5c5f517d5 0x2fc44474c379922 0x30fe64c888e97e3) (w 0x1f42625c5f518fd 0x17d465c47d18072 0x31a62fa8c6898ab 0x1b6a618cc31111d))) (q (q (w 0x276c44746db8072 0xae015888e93b7 0x223a5b7cb6f111d 0x1ecc4474c7f9a0e) (w 0x30962fa8c248f67 0x18e2110c5f50441 0x17d427546398bea 0x23a601c88e889d7)) (q (w 0x223a408c811111d 0x18fc447498b9316 0x1ee63dc888e8c7f 0x35ea59bcb37111d) (w 0x25cc4474c878bea 0x249e493888e92e7 0x36225e1cbc3111d 0x17d431d4c8b8bea)))) (q (q (q (w 0x25ae4b5888e8c77 0x223a37fc0390dfd 0x36ac4474a6994d2 0x2a4e549888e9923) (w 0x15b264ccdb1111d 0x3844447456d8072 0x260e4c1888e9947 0x223a652ce57111d)) (q (w 0x2c0c4474cab9caa 0x32c6700888e9607 0x188a65ace29111d 0xe40f546238072) (w 0x32e667a888e83d7 0x255a665cde7111d 0x378c44749578072 0x338601c8e8899a3))) (q (q (w 0x149a4dac0391369 0x99c44745278072 0x290e01c8a4284cf 0x329a114c5f50451) (w 0x3bac4474ca78bea 0x325e64b888e99c7 0x223a67acf3b111d 0x3c344474c439886)) (q (w 0x34a62fa8f189a0f 0x32ca46cc03911b1 0x17d46cf4cb38bea 0x35962fa8d649a6b) (w 0x223a6b7c5f51e5d 0x644474d7b9e4a 0x1b8601c86e08033 0x223a476c8ed111d))))) (q (q (q (q (w 0x22ac4474d859d52 0x1c4601c87109157 0x31426c4cf4b111d 0xe425a4c518bea) (w 0xb362fa82cc896b 0x363a05dc0390175 0xe418f4d8f8072 0x1e262fa8788863f)) (q (w 0x223a3e1c7c3111d 0x26544474d6b9ad6 0x35fe2fa8d7e932b 0x2c4245ac0391169) (w 0xe43de4b118072 0x22e645c888e8f7b 0x29da1c7c039071d 0xe459f4a778bea))) (q (q (w 0xc4e189888e967f 0x319a4efc9df111d 0x17d46364c678bea 0xe42fa8a3698db) (w 0x24be01c892e946f 0x2302663c5f5198d 0x17d463248c18072 0xd3601c834c98cb)) (q (w 0x223a1f2c3e5111d 0x17d43894c939926 0x364e709888e8e27 0x223a6cfcf53111d) (w 0x3bdc44748ef91de 0x36c6726888e9b57 0x190a69fcd3f111d 0xe456e46438072)))) (q (q (q (w 0x36f601c8ed895bb 0x19a26ebc0391cf9 0xe448746698072 0x376e705888e921f) (w 0x223a5eccbd9111d 0x37344474c5798ae 0xe43f8888e9b9b 0x288e01c8a228fe3)) (q (w 0x3db26f1cef9111d 0x1e044474de78072 0x82601c82088f03 0x223a6ffce39111d) (w 0xe44964807900e 0x38067b8888e925b 0x213a331c663111d 0xe4419484f8072))) (q (q (w 0xeb61d6888e9067 0x223a5afcb5f111d 0x36bc447437f86fe 0x382e79c888e9b5f) (w 0x3df225ec0390979 0x11a44474e118072 0x181e01c860688d3 0x223a109c0390425)) (q (w 0xe445347a38f46 0xe42fa8d74914f 0x2006400888e8beb 0x21da263c039098d) (w 0xe417c48778072 0xe601c86e485f3 0x223a372ce3d111d 0x29b44474b5596aa)))))))) (q (q (q (q (q (q (q (w 0x2bae575888e94db 0x223a483c907111d 0x2f744474d759d62 0x2f762a78656911f) (w 0x278a709c34900e5 0x185432349e383de 0x389630986669c33 0x18da384c0590e11)) (q (w 0x18de33b86750b92 0x37ae7a4852f1bd5 0x2b12714c34b0cc9 0x14e45814e3992f2) (w 0x23a442a4e3d8626 0x26b46964e4d90ae 0x177a72ac82d105e 0x6140d04e579382))) (q (q (w 0x25b40da40c98192 0x25b62ae8b04830b 0x33662ef8cd90bb5 0x215c42a8ed71071) (w 0x39f63d484a09cd3 0x375a744c2fd0f41 0x21c0da4e9b852e 0x3aae1a189549d53)) (q (w 0x14345f54eb18cee 0x1992286c38907de 0x3b6630a87071e46 0x3722258c4b10281) (w 0x372605680af19a6 0x182a772c26906d1 0x5244db4eeb88d6 0x21c41c68ba49de7)))) (q (q (q (w 0x25cc1348e069def 0x3be62e58e079b26 0x216c1b688d71069 0x22c440e87e916c2) (w 0x2ecc288828103ae 0xdea40ec97b0b96 0xba40eb8f0d8686 0x207433b8c5d19a6)) (q (w 0x2b1438b85cb1652 0x25da40ec5cb1c0e 0x11942f94e0780fa 0x17ce182865688cb) (w 0x25ec2bd846503ae 0x290a78cc5110b96 0xb5c2fe4f238292 0x215c4b78b0500e6))) (q (q (w 0x1f344eb87b710aa 0x17fc0a484f89e4b 0x3c9227cc2971486 0x173420984f903ae) (w 0x275c30982e918ba 0x15ec5c0855b0f9a 0x39d4132853b144a 0x23442e586770686)) (q (w 0x3c644a58631103a 0x3c6433b82690bd6 0x33cc44a44138b96 0xa5c1968bd3141e) (w 0x2b1437b86a310a6 0xd7c1a1853b1a52 0x13e640e8413190e 0x1c5c50782ff06ed))))) (q (q (q (q (w 0x2b1414b86a3065a 0x104c643835f0686 0x321c1af8853103a 0xdc22ffc81d0826) (w 0xb542098c8706be 0x385442d48d1903a 0x35241be88c90e1a 0x5240dc81c10282)) (q (w 0x7cc19088d11a3e 0xd7c1a181ef05aa 0xe2c25584b30c26 0x172c4808bb31a6a) (w 0x104c64382690bfe 0x3c8c68f41b9903a 0x1fca464c2d51706 0x5240e08a4303c2))) (q (q (w 0x2f5c0b98d1f0016 0x132c46481b903ae 0x24041c584b30956 0x16942d083fb0a9a) (w 0x13e45d985eb0bfe 0xd7c1b2826904ca 0x104c69a8c870686 0x1e7a0b9c5cb103a)) (q (w 0x104e07681b99452 0x321c5c98365170d 0x24ba259c3870b96 0x6e442984bb052e) (w 0x6e643888910e32 0x252c27e876b10a5 0x35140eb828112c2 0x6e430981730b96)))) (q (q (q (w 0x322a0dcc1730966 0x71a259c1f306be 0x25846b1875d0826 0x168421e837103ae) (w 0x9a413289cb18ba 0xb540dc8c8706ca 0x172c25981c902e6 0xf1c69088888373)) (q (w 0x17a41c58e0700fa 0x1ed4323855b0fc2 0x104e56287cd12f2 0x222421ec07512ed) (w 0x29245d8844909f3 0x104c431838b1426 0x172c339862d0c26 0x19dc28a88910372))) (q (q (w 0x172c55544138b96 0x104e20981d68bd7 0x104e20982810bd5 0x183c06884b103a9) (w 0x18b433884a90cc6 0xc840eb8d0919a6 0x6e4209835f06ca 0x172c0f781f305aa)) (q (w 0x72468a41b98392 0x34240ea8cd30226 0xd942e581d717ae 0xb540f781f30642) (w 0xa2c5d88a868643 0x284c53589190bd2 0x643c0862d0502 0x321c33b86731556)))))) (q (q (q (q (q (w 0x5cc0dc83210b96 0x1fc20dcc2d512fe 0x21f440a88891a22 0x364c57584fd10e2) (w 0xc8643187cd0f6e 0x290c78e8bd3195d 0x214c190853b052e 0x75c4b08ac50d46)) (q (w 0x39d41a181730b96 0x6e41af826906ca 0x214c4f586768643 0x267c4b08bd706da) (w 0x5cc19081d70502 0x15ec23244138b96 0x11945cf82e888cb 0x2e7443844658b96))) (q (q (w 0x24bc5d38a9c8963 0x19cc3098e071112 0xa5c1748b9f0e52 0xdb43f0887d10a6) (w 0x25cc20984651232 0x5cc0dc85cb0642 0xc860f78d968373 0x104e1748491173d)) (q (w 0x2224502878f1ded 0x3d244a2887d1116 0x172c4b9853b172e 0x1ca4213851306ca) (w 0x8440028d6288cb 0x2e7c29e8e2f1c82 0x11342328b5b0642 0xb5439484270826)))) (q (q (q (w 0x172c4b9817303de 0x25da209c2e906ca 0x6e446e446580f2 0x3d342a344138826) (w 0x203c709884c8923 0x17ae1a48a428af7 0x1ea43bd8a6f0941 0xbdc17d86c50d36)) (q (w 0x175c331cb910bff 0x1edc0dc82590cb6 0x2de23b5c7cd13ae 0x1f9235ac6b500de) (w 0x18c439485cd1c0e 0x14bc4b7835f0ce6 0x1ad432085cb0ed6 0x10ea3b5c1730a76))) (q (q (w 0x172c64384b31706 0x268c258882c8877 0x21fc7a18aa508d6 0x2e4417e87fd0e52) (w 0x205c1af867709fa 0x1ad43b58855112a 0xb543b9898f0876 0x5cc20981b90b96)) (q (w 0x17ac40b443b8a76 0x39c2ff44b19d0a 0xbfc0a88239144a 0xd243de8a19065a) (w 0x6e412c865b0bae 0x1a8c38b82970a76 0x1f344eb87b7158a 0x5cc209843b0962))))) (q (q (q (q (w 0x1dae297881881cf 0x321c30986b50379 0x17fa0dec5cb0ce6 0x1cc51282ff0ed6) (w 0x39c0de834304ca 0x1f343db89d70962 0x175c29d843b052e 0x104c0dc82590cb6)) (q (w 0x2eac19040e782e6 0x172c3398c870c26 0x1c5c4bf8316837b 0xa5c0de8e75158a) (w 0x104c0dc82d50646 0x6f63e689d701ce 0x14f47bc8b870ced 0x172c19085711cea))) (q (q (w 0xc865e6887c862f 0xc5c25981bd10a5 0x5cc2e582d501ce 0x2e0c5c840e78826) (w 0x6e44aa417385aa 0xc5e17a8982837b 0x6f41a189730d71 0x6e45c880e70b96)) (q (w 0x7247248d5881cf 0x3d0c44541b9806a 0xaa430741bd90c6 0x19ac0de846b08e2) (w 0x21f427e81b90b7a 0xd45f688710a22 0xbac0e48919173e 0x161405385f08373)))) (q (q (q (w 0x2724067819b0d1a 0x100c0fa8d5d0596 0x1c2de85cb0cde 0x144c66985110012) (w 0x145401a8bed01ba 0x357a053cb9f1b4e 0x17a46b082810de2 0x369c0538e5912c2)) (q (w 0x24646698b9f0392 0x6e417580dd0a26 0xa0403580b6814f 0xa0c2bf85f0819f) (w 0xd405380cf03ea 0x24641758b9f19a6 0x29e5eb85130392 0x65c0308db7027d))) (q (q (w 0x45c4ac8dd08373 0xd8c07182cb0336 0x1bb4479828303ea 0xd406785110372) (w 0x246466981c905d6 0x144c28a80a70716 0x179450841b997ae 0xb2c6ac8e490256)) (q (w 0x29c14181f51cd6 0x7245eb8035019e 0x6f600f800a819f 0x2d40cb8061027e) (w 0x7240dc80cf0dda 0x246466982eb006a 0x144c28a80a70716 0x20b2053c82b17ae))))))) (q (q (q (q (q (w 0x33e0fb820117b6 0x65e0028a0b144d 0x3cca0dccaef1eed 0x2bec6c687f90262) (w 0x214c693887101f2 0x3e617585110ff6 0x3e607c836d05d5 0x23c2209cbdf0cf1)) (q (w 0x125c267443b8236 0x363c56244b18876 0x2e40b181c700ea 0xa5c209843b0962) (w 0x214c69381c905fa 0xbac3fd81d906da 0x754289851101f2 0x26c40688a9281f3))) (q (q (w 0x129c3fb441393b6 0xf0c3b6446f88de 0x12ce2df84248963 0x389a0afc15f1d1d) (w 0x24843004513868e 0xde617f83788aff 0x2c1a2c2c7a50f39 0x198449745cb9852)) (q (w 0xa5c2388a431df6 0x198679b8a568bcb 0x922335c5ab1bd5 0x4540a2466f84ba) (w 0x11e448c4679805e 0x1ad640984c288f3 0x3c8235cc8f515fd 0x1112378c8d511f2)))) (q (q (q (w 0x177a3b5c09111ea 0xbac102476d889a 0x1e06415811901da 0x112a3c7c07900f5) (w 0x56c3a847818f02 0xdac3ef87db152a 0x1e3c1ea800b07ee 0x2abc1d6475188d6)) (q (w 0x73c3a8478f998e 0x20ac79881190f02 0x21623a8c0ed01a6 0x2d147c147a5948a) (w 0xbac25584a906d6 0x46422488f508c2 0xfe41f687510122 0x53c4db47518f02))) (q (q (w 0x1ef66f2807a8f03 0x34c79887510015 0x1f343a48eca8ea3 0x49c01088710fbf) (w 0x1d44069846b01da 0x120c1c54127988a 0x1814682853d155e 0x1fc600f8559143a)) (q (w 0x141fb84790895 0x18428e819c8fe7 0x72400284791232 0x16c0ce47f997ae) (w 0x12b43fc481380a2 0x1fce3f989290926 0x6723fcc99b1529 0x1fe40f180611de6))))) (q (q (q (q (w 0x2326102844a903b 0x12b41b5881d0f01 0x1fcc07689290926 0x20ac3a8812717ca) (w 0x3b4464478181a6 0x34c41587f3103b 0x49c3c083f70ea2 0xe342358584824f)) (q (w 0x1d4626480ed10e2 0x78c56c4127824e 0x1f8c76b87e48f03 0x3b5c41647f38fb2) (w 0x1fcc56b8821105e 0x1e7435080ed14b2 0x287451f87cd0f6e 0x34c0958027003e))) (q (q (w 0x118454148d1824e 0x125451f838711a2 0x49c069812b0c0a 0x21e43ca87ea91a3) (w 0x21e64cd819300f2 0x21143f284651129 0x284c48c882b10f2 0x23442418b5f11ea)) (q (w 0x18142268a1d01da 0x7c013844b09d2 0x21e609380d30256 0x130c44686431121) (w 0x2464438879d0e96 0x11ac07684831426 0x34c0958605089a 0xa3a43cc879024e)))) (q (q (w 0x197c3fb428f9d56 0x1dfc444852f1126 0x125414789550ee6 0x13bc1ea846b10f2) (w 0x4ac00f80270896 0x222c48c812701a6 0x4ac00f8027143a 0x224a147c12701a6)) (q (w 0x22242978abd168a 0x1dcc3bf888d1116 0x118447a84ab0906 0x18146828a1d051e) (w 0x9c22584e907aa 0x49c069812b003e 0x4ac01380250fe2 0x147c12701a6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,995415378846400626),(16,136903090692231),(17,14429577351),(21,9187577556224219463794),(22,9335043359741346840601),(24,8560226112736668622983),(27,8892249488366194991249),(28,270248416054083610),(29,53199119357152700186869899),(49,684626310747906070),(50,936862535705043083),(55,139104932995279),(56,1121528813870399654),(57,4026990624),(61,17594266599438),(79,510079659085119510680716787846),(80,9298240005717674803242),(83,1139543211708235809),(84,71334740848004539675189385),(85,1080992565912535083),(93,238046415151118),(99,7896026205551422775430),(100,4462669911486872350414054800588938),(103,8338833631706928701470),(108,103367400792108542871592982),(112,64383048328715367900954771),(115,139104395567159),(116,4462655047742924050855373231497355),(120,968390482010407062),(123,1049465171377447046),(124,1139532211961094177),(144,12765664863547799822362),(145,968389382498607239),(147,950373333110866071),(148,963870386017198219),(155,8486497689285240144072),(161,55315034689386229911437448),(167,8043618172539943247899),(175,4243160996958571937803),(176,27202970889757340920266758),(185,1116994966062030880),(187,1751915099662180358),(191,1139547609620979900),(192,4462669911486872350414054800654482),(193,1121530461661241528),(194,16624574865262352122691598),(197,1288047087694594070),(201,1288047087694561294),(202,113811735502881),(203,69823804979456633365512331),(204,121508719665298),(216,1540279456911474758),(217,1288047087694594062),(218,1288046537603203086),(219,1558296054712582170),(220,4243016879569862082582),(222,83022926962826),(223,1135039063399309484),(225,1058470170803519626),(229,86871888756769),(231,86871620321313),(234,10470228001),(235,10470162465),(236,10201727009),(240,5866753748655930482823),(243,936862535234707471),(244,2515296122368783587787465577086982),(245,111234457600773039487164461),(246,222104838832168),(254,13208413748962376736809),(257,3800263490556664102922),(258,78617229123606),(260,623987672086856398450318598176),(265,68726657867831),(269,1612345298024603689),(270,891425031574052344718489616454),(272,134705007009907),(273,76171514199766513923932342),(276,74962256293718162583183475),(280,900821639964467334),(283,8892371075658583056529),(291,5801393134317497642352485331558432),(307,1058472919582482546),(309,544757696995631995089851752600),(311,623988277582909994478114914452),(314,8892389092256384262289),(323,16107610289),(324,614091105900292572029103235270),(325,128107534688406),(327,8080637790617410453655),(330,11437373171306787553299),(334,17531416866987303042629638),(336,6287829244992428595538186706436102),(337,100617462112370),(339,1558296054712647754),(340,99517816004722),(341,100617327632498),(342,102816350888050),(344,819754100241612915),(345,837768498751094899),(357,815239503753166984),(358,9298280541963484291187),(364,1378133375638200343),(370,9335174030109292347470),(372,1139543211641249949),(373,10604445729),(374,175938772361248),(380,20106885893416393068330141798646513702),(384,1396182408629731369),(386,1515552),(388,1139547611097325726),(390,9335169526511208890573),(393,9187564043223428407410),(395,139104931954745),(399,11142887389289694806030),(400,119857236893723),(405,503678055741790088286143465109240276279323),(409,11585037213481465954335),(412,1139539913039519931),(422,14020088509751536082989),(427,37478951172067865624117276),(435,9150287688078612226075),(442,136905372278937),(443,21475328056),(444,1441218405239021600),(445,21475328032),(446,21475295264),(447,1121514519010951282),(449,216059672625224),(455,37783175096029308653264927),(460,1288047087694594065),(470,8523364149786573914226),(471,118211392823431),(486,413),(488,136355549880457),(494,12765556771658379026443),(498,9187518997333362139250),(514,127008760782983),(521,8338914727845095194738),(529,138554573168781),(534,1010262439420710375717817466898),(535,1139531115805253786),(537,1504246261309063238),(538,1504246261309063182),(539,1504246261309030414),(540,1504245711217672206),(541,118208171532426),(542,9597411383),(552,66528037429321),(554,3099417838839076028432),(562,56628540071953),(564,8080642293117458972786),(567,517967839459205205),(572,7637663695530825400353),(573,9187564045424532250829),(575,118211795902578),(577,120410819158130),(579,117112149532786),(580,120410953375858),(582,118211661160562),(583,120410684416114),(584,57181517660198),(586,963886882650996851),(587,981901281160478835),(588,981902380672106611),(590,1139539913509404845),(592,921139219441970303187357696050),(600,13208332681419567013961),(601,72846451592402332255076492),(602,508963937866530830),(606,8670987639217533353998),(608,1540278906820018198),(609,1540279456911474710),(610,1558295504352788506),(611,515045622238861879591110434838),(617,1040449725517127830),(620,66527433523256),(624,171154380106678286),(625,252219173399347214),(626,8388870173),(627,1139547611097522345),(629,121510196109427),(636,15436210231),(646,9335110967620351402099),(649,503638508511097502809358146676074482122792),(653,563016481593032760),(654,932353984919879819),(656,309521584070549424160954171448),(657,12765628834750780792858),(658,10551947470165694996497),(659,4243233078744013463607),(660,10551929453568162258958),(661,43432857034774),(667,129208120270962),(669,15436898419),(670,15705333875),(679,9187528014428556943513),(690,1062978718636040331),(694,409871001766641678),(695,891425031574052344718489354278),(701,7600896313666168094752),(703,111834161457776018038775858),(705,1121511219872071829),(706,47834259308566),(716,10551803340134145040406),(717,9335043406478376927403),(729,563013732679770189),(730,8855491084563197567006),(731,14905473674646081077292),(732,1058466322848080019),(739,1058458625931321514),(741,623997044324473768516387455091),(742,1121528812594897041),(744,2176968032515577339926),(745,623996742093032377854448730280),(748,68723436568618),(749,202317723697256),(751,202317723697232),(752,202317723664464),(753,9150666051479267647654),(754,37783175023969513712836634),(755,8892389113699075989684),(757,517946396431851546),(758,8892393620597305114769),(761,16712007712),(762,981902374229180438),(764,97863179329587),(767,503677388511116232134092336718140674596908),(769,134705409843314),(770,114363102060679),(771,37783396483989136042557480),(772,124808731189362),(773,134155586912370),(774,134155586650226),(775,134154512908402),(776,124258908258418),(781,1139531115805270173),(782,1085481319784390791),(783,9187564045424129581225),(784,36272091640008665385730100),(785,931043344219167655751412285492),(786,10603847695),(787,139104933027954),(788,136905641074802),(789,136905640812658),(790,139104664330354),(791,139104664068210),(795,9335137989766931775669),(796,9150688572223633391731),(797,626472622134709627167352127603),(798,1135041810500321395),(799,9298276030114096889970),(801,544997683292143648),(802,1693419988130267224),(803,1693419988130267192),(804,1693419988130136120),(805,1693419987324829752),(808,9298240006267967348906),(816,563012083009683516),(817,503677388511116232134092336718140540289056),(818,1711436585663037500),(819,1711436585662906428),(820,37782916774041237999403034),(821,4612203994514123972650),(822,9335137998013873062076),(823,10994750418568285085706),(828,6789226065828122861703),(829,463919145969901590),(830,9187577554025263587538),(831,64987437370481044064665735),(832,563013732679901276),(833,68726725247035),(834,66528037625936),(835,72846488431799449416040480),(836,127008023118031),(837,213856219643910),(838,8486466158039661658246),(839,216055242899462),(840,218254266155014),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,1896072624640409638),(847,9335137985368885264541),(848,3514655),(849,3547451),(850,9335174026812032729202),(852,37783396497499936803749944),(854,936862535503691847),(855,3416349),(856,3383583),(858,48384350765078),(860,954876933744763019),(861,3547423),(864,216057524879400),(865,218256548134952),(866,220455571390504),(867,3187043),(868,3187015),(869,120960977133715),(870,91277662773430408502935594),(871,3948013091777675517966),(873,3186987),(874,3252597),(877,32988167667726),(878,113808983597131),(880,56628540162062),(881,360331405865336846),(882,71032915262005098922950770),(883,34456378341592113233592338),(884,1666430276136091730),(886,7674638245172531699743),(887,1040455773166624934),(888,8892299034010014236811),(891,3547447),(892,36269877760486248263516184),(894,3383611),(895,32989308665882),(896,7711644334306893152404),(898,86446239720617418101612566),(899,14020088512500852293692),(900,8117414163180929843339),(901,175930249535544),(904,50583642456090),(905,8080637785666051260531),(906,544983387359035417),(907,3547457),(908,66528238829624),(909,3099395317538511470598),(910,218258695880776),(911,3285347),(912,222656742391880),(913,224306009833544),(914,3318087),(916,139104932995150),(918,32039633624114613744893962),(919,269898132273184108093777444874),(920,3318109),(922,37783101309053013345296398),(923,9335137989765589434525),(924,111225787635561994417471540),(925,3514703),(926,7584153680),(928,27506272503542194532073478),(930,15435489319),(931,10551947481162623213590),(932,3449175),(933,3514711),(935,3383643),(936,14161600663),(937,9664323599),(938,3514715),(941,10551929453568162258970),(942,1062974317032202355),(943,1058466323049701515),(944,1824024375511933004),(945,1288072926217846806),(948,129207784546474),(949,7822351843439678726283),(950,202324166189164),(951,981897982156300435),(952,32438948806682),(953,416),(958,113260302041103),(959,3416427),(960,66496713050082214595928203),(961,3481963),(962,371),(964,69521278363136448215449715),(965,8892389103253648261258),(967,69823399124062662661619851),(969,136903225057464),(970,68727060914256),(971,76473708761182573486997692),(972,136905372598441),(973,7674750867052342616200),(974,428),(975,30790016974870),(976,517946396499173398),(977,1035946126091075698),(978,1080966169043075104),(979,563016481458978920),(983,15436406921),(985,9335038901779036323954),(986,3449209),(987,3449191),(988,71032952232058840738758770),(989,4612231017211802509372),(990,7674777888639838052374),(992,563016481593065532),(993,76473745587107379573063794),(994,12322888959833724805134),(995,1080966175754780784),(996,7261726632732959085979889155498082),(997,716158662482206859),(998,420),(999,1139531115805499549),(1000,4243215057748501389391),(1001,132505983885488),(1003,15436529703),(1007,9150548914448917741590),(1014,109412398870107955571318843),(1016,571994494623927941041799487623),(1017,886435798775101740845624000528),(1019,63779392733266),(1020,8043618164835040354326),(1024,70428452356703584060072050),(1025,1135033560404377661),(1026,136349642858551),(1027,68312352552513623454531698),(1030,3948013107173992423450),(1032,9298276030114432434290),(1033,8117481711128026448011),(1038,7637861882502268059679),(1039,138550948626493),(1043,102266997989522),(1049,7626810007714714941075601494573086),(1054,23878351220444054044270614),(1063,1053955568677117978),(1071,1697887849535553558),(1079,8043744286519219970071),(1081,8523413693231168536710),(1082,9298244509316563935374),(1083,409868250168680467),(1085,1058472919313989746),(1095,1121525515335147634),(1107,4612167953621134778447),(1109,8523382168583935721586),(1110,113813011112078),(1111,1612416773058781282),(1112,8120623136),(1113,1085481323139809415),(1114,265729422391386126),(1115,7674777888648294695046),(1116,1058473471284396146),(1117,1080990366620844071),(1118,136354877808745),(1119,1058470171944542394),(1120,270233571908861969),(1121,10551947470165694996502),(1122,770202407363797126),(1123,1058459725644046478),(1124,7637861882494282096662),(1125,270233571908829198),(1126,102260688543771),(1127,1058473471284658290),(1129,13872496542763753201752),(1130,1085485721589457035),(1131,2147737617),(1132,409860003831472150),(1133,1504253408134668358),(1134,16643448864),(1135,111230510555992018222112829),(1136,12617969311018801094687),(1137,3099395317540793450536),(1138,1040449725382910150),(1139,3481959),(1140,517972787932479526),(1141,1058466873409683663),(1142,990912328974811250),(1143,8154429267762761384050),(1146,116562259992721),(1147,4787223137138765071650748412035208),(1149,37480722275687667310362664),(1150,166033168457770),(1151,563012083009781840),(1153,4612231017210795745367),(1154,2482463),(1155,9187564043225106022514),(1156,114363101986887),(1157,118210990121095),(1158,1085496717980688557),(1159,409860003831472142),(1160,98416425255046),(1161,986403230916870298),(1162,166033436925966),(1163,9335137998013872963760),(1164,10604380193),(1165,842271545871089778),(1166,1396182408629731366),(1167,226506979115040),(1168,127004733890631),(1169,1657391190910009385),(1170,118211527385238),(1171,1017931727581429874),(1172,995415378779332754),(1173,62265509529822132948951066),(1174,58827899101210),(1175,63779392602162),(1176,32989308600346),(1177,856757880895007686586643243027),(1178,1139543212648366288),(1179,86446239720617418101612558),(1180,191870416814152),(1181,3431499767861029175324),(1182,1139547609016713330),(1183,1139543212648317130),(1184,1139543212648366256),(1185,6774550139004043850762386988482574),(1186,3481935),(1187,3449143),(1188,4612194984015327363104),(1190,120407060603014),(1191,3416379),(1192,37781108803955435071840278),(1193,103914385932346),(1194,491552),(1195,517972787932512298),(1196,102814874558598),(1197,1040449725382910154),(1198,335),(1199,3481903),(1200,1085497266461343889),(1201,1139539913509134509),(1202,224308023312483),(1203,12322906976431257542726),(1204,1396217593001721878),(1205,8338874179505261527154),(1206,108203325485551235583762470),(1207,8634112156672665083962),(1208,1292580927314640918),(1209,1139547610761625714),(1210,17833685210871661313736710),(1211,6912663566),(1212,3547439),(1213,139103053766856),(1214,3416445),(1215,16644489273),(1216,213310893555784),(1217,139104932528242),(1218,8634058125027579117706),(1219,120410952876179),(1220,1139543212446843085),(1221,1139547610090455154),(1222,1062978720179241074),(1223,3416411),(1224,968388282987126926),(1225,13873068568094002561140),(1226,139104932921458),(1227,8117414156033902870561),(1228,1139543210634641553),(1230,8855274888140710928435),(1231,1139543212648005808),(1232,990912328639283339),(1233,8486484121853924925523),(1234,1035930179346415677),(1235,13208413754460270542886),(1236,118207768813703),(1237,1053962173599563979),(1238,8633787858466026315806),(1239,128658296430691),(1240,1017933926738837618),(1241,119857236664347),(1242,30788406132753),(1243,17594266632214),(1244,1085495067505434797),(1245,118211795402899),(1246,8892371089404626256054),(1247,15052930516600733884422),(1248,3481969),(1249,1630433372470599739),(1250,138553096110173),(1251,8892371089404626256008),(1254,1135039063399211180),(1255,3383659),(1256,1085494517682487497),(1257,1414190210337841178),(1258,120410080493651),(1259,3449203),(1260,287236849089221411937397956634),(1262,6494024117452704669832),(1263,623997044324487282061497999474),(1264,120410617364555),(1265,9298244509315087335593),(1266,136351858475181),(1267,101716705247376),(1268,1035947773277192231),(1270,8523382168583599734931),(1271,1085494517749383337),(1272,8634112154473641828406),(1273,1135043461982617789),(1274,1918659564040838266886),(1275,3947837442596651810822),(1276,9298275992726473170974),(1277,3416435),(1278,1360145915297710094),(1279,72845344589573134576918664),(1280,1117021357562339383),(1281,120407194820742),(1282,481935193277063238),(1283,13651153631026661179442),(1284,986402131404865678),(1285,1040449725651321031),(1286,66496823744058005826723980),(1287,1117021362931564587),(1289,132505379938511),(1290,1612345298024710199),(1291,623994324019996184319509495980),(1293,129207784136843),(1294,1058466322848465038),(1295,129207784038539),(1296,1121498023584923801),(1297,11807033228536776048672),(1298,1139543212648317098),(1299,1040455772025569414),(1301,139104597278781),(1302,116008879734918),(1303,1139544862318485724),(1304,58830449360938),(1305,1139531116342493384),(1306,127008023109782),(1307,1053968764360261670),(1308,3984978645767349035034),(1309,139104060407989),(1310,7583793184),(1312,8523382166934332252302),(1313,517946946456313882),(1314,7583760416),(1315,130304208887976),(1317,986402131471908998),(1318,1139540462124204220),(1319,1612416766616289350),(1320,1058466323049865370),(1321,990912328102027403),(1322,9335174029561348718773),(1323,14020088508102268911676),(1325,1058466873409249419),(1326,986406529451376754),(1327,1657393389933256784),(1328,1040449725315760270),(1329,114363102093451),(1330,4206335084793312657414),(1331,990912328974876819),(1332,1049459124130234482),(1333,9150670557827942711496),(1334,9187446934790850691186),(1336,8523413693780991590534),(1337,121510196502728),(1338,1135044010866016371),(1339,9335137993614417010803),(1340,3837386676579871416342),(1341,9187564043223025680528),(1342,16711614569),(1343,16710967353),(1344,515045021133498247701884706958),(1345,1121530463741853896),(1346,7933054828629254725777),(1348,28521611278),(1349,62569475050789542951002254),(1350,130300517253179),(1351,139104060407869),(1352,132505178595344),(1353,120410952876146),(1354,86446239720610821031845910),(1355,124259646742642),(1356,1017933926604423282),(1357,1058466322915647686),(1359,16712106153),(1360,819734300642762767),(1361,936862531476611143),(1363,43432857034778),(1364,1657463217445486696),(1366,27506161805062804009533446),(1367,127007620407462),(1368,1085496716772851885),(1369,1292566082363932698),(1370,8634067138824709456076),(1371,8670960626971792859293),(1372,101717040750726),(1373,73752592532275843088703636),(1374,13356005721448725102666),(1375,69953138594112420575669741950050074664),(1376,9187577553474702426318),(1377,819742001720664094),(1378,432),(1379,104576031409769848825667615),(1380,71335294367430789385797746),(1381,32039412254177976394006534),(1382,1139539913509396685),(1383,1139539913509298381),(1384,9187559539076192723097),(1385,1085494518957400233),(1386,126455716831366),(1389,118211594346675),(1390,563009333223710752),(1391,995409880751382726),(1392,13208990287230585815110),(1393,12323393397626606575630),(1394,1657391190910009447),(1395,14430126215),(1396,114363102478471),(1398,932356186828890247),(1399,4243016879569526505487),(1400,1035946125889749192),(1401,8486466158589753508040),(1402,136905372393641),(1403,1085494517682217105),(1404,13208413754460270772294),(1405,311),(1406,136904701657257),(1407,936862535235281035),(1408,1121523315976364201),(1409,1121520564311597170),(1410,13208386729564038815782),(1412,1040455772629557383),(1413,136905574195431),(1414,30239925518358),(1415,118207567519858),(1416,2170366398229017461856369264246802),(1417,1035949424760234190),(1418,1196798353319429846262175928238086),(1419,13208332681418425622535),(1420,100953423491586954449510414),(1421,1035927979517337616),(1422,12765561280205473407007),(1423,118211795673235),(1424,981897982156300423),(1425,11437373169657520209951),(1426,1085494518957547689),(1427,9003002017000365203609),(1428,1139540462795399282),(1429,8707921672962785788108),(1430,11585118278274758623263),(1431,127008023134415),(1432,1121528814205984976),(1433,1441214006856777753),(1434,118211795427475),(1435,9335038899576925937778),(1436,28723617905),(1437,8486488679886492393677),(1438,124259109585010),(1439,3948067152569081397327),(1440,8634058125577939419334),(1441,1085466478122467473),(1442,9335151511563212128460),(1443,224858516987944),(1444,1121528813870293106),(1445,26297235985448724523532298),(1446,132503232192657),(1447,74962256302711064495333524),(1448,1504246261309030431),(1449,7416298266895443984529),(1450,121510330515570),(1451,1139543212648267957),(1452,1837530776011939919),(1453,1121528814205984944),(1454,8080642294215360282803),(1455,139104932823154),(1456,3959685149),(1457,76473450461721297466007696),(1458,136903493329049),(1459,6936809416135599331503817682403334),(1460,579425459663930110651060027592),(1461,66499000698567076326113426),(1462,9298240006267967611082),(1463,76171182131349938308202610),(1464,9298240006267967471818),(1465,225331384385924658206408327174),(1466,8080619774019407945867),(1467,1666466567536140370),(1468,76473450479738995181469900),(1469,33853944816845430664527916),(1470,940931148534689195368192213052),(1471,76473745650166570851860680),(1474,76171182131347190535807180),(1476,8855486620552029077654),(1477,16711065657),(1478,8389091360),(1479,12765709898993713274909),(1480,458784),(1481,9335169523761758765171),(1482,544757697290793403921059741836),(1483,76473450479738995382894798),(1484,8855419042361449373723),(1485,931039717331005828323848421448),(1486,118211594150041),(1487,139103053611165),(1488,9150666053128802877545),(1489,9335020892325443477618),(1490,981902930495455347),(1491,1040451375120064627),(1492,1085494518957662409),(1494,9187537021627811831922),(1495,8707921672962785788105),(1496,132506990485703),(1498,118210788843673),(1499,76171477279255118197964914),(1500,1062978720179503218),(1501,931043344219167655751412547668),(1502,1139534964968824946),(1503,1044962120432017577),(1504,118210789040281),(1505,1139534962686836850),(1506,58830449360955),(1507,265729972281516046),(1508,9335137998015349203089),(1509,1085496717980950733),(1511,7564079388915934544008),(1512,1657391190909968464),(1513,58827899101234),(1514,36271648864101102147436584),(1515,10604478497),(1516,8670956121169920614514),(1517,127008761258150),(1518,9187518998431128805529),(1519,83016886444082),(1520,127008022642823),(1521,9335137998014275797193),(1523,166030081343529),(1524,63475173277808086433841299),(1525,8117553798412569755763),(1526,7932820613957418115208),(1527,1845914700889494800027447644577810),(1528,136901480063090),(1529,111230326070596813047300186),(1530,13577366650333038239821),(1531,9298244509318174605513),(1532,1558361475654434842),(1533,1666466566462398514),(1534,98531328466168114862940166),(1535,344102),(1536,13356357008817132494890),(1537,121510733349021),(1538,136904768422005),(1539,127008022716551),(1540,118210788843655),(1541,9335137998014544224463),(1542,1044962122311057576),(1543,1058470171944542347),(1544,127008023060630),(1545,16712106041),(1546,1121528814138876018),(1547,1085496718383489169),(1548,12618090908207934595091),(1549,1085496717980852429),(1550,1121528814004502732),(1551,8670987640872774353051),(1552,1121523315976560841),(1553,13208990254245236752422),(1554,1135044010866090099),(1555,9298280541963484373107),(1556,1135044011469906035),(1557,968390482009923719),(1558,9335110971468507898056),(1559,1441220604195176480),(1560,990912325082046578),(1561,175930249535520),(1562,136905372786914),(1563,118209782112370),(1564,1139547610493149365),(1565,1139544860908806325),(1566,1139543212648169641),(1567,986399381619105906),(1568,13208990287230585585702),(1569,1017933924591100018),(1571,56826413324833400894414988),(1572,1139539913106366621),(1573,981902930159935603),(1574,6752269527285920612497),(1575,1504245711217672223),(1576,76171514195260714602004595),(1577,171154380106678289),(1578,9335169526510537777267),(1579,75264524660120517112094834),(1580,130306826453197),(1581,6789122481387425939603),(1583,53199119357155448965939336),(1584,1139547611097522389),(1585,1139547610493132953),(1586,1103501769634365555),(1587,9187460449436949430387),(1588,623994324019996184869802205299),(1589,1062978718434410635),(1590,9335038907277064642675),(1591,1058462474557808840),(1592,1080950776014307358),(1593,136903493353653),(1594,1139547611030405333),(1595,1058459725174284427),(1596,8117409652433872838689),(1597,1035914782559559695),(1598,986399382491603098),(1599,1121520564580032626),(1600,114363102224523),(1601,1058470171206344843),(1602,1053936331586150541),(1603,9335169526508390031475),(1604,114363101437967),(1605,9335169523759611019379),(1606,114363102478351),(1607,1058460275534078091),(1608,986406529921523826),(1609,1121520566325100658),(1610,1139544862318485692),(1611,1121528264047370354),(1612,1139534963089514610),(1613,9298244509318241714379),(1614,1058460275534569670),(1615,76171514199766512648708300),(1616,1085485721589465289),(1617,1139547609687883890),(1618,9335110974215340597362),(1619,626472622171535567917967384691),(1620,131955220938833),(1621,1139534962821079154),(1622,113812741644303),(1624,8338910223695174844530),(1625,1067473522573025395),(1626,9335174026812368273522),(1627,14316033520725496619046),(1628,1058472919582457970),(1629,6493965560761608634401),(1630,136904701190297),(1631,1414162721406165018),(1632,1067469673812541582),(1633,1121530463137489065),(1634,1067467474789310662),(1636,936862535436583047),(1637,990912327095312498),(1638,12618090910408166268950),(1639,5903674262249538740366),(1640,76473598062703732787036274),(1641,132505379938449),(1642,118211594543305),(1643,1040455773166624950),(1644,911160140858078926698029940780),(1645,139104932528309),(1646,136904768413849),(1647,1121528813870252205),(1648,9150404802557564420126),(1649,623994324019964650324212531314),(1650,111611974123661),(1651,1035945575932190859),(1652,1116992773749678110),(1653,116008611299462),(1654,116009685147786),(1655,118211392749703),(1656,32038674276311596202786826),(1658,1017931725567844466),(1659,579421832554398342737652990090),(1660,1842004685268148230),(1661,1441220608355901472),(1662,1824007878944710662),(1663,139102986346675),(1664,32039412254177976394047494),(1665,120960977551507),(1666,113813212414094),(1667,1139528917520367730),(1669,10551947455322220896270),(1670,1040448076048335047),(1671,990912328639144093),(1673,129204025663563),(1675,711589633993129998),(1676,491576),(1677,1139531116678127770),(1678,968388282986668167),(1679,1139531116342476954),(1681,118209782145162),(1682,164380478373928),(1683,1302582),(1684,76473708761182573218447475),(1685,1139544860908757149),(1686,1630362445917470779),(1687,1085481323139833991),(1688,9335038905074752634913),(1689,1062978719843827884),(1690,9335169526510470668403),(1691,9335047917225635365071),(1692,986403230782185611),(1693,968387729405657226),(1694,11437499272096421175334),(1695,1121525514999603314),(1696,8043694749126906568850),(1697,1058466322915647630),(1699,1117024664621293736),(1700,136353804386393),(1701,1049465171444646094),(1702,1058466322848104590),(1703,136902688170168),(1704,12281397278),(1705,1139539913106628796),(1706,129206643695786),(1707,828750302635163671),(1708,6789217058629136621704),(1709,927841589400092687),(1712,1121528814205788361),(1713,981899631557959818),(1714,569518312461471699435135221875),(1715,9150666051479267508390),(1716,9298276032309361516649),(1717,1139547610090717298),(1718,9298240006267967209642),(1719,71032472508611135775236211),(1720,9335151500564874297500),(1721,8671005660219421343883),(1722,136901345615986),(1723,109412029908202684592807978),(1724,128103306305670),(1725,124255217016946),(1726,995415928602190022),(1727,1135041810433212531),(1728,136355549855824),(1729,12322888959833657655327),(1730,9335174026808475754610),(1731,76171182131344440615600298),(1732,118208171499634),(1733,8486430102296889712670),(1734,11437499272096421175318),(1735,1950091077935579150),(1736,1035941176207327271),(1737,1139547609687761010),(1738,8043708259925788049435),(1739,9187564043226314096808),(1740,119860592730187),(1741,1053944579600334891),(1742,71334740861516985543000203),(1743,1139547607003398258),(1744,3948013091777675517969),(1745,175929444237344),(1746,1117019163639873575),(1747,1085481323140030609),(1748,11437373169657520111647),(1749,9187537021626939244658),(1750,91276150117890668661719046),(1751,8338896712343852466290),(1752,1139531664151781490),(1753,4612231016110881308731),(1754,1819518574713471015),(1755,968358042658816138),(1756,118207768879242),(1757,1121530463204581529),(1758,1657386792527716369),(1759,13825720335),(1760,1053963273782313099),(1761,5111707026057354508643886771110033),(1762,62871780292669494613074056),(1763,6863008549520195027115),(1764,524942495822559030177147486344),(1765,13356005721448725102651),(1766,1017931725836279922),(1767,72543223797119520225738892),(1768,8043618172539877081231),(1769,1121498024121827481),(1770,136901614207129),(1771,58827831918618),(1772,8744693534779314937998),(1773,139104932405362),(1774,1711436585126035516),(1775,11143175551487534530598),(1776,139100906021032),(1777,9187537018878160076914),(1779,463914196288331787),(1780,1040445877024596103),(1781,517973337956999210),(1782,1058466873409659027),(1783,8523413693231168536719),(1784,1058470170803527819),(1785,1058466322915647623),(1786,1085487920612253835),(1787,1751932692720738310),(1788,1117024661197946937),(1789,136905573703833),(1790,1139539912234213546),(1791,1139527816330846322),(1792,1058472916428152946),(1793,1751930493697449994),(1794,76473450479738995181469876),(1796,932355633516232839),(1797,118211795402866),(1798,224307486441571),(1799,1139543212648267893),(1800,238046415151121),(1803,13872496542763753201720),(1804,13872514559911175979064),(1805,1121523314298642585),(1806,767614100285683726121861111835),(1807,265742618007527463),(1808,11806479223651947700256),(1809,1080977170870697999),(1810,1711502556964552764),(1811,61479310120983581885907971940762877992),(1812,1711436585663037499),(1813,13208990287230585815078),(1814,13355951674954057474093),(1815,1085497268072161446),(1816,8195009592078595304595239553302568),(1817,222653185146895),(1818,166030215585830),(1819,950361788171845811),(1820,303),(1821,1139543212648169648),(1822,9187564044872695849074),(1823,64987511238522682488291475),(1824,129206173704365),(1825,1414189110893436978),(1826,1085466478122434705),(1827,72845455256526777952116878),(1828,139104060121269),(1829,111829881547431942942285874),(1830,70730646787462470421659686),(1831,12618036865563303231567),(1832,7416419864085382987921),(1833,11142662183469264855054),(1834,896339319089276680710371368990),(1835,233653805088848),(1836,1085497268072161425),(1837,936862535235256395),(1838,8276139231400080858972935762116627),(1839,1058470170803470504),(1840,16712007737),(1841,76473450484245341574242449),(1842,1117024664621220021),(1843,7261399777570449922909246547361830),(1844,886435798775119776134854410298),(1845,6752323570481717518472),(1846,166031557738513),(1847,1116992773615460380),(1848,13208332681419566997559),(1849,986402131270672523),(1851,1058458625931436205),(1852,1824007878944710671),(1853,1121528812259319953),(1854,990463861641951598581708652594),(1855,139104932503705),(1856,32039965665507386935296006),(1857,14462706763836066160646),(1859,1116992772810154000),(1860,517946396431818774),(1861,716152614832693382),(1862,10588822942266880737311),(1863,517946396431958042),(1864,1360120626530181134),(1865,136905372786872),(1866,225330477396380492665574211590),(1867,12027736552154121953286),(1868,76472675437228434505547921),(1869,517972784979566618),(1870,72845418363038630533013646),(1871,66498483964537087903039633),(1872,321263112565330333312722423503567937839244),(1873,66196547657538609962229900),(1874,55617266144289887205113992),(1875,76472675473257231524511897),(1876,10551893411576601034759),(1877,1548320),(1878,62870046285209169762017416),(1879,12282101793),(1880,139104060407840),(1881,136901345615989),(1882,1117005969499996217),(1883,7859141725703172726920),(1884,1121530463137374361),(1885,626446022704158281875865084041),(1886,139100905865373),(1887,7859141725703172726934),(1888,1139540462795194525),(1889,111829881506892948957519927),(1890,515043810768819082324989821067),(1891,1824007880823758854),(1892,936862535504150543),(1894,34759827421229969580310534),(1895,1121528813870047385),(1896,12765628834200420605963),(1897,98967926169768),(1898,8855473096552094556231),(1899,13208386729564038815799),(1900,7707625170971705306018316785516572),(1901,74962256293718160368271494),(1902,708177872841491411418101317646),(1903,8486322015906839584791),(1904,139104932520117),(1905,138554573144173),(1906,1135011022429913265),(1907,9335137998015013798060),(1908,8671005666816961405067),(1909,134155586125907),(1910,66800715464475091397607563),(1911,9298140900131283918875),(1912,1558357077607989274),(1914,1135035761441079339),(1916,9335174030110097776754),(1917,517964540790104090),(1918,1040455771018895529),(1919,175929444204576),(1920,8892299034010014261387),(1921,1058456975589851235),(1922,8671005660219421368459),(1923,986399382491603083),(1924,76472638732920062094139546),(1925,55616380669045303061651592),(1926,21476384800),(1927,56825306493165181198278796),(1928,1139531116342124698),(1929,62871558931738411075223692),(1930,92487031332919954129707026),(1931,76473708761179823500034248),(1933,614091105900292572028834799814),(1934,9335137998015013822650),(1935,569517102945257196904988704902),(1936,1085484072322023622),(1939,1085496716705276043),(1940,12765664862997775466522),(1944,118211393020039),(1945,517963990832963606),(1946,72846488553444473883279498),(1947,381),(1950,31435871731116144759070751),(1951,7859263322892843270280),(1952,1049465170840576134),(1953,481935743771099215),(1954,11437526324480443850790),(1955,7637672709877644050571),(1956,424),(1958,359),(1959,9187559539075186098344),(1960,12322906976431257542670),(1962,64078972100324597892792456),(1963,1058470171273437386),(1965,856730678146176996341057290266),(1966,12765561280206010277919),(1967,9150638968851158327395),(1968,995415378242396298),(1969,16644489248),(1970,34456378341592113233592343),(1971,11807033231835310555168),(1973,131957099831405),(1975,1630361895557537869),(1977,1360145918250672183),(1978,85214298890254),(1979,17044175241230),(1980,9335137998015416565948),(1981,104576326557677776622018591),(1984,16911917088),(1985,16912957472),(1986,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197e03d80790fc1 0x21e641580ed1232 0x234644486851119 0x9443d8b5f1b01) (w 0x1424983890806 0x113400f80270896 0x126443c861d0c0a 0x34c095828f1252)) (q (w 0x56474a48f1824e 0xa9c26284d70a02 0x2ce43a587550986 0x21f4448888d1126) (w 0x23c4541887101da 0xf54201887b1056 0x34002846b0896 0x126400f8027004a))) (q (q (w 0x12ac24d8389070e 0xa3c43c861d0926 0xa3e09380d30256 0x23d46158aff0015) (w 0xa3c23f84c901a6 0x1adc72b88ba8937 0x1d423c819309c2 0x8042ae84b48c3b)) (q (w 0x20844168831106a 0x11342d480750c3a 0x1bc402a84430b4a 0x12d623f800b07f2) (w 0x12d230ec537144d 0x45c30e80d301da 0x12d6093828f0992 0xbd448c84e31055)))) (q (q (q (w 0x180c20e838b0306 0x23141fc8a1f0b4a 0x1d423f809d116e 0x126c26480ed096a) (w 0x2a0c1c28f022e 0x60c22584b587f2 0xa3c26480d3022e 0x20ac3eb80628307)) (q (w 0x9443d849b01da 0x49c0c181250992 0x138a031c28f01a6 0x1f843fd807905fa) (w 0x3b40e7882b1082 0xfe44644183824e 0x45c48c882b0016 0x132406980ed0306))) (q (q (w 0x34c6db4183851e 0x68c0a7449b851e 0xac44db81490682 0x35b4328842303e6) (w 0x21020d1c53b0b42 0x2224562897911fa 0x68c30ec23909c7 0x2e9425484ad01da)) (q (w 0x13240c18d1d08c2 0x49c24d81251056 0x68e147806301a6 0x156c226873d1119) (w 0x118467681a30aae 0x126c09281831a3a 0xa3c26480d3024e 0x1bbc2cb86708347))))) (q (q (q (q (w 0xc0c522467198ea 0x210444687fb1122 0x118422581a30ce2 0x126c0928d1d003e) (w 0x12a40698c65024e 0xa3c2648063174a 0xbaa031cced0306 0x126c17541a39b6e)) (q (w 0x13240c18c7700c6 0x72c68b4063851e 0x8440f789cd0a22 0x13dc2d28aaf03ee) (w 0x14c02a8d390a76 0x287403a83f5181e 0x3c8447a800b1536 0x28741fa8a9b003e))) (q (q (w 0x3b4031848908fa 0xa3c264812701a6 0x60e06981bc80c7 0x6f614784c90896) (w 0x156c3fb8c050fd1 0x1f943f9852f12da 0x8043e687b708ca 0x1bdc10089690607)) (q (w 0x2a8403d4465958a 0x222423288408937 0x1dac538882b111a 0x3b479081bd000a) (w 0x11f4264812708d6 0x18c14784890a7a 0x11940e7849a837b 0x2c444888d022e)))) (q (q (q (w 0x1bbc069846b01da 0x14f40de83f719da 0xa3c244812700c6 0x284c302800a88cb) (w 0xfdc23e80d308ca 0x1122232c28f037a 0x132423288f50306 0xa3c0de83f708fa)) (q (w 0x16d45a288368307 0x22cc3fb858f0c26 0x1dcc00f89ad0efe 0x60c417800b105a) (w 0xfdc1c58ced0dde 0x6f41ea84e907d2 0x11ac244847d0a7a 0x60e031828f01a6))) (q (q (w 0x85a0dec3430681 0x14f4093802514e2 0x2f5a10bc28f00c6 0x1c12232c1c91026) (w 0x112a24dca950f02 0x67440985b58096 0x6d457788528ce3 0x7244208671029e)) (q (w 0x14c28e414f8936 0x1e74350814f0937 0x20ac0768005024a 0x2e9425484ad01a6) (w 0x49c14781830992 0x100c576800a829f 0x2e941c480d3029e 0x18c14781830992)))))) (q (q (q (q (q (w 0x100c40e882a829f 0xa3c2648ba50712 0x34c0d180630306 0x26cc4db41a3851e) (w 0x156c32a8e868a3b 0x2c6c3f9813905c2 0x14743c086711542 0x26dc03d814900f2)) (q (w 0x1f3437b87b718f2 0x68c0028125158a 0x12a410b86ef029e 0x2e94632853d095a) (w 0x132409380d301da 0x20ac031828f0306 0x21458d82a08273 0xc8c01e8aa100f2))) (q (q (w 0x5b43c0865e829f 0x14092882b01da 0x53a0d1c0d3024e 0x2b144db807b0dee) (w 0xf3c55c8146829f 0x239400283ad0f1e 0x232c30481bc842f 0x85c03a805514e2)) (q (w 0x53c24d800503ca 0x20ac07681a30d72 0xa3c264813908fe 0x34c0938005024a) (w 0x8446a385568347 0x7c40a788e51aea 0x1bc400280eb0d72 0x33942da40eb88fe)))) (q (q (q (w 0x5b475581a100ce 0x19c47a8dc480cf 0x68c099813501d6 0x11fc41584c901da) (w 0x14092828f0272 0x29ca033c0d3024e 0x1dac03081e31e26 0xd02075c8f50122)) (q (w 0x29840cb805d0c12 0x106c28b8361029e 0x8140b6847f0892 0x53a075c47f01d6) (w 0xfb420d876b0d12 0x3b403380eb0a32 0x4e423f882b0306 0x14092828f0992))) (q (q (w 0x1ef2033c0d3024e 0x23d43fc40eb81da 0x3b403380eb08fe 0x132409c882b0306) (w 0x3c4c1c54067851e 0x2443b583ed00a2 0x72448c805191ea 0x34c002812500ce)) (q (w 0x4e423f84c9024e 0x45c0e74067851e 0x1d44c241258016 0x34c076812500f6) (w 0x20ac03181830992 0x3aa031c28f00ce 0x18c47a882b0992 0x19e147813908fe))))) (q (q (q (q (w 0x18c47a84c90891 0x18e147813908fe 0x34c031801f08f1 0x33a4522401f80ce) (w 0xe342c240639062 0x1d2c2a184c080cf 0x90c3ce8bff0e7a 0x223444588531112)) (q (w 0x4961b7801e81d7 0x2e42099c4e91251 0x494420813985fa 0x4e43fd414f8ff6) (w 0xfa424941839082 0x54426241978712 0x54643e881510a6 0x53c08880d30969))) (q (q (w 0x1d540a841a3803e 0x6ec40981518f3a 0x124c20184ad06da 0x65c09983d508d6) (w 0x34c00f814f0226 0x53c0888a4b0346 0x2822099c01f01a6 0x53e00f81c1038a)) (q (w 0xe3426484c110e1 0x112a0cbc46b01da 0x7c0998751038a 0x65e3a581968267) (w 0x156424c85370805 0x47c67680d30fe2 0x26c0138d050896 0x1f7a0d1c01f19d6)))) (q (q (q (w 0xe1c0ec84611506 0x14e43018a1d0926 0x2f7a0ddc46b0a76 0x2cf43fd828d0262) (w 0x44409281331082 0x11ac07686b5003e 0x47c249849910e2 0x3aa098c0d3003e)) (q (w 0x35341b681d908c2 0x68c0dd813109de 0x18142258871089a 0x26c013811f0222) (w 0x34c23580ed19d6 0x204a013c133003e 0x117c5428a73095a 0x112468281d903aa))) (q (q (w 0x49409484c90896 0x9c04c81330392 0xdb40a8409b803e 0x72422583d51026) (w 0x24a425680670132 0x34c23580ed0926 0x26c0898871004e 0x53a00fc133003e)) (q (w 0x7e013801f07ee 0x682013c4970031 0x224a033c0691dda 0x9a034c6470c2a) (w 0x179a013c3890a1e 0x278c2e9409b9836 0x4964bf8b2281d7 0x2e42094c943086d))))))) (q (q (q (q (q (q (w 0x7c51a413185b6 0x4142c24133965e 0x54617f837c829f 0xe2a0d1c95d0871) (w 0x96c67841bb8c52 0x706106887a837b 0x2ee20f2c537117d 0x14245bf4205951a)) (q (w 0x2bd45f881f4842f 0x315c1fa8ab1051f 0x28947698e3a875b 0xf3e29b8ad3194a) (w 0x1ee21f6c4871925 0x161c014800b07f2 0x14dc2ea81ef1ace 0x126e1d18c6e8933))) (q (q (w 0x14dc0f882a31819 0x397c10582ae896b 0x12d629b88b9096a 0x13264978b8b0f3d) (w 0x37ca277c6350715 0x14765c283f51eae 0x5f22c3c3ef0715 0x36420bec4f71a06)) (q (w 0x11f451945b598f6 0x123400545d38716 0x38624080e08bcf 0x133a240c4611a39) (w 0x62a28bc5170952 0x15e445c46059566 0x18160ad86048c13 0x18fa08ec11d13d9)))) (q (q (q (w 0x30441c546358a6e 0x133c5f085e68cbf 0x197c2e18bb907e6 0x2eda2f3c537177a) (w 0x14dc004848d1b5e 0xabc73284b48ce3 0x18fc0f88eda8d13 0x197c1c284170d12)) (q (w 0x19c429b896b08fe 0x382c32f468997c2 0x105c6f886888cbf 0x197c29b85bf0016) (w 0x2e6220bcbe10ce2 0x32a4495877d097a 0x3bf411a89970162 0x18fc0fa8369096a))) (q (q (w 0x8d64158537143e 0x22c13f8905126d 0xb4c4cb870910c6 0x359c30681f713e6) (w 0x20ac11a81f10546 0x23bc2df841706de 0x2ee420e8c83009e 0x16402e824f04a2)) (q (w 0xe245f086710016 0x14dc32f87690472 0xfcc69f8daa809f 0x179c02785370cbe) (w 0x8440f78dc6809f 0x200430888b90552 0x2c2468dcd19ea 0x197c3b48be1009e))))) (q (q (q (q (w 0x3d9a027ca930a6e 0x2912108c3cd0e1a 0x2ea11ac8691d6a 0x2912151cac50116) (w 0x20c345441792fe 0x22c445140898112 0x21c225ac417108e 0x333a25ec0ed146a)) (q (w 0x39e40c541df83be 0xef432245e78326 0x2d5a2a2c5630a8a 0x9445124563972e) (w 0xa34309860c8c8b 0xfc46d871a8cbf 0x2ab42b682a7098a 0x15b623884d709aa))) (q (q (w 0x10e426281770e99 0x38120bbcaad09b6 0x106c03244db8ac6 0x323a28cc0190a32) (w 0xecc43d456391ea 0x2d42338cbe1004a 0x1a5c2db468992ba 0x3c205804304c2)) (q (w 0x6dc0c48ddd017e 0x1abc4be818b171e 0x1c3438786b10e9e 0x389430741898a06) (w 0x2544359828d12fa 0x9861a781050b32 0x1e7a1a7c77b0ad5 0x1b47874503820a)))) (q (q (q (w 0x1666082807a8ad7 0x133a2dbce391229 0x14bc44e46af821e 0x71c03a8d8e8d67) (w 0x137c72746b58392 0x1e7439d81288d6f 0x1bc60878b0e8d73 0x20c2382c10d18b5)) (q (w 0x123471f470991ae 0x1c3e0d38bd6891b 0x1f1a135c1f304d5 0xdac1fb84fb02de) (w 0x97c37c471b86de 0x190c15e812f043e 0x1cf42ef8a45147a 0xe3422684c10362))) (q (q (w 0xb541fb844b088e 0x1e44029887108d6 0x1f1c3e68749079a 0xdac1b7816f17ae) (w 0x284c223412f8912 0x120c1fb8053025e 0x190e46b87d4825f 0x2f1c37cc8d70fb5)) (q (w 0x2d8440446438c86 0x190e5eb86431046 0x208c3a6cb8d106d 0x1dae748837a8ea3) (w 0x1a8438b89790366 0x1be43c7c79d158a 0x144423c836b0ea2 0x37d450480750c86)))))) (q (q (q (q (q (w 0xdbc1b58009000a 0x3b1237cc3f709ee 0x2464175847911ea 0x140e48bd71ce6) (w 0xfdc50447bd8012 0x214c56e88928fab 0xbca3efc36b1dc6 0x17540f78215060a)) (q (w 0x1f7c2d28b6f19c6 0x1428887d500aa 0x1ef437c84fd024e 0xfdc27b84fb0906) (w 0x190a093c38506de 0x1f54048836b00ea 0x222a093c36f024e 0x1b6c0558ef51292))) (q (q (w 0xfdc27b84fd00ea 0x207c21085651412 0x2cdc4898e730716 0x1ef437c836b024e) (w 0xfdc27b84fb0906 0xfdc456412786de 0x215a10ac12700a6 0x190e42c885d1292)) (q (w 0x245b5841b14c5 0x5bc1b5812f06de 0x2b6c6b946db824e 0xe2c54b8b550a72) (w 0x2dac10a80530db6 0x49c097800902de 0x247a36dc36f06d6 0x1c6c321832f0dfa)))) (q (q (q (w 0x207c27e8bd70292 0xa3402c8cb91466 0x106c1c584af0c1e 0xfdc02986db088e) (w 0x240b78b6b042a 0x49c097836f06d6 0x20bc46087e48c87 0x1be46eb88528df3)) (q (w 0x183c14686431bea 0x111c20d838b095e 0x28cc40f86db1972 0x4bc5b58bd7042a) (w 0x52402c816f00a6 0x241b5836f024e 0x74c6a8412787ee 0x4bc46b8d50825f))) (q (q (w 0x2e32097cdf50fb6 0x4bc4498df51d5e 0x2304415412f86d6 0x190e0e582158fc2) (w 0x1f9a36dc17518e1 0x1b6c0a488c1147a 0x4bc51e87c68db7 0x5d45eb881f02ea)) (q (w 0x1ef61b78bd68e37 0x1f9a3efc81f18e1 0x28f442c881b116a 0x1d404880990fbe) (w 0x4be40f87bd025e 0x1f523dec14d1261 0x2dd2097c71b025e 0x2494221471b99aa))))) (q (q (q (q (w 0x7c73983a10fbf 0x2438983f70e36 0x4bc0b7812707ee 0x3c243ef412f86d6) (w 0x13dc68d801f12f6 0xfdc004871309f6 0x34da38dc12f024e 0xd0c36d44eb89d6)) (q (w 0x330450988f5149a 0x11f45eb8a63115a 0x49c1fb84eb09e2 0x14c0b7812f06de) (w 0x37d432144eb8e36 0xbcc2a888bf168a 0x35c41a182c30592 0x5bc0a4836f0cea))) (q (q (w 0x112c5f584ab18da 0x4bc278801f19ce 0xfdc093836b09d6 0x25ea093c71b00a6) (w 0x1c6c0298127115a 0xf92093c12f07ee 0x25c43ad412f8906 0x8c40a043e5820a)) (q (w 0xc0a118c4ad1e7e 0x2e44415888905ea 0x227a181c7091082 0x228442288571c42) (w 0x2400284788957 0x34e2275c7d50132 0xfdc00f8443124a 0x2c6c13e46438faa)))) (q (q (q (w 0x1d456289790606 0x13ac3ea80990122 0xfdc52e853b181e 0x25e418f4303824e) (w 0x2d741a046db958a 0x1e6414281f304d2 0xc0c36d8a6b0fa6 0x10fc1d0838b0842)) (q (w 0x4cc29d8c0f0c86 0x24403a812709ee 0xfdc52e87d500aa 0xfdc27d847d08d6) (w 0x1d42cc88408607 0xc0c43884eb0faa 0x1f5404c882b024e 0x1f5c03c81848133))) (q (q (w 0x27346fa882b0fc2 0xa3415780ed03e6 0x12242848b55099e 0x14ec660884111da) (w 0x303c2d28d431ae6 0x52409383f70012 0x5d40bd805300b2 0x23a43f141858132)) (q (w 0x20ac1cc87e51636 0xe34209879d0d42 0x37d422581cb0d1a 0x52409383f7000a) (w 0x5d40bd805302de 0x72e0c285390132 0x1a840828aa10365 0x14e42098ce68607)))))))) (q (q (q (q (q (q (q (w 0x49c04c817b030a 0x1ccc2d683e2887f 0x20e434c8d2d1462 0x27c442288471b36) (w 0x1dcc3bf810501fa 0x202c65f883887c7 0x1a8c0b781491b36 0x49c04c817b158a)) (q (w 0x26fc47444eb830a 0x39a410086990abe 0x142674d885910aa 0x142442b85eb1031) (w 0x3c1f184eb01f6 0x26dc35087b70366 0x109c21f879d0f9a 0x5bc0a4803d09ba))) (q (q (w 0x2640bd81850396 0x8045ff43e3824e 0x20b4411824309d7 0x2f5a2f5c821105e) (w 0x339c04c464382de 0x1c2614c82e28db7 0x215c04282010a12 0x1bdc0dc8f7710aa)) (q (w 0x6e63e687b7158a 0x12dc0dc81ad063d 0x10fc56289790db6 0x72c2f583e31082) (w 0x49c01e8427030a 0x2640ba817b0292 0x2640ba8642830b 0x2640ba882a8373)))) (q (q (q (w 0xc7e1a4892c8397 0x29043ce8303136d 0x61453088710292 0x49c04c805307ee) (w 0x2062181c1cb0372 0x375c42288a104c2 0x12bc307828d10a6 0x120c5198dc109fa)) (q (w 0x5ec0b781490606 0x14c5308871115a 0x32e40e581b9024e 0x61404c805907ee) (w 0x224c14b895084c3 0x11ac519881510a6 0x5bc0a4810507ca 0x112c1c688ad02f6))) (q (q (w 0x21c413081cb0372 0x26402983f714c2 0x2660938841030a 0x49e04c8ded0015) (w 0x36a0c2c48909e9 0x3d3458240db851a 0x16fc2b2878a8373 0x2ec56241cb88b2)) (q (w 0x19242fb82de84c3 0x15042ed42df85fe 0xc0e1e68bff0f22 0x2e441a9830b0d25) (w 0xf343868cfb12aa 0x393c3098eea87c7 0x11419743f791a6 0x4cc29c432f865a))))) (q (q (q (q (w 0x14266f98126887f 0x25aa2a0c5371021 0xd940d245658a6e 0x290c420436580d6) (w 0x17de18e81468bd7 0xcb2321c3190281 0x251c3518d8d06e6 0x1b6e14b87cd158a)) (q (w 0xe0e1c1873f08ad 0x211a0d1c3950345 0x2e7c31b471b933a 0xa0c4f7463786c6) (w 0x45c01782ca8e7f 0x1f4e3e088908f17 0x27d23eac0e50715 0x7b23efc23b0482))) (q (q (w 0x1f5c58647f19c66 0x1fe629b8c0c8fe7 0x3dda393c68f0e4d 0xd940fa48019c06) (w 0x3cfc267436581ba 0x24b4445480b9eaa 0x20662e089609023 0x7fc3498df71001)) (q (w 0x9f4120823b03f2 0x2006562897904f6 0x214a40dc3f118f9 0x125a2dbc88b0b6e) (w 0x134400e8ae71e7e 0x71c0eb8167000e 0x20760e4811f1352 0x209e4138ea5055d)))) (q (q (q (w 0x32a45d0896717e5 0x19dc34f8d530b52 0x218c448863f0c8e 0x32a231fc38b03ae) (w 0x1d4c21b844d1372 0x18fc18e864d03ea 0x1cec1c586130c06 0xf343d887910f3a)) (q (w 0x12ca31fc2f510c6 0x10e42268ca907aa 0x183429c8753086e 0x4fc0c6818f0c7e) (w 0x209c57382cb028a 0xecc00e879d0e76 0x75c00381c9071a 0x382c1c5801910c6))) (q (q (w 0x59c40e84d11216 0x71c1b6836f03ae 0x72408f89a919de 0xae405e8dac831f) (w 0xb7417080ab0ac2 0xece10088fd0a92 0x219443f8a051129 0x1bdc3db8d190766)) (q (w 0x390456287cd12f2 0x2f3c4f285cd089a 0xe2c6e480af015a 0xe340c682f502ce) (w 0x7840a2880b1e7e 0x340038b9d09a2 0x63c017890b038e 0xdbc420836d19de)))))) (q (q (q (q (q (w 0x63e0e4811f1352 0xe00186ab0211 0x42605a841f0159 0x222a0c7cc07031d) (w 0xdbc42088531d36 0x8c0e3814906da 0x7620f0c1c9023e 0x2a041ff43b3831e)) (q (w 0x59c21cc4d11ac6 0x7840e183b303aa 0x8c0e3836d19de 0x47c00281c90a76) (w 0x10e20f0cc07031e 0x63c0ea8167000a 0x47c0498cef038e 0xd0c40844398392))) (q (q (w 0xa1c1298b950b4a 0x1b420e810904d6 0x7540e484670712 0x11fc573426b90a6) (w 0x2bc669826a850f 0xea4143838b00da 0x6421c8c09003a 0x33bc0a481d502ce)) (q (w 0x724049836d038e 0x7840c7811f000a 0xea43cd401d8766 0x1b4035838b03ea) (w 0x24640e4867e8127 0x47e00e82eb003a 0x24a0b3c01d05d5 0x1e2c0a2813f01ca)))) (q (q (q (w 0x59c08b8919005e 0x2f5c00e81c9023e 0x7448c4093803a 0x47c01782ea823f) (w 0x1694445411f803a 0x19dc449879502cf 0x3b4c20e8bcf089a 0x51411581f504d2)) (q (w 0x242c1c581090f16 0x394669888d0046 0xbac08f8117027e 0x72448c809317ae) (w 0x2b9c1c58027003a 0x39447a80071216 0x47c0e48117027e 0x7448c8bd705d6))) (q (q (w 0xd0c3dd401d8126 0x296c0b7888b0342 0x24645eb81c900c2 0x122c0b584f28047) (w 0x24c529800a8127 0x2002049cbd7003a 0x6a433387a1057e 0xf3437f87bf0356)) (q (w 0x214c415834b052e 0x1d42d285b6822f 0x2bc05b826304da 0x50c626892503ea) (w 0x72408b88410232 0x300c01a806109fa 0x264477891905d6 0x74005816f0126))))) (q (q (q (q (w 0x2d4c601411797ae 0x24c08b810f01ba 0x24e48c8bd705d6 0x122c0b58d311125) (w 0x10bc449411797ae 0x24c08b800b02de 0x2c32049cbd7003a 0x21040458297019e)) (q (w 0x90c07681190dc6 0x2b4226822b028a 0xe2c0fa8035015e 0x218c74c888b0a7a) (w 0xfc40c280e301ca 0x2640b783fb00ae 0x2c288806108ca 0x740e481171126))) (q (q (w 0x214c48c8bd705d6 0x3b92067c09307aa 0x1843c081a101c6 0x2b41e38d7d022f) (w 0x3a8c1c58035015e 0x724030805707e2 0x196c48c8bd705d6 0x300c01a8bec823f)) (q (w 0x67c161826e831f 0x3742458e3f031e 0x740e4811f0016 0x196c48c8bd705d6) (w 0x63e0b5800a823f 0x24c067894d023d 0x261a049c01d17ae 0x7400540cf8236)))) (q (q (q (w 0x3aa08dc093019e 0x32a450f89e513ce 0xf2c21b853b028a 0x29d439d838d074e) (w 0x31f4145879d176a 0x15c23e88630c36 0x71c26787cb00ea 0x264089836f1526)) (q (w 0x3b474440eb8392 0x47e3fd81d90f96 0x142c28788ab0a71 0x47c0c2841317b2) (w 0x3ac429836f1082 0x71a075c0930236 0x7540eb81131d16 0x724067801d01d6))) (q (q (w 0x740498a030126 0xd245218b0e8127 0x7400588150642 0xdbc42081d50226) (w 0x111a067c8530126 0x37747ad40eb91ea 0x207c4e287bf0eaa 0x16fc2e483cd0f3a)) (q (w 0x10942d48dd91b9e 0x46e05780350716 0xe2c20e85a51021 0x290c28c811b124a) (w 0xdbc420809301d6 0x164026805b0292 0x75c067808f038e 0xd240e481d50226))))))) (q (q (q (q (q (q (w 0x382a026c853102a 0x20541a4804d1486 0xdbc0e388410292 0x75c08980cf011e) (w 0x1360e481d510a6 0x16e21d81df0015 0xfe402f8a610c39 0x25c02d816500c2)) (q (w 0x33e026836f003a 0x249c23f853715e1 0x44c3fd82fd0f42 0xdbc42087cb01da) (w 0x2a08dc853070e 0x46c08fc43b1376 0x33e02680cf003a 0xbf43d0843f124d))) (q (q (w 0x1f2c07681130ff6 0x210400e809700b6 0x134067885306de 0x954131803a80b7) (w 0x23c030811300be 0xff408f81650f96 0x740e480cf00b6 0xee1c4804d0126)) (q (w 0x283202dc16501d1 0x1ad4562408f82c6 0x1f2c00580b902c6 0x214c1b78841003a) (w 0x1e8400c40cf809a 0x3a45458a8481d3 0x7143fd805b05fa 0x33c07681130876)))) (q (q (q (w 0xdbc420803b10a6 0xee02680930392 0x222202dc1651e8d 0x1d469389770266) (w 0x740058163038e 0x7240ec811300b6 0x7240b1809e819f 0x44c00e800b003a)) (q (w 0x9c5ce409f83b2 0x13441d38b9f0a2e 0x6404f80091aca 0x764089801d019e) (w 0xda42e185b6804f 0x684167807504e2 0x44c0e3804b033a 0x594049802703b2))) (q (q (w 0x1340e4803b013e 0x1e7439d8ae2819f 0x1094226807510c6 0x71c0258057019e) (w 0x76408981c902ca 0x24c0268027013e 0x25dc44440cf8076 0x33c1c58bb5074e)) (q (w 0x1d4025819d01ca 0x5941b781c71082 0x76408981c9013e 0x24c026803b004e) (w 0xe84118838a8097 0x740e48bb5099e 0x10f4223409f8226 0x106420f895b1112))))) (q (q (q (q (w 0x210404f800b011e 0x9c025805b06de 0x13401d81d90226 0x9e049801d0392) (w 0xee52183730f41 0x218c22686891055 0x3aea025c027071a 0x132a026cbed01ae)) (q (w 0x2f041b8405b88fe 0x12e025802705d6 0x11fc047c6290c1d 0x210408c8642813f) (w 0x2cb4146809f1486 0x72463a88930696 0x253c0ad8bd701ca 0x360417581330ee6))) (q (q (w 0x118447a81331056 0x24c48c885310fa 0x12e025844d004e 0x3a3a067c01f0995) (w 0x2940ce40e98292 0x11e406e8bed01ae 0x131427e83d5088e 0x20ac235815b1eba)) (q (w 0x7241b88119099e 0x2f5c0258919003a 0x9c049887d10a6 0x9c175879d0eaa) (w 0x47e01382ea8237 0xfcc0058db918b5 0x1e9c2d4859f1656 0x7242ae8e1705ea)))) (q (q (q (w 0x2f5c29d811f003a 0x222404983cd0f62 0x9c44886150236 0x5965d78a6a82c7) (w 0x22320e2c6151c51 0x14ec025816302ca 0x1efc44981c50b52 0x24c448811b079a)) (q (w 0x90c6bb416390a6 0x58c3b9877f1116 0x21f408d88631112 0x238a0b1c8530126) (w 0x7f42fe86190c2e 0xe445e08841052e 0x16b42d78af9071a 0x5963e687b70a5e))) (q (q (w 0x36e41db804d0999 0x2cac1f983850016 0x2f5c00e81c90b3e 0x5942c7404d9232) (w 0x2b920b2c52f07b6 0x594445804d0b52 0x1e44448887d0a76 0x1dcc4fd877f079a)) (q (w 0x214c0b188631112 0x24c013811b023e 0xe1c535404d911a 0xf6c2c785a91726) (w 0x31545bc888b0a5e 0x1dfc43e853b014e 0x13443188890ee6 0x12c013809302c6)))))) (q (q (q (q (q (w 0x3a6408b404d8236 0xb2c1158dd103ea 0xf2c0a280b7015e 0x12c0e484d1076e) (w 0x2c03080930032 0x7408d811f0de2 0x9c48c804d17ae 0x4d421e80ae82c7)) (q (w 0x10ac2ee416580c2 0x16a42df888d117a 0xe2c41584251eee 0x11fc26283db1116) (w 0x1e743aa887d08d6 0xd457883cd0f22 0x204c0a48dd1015e 0x4644208165033a))) (q (q (w 0x2c030816301da 0x72448c88631112 0x9c5eb804b003a 0x13437880930032) (w 0x1a02026c11b023e 0x224c541888d0c26 0xd40fa8b9f1d3a 0x323c6e2888b0066)) (q (w 0x2f5c17581c90122 0x2a08dc4fd1232 0x646ba811b0de2 0x288208fc2eb003a) (w 0x37459a81410b9a 0x2d9464f4163821e 0x2c647811b00ca 0x2e7c6288e7b02c6)))) (q (q (q (w 0x24645eb801d1896 0x46e08f81c905d6 0x46417a87a11081 0x3d046b2865701da) (w 0x2c4c01a8ba517da 0x7408f811b026e 0x724175891917ae 0x319c6a586568237)) (q (w 0x46442087a105ea 0x47e00e8d6501da 0x2cd42678b530f11 0x2f5c08f810f01ba) (w 0x3a7a08fc2eb1232 0x2cd4267838b01ae 0x2b8209bc10f01ba 0x133c2688c65071a))) (q (q (w 0xb4475e8ee482c7 0x4ec09a86530302 0x14bc3e687b702c6 0x3714059888b0066) (w 0x2c23c8061191e 0x7408f8c4b026e 0xbac444891917ae 0x1340e488530236)) (q (w 0x47e04980270096 0x9b407280a90715 0x45c0fa81a51a82 0x2cc01980351dca) (w 0x2c23c80611b8a 0x24645eb82eb0392 0x3b946e880b28153 0x4ee03081810f02))))) (q (q (q (q (w 0x72408c81651081 0x2bc6e8811682c7 0xedc1e58117816e 0x18409d816309a2) (w 0x35d4378800b0152 0x7408d811f16be 0x214c48c8bd70126 0x72402582eb1112)) (q (w 0x45a026c04d004e 0x3d0c0b340a980c2 0x66c16481f504ca 0x504019846b01ae) (w 0x43c0e48bed099e 0x218c049887d01ba 0x1b421084150266 0x13f40268b350716))) (q (q (w 0x43c0e48b53026e 0x2f5c013891901ba 0x153c2f540d7804e 0x21f40ad87d3184a) (w 0x224c429834b09fa 0x4cc00c8ba7173e 0x9c5eb804d0126 0x2f7208bc0271056)) (q (w 0x39424b411b8632 0xd0c07681a5099e 0x47e0e48a430076 0x125c0548135099d) (w 0x1e040d080e51d7a 0x46c420811f0292 0x12c04981c9197a 0x35c005806110a6)))) (q (q (q (w 0x45c48c8bd7003a 0xa054c027009a 0x36340ad815d002a 0xa5c17f811f123a) (w 0x214c09684b71082 0x35c0058061007a 0x45c48c8bd7003a 0x24c43e8ac50dee)) (q (w 0x3af409d4003804e 0x3940a081810592 0x46462684cf092e 0x2f5c02580930392) (w 0x9c06b800b1232 0x224200ac117003a 0xe00a80a90006 0x28e200acabb00b5))) (q (q (w 0x541c584250b52 0xf6c16882c90282 0xd4134888b03ea 0x2bc0598cb90066) (w 0x5246e880590686 0x7240ce84650302 0x24c43e88530096 0x184026813310c6)) (q (w 0x2f5c00e80d70016 0xc08b80271232 0x15465c85b6802b 0x4d4057807500ae) (w 0x184026804b0392 0x246400e80d70016 0x9c5eb80150006 0x2dc11581448007))))))))) (q (q (q (q (q (q (q (q (w 0x3674059403d8066 0x3af40fa8ee504e2 0x13441d3838b007a 0x13402581c90006) (w 0x7406b800b00c2 0x39407181171232 0xe0138bd7002a 0x7d41c5826d1d41)) (q (w 0x2bc0598033006a 0x39400189971ba2 0x18408b801501c6 0x7245eb89190016) (w 0x12c0138093003a 0xe01382eb01ae 0xd464880571d59 0x29743578c030016))) (q (q (w 0x7240b88489030a 0x24645eb82eb003a 0x640d040158006 0x7240b6856300c2) (w 0x37424640278006 0x74005891b02d2 0x12e5eb82eb0006 0x334c448863511a1)) (q (w 0x2bc6e4844d0b06 0xf2026c9190392 0x17544448cd302ca 0x13402b85a51972) (w 0xdac42080610392 0xd842b1801918f2 0xd741ac81f50066 0x24641758015004e)))) (q (q (q (w 0xc025825117ae 0x17c65c84f8809b 0x944030804d07e6 0x12c0b6836b1082) (w 0xcd448c800317ae 0x12c48c8015004e 0x361a013c00317ae 0x641ae83f91e4e)) (q (w 0x3945d18c790336 0xbac0e48251004e 0x184001816d002a 0x9e48c8bd70096) (w 0x25dc47b83a71111 0x2dc212822f0716 0x1d41b588410392 0x7d40198c7901ca))) (q (q (w 0x644cb835d06b2 0x2400e805f08f2 0x12c030816d002a 0x2464175800317ae) (w 0x1342268734809b 0x222c43e888d0b9e 0xd744318075004e 0x644cb83611126)) (q (w 0x2400e805f08f2 0x12c030816d002a 0x1365eb80031232 0x1346698283016d) (w 0xd6407281f50066 0x644cb8c7906ba 0x740e4805f08f2 0x5b4004801505d6))))) (q (q (q (q (w 0x2f5c02580610006 0xd640cd404d9232 0x1894371405981c6 0x39447a886307b6) (w 0x2bc115844d028e 0x1540fa803313ba 0x5443e82390496 0x18402c80271116)) (q (w 0x2f5c025816d1232 0x16e0e4800305d6 0x26ac1158eb711e9 0x17e01980af015a) (w 0x39402883a10715 0x6840cd80670032 0x15c02f81f506ba 0x9c02c805b009a))) (q (q (w 0x54025816d00c2 0x2f5c17580030392 0xac41a040159232 0x92c025c36b004f) (w 0xd74623800b02da 0x740e481f300d6 0x24645eb82eb0006 0x164025404d802a)) (q (w 0x27fa025c1c90006 0x3cdc33240518506 0x1eec4458c6b0b52 0x2a7c44840578c2a) (w 0x144446801500ae 0x1340fa82eb0066 0x1460e48bd71232 0x14202bc1191899)))) (q (q (q (w 0x5444983890c7a 0x18f40728c7880a3 0x2f5c1b082eb0442 0x17dc27e87d280b7) (w 0xbac01981c918f2 0x594444405f9232 0x21041e383a7007a 0x15c02f80e50716)) (q (w 0xd0c1b080511126 0x2402681f50096 0x5b402c8919002a 0x72400182eb17ae) (w 0x8c5d38992807b 0x223400a86410c2a 0xc742c086548047 0xf343d880231122))) (q (q (w 0x6641c5803d006e 0x14402d805f01ca 0xd0c1b0889300ae 0x2400a89190096) (w 0x2f5c0b6805903ea 0x1340e4800305d6 0x22243e78ba68047 0x2ffc3ca82011126)) (q (w 0xc0e480571082 0x5448c8bd705d6 0x1e544494015889a 0xe2c20d899706c2) (w 0x51c44680e5002a 0x2bc141822b089a 0x17402a89dd1116 0xcc011823904a2)))))) (q (q (q (q (q (w 0x7240b6805903ea 0x24645eb82eb0006 0xcc09f4015809a 0x43c06e805903ea) (w 0x72400a800b02d2 0x2f5c1758003003a 0x38200ac04d1232 0xcc1c581f5054a)) (q (w 0x5a408780dd16a6 0x184036800b17da 0x2f5c48c804d002a 0xc00e81c905d6) (w 0x7627e87c0802b 0xe001836d0029 0x66a00ac22f0211 0xfc10140238586))) (q (q (w 0xf343868bff0ed6 0x1f3201bcac512f2 0x33da01ec2f90d3a 0x12e0028de90762) (w 0x32dc11d82d70659 0xdcc6c780890d26 0x1364bc82fb05ee 0x1464c086c9073d)) (q (w 0x308a02ac0ed1525 0xb8426582f5071a 0x26da02bc0ed003e 0x4c474405982aa) (w 0x11c518405b8022 0xa5c1714047808a 0x17e2968a4e80bb 0x39c4171828d0bf1)))) (q (q (q (w 0x333444240678402 0x2a61a386cc8127 0x136a057c5111029 0xb7c26140b38a6e) (w 0x2de3da89470e92 0x6ea06bc4831925 0x2d242e640e187d6 0x426771866481cb)) (q (w 0x24a087c8cd10f9 0x172049c749016e 0x41446c405d820a 0x45e3908db4816f) (w 0x276208cc68f1d05 0x43c3ad411b8c2a 0x21c43ce86a11082 0x4b61c283b4823f))) (q (q (w 0x4d631783631929 0x43409bc16b17d1 0x14a209dc48f0556 0xd2c496415d9d1a) (w 0x18e40f8828482c7 0x321c4cf8c951cc6 0x59e78681658b7a 0x5a61748a3b03e9)) (q (w 0x224a0b6c10f154d 0x14c448187f71c1e 0x13f444586990ece 0x3d7456383dd0206) (w 0x224423889330e8e 0x5b4001887110a6 0x1a843b9898f0a7e 0x60643e879d0e96))))) (q (q (q (q (w 0x2cc0c2c80d1115 0x6660018871084e 0x32c465c87690edd 0x2cb4498828d0472) (w 0x203444585370696 0x1dcc4a781991126 0xc438885302b6 0x21f40c0842702da)) (q (w 0x60613280c882db 0x50401780d30255 0x3a0479440d3828e 0x28d44388efb01fa) (w 0x1d54076807f010a 0x56c3ce88d9121e 0x218c2c488530333 0xc2c5c841a182da))) (q (q (w 0xa4c1a38e3303da 0x1a8c199892d0536 0x21ac4338ac5121e 0x5b40d3884d1b2a) (w 0xf545488446834b 0x1e451a88711e52 0x243c4c780ed00ea 0x6ee0ad877311b2)) (q (w 0x6860d081a510a6 0x69643581511075 0x21c208fc133023d 0x2e3445041c58266) (w 0x11fc56d8d0683bf 0x180c515860483c3 0x88626884cb01da 0xe9c2a689890715)))) (q (q (q (w 0xa044cc42218442 0x2b4c5d481f50716 0x78466982211956 0x36843ee82430032) (w 0x6840598867109a 0x38cc375422182da 0x8c615c829f045f 0x243c6eb892d01fa)) (q (w 0xb54110887111b2 0x219c0d38d95109a 0x2ce0b681a10166 0x21c449283a71379) (w 0x3b40828dff0d3e 0x15ec03985d10686 0x684059883b1d6a 0x2efa039c16d109a))) (q (q (w 0x3c7433640b38aea 0x8861e7853708ba 0x2052125cadf1681 0x9460ad888b063e) (w 0x92c1d18255973e 0x17bc51d8e4484cb 0x2cc5a085c916c6 0x9a618589f48167)) (q (w 0x1cc429822104a1 0x90c37c42518342 0x37fc135c3430072 0x7d457b8b630716) (w 0xe8c128863705d2 0x214c0ad82650166 0x6840398221034e 0x95413586748167))))))) (q (q (q (q (q (q (w 0x11742308a130c5a 0x69c429815b0166 0x1ce0d080730442 0x1cc059c1a706e1) (w 0x21345c6886c80e7 0x7d2110c07302da 0x241fc880704ce 0x15cc46742518a6e)) (q (w 0xaac59e838b0746 0x306c09982510016 0x95629b8ad31612 0x24b2132cb8d0fd5) (w 0x56c6eb88770462 0x994230844707aa 0xb5436780751b42 0x88412a885303be))) (q (q (w 0x1ce05981a100e6 0x11240fb807513f9 0x1cc43e41a18ab2 0x886099886e80e7) (w 0x24520b4c5bd02d1 0x1d544bc84c51912 0x5a4445879d158a 0x2bdc42980a7021e)) (q (w 0x5b4431870f08c2 0x21f423881a71232 0x8c6039800310e2 0x2dec3a785010241) (w 0x156c03486a90f62 0x9642e082810bda 0x50417a831103ea 0x18542eb84d709aa)))) (q (q (q (w 0x3bc2034c10d0b12 0xe343d884430e9e 0x1c1417a85210c92 0x3c9c00580dd00d2) (w 0x11c42308de90392 0xbac11b800310e2 0x204444888930c2a 0x214c0ad88930696)) (q (w 0x69c48c887d0462 0x1cc0b688630e1e 0x29c6d8873680d3 0x58c445412195ee) (w 0x48412a81419126 0x1c3c43e885302b6 0x218c03481a71232 0x46a034c16d00e6))) (q (q (w 0x2244449810f0696 0x8c4001887110a6 0x1cc034884110fa 0x2cf4154826e8237) (w 0x380406e849b152e 0x3c9c0058a270386 0x5042308de90a6e 0x2f5c09081c905d6)) (q (w 0x46c429815b00d2 0x69c48c816d10c6 0x218a034c07310fa 0x21f40ad8073954e) (w 0x1a4a090c8530237 0x90c366416d9c06 0x66418383470463 0x1c5c4bc8eff1b46))))) (q (q (q (q (w 0xb54213853f158a 0x4840348891111a 0x4820ccc87d10a6 0x1d8a08fc199023e) (w 0x1bfc1468dbf1ca6 0x25e40d382f506e6 0x18020cccac50d76 0x40c19286991c1a)) (q (w 0x36fc3b1837704f6 0x21c429f81a70332 0x2b1435d89790e2e 0x41401d42558006) (w 0x2b1c1ee82551082 0x1d2c3aa89fb1266 0x2b143ce87730d76 0x214c43e810f08e2))) (q (q (w 0x47c001887110c6 0x4c26a80508077 0x161479981b5077a 0x102456286bb0ec6) (w 0x11c43ce8755098a 0x12456540519df6 0x40c07e891504f6 0x13142048051035a)) (q (w 0x1e7477d89790eaa 0x21c4238853f158a 0x224442984270006 0xec08f887d021e) (w 0x14608281c48077 0x21c407e82691121 0x21403f80ed009e 0x243c46c82bd068e)))) (q (q (q (w 0x47e4298a45147a 0x2f9c1a383450001 0x368c77f833317fe 0x1c5c4bc86a3141e) (w 0xb5429f889f158a 0x21c407e89f4838b 0xc2c1a380ed146a 0x21403f88d9060e)) (q (w 0x7145228a3d0f1e 0x1a4446811f10a6 0x291208fc1210076 0x368c1a383450462) (w 0x716562871712f2 0x210208fc11f10f9 0x4840998871016e 0x174205bc853023e))) (q (q (w 0x221441f82ff0442 0x48408f80b710a2 0x32e43b48b20816f 0x9ec0fb82390dca) (w 0x22c562897904fa 0x47e001853710c6 0x218a090c0e30f01 0x56c0018871030a)) (q (w 0x2dc01d8853023e 0x2e4373411f90fa 0x24c4146823b1962 0xdcc183830b0dfe) (w 0x1f545a741858006 0x88629b88b917b6 0x7d411c85c51319 0x32940fb820b04f2)))))) (q (q (q (q (q (w 0x116c0328f8484ab 0x88412a889284cb 0x25e40c282650e16 0x24640878ac50e2e) (w 0x14dc17588531122 0x69c5eb81c900d2 0x47c16a80b70076 0x135c26a8454830b)) (q (w 0x248c26c873d0b5a 0xd1c1a280010ad2 0x375c4968bff06e6 0x222c1e687910486) (w 0x214c448888d021e 0xc43880690a7e 0x109c05b81d30076 0x60c2811f05aa))) (q (q (w 0x1fc0fc834712e9 0x1bdc6d4801106ee 0x3ddc562879f0e2e 0x414429810f12fe) (w 0x400188711082 0x3a8c6694001816e 0xee0f1806b1c8e 0x2102034c6970db1)) (q (w 0xa8c431406b9162 0x47e045878e816f 0x244445c8a1b14d1 0x13c33889b105de) (w 0x302c79a404f8a6e 0x61604c83f50b7a 0xd2c0d3801d02f9 0x118410a401d90a6)))) (q (q (q (w 0x300c63e85090292 0x224c429834b003a 0x69c44889d1030a 0x2dc000809907ea) (w 0x35bc0c78814803b 0x28f403a83491412 0x74429888d04c2 0x405b809907ea)) (q (w 0x302c4bd8508803b 0x2dc00e81e482fb 0x7dc13c401d8002 0x12640f78d32831f) (w 0x83c43d8bdb1ace 0x13c0e1800b07de 0x1592027c5371886 0x14dc54c84831c02))) (q (q (w 0x224c1a5870683cb 0x2d2a10ac4fd014e 0x11ac2c284c309aa 0x5240ab815309ea) (w 0x1e743a586a10ec6 0x6a40cc837684ab 0x1f04332841104aa 0x5a4449834b0c2a)) (q (w 0xf3438687bf042a 0xbac4388001046e 0x24645eb889110a6 0x740d388630006) (w 0xeec6d9889282d3 0x2f5c27e8c030a22 0x5242278b1884cb 0x1cec350876304aa))))) (q (q (q (q (w 0x12ec26c42558f3a 0x14c410386010ad2 0xddc3b286d1064a 0x3f408181990d2e) (w 0x9f412082550352 0x25e41328dbf04f6 0x1f34562870d13ae 0xb540b4888d079a)) (q (w 0x21c400085890a7e 0x218c001889110a6 0x1e820b4c01d034e 0x666420897f020a) (w 0xc429887102d2 0x117c2214169803a 0xbc79f42078746 0x49c5f5801f04ab))) (q (q (w 0xfd41038c0311d6 0xc0e4800102d2 0x7448c8bd705d6 0x13a41024169834e) (w 0x142c2888bb71126 0x317a102cbd709fa 0x8dc73581f5169a 0x99e29b8405005e)) (q (w 0xe2c66983ab138d 0x14dc5e5826703ca 0x2b341104267805e 0xdc429b804f041e) (w 0x296c618800b04ce 0xbac0e48001040a 0x69c48c8bd710a6 0x49a00ec169003a)))) (q (q (q (w 0x22c2db404f9806 0x6660cc887082d3 0x218a102c00310a6 0x24b20b4c01d02d2) (w 0x164c0a485a9151e 0x340c24283d51a3e 0x6841d1897b0716 0x38443f4826788c2)) (q (w 0x227c42d8c6d141e 0x2c08e8ac512f2 0x9a604c853d1612 0x1dfc1348b8d1151) (w 0x7442d80010ee6 0xd1c11f832c84d3 0x55c00882fb162a 0x1743ad85291646))) (q (q (w 0x251c3518cd710e2 0x1f3456282970d42 0x227c13488490f3a 0x8fe00e853d10b6) (w 0x2c2404c811d0015 0x384413387e0823b 0x4744bc8c6d0486 0x99e04c8b090016)) (q (w 0x53428283811735 0x2c4439887610eee 0xc2c20881ed0d82 0x33ec3e0834d0cca) (w 0x224c1a58615185e 0x222c00580b904ce 0x2c24429811d10e2 0x26429e84dd0a7e)))))))) (q (q (q (q (w 0x2b1438b85d70002 0x1dfc1e687bf0f62 0x740b4823f0ee6 0x214c0998198823b) (w 0x222a08ec169023a 0xaf442983470462 0xb544468a45147a 0x47456289790a7e)) (q (w 0xa5c5914199803a 0x664429884112fe 0x8a443887cd128e 0x5a400e853d023a) (w 0x2f4c24280da823b 0xe8c1a1806d0716 0x8540d0819f033a 0xf3456287bf12f2))) (q (q (w 0x214c0e4853d021a 0x5ac17580dd1116 0x24642308de90016 0x41028bd70132) (w 0x740d3889102d2 0x6ac49640db823a 0x5ac0cf89150686 0x25e40ca800b01ba)) (q (w 0x2234562820504ca 0x22445eb888b01b6 0x4740e482eb10a6 0x5a404c801d034e) (w 0xd0c49640db8002 0x122469184d2823b 0x8dc3f041998132 0xb446b81f50ff6)))) (q (q (q (w 0xb62888db105d2 0x47e429811f10c5 0x32fa0d0cdbf0b6d 0xb440a8243029a) (w 0x21c47c08ac50d46 0x7444580010332 0x36c448816910a6 0x6660e2888c805b)) (q (w 0x14fc016888b10a6 0x2a016c2d5003a 0x2f5c0ca813b8276 0x36c0d3802d05d6) (w 0x2cc00081690132 0xb6151886a8003 0x1ef206dc84f10f9 0x14ec69441698692))) (q (q (w 0x32842e941c58002 0x163c43b81e88453 0x2364487800f1462 0x7a62c78b1d0822) (w 0x111c2308da10fc1 0x1d43bf81e907aa 0x1e7448787730eaa 0x175c4d7887d1116)) (w 0x71408f865b0002 0x1e990a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1761313),(10,70427492918818678030581896),(12,995415378846400626),(14,1117021915707818015),(15,14161666199),(16,136903090692231),(17,54710497992602620552970380),(19,465521978768795551508016021619),(21,9187577556224219463794),(22,1117005965338869791),(24,8560226112736668622983),(27,255033481667287217550836064274),(28,270248416054083610),(29,596753294007457792766359249038),(30,2454453844411180794473893188698150),(35,58830448975883),(37,70730683825116388485349511),(38,1072150977612830373816752676882),(39,8670956116774759932038),(40,1040445317067300887),(42,120410952581143),(43,7261870236195220250834057556320294),(44,409845160357314579),(45,517972787932028935),(46,93695994163116321102151711),(47,1612416774937829446),(49,9150666024536668110878),(50,936862535705043083),(51,886458763679773548575596142614),(52,164378196393990),(53,12214804512),(55,139104932995279),(56,1121528813870399654),(57,113251845398554),(61,17594266599438),(68,213860313350159),(71,1121513419297931378),(73,1042420474522404676952757035030),(76,14698537099),(77,1085496717980836020),(79,1121514519010885746),(80,9298240005717674803242),(83,1139543211708235809),(84,747746613587538379793311891498),(85,1080992565912535083),(87,139103053766684),(89,12483739679),(91,13824688159),(93,238046415151118),(99,7896026205551422775430),(100,4462669911486872350414054800588938),(103,118211393142935),(105,4340958121495338938979303585644689),(107,1121520566727778418),(108,103367400792108542871592982),(109,1053962173397303322),(112,75264672234066509316030578),(114,9187564043222757023858),(115,139104395567159),(116,698121168120897578),(117,954876934013198478),(120,968390482010407062),(123,1049465171377447046),(124,1139532211961094177),(132,114857251103395483030028348),(135,119859249930267),(139,35364179619045444489150503),(140,30830486416546749686562822),(141,981897972424114207),(142,103911029956634),(143,113262180171807),(144,66497598507309101627875467),(145,968389382498607239),(146,93700901424897285605965855),(147,1058466873409659014),(148,826971452515142071626267508750),(150,963883583713894534),(151,9187519000632098349170),(152,30239187271703),(153,15503909071),(154,9335137998011993661554),(155,66196437058138960930455699),(156,3691249689),(157,66195440839381188409868402),(160,138554169057306),(161,55315034689386229911437448),(167,391858252256043039),(168,175929981067296),(174,26296202859673312393682958),(175,4243160996958571937803),(176,27202970889757340920266758),(177,68726657867802),(178,626472622171607642554435346547),(179,6490997545790706143305672766152736),(180,32438411845661),(182,16624648679265192862998538),(185,1116994966062030880),(187,31608697295079588116064290290408068527680766754822),(190,9335137998014544208072),(191,1139547609620979900),(192,36558191909944769534374045653771845770),(193,12215058464),(194,9335137998014544208058),(196,436943330585811472800078855681969345478671),(197,1288047087694594070),(199,20268245034),(201,1288047087694561294),(202,113811735502881),(203,235859405758615),(204,8854919096619766300704),(208,128656686399646),(209,463918595677175822),(210,11807033213143613030432),(216,1540279456911474758),(217,1288047087694594062),(218,1288046537603203086),(219,1558296054712582170),(220,517972787999858726),(221,596756922039106047840857882655),(222,32038784983802034270830602),(223,1135039063399309484),(224,8671010155020405497970),(225,1058470170803519626),(226,76473708761182570533511199),(229,1085496716705767610),(231,86871620321313),(234,10470228001),(235,10470162465),(236,10201727009),(239,1135035756071837728),(240,1139528917520408690),(242,71032915284526946693070962),(243,936862535234707471),(244,626472622171531056616858451999),(245,111234457600773039487164461),(246,222104838832168),(254,13208413748962376736809),(257,3800263490556664102922),(258,9150422830153904431135),(259,1040445326933696657),(260,623987672086856398450318598176),(264,1117024661197520928),(265,68726657867831),(266,940907275791693306180028293153),(267,626472924366164547869290889416),(269,1612345298024603689),(270,891425031574052344718489616454),(272,41210936229538909918150507829535121522),(273,76171514199766513923932342),(276,76473450407675353091375306),(279,168777115385871),(280,747748126257445912123963506732),(282,9150666037732418633760),(283,8892371075658583056529),(291,5801393134317497642352485331558432),(293,8634071641874446803142),(296,4766938251050645703121184612245618),(298,64383085141138172070207623),(304,2147737614),(306,66801231919247815847927841),(314,8892389092256384262289),(324,614091105900292572029103235270),(327,1121528810648731762),(330,11437373171306787553299),(334,17531416866987303042629638),(336,6287829244992428595538186706436102),(337,5301862431),(339,1558296054712647754),(341,100617327632498),(342,102816350888050),(345,837768498751094899),(357,815239503753166984),(358,9298280541963484291187),(364,1378133375638200343),(370,9335174030109292347470),(372,1139543211641249949),(373,10604445729),(374,175938772361248),(384,1396182408629731369),(385,508966138433789994),(386,1515552),(388,1139547611097325726),(390,9335169526511208890573),(393,9187564043223428407410),(395,139104931954745),(405,503678055741790088286143465109240276279323),(407,1414163272303001611),(409,11585037213481465954335),(412,1139539913039519931),(423,15053047625036465766440),(427,37478951172067865624117276),(434,5131994377749018893908951772061841),(435,9150287688078612226075),(442,136905372278937),(443,21475328056),(444,1441218405239021600),(445,21475328032),(446,21475295264),(447,1121514519010951282),(449,4132449019414960472080),(455,37783175096029308653264927),(460,1288047087694594065),(470,75264524660120516977680498),(471,118211392823431),(486,413),(488,136355549880457),(494,12765556771658379026443),(497,213313645387808),(498,26297162157928485549760538),(502,1121520566324584562),(507,62480652945560966867165760774480781391),(523,136351656583200),(529,138554573168781),(534,1010262439420710375717817466898),(537,1504246261309063238),(538,1504246261309063182),(552,66528037429321),(554,3099417838839076028432),(564,8080642293117458972786),(567,517967839459205205),(572,7637663695530825400353),(573,9187564045424532250829),(575,118211795902578),(576,1085485721588998279),(577,120410819158130),(579,117112149532786),(580,120410953375858),(583,120410684416114),(584,57181517660198),(586,963886882650996851),(590,1139539913509404845),(592,921139219441970303187357696050),(597,792357796619918102712984354848),(600,13208332681419567013961),(602,136355549462560),(606,127007485247511),(608,1540278906820018198),(609,1540279456911474710),(610,1558295504352788506),(611,515045622238861879591110434838),(612,9186996507748172447766),(620,66527433523256),(621,9335137998015014060238),(624,171154380106678286),(625,15436529706),(626,8388870173),(627,1139547611097522345),(629,6912663594),(631,1121531011081502901),(641,391843957598208031),(644,1058466873409667279),(646,9335110967620351402099),(649,503638508511097502809358146676074482122792),(653,563016481593032760),(654,76171182131347190535807111),(657,12765628834750780792858),(658,10551947470165694996497),(659,4243233078744013463607),(660,10551929453568162258958),(661,43432857034774),(667,129208120270962),(669,15436898419),(670,15705333875),(672,76171477279255116385763442),(674,113652235457531251960594505),(690,71032915243979706371031154),(693,61964384938171274156474513),(694,471006293541859169428238257925715126272006),(695,891425031574052344718489354278),(703,111834161457776018038775858),(706,47834259308566),(707,1058466323184050376),(716,391843406298734606),(717,9335043406478376927403),(729,563013732679770189),(730,69520835506141546326319119),(731,15704997902),(732,1058466322848080019),(739,1058458625931321514),(741,623997044324473768516387455091),(742,1121528812594897041),(748,68723436568618),(749,202317723697256),(751,202317723697232),(752,202317723664464),(753,9150666051479267647654),(754,37783175023969513712836634),(755,14943150779228091572246),(761,16712007712),(762,981902374229180438),(767,503677388511116232134092336718140674596908),(771,37783396483989136042557480),(772,9187537021624724537458),(773,134155586912370),(774,134155586650226),(775,134154512908402),(776,124258908258418),(782,15436529835),(783,9187564045424129581225),(784,36272091640008665385730100),(785,931043344219167655751412285492),(787,139104933027954),(788,136905641074802),(789,136905640812658),(790,139104664330354),(794,76171477279255116050219122),(796,9150688572223633391731),(797,626472622134709627167352127603),(802,9335137998015013806219),(803,1693419988130267192),(805,1693419987324829752),(808,9298240006267967348906),(815,124252666609715),(816,563012083009683516),(817,503677388511116232134092336718140540289056),(818,1711436585663037500),(819,1711436585662906428),(820,37782916774041237999403034),(821,4612203994514123972650),(822,9335137998013873062076),(823,10994750418568285085706),(824,1058472920454586482),(828,6789226065828122861703),(829,463919145969901590),(830,9187577554025263587538),(833,68726725247035),(834,66528037625936),(835,72846488431799449416040480),(837,213856219643910),(838,8486466158039661658246),(839,216055242899462),(840,218254266155014),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(847,9335137985368885264541),(848,3514655),(849,3547451),(850,9335174026812032729202),(854,936862535503691847),(855,118211594100883),(856,3383583),(857,8855491060922825105507),(858,1072104134504741746658267897874),(859,846782120142559458392667709515),(860,27506272508047993652527118),(861,3547423),(865,218256548134952),(866,220455571390504),(867,3187043),(869,120960977133715),(873,3186987),(874,3252597),(877,4243016879570600337430),(878,113808983597131),(880,56628540162062),(884,1666430276136091730),(886,7674638245172531699743),(887,1040455773166624934),(891,3547447),(894,3383611),(895,32989308665882),(896,7711644334306893152404),(898,6789226065828391362707),(900,11437499269896189689875),(901,175930249535544),(903,10469253151),(904,50583642456090),(905,8080637785666051260531),(906,544983387359035417),(907,3547457),(908,66528238829624),(909,8855274924974552252467),(910,218258695880776),(911,3285347),(913,224306009833544),(914,3318087),(915,179771359182854),(916,139104932995150),(918,32039633624114613744893962),(919,269898132273184108093777444874),(924,111225787635561994417471540),(925,3514703),(926,7584153680),(927,1085494517749325969),(928,27506272503542194532073478),(930,15435489319),(931,10551947481162623213590),(932,3449175),(933,3514711),(934,1134993971475644446),(936,1135009371282210846),(938,3514715),(941,10551929453568162258970),(942,1062974317032202355),(943,1058466323049701515),(944,1824024375511933004),(945,1288072926217846806),(948,129207784546474),(950,202324166189164),(952,32438948806682),(953,416),(958,113260302041103),(959,3416427),(961,3481963),(962,371),(967,32437740757006),(969,136903225057464),(971,76473708761182573486997692),(972,136905372598441),(974,428),(975,30790016974870),(977,1035946126091075698),(978,1080966169043075104),(983,15436406921),(985,9335038901779036323954),(987,3449191),(988,71032952232058840738758770),(989,4612231017211802509372),(992,563016481593065532),(993,76473745587107379573063794),(994,12322888959833724805134),(995,1080966175754780784),(996,7261726632732959085979889155498082),(998,420),(999,1139531115805499549),(1000,4243215057748501389391),(1003,15436529703),(1007,2176950011520534855686),(1014,109412398870107955571318843),(1016,1918659564041710747663),(1017,1035927973544738838),(1019,63779392733266),(1020,8671014676762847412338),(1025,1135033560404377661),(1026,136349642858551),(1030,3948013107173992423450),(1036,8892389103251701997713),(1037,8080597252170094690443),(1039,138550948626493),(1049,7626810007714714941075601494573086),(1054,23878351220444054044270614),(1071,1697887849535553558),(1081,8523413693231168536710),(1082,9298244509316563935374),(1083,409868250168680467),(1085,1058472919313989746),(1095,1121525515335147634),(1107,4612167953621134778447),(1111,1612416773058781282),(1112,8120623136),(1116,1058473471284396146),(1117,1080990366620844071),(1118,136354877808745),(1119,1058470171944542394),(1121,10551947470165694996502),(1123,1058459725644046478),(1125,270233571908829198),(1127,1058473471284658290),(1129,13872496542763753201752),(1130,1085485721589457035),(1131,2147737617),(1132,409860003831472150),(1133,1504253408134668358),(1134,16643448864),(1135,111230510555992018222112829),(1136,12617969311018801094687),(1139,3481959),(1140,517972787932479526),(1141,1058466873409683663),(1146,116562259992721),(1149,37480722275687667310362664),(1150,166033168457770),(1151,563012083009781840),(1153,4612231017210795745367),(1155,9187564043225106022514),(1156,114363101986887),(1158,1085496717980688557),(1159,409860003831472142),(1162,166033436925966),(1163,9335137998013872963760),(1164,10604380193),(1165,842271545871089778),(1166,1396182408629731366),(1168,127004733890631),(1174,58827899101210),(1175,63779392602162),(1176,32989308600346),(1177,856757880895007686586643243027),(1178,1139543212648366288),(1180,191870416814152),(1181,3431499767861029175324),(1182,1139547609016713330),(1183,1139543212648317130),(1184,1139543212648366256),(1186,3481935),(1187,3449143),(1191,3416379),(1193,103914385932346),(1194,491552),(1195,517972787932512298),(1196,102814874558598),(1199,3481903),(1200,1085497266461343889),(1201,1139539913509134509),(1202,224308023312483),(1206,108203325485551235583762470),(1207,8634112156672665083962),(1209,1139547610761625714),(1210,17833685210871661313736710),(1211,6912663566),(1212,3547439),(1213,139103053766856),(1214,3416445),(1215,16644489273),(1216,213310893555784),(1217,139104932528242),(1221,1139547610090455154),(1223,3416411),(1224,968388282987126926),(1226,139104932921458),(1227,8117414156033902870561),(1231,1139543212648005808),(1232,990912328639283339),(1233,8486484121853924925523),(1234,1035930179346415677),(1235,13208413754460270542886),(1238,8633787858466026315806),(1239,128658296430691),(1240,1017933926738837618),(1242,30788406132753),(1243,17594266632214),(1248,3481969),(1249,1630433372470599739),(1255,3383659),(1257,1414190210337841178),(1258,120410080493651),(1259,3449203),(1263,623997044324487282061497999474),(1264,120410617364555),(1266,136351858475181),(1267,101716705247376),(1268,1035947773277192231),(1272,8634112154473641828406),(1274,1918659564040838266886),(1275,3947837442596651810822),(1276,9298275992726473170974),(1277,3416435),(1279,72845344589573134576918664),(1280,1117021357562339383),(1283,13651153631026661179442),(1285,1040449725651321031),(1289,132505379938511),(1290,1612345298024710199),(1291,623994324019996184319509495980),(1293,129207784136843),(1295,129207784038539),(1296,1121498023584923801),(1297,11807033228536776048672),(1298,1139543212648317098),(1299,1040455772025569414),(1302,116008879734918),(1303,1139544862318485724),(1304,58830449360938),(1306,127008023109782),(1307,1053968764360261670),(1308,3984978645767349035034),(1310,7583793184),(1312,8523382166934332252302),(1313,517946946456313882),(1314,7583760416),(1315,130304208887976),(1320,1058466323049865370),(1322,9335174029561348718773),(1323,14020088508102268911676),(1325,1058466873409249419),(1327,1657393389933256784),(1329,114363102093451),(1330,4206335084793312657414),(1331,990912328974876819),(1333,9150670557827942711496),(1334,9187446934790850691186),(1338,1135044010866016371),(1339,9335137993614417010803),(1340,3837386676579871416342),(1341,9187564043223025680528),(1342,16711614569),(1343,16710967353),(1348,28521611278),(1352,132505178595344),(1353,120410952876146),(1355,124259646742642),(1356,1017933926604423282),(1357,1058466322915647686),(1360,819734300642762767),(1361,936862531476611143),(1363,43432857034778),(1364,1657463217445486696),(1370,8634067138824709456076),(1371,8670960626971792859293),(1374,13356005721448725102666),(1375,69953138594112420575669741950050074664),(1376,9187577553474702426318),(1377,819742001720664094),(1378,432),(1380,71335294367430789385797746),(1383,1139539913509298381),(1384,9187559539076192723097),(1386,126455716831366),(1394,1657391190910009447),(1395,14430126215),(1396,114363102478471),(1401,8486466158589753508040),(1404,13208413754460270772294),(1405,311),(1406,136904701657257),(1408,1121523315976364201),(1409,1121520564311597170),(1413,136905574195431),(1419,13208332681418425622535),(1421,1035927979517337616),(1423,118211795673235),(1425,11437373169657520209951),(1426,1085494518957547689),(1427,9003002017000365203609),(1428,1139540462795399282),(1430,11585118278274758623263),(1432,1121528814205984976),(1433,1441214006856777753),(1436,28723617905),(1437,8486488679886492393677),(1438,124259109585010),(1439,3948067152569081397327),(1440,8634058125577939419334),(1441,1085466478122467473),(1443,224858516987944),(1445,26297235985448724523532298),(1446,132503232192657),(1451,1139543212648267957),(1452,1837530776011939919),(1453,1121528814205984944),(1455,139104932823154),(1459,6936809416135599331503817682403334),(1460,579425459663930110651060027592),(1462,9298240006267967611082),(1463,76171182131349938308202610),(1464,9298240006267967471818),(1465,225331384385924658206408327174),(1467,1666466567536140370),(1469,33853944816845430664527916),(1470,940931148534689195368192213052),(1471,76473745650166570851860680),(1476,8855486620552029077654),(1478,8389091360),(1480,458784),(1484,8855419042361449373723),(1487,139103053611165),(1488,9150666053128802877545),(1494,9187537021627811831922),(1496,132506990485703),(1501,931043344219167655751412547668),(1502,1139534964968824946),(1505,1139534962686836850),(1506,58830449360955),(1508,9335137998015349203089),(1509,1085496717980950733),(1511,7564079388915934544008),(1512,1657391190909968464),(1513,58827899101234),(1514,36271648864101102147436584),(1515,10604478497),(1517,127008761258150),(1521,9335137998014275797193),(1523,166030081343529),(1525,8117553798412569755763),(1527,1845914700889494800027447644577810),(1528,136901480063090),(1530,13577366650333038239821),(1531,9298244509318174605513),(1532,1558361475654434842),(1533,1666466566462398514),(1534,98531328466168114862940166),(1535,344102),(1536,13356357008817132494890),(1537,121510733349021),(1538,136904768422005),(1541,9335137998014544224463),(1542,1044962122311057576),(1545,16712106041),(1546,1121528814138876018),(1547,1085496718383489169),(1548,12618090908207934595091),(1550,1121528814004502732),(1551,8670987640872774353051),(1552,1121523315976560841),(1553,13208990254245236752422),(1555,9298280541963484373107),(1556,1135044011469906035),(1558,9335110971468507898056),(1559,1441220604195176480),(1560,990912325082046578),(1561,175930249535520),(1562,136905372786914),(1563,118209782112370),(1564,1139547610493149365),(1565,1139544860908806325),(1566,1139543212648169641),(1567,986399381619105906),(1568,13208990287230585585702),(1569,1017933924591100018),(1571,56826413324833400894414988),(1572,1139539913106366621),(1573,981902930159935603),(1575,1504245711217672223),(1577,171154380106678289),(1579,75264524660120517112094834),(1580,130306826453197),(1581,6789122481387425939603),(1584,1139547611097522389),(1585,1139547610493132953),(1587,9187460449436949430387),(1588,623994324019996184869802205299),(1589,1062978718434410635),(1590,9335038907277064642675),(1591,1058462474557808840),(1593,136903493353653),(1594,1139547611030405333),(1596,8117409652433872838689),(1598,986399382491603098),(1599,1121520564580032626),(1600,114363102224523),(1602,1053936331586150541),(1605,9335169523759611019379),(1606,114363102478351),(1609,1121520566325100658),(1610,1139544862318485692),(1611,1121528264047370354),(1612,1139534963089514610),(1613,9298244509318241714379),(1614,1058460275534569670),(1615,76171514199766512648708300),(1617,1139547609687883890),(1619,626472622171535567917967384691),(1621,1139534962821079154),(1622,113812741644303),(1624,8338910223695174844530),(1625,1067473522573025395),(1626,9335174026812368273522),(1627,14316033520725496619046),(1629,6493965560761608634401),(1630,136904701190297),(1633,1121530463137489065),(1634,1067467474789310662),(1636,936862535436583047),(1637,990912327095312498),(1640,76473598062703732787036274),(1641,132505379938449),(1643,1040455773166624950),(1644,911160140858078926698029940780),(1645,139104932528309),(1646,136904768413849),(1647,1121528813870252205),(1648,9150404802557564420126),(1649,623994324019964650324212531314),(1652,1116992773749678110),(1655,118211392749703),(1660,1842004685268148230),(1662,1824007878944710662),(1663,139102986346675),(1664,32039412254177976394047494),(1665,120960977551507),(1666,113813212414094),(1669,10551947455322220896270),(1670,1040448076048335047),(1671,990912328639144093),(1673,129204025663563),(1676,491576),(1682,164380478373928),(1683,1302582),(1685,1139544860908757149),(1686,1630362445917470779),(1687,1085481323139833991),(1688,9335038905074752634913),(1689,1062978719843827884),(1690,9335169526510470668403),(1693,968387729405657226),(1694,11437499272096421175334),(1695,1121525514999603314),(1697,1058466322915647630),(1700,136353804386393),(1701,1049465171444646094),(1702,1058466322848104590),(1703,136902688170168),(1706,129206643695786),(1707,828750302635163671),(1708,6789217058629136621704),(1709,927841589400092687),(1712,1121528814205788361),(1715,9150666051479267508390),(1716,9298276032309361516649),(1717,1139547610090717298),(1718,9298240006267967209642),(1721,8671005660219421343883),(1722,136901345615986),(1723,109412029908202684592807978),(1724,128103306305670),(1725,124255217016946),(1727,1135041810433212531),(1729,12322888959833657655327),(1730,9335174026808475754610),(1732,118208171499634),(1733,8486430102296889712670),(1735,1950091077935579150),(1736,1035941176207327271),(1737,1139547609687761010),(1739,9187564043226314096808),(1740,119860592730187),(1743,1139547607003398258),(1745,175929444237344),(1746,1117019163639873575),(1747,1085481323140030609),(1748,11437373169657520111647),(1750,91276150117890668661719046),(1752,1139531664151781490),(1753,4612231016110881308731),(1756,118207768879242),(1757,1121530463204581529),(1758,1657386792527716369),(1759,13825720335),(1761,5111707026057354508643886771110033),(1765,13356005721448725102651),(1766,1017931725836279922),(1767,72543223797119520225738892),(1769,1121498024121827481),(1770,136901614207129),(1771,58827831918618),(1773,139104932405362),(1774,1711436585126035516),(1775,11143175551487534530598),(1776,139100906021032),(1777,9187537018878160076914),(1779,463914196288331787),(1780,1040445877024596103),(1781,517973337956999210),(1782,1058466873409659027),(1783,8523413693231168536719),(1784,1058470170803527819),(1785,1058466322915647623),(1788,1117024661197946937),(1789,136905573703833),(1790,1139539912234213546),(1791,1139527816330846322),(1793,1751930493697449994),(1796,932355633516232839),(1797,118211795402866),(1800,238046415151121),(1804,13872514559911175979064),(1805,1121523314298642585),(1806,767614100285683726121861111835),(1807,265742618007527463),(1809,1080977170870697999),(1811,61479310120983581885907971940762877992),(1813,13208990287230585815078),(1814,13355951674954057474093),(1815,1085497268072161446),(1816,8195009592078595304595239553302568),(1817,222653185146895),(1818,166030215585830),(1819,950361788171845811),(1822,9187564044872695849074),(1825,1414189110893436978),(1828,139104060121269),(1829,111829881547431942942285874),(1830,70730646787462470421659686),(1831,12618036865563303231567),(1832,7416419864085382987921),(1834,896339319089276680710371368990),(1836,1085497268072161425),(1837,936862535235256395),(1838,8276139231400080858972935762116627),(1839,1058470170803470504),(1840,16712007737),(1843,7261399777570449922909246547361830),(1844,886435798775119776134854410298),(1846,166031557738513),(1847,1116992773615460380),(1848,13208332681419566997559),(1851,1058458625931436205),(1853,1121528812259319953),(1854,990463861641951598581708652594),(1855,139104932503705),(1859,1116992772810154000),(1863,517946396431958042),(1865,136905372786872),(1867,12027736552154121953286),(1868,76472675437228434505547921),(1869,517972784979566618),(1870,72845418363038630533013646),(1875,76472675473257231524511897),(1876,10551893411576601034759),(1877,1548320),(1880,139104060407840),(1881,136901345615989),(1882,1117005969499996217),(1884,1121530463137374361),(1885,626446022704158281875865084041),(1886,139100905865373),(1887,7859141725703172726934),(1888,1139540462795194525),(1889,111829881506892948957519927),(1891,1824007880823758854),(1892,936862535504150543),(1894,34759827421229969580310534),(1895,1121528813870047385),(1896,12765628834200420605963),(1898,8855473096552094556231),(1899,13208386729564038815799),(1900,7707625170971705306018316785516572),(1902,708177872841491411418101317646),(1903,8486322015906839584791),(1904,139104932520117),(1905,138554573144173),(1907,9335137998015013798060),(1908,8671005666816961405067),(1911,9298140900131283918875),(1914,1135035761441079339),(1916,9335174030110097776754),(1917,517964540790104090),(1919,175929444204576),(1920,8892299034010014261387),(1921,1058456975589851235),(1922,8671005660219421368459),(1923,986399382491603083),(1925,55616380669045303061651592),(1926,21476384800),(1928,1139531116342124698),(1930,92487031332919954129707026),(1931,76473708761179823500034248),(1933,614091105900292572028834799814),(1934,9335137998015013822650),(1935,569517102945257196904988704902),(1939,1085496716705276043),(1940,12765664862997775466522),(1944,118211393020039),(1945,517963990832963606),(1950,31435871731116144759070751),(1951,7859263322892843270280),(1954,11437526324480443850790),(1956,424),(1959,9187559539075186098344),(1960,12322906976431257542670),(1967,9150638968851158327395),(1968,995415378242396298),(1969,16644489248),(1970,34456378341592113233592343),(1973,131957099831405),(1975,1630361895557537869),(1977,1360145918250672183),(1978,85214298890254),(1979,17044175241230),(1980,9335137998015416565948),(1981,104576326557677776622018591),(1985,16912957472),(1986,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a611483d51789 0x5240a6832b1029 0x102c3c685ba847f 0x34b47198a31068e) (w 0x21c407e8243125a 0x222c2eb865b0452 0x6cc4db87730efe 0x1dfc11f879d0d42)) (q (w 0x222c3e6877313ae 0x214c0f48d35135e 0x47e000811f038a 0x3dec07e84091a01) (w 0xbca0e2c00f1df6 0xbd42d48639058e 0x2b940fb834311be 0xe344d38a3d148a))) (q (q (w 0x1edc1e6879109a2 0x714438806b0f9a 0x223448788d901da 0x21f408788911112) (w 0x1e743aa811b084e 0x214c2c4811f0002 0x14ec45f802c8237 0x16140d781a2805b)) (q (w 0x3c4427b846b07aa 0x5240a688150a22 0x144428441e9872a 0x17740b4844d102a) (w 0x167c2d385a90472 0x15743c880b707ea 0x214c444888d079a 0x47c000853b005a)))) (q (q (q (w 0xa6c101402d8236 0xccc03f85af068a 0x243c4b68ae5147a 0x214c4488889111a) (w 0xf343c8887d1116 0x2b1435187cd0f6e 0x46e000811f005a 0x210a0b4c2311129)) (q (w 0x1fc39742299162 0x28f40fd8a31068a 0xf343c88ae50486 0x25b40d980b7084e) (w 0x2244444888d047e 0x13744d7888b10a6 0x1edc4eb877f0236 0x1e743e687730d42))) (q (q (w 0x3e0c000811f005a 0x46e1018bfe805b 0x28c400780430d2d 0xc9c19289b70366) (w 0x7b43d684a10536 0x1a841a283470d36 0x47e3e689d70f3a 0x1784118c25f11f5)) (q (w 0x1574183830b15ca 0x1f0424f8ed8847f 0x99e0ad814d064e 0x162451e823f1489) (w 0x3c5a134c3cd0f22 0xd1c01b426b9b4e 0x3c4440a426d868a 0x284c13587e084df))))) (q (q (q (q (w 0xba443181f511ae 0x1cec6c188151b62 0x13dc1ea88890f3a 0x12242418871015e) (w 0x524016800104de 0x43c4298893029a 0x28f4121826c84d7 0x7a443183f51116)) (q (w 0x13dc0a9888d1112 0x40a4814d015e 0x9bc016848910e2 0x43c4298149029a) (w 0xe2a0a6c89304d6 0x3c5a135c8f51322 0x2ef450982890742 0x14d410d426d8a72))) (q (q (w 0xd1c3b282031b5a 0x291403f8e33068a 0x1f343db8589147a 0xe2a137cac512f2) (w 0x3cc40f0800b11aa 0x78613681cb186e 0x1124136c3c914d5 0x16f43f08461126a)) (q (w 0x2d342f8428780ea 0x111c201800501ee 0x1f842308f1b061a 0x1d414385391956) (w 0x1e7435081b30732 0xb4059807303c2 0x9b449a40058002 0x9a444440b38b7a)))) (q (q (q (w 0xc2c7b241e1911a 0x29146eb8345068e 0x223416a888b147a 0xc2c3f841e183c2) (w 0x28f45228345068e 0x40f089b684d3 0x214c4488005005a 0x382c1354005829a)) (q (w 0x2244002806a83c3 0x17c49a40059126 0x332478b406b89b6 0x9b6305800b0c5a) (w 0x29aa091c1230015 0x48a143c5bd17c6 0x48e62180990912 0x375c49686eb1e29))) (q (q (w 0xa2e44f82899c66 0x120c78b83a50015 0x1f84230844904da 0x1a840d9839900ea) (w 0x61429c8c430f3a 0x26da039c0730132 0x9bc446405580aa 0xb5414541859112)) (q (w 0x9a4144889c84db 0x21c407e818504da 0x1a840d9800f00aa 0xb54039879d136e) (w 0xb400088531126 0x210202ac005029a 0x1454988710eb6 0x1e7435080ed005a)))))) (q (q (q (q (q (w 0x160a68055136e 0x2552016c469050d 0x2e34429405586a6 0x8bc0d94005800a) (w 0x1a2c1f14073853e 0xe84637414d80fe 0xb6244802c830b 0x24cc06c81030ad9)) (q (w 0x1cec35087d1072a 0x8be3ce87550e96 0x24640018f050385 0x16c08181b484d3) (w 0xa6c28387570d16 0x392c768890308de 0x218c134888b135e 0x3ca41ea8409045e))) (q (q (w 0x3bec350875513ae 0x14ec0e6879d0f9a 0x224442980011112 0xc4388471034e) (w 0x8be43e810f000a 0x222c03a83db0345 0x1f343db806b016a 0x222a035c863072a)) (q (w 0x334c59f862d145e 0xa0c019806b089a 0x29c1748db103ea 0x2f5c00188710392) (w 0x218c48c82eb10fa 0x6dc6898ddc80d7 0x19ec26b874084d3 0x68c0d680870102)))) (q (q (q (w 0x21e0018871098a 0x393c2c284d717dd 0x140427f808709be 0x1d54350874b1266) (w 0xc43883950f3a 0x9b413480da84db 0x224c1a589310472 0x1efc0d3887d00d6)) (q (w 0x218c3ce8755079a 0xf5c3b08bba80d7 0x1ec438881b708da 0x1d943ce8755079a) (w 0x1ada06dc71f0f52 0x36c46d80870ec2 0x1d543a5873b0eca 0xc43883950f3a))) (q (q (w 0xf6c46d808681b7 0xc43883950a46 0x9b42288b7c810f 0x21c29a80db0696) (w 0x1ac446855d15f2 0xc4388863072a 0xf343df870d10fa 0x1edc3ce87550e76)) (q (w 0x30f45b4406b8f9a 0xc346d881f51b4e 0x118400180a705d2 0x1a2c29a8b16810f) (w 0x6d44c087650082 0x12ec26b87610972 0x15144e98b7a81b7 0x1844309852d0cca))))) (q (q (q (q (w 0x1edc3d8846b0c1e 0x162456286a30f9a 0x8e413484ff0a02 0x1efc3ce87551262) (w 0xeec396426d879a 0x13141ea804915e6 0x9a428084ff04da 0xf343df80030b12)) (q (w 0x8e4213879d0eaa 0x2cb414681411262 0x118404388930696 0x246443e8bd70bae) (w 0x22440358ac50d46 0x2f42043c1a71112 0x135c5dd426d881a 0x141c3ac86d50e3a))) (q (q (w 0x6dc24f826d04df 0x2be2136c55d098a 0xa26221838d1e06 0xf54144844d0bc1) (w 0xc4388f0504da 0xf343d88791039a 0x1f343db879d0eaa 0x24e4283426d8aba)) (q (w 0x16b420685dc8513 0x6dc24f826f0517 0xf343d88791098a 0x269a137c79d0eaa) (w 0x12e40da87410022 0x182a14fc4bb09ae 0x11ac14f88d30c26 0x135c26a8288853f)))) (q (q (q (w 0x129c1c98288854b 0x1c4415288d30362 0x9bc1ec83e1053e 0x21c413685391116) (w 0xf343d88919039a 0x1edc3ce874b0d42 0x22442ae80030f9a 0x69c00280011112)) (q (w 0x234c32e8ae48363 0x36c22a88fe84db 0x11cc280826d09ae 0x21c426281b7093e) (w 0x1ec43c881d30006 0x1e743aa86a1079a 0x36e2ae87cd0f6e 0x6de33082691115))) (q (q (w 0x135c22a88ff0e59 0x6dc28084ff04da 0x24c411c80db0092 0x22342ae81b10696) (w 0x1d540358427010e 0x1e743c887b10f7e 0x74c0018871079a 0x4444887d045e)) (q (w 0x14087889110a6 0x24ec251826c80d7 0x1e442288bf51b66 0x21e2ae83cd0f62) (w 0x23d41c580310015 0x51479f80dd0466 0xcc04c801f027e 0x13dc0fa886307d2))))))) (q (q (q (q (q (q (w 0x34c47538e9903d2 0xc43881c9015e 0x69c48c8bd705d6 0x101c1c140318292) (w 0x1f140d184d709aa 0xc43880870cf6 0x99a06dc79d0e76 0x26bc3fb85fd0a8a)) (q (w 0x1ec430a82150a12 0x275c3db83cd0f7e 0x218c48c84610f9a 0x6ac018889301b6) (w 0x73426e88890352 0x182a09fc1a703a6 0xe2a0d8ca510a72 0x123c241800b1a5e))) (q (q (w 0x6c20f4c0991232 0xf343df86670c26 0x7a427a84fd0696 0x24642308b3b027e) (w 0x224c06d88630292 0x22440d481ab0062 0x74c0e684dd1112 0x222a09fc1a70006)) (q (w 0xc29d87bb18d2 0xa2c39141b19126 0x33e426b84d514ae 0xfd400684c31116) (w 0x13d427b800b08d6 0x9942ae81b11862 0x218c04c813f111a 0xc4449834b01b6)))) (q (q (q (w 0x21c40a481a90356 0x1e4426e81cd03a6 0x1e743a583cd0f7e 0x2f5c44888890006) (w 0x1a843b1400d834e 0x5bc017800a8063 0x13dc68184f11e7e 0x6b40d183d517d6)) (q (w 0x1e740e4803101da 0x3448c8bd705d6 0x1ac0e680af10a6 0x69c000888910c6) (w 0xc6002800310e2 0x2ad46988191122d 0x1d423580b5015a 0x21c40d381b50982))) (q (q (w 0x27fc3a586a10006 0x63409e40ad8392 0xf5418a86ed09ee 0x1f140d18841089a) (w 0x2b407681ad020a 0x36c40fa80330506 0x1cec0e482e90062 0x24645eb82eb0f3a)) (q (w 0x7340578853001a 0x2224431839500d6 0xc43881a70002 0x113c2f04031800a) (w 0x3aa426080811d9a 0x1e440018871036a 0x1e743a586a1079a 0x95400540ad88a2))))) (q (q (q (q (w 0x2fac68184f1016b 0x3b40d681a307aa 0x7244d78a5b015a 0x2bc48c8bd705d6) (w 0x1edc57c855d039a 0x69c44483950f9a 0x14d2056c00310e2 0x1d8455a87650b12)) (q (w 0x10cc017844f179e 0x13c40b783d50016 0x130403a846b1a62 0x1a840e481b50cf6) (w 0xbac3ce874b0e76 0x1f343db8af91232 0x30c40018871072a 0x14d206dc1a717ae))) (q (q (w 0x2d643b2869907be 0x113c1fb84d50ec2 0x40c07e87c50346 0x14b405680db035a) (w 0xe54018888d15f2 0xf343d8887110c6 0x1edc3ce874b0e76 0x224444480030f9a)) (q (w 0x2bc0008853001a 0xc60358005039a 0x3a9c09e831506c9 0x5ac06e8ebb021a) (w 0xbac0e481950016 0x2b604c891917ae 0x21044bf87d71b51 0x224c0578031015a)))) (q (q (q (w 0x1f344a381cd10e2 0x1403581a70006 0x135c76640318002 0x19ec75484c10102) (w 0x222a056c395036a 0x68c1ea858b0b46 0x10442d480ad035a 0x14ec30a87c10cca)) (q (w 0xf343df800310e2 0x22243ce874b0d42 0x1a6421640ad8472 0x3aa42608081018a) (w 0x2063a586a1036a 0xf9c22b858d0961 0x12434c87330e86 0x3f43e281a3080e))) (q (q (w 0x2b404081ad0206 0xc4388395010e 0x1e7439d81cd03a6 0x1bfc44487cd0f6e) (w 0x502024c34b1262 0x65427e800b1bda 0xd2c32d82050f82 0xc402488630132)) (q (w 0x13744298891001a 0x20603580050002 0x24642308d430281 0x2c0768136810f) (w 0x21c03a8095036a 0xc2308b3b03d2 0x69c48c8bd705d6 0x387c6d440878132)))))) (q (q (q (q (q (w 0x2c0ca884112fe 0x21c44682651862 0x12443180990102 0xd2c37f8931051a) (w 0x2f5c00680310cb6 0x21c40d388531122 0x1e74350806b09ba 0x1400187cd128e)) (q (w 0x1e4c7bc40018002 0x2e444aa82f50686 0x18c46694005926a 0x365a006c9350c9e) (w 0x337c39f81f51872 0x318466940318ae2 0x1e6448340318062 0x1ae3158dba8093))) (q (q (w 0xdf2040c6310715 0xc644c1408785f6 0x309c16684f4815b 0x3be466181f4815f) (w 0x3a4a062c3130c4e 0x4de61780db85ea 0xe2a09ecb6d09ed 0x83c43d8bdb025e)) (q (w 0x397c1f783fb0016 0x14dc5808c431606 0x4fe0b7881a825f 0x28947738263133d) (w 0x189c56041419e3a 0xc5c522418d8912 0x3429e80308323 0x176444d40318ae2)))) (q (q (q (w 0x1b2c4d0800a832b 0x19f42678ae7095e 0x15dc1c541a388fa 0x68e0d18a750353) (w 0x133c268847d1415 0x6c610681f4835b 0x214c4498f6b1a59 0x74e3148652836b)) (q (w 0x7a62b98b250ff1 0x81661382cd11d5 0xafc52887df01d1 0x7fc0fc846b08ea) (w 0x275c02e86010bfa 0xa5c3e6879f128e 0x6c0a240e9820a 0x6e2ac8a27004a))) (q (q (w 0x1c02012c51117ad 0x294454d81cf019a 0x300c0b583a3040e 0x3362dc83f50392) (w 0x7a20e7c613125d 0x33145a041e98a6e 0x1ca10ac46112c2 0x26dc35080bd0572)) (q (w 0x1ce3ce8dd7125a 0x40407d87270739 0xa444fb422f820a 0x1ec17180850532) (w 0x27da119c7cd128e 0xa641488bff0736 0xb8c72682558ac2 0x20e442a82011cd2))))) (q (q (q (q (w 0x1f343db894710ae 0x80404282a084c7 0x6bc4bb4265807e 0xe8406780f084cf) (w 0x9940c940cf8716 0x3c635d86f70316 0x236046868f0d4d 0x5f42de8bb11535)) (q (w 0x122c357417d9816 0x9a62458a6684cb 0x299408380670b09 0xe547388de7052a) (w 0x2b1437b85890402 0x1802136c7cd0f6e 0x38dc6b5426f8a62 0x278451842839316))) (q (q (w 0x1f344eb860108d6 0xa2e157860c8513 0x21c214fced51429 0x11c426442a18006) (w 0x15dc0408652854b 0x14b476185368103 0x289c09683fe8553 0x1f7c196412d8386)) (q (w 0xb26000882a8563 0x2b1437b87451239 0xb364488853052e 0x2b1401e89791c69) (w 0x222444682010aba 0xb342c488b10542 0xa1a01ec89110a6 0x2ca4016848919a6)))) (q (q (q (w 0x39c4431402d8b7a 0xd0c3cb42879112 0x156c49a845d12aa 0x22643e687b70a8e) (w 0xb400c8eb0859f 0x1f343db8e7110e2 0x3694167886b0b7a 0xb3416a88b11132)) (q (w 0xb601e81410a5a 0x118404b80b30891 0x8b46ab82e08167 0x156c37b89410456) (w 0x4d40fa8491158a 0x22240ec81d70402 0x39c16682c90166 0xb40e481410a5a))) (q (q (w 0x1edc14340b3807a 0x14b417f80b30f9a 0xb4150803d0282 0xa54026402d9122) (w 0x2ce29a8a14807b 0xd2c09ac2ff1a31 0xb4115c8531126 0x197c16e402d9122)) (q (w 0x194c5fd8d4a845b 0x35d46cf42878cae 0x63400c42cd9b0a 0x2146d6401996be) (w 0xa540838dac831b 0xc94167c20105c6 0xb7e16a837085a3 0xba66258c750715)))))))) (q (q (q (q (q (q (q (w 0x25dc47e80410379 0xb3c71341bd90aa 0xaf40de8297068e 0x1c3451e8087148a) (w 0x2b1437b8979079a 0x22340dec7cd13ae 0x22fc56782e910e2 0x196c32085890a76)) (q (w 0x22ec71542cf805a 0x1a942968191112e 0x1edc16a82cf0c4e 0x176a167c02d0f9a) (w 0x39842ad873d0462 0xaf41e687910cb6 0x1c3451e8087148a 0x41c3454231879a))) (q (q (w 0xbd41438871052a 0x34f41718cb71bce 0x216445d88690e36 0x25e416a8231112e) (w 0x1f344eb8ac50dee 0x64414f88968463 0x1a94296801910e2 0x162416a82cf0462)) (q (w 0x8c601687cd0f6e 0x96c12480bd00d1 0xb741708041001e 0x8044bb88fd1a7a) (w 0xd140fc8e2680d3 0x215414b83471a7a 0x176a143c37700d2 0x8e42d085a914fa)))) (q (q (q (w 0x8ec713429f91fa 0xa7c42a8297065a 0xbd41b982fb05ee 0x1c3432d8589050e) (w 0x1bdc4bc83cd0f22 0x1f344eb8ac50d46 0xb4320853b0462 0x8042484231911a)) (q (w 0x265414fc55b1112 0xb5411886a50a5a 0x1a41bb4231805a 0xf601e8d3c859f) (w 0xa54171800f0d15 0x389c349820112ee 0xbdc197832d0476 0xa84143837305f6))) (q (q (w 0x156c60242ef852e 0xe342358549125e 0xb8c07684d1099e 0x1f343db8ac50dee) (w 0x14745b6812685f3 0xbe4438430787ea 0x226c0de82010617 0x19045228b8d05ea)) (q (w 0x8c47c14311852e 0x17940ad882a862b 0xc5e44982a110fa 0x108c34184fd132d) (w 0x5242d086510b52 0xd2c2ec8a430472 0x8c442982971126 0xbba18fc3150a76))))) (q (q (q (q (w 0x1bdc4bc83cd0e1a 0x1f344eb8ac50d46 0x3b407f86b48643 0x11d413743258542) (w 0x1a4c345826f8ece 0x8040ff83278d36 0x1e7c17182fb05ee 0xcbc11d8149064a)) (q (w 0xc841a585d91486 0x275c18f8853052e 0x2b143e686f70d46 0x19042c483150542) (w 0x524192431f805a 0x41c197868a8643 0xcae65b82e3052a 0x2a6c04a845f009d))) (q (q (w 0x14b42a5838d0896 0x25d2027c8bf07ea 0x90411d82fb010a 0x9e41bb8b2d12ee) (w 0x13c43e834b1056 0x2464100826d10c6 0x2f5c44488531126 0xc54150831f0462)) (q (w 0x1a8c4bc83cd0e1a 0x13e3e687b7158a 0xcce44d826d10d9 0x23436380130165) (w 0x23f44bb8241196e 0xa8410082951a32 0x1edc56286f712f2 0x1a2a009c1a70f9a)))) (q (q (q (w 0x9f465b80770482 0x4c1bb829504f2 0x224c1a588890fae 0x8c42c4842710a6) (w 0xc54150831f05aa 0x1bdc4bc83cd0e1a 0x218a009c04f158a 0x13e429888904da)) (q (w 0xc54150831f0026 0x1a2c120815e8027 0xbe44388295020e 0x34f41718cb705ea) (w 0x25e444d88870402 0x1de14b8ac50dee 0x1bc42988bf171a 0x23601680130a76))) (q (q (w 0xebc6c48f010015 0xb42059c37f14da 0x2e4447e82bd05f6 0x2b1437b897912aa) (w 0x226c059815f90e2 0x4c21381cb0e52 0x214c16f8b8d005a 0x307432b408d811a)) (q (w 0xc5c42940b383a6 0x2b1419087f28463 0xa5c03b834b1486 0x1bc45f823110a6) (w 0x4c016808d0a76 0x14b414f407785aa 0x18a4015864f0483 0x7d42e08d610716)))))) (q (q (q (q (q (w 0xb54059831d0636 0x165c14f85e884db 0x111c0fa8d3f0a5a 0x118473d80971d3a) (w 0xdc413681d903aa 0x2340e480770396 0x1de016801305aa 0x4c29d81411f05)) (q (w 0x218c3eb803c811b 0xb5404682a110a6 0x1dc56286a30dee 0x641768852807b) (w 0xf403b83cd0e1a 0x2e341994019805a 0x21c401e807710a6 0x90400240198032))) (q (q (w 0xb400980190282 0x1402782a0800b 0x37b2002c077007a 0xfc7474013819a) (w 0x363c0f682770d2e 0xd1c1a28d3d0602 0x346437b810701fe 0xa5c562879f0542)) (q (w 0x2b0c4188823148a 0x2afa00cc2d5106a 0x1f3417d82f7068e 0x29145c6802d947a) (w 0x14fc2c488b11146 0xf60b98297000a 0x52474782771b1d 0x3b407f8d3d0d6a)))) (q (q (q (w 0xa84562879f0dee 0x1de429804f852e 0xf4002801d0032 0x1c5c385408d85fe) (w 0x1a5c23a8600819b 0xb8c36381ff0a62 0x8ec19281ed0d26 0x1bfc196832f0292)) (q (w 0xbdc37b86a313ae 0x2b143e6837305f6 0x23442d8297009e 0x162400c803d0542) (w 0x66002801d0a7e 0xf608381ff05c5 0x1a5c44883011c61 0xcb4197823b007a))) (q (q (w 0x11d43098c950686 0x1a8c4eb86010bfa 0x162456287cd0dee 0x14b414b82a10a7e) (w 0x6446e88530282 0x13c4154019800a 0x8ec193408d85fe 0xbec17b8173865e)) (q (w 0x22a4027834b0bb2 0x275c01e808d106a 0x2b143e686f70d46 0x6414b82a10b12) (w 0x1400e853f10a6 0x33441b401991ba 0x8b2046cac5009e 0x76656287190dee))))) (q (q (q (q (w 0x13640fb855b1171 0x30320ecc53703b2 0x14dc1e888b9044e 0x279411281f4844f) (w 0x1bd2116c1450596 0xb842b28a27032e 0x8b4076810b0222 0x72400e882b03ee)) (q (w 0x14dc0a0822711ba 0x44616a80050032 0x34cc0858cd10515 0x178c0f881ef028a) (w 0x7441581111ace 0x50411388dd0392 0xb5400280190a6e 0x746a481d8803b))) (q (q (w 0x1446e800305fe 0x224411588910032 0x7604086568033 0x392466d408185ea) (w 0xa5c0168a448223 0x14fc2c48853111a 0x64002865b0c82 0x25040068a7a805b)) (q (w 0x64016857101ce 0x31246e9400d800a 0xc2868025003a 0x3e469540259cfe) (w 0xb63198e7f03aa 0x1054040c081009d 0x397c0fa849d06e2 0x6416a802d15fa)))) (q (q (q (w 0xb6429800d000a 0x204175802517ad 0xc00280190a1a 0xaa2012c853001a) (w 0xb4012887d0f0a 0x34150800510a6 0x962ea8d32801b 0x286c005402d801a)) (q (w 0xa461380af04d2 0x1c410285530b96 0x3400c802d0ae2 0x307c09e4029800a) (w 0x340148bcb07de 0x18040a489d48053 0x1f344eb82971d1e 0xb629682390b3a))) (q (q (w 0xdcc17b82fb0561 0xa5c56286a3009e 0x3e0c01e860108ea 0x275c1b88853052e) (w 0x14b456287cd0dee 0x3401481a310e2 0x20616a80050032 0xa42d2802d10a5)) (q (w 0x3e0a014c08107de 0x340148cb30006 0xbdc28940298102 0x2065228a3d010e) (w 0x8c2057c00d1f05 0x5cc1964145801a 0x2341b982f705f6 0x1bdc35189d7007a))))))) (q (q (q (q (q (q (w 0xa5c1508ac50f9a 0x2bc0a281a710a6 0x34002853f0b12 0x2882014c029028b) (w 0x4da0b9ce93197a 0x336209bc3cd0e1a 0x1e442d282f70b52 0xf34074802d011a)) (q (w 0x397c2968853111a 0x1429f83f5040a 0x7cc00680190c82 0xa84014825903de) (w 0x1a6c137402d815e 0xddc17b82fb009a 0x1f3438686a313ae 0x218c1a583cd158a))) (q (q (w 0x162442982971126 0xa412c800d0a7e 0xb400280af0542 0x3846f1400d828a) (w 0x32d47c140298056 0x3416a80050032 0xfb47c2838a805b 0xe24012404d8012)) (q (w 0x32c4157849303e6 0xc1c610804d0aca 0x4f2046c537196a 0x92057c3fb02ea) (w 0xe2c2bb87f903de 0x79405781c307de 0x285a012c537196a 0x124c157838903e6)))) (q (q (q (w 0x2be29b85651962 0x2bc00380090259 0x941b840af8a6e 0xb4001808d015e) (w 0xb540028019196a 0xf1c0244025801a 0x233c04d86290716 0x942b8888f0056)) (q (w 0x1400c800d0a6e 0xe1c10b400585aa 0x224c596887c801b 0x9635988968033) (w 0x27dc36282991cf9 0x9e412d805b005b 0x15846d182f704fa 0x21643d282010aba))) (q (q (w 0x21544b78e6910ae 0x25e41e6870d05aa 0x1f344eb87b7158a 0xbd41854049800a) (w 0x225414381bd0402 0x1bdc1e6870d113a 0x1f3402489d7052e 0x19040028ac512f2)) (q (w 0x23600288b1113e 0x16a47638ec113d1 0x9e466c81ed03fe 0x8a44d28a45010e) (w 0xd141a38f73112e 0x90c74d8bd30686 0xb540248297011a 0x25e41e687910e1a))))) (q (q (q (q (w 0x1fda024c65b158a 0x12fc4fb86010576 0x158408380ff04f2 0x21641318201142a) (w 0x21544b78e6910ae 0x1edc562897905aa 0x23600287cd13ae 0x225417782ff059d)) (q (w 0x1bdc4bc83cd0e1a 0x1f344eb8ac50d46 0xa84046865b000a 0xc9476f409b8092) (w 0x3a6c7b986db0292 0xa84046809b0486 0x2b144bc82d50092 0x1d4222884c8093))) (q (q (w 0xe341ea8431089a 0x285455e8a5f04fa 0x215c42c885d0402 0xf343c8885512de) (w 0x1f343db8ac512f2 0x12400287730efe 0x227418884aa811b 0x141e6870d05aa)) (q (w 0x65204dc08d0092 0x2be14b82431ee6 0xd2c100832b0541 0x228444a809b019a) (w 0x1240468297015e 0x2b144bc86f70d46 0x25ec5bf4049800a 0xd4c66c408d98da)))) (q (q (q (w 0x20444e409b8b56 0x275c14b83cd0e1a 0x73c33940818f9a 0xfc2d4868b0186) (w 0x24543498cd903fe 0x1c340438eff04f2 0x2b144bc83cd0f22 0xd141a18e9b0486)) (q (w 0x2be14b8bd3068e 0x3360bf84951e21 0x190404080af1119 0x12432d853f11ba) (w 0x1267c18853000a 0x67c25680dd0929 0x27d2040c5111e22 0xd141a380ff03f2))) (q (q (w 0x2f4c01f86db04f2 0x222c2db82431d36 0x1bdc14b803d12f2 0x214c1508005158a) (w 0xb0c52a403d8092 0x1416a898b0506 0x1e4466c403f807a 0x28f41e682f706a6)) (q (w 0x2652024c8b1148a 0x3af46518b9f0aee 0x10d2057c6271d72 0x36f403e84530b16) (w 0xb54271407d9cda 0x1444588530486 0x1b0c2998e2c81c3 0x3a635e86bf0d8e)))))) (q (q (q (q (q (w 0x1cba044c0ff0111 0x16b4021876116ce 0x34b42ca856717fa 0x1cac3d685330c46) (w 0x1ec434d81ed0ece 0x1dcc3bf879d0e96 0x9e40ff81f9122a 0xd1456289790486)) (q (w 0x1c3417f8377068e 0x1c540ed4107879a 0x1f404180e912ea 0xd241a28347020e) (w 0xddc48a81f903fe 0x14fc32d82ff04f2 0xf343c8870d0542 0x1e7439d8ac512f2))) (q (q (w 0x222c12187730efe 0x38400088531122 0x600288dd007a 0x25d434980890f3d) (w 0x6000888c80fb 0x390c1bb82d717fd 0x34b42d489730686 0x1dcc38686a30efe)) (q (w 0x222c12183cd158a 0x14000803f0a5a 0x224a000c853007a 0x120c593403d8426) (w 0xfe52086290a16 0x14000803d1115 0x270c2aa400190a6 0x20c0fc807c8113)))) (q (q (q (w 0x224717407d8022 0x2ffc34f81f70ae6 0x1dfc09a83431bfe 0x20e44582430ee6) (w 0x156c3d483450c45 0x14cc2f4871f1a32 0xf542c98a310b52 0x1ec42308097088e)) (q (w 0x2263b9877f079a 0xd1448a807d17fd 0x2244318135068e 0x90c027808303ae) (w 0xbfc070853f10a6 0x222c15082df0cb6 0x23740008ac512f2 0xdcc5e9404f800a))) (q (q (w 0x13e027889080fb 0x262c14182c11305 0x22611e88fc8107 0x42eb896f0cc5) (w 0x275c3db86410cb6 0x2b144bc80890f9a 0x1442b8855009e 0x1416a85390106)) (q (w 0x139c6cb4097809e 0x38429e899481c3 0xb5404b80e98ae2 0x25e0278001000a) (w 0x1bdc100805d0615 0x27d202ec297158a 0x55c70e834703fe 0x90c6eb8bd302a6))))) (q (q (q (q (w 0x1bdc4bc805d112a 0x57a02ec297158a 0xbd414b820105f2 0x42c066887e820f) (w 0x440e38ec70226 0x24545ff81dd00ea 0xd0c1a389a503da 0x90c6eb8bd30292)) (q (w 0x20ac08388950ffa 0xbdc17e82fb00ba 0x1414b8b9105ea 0x13c04b8ac512f2) (w 0x1416a85390106 0x1416a80e9009e 0x20aa008c04f0002 0x2b1437b8b2300ee))) (q (q (w 0x214c14b80110542 0x222c429829700fa 0x20c008c011000a 0x13c00282d50a72) (w 0x15c4008899480bb 0x6000804f00ba 0x327a008c2fb1ccd 0x214a027ca131676)) (q (w 0x14000888b007a 0x1606b804e8003 0x30c201ecb47069d 0x4420405d9806) (w 0x361c4800c80ef 0x1f66148c730715 0x20e6148b1f0715 0x8fa047c487011d)))) (q (q (q (w 0x84452283cd0f22 0x1dc1b782c8812f 0x3362268aa280ef 0x2a2074c0011a4d) (w 0x28f45228979068a 0x66444540a9958a 0xca401b41078002 0x3ca405c8345068e)) (q (w 0x20b4414800b147a 0x3dec43e40379062 0x70c4c783d5006e 0xba44388ee90ee6) (w 0x1dc1b88021159e 0xde429853b117e 0x9ac2678b1f18cd 0x3b40e288c710e2))) (q (q (w 0x29144db87eb05ea 0x3bbc443807500f2 0x263c3508edd114a 0x109c3b9879d171a) (w 0x22fc2c4807706e2 0x214c01b882b0a76 0x42e0c88076806f 0x42c3e38d851b3d)) (q (w 0x1dc1b88ee1006e 0x169411c80388217 0x5ac40f851f18b2 0x123c0478a510292) (w 0xfd4093800b0556 0xe603b80210132 0x91c00581e318b5 0x231c0f088711ae6))))))))) (q (q (q (q (q (q (q (q (w 0x1fac076881f05ea 0x230c6d18eff00ea 0x3b7445288870a4a 0xf345c686a10e1a) (w 0xdc4010874d0f3a 0xdc401b803900ee 0x7201bc10b10a6 0xbd405482391bfa)) (q (w 0x1dc29f8001148a 0x23e18c801c8073 0xdc42980391119 0x32741c540379f06) (w 0x3afc01a8f1f11ea 0x2c0868f0b01ba 0xc0e480211e0a 0xbac18c891917ae))) (q (q (w 0x264009800a8073 0xdc401c8bd70042 0x3124129401380ee 0x14546fe845b00ca) (w 0x1fda054c077011e 0x19741ea85a30a5a 0x8ec66c8f7b0b52 0x263c3c882930472)) (q (w 0x1bfc4988efb1a32 0x43c4468773079a 0xd2c238853f0c82 0x214c150801310fa) (w 0x1dc01c80a91126 0xdc41758bd71232 0x2a054c82b006e 0x2c04610804d04a2)))) (q (q (q (w 0xe400980a90a6e 0xc03b83710042 0x1eac2504013806e 0x21403f8e33053a) (w 0x9844fd82bd006f 0x2c05c8773147a 0x1904000896f0f4a 0x1dc010888d0026)) (q (w 0xe2a026c09906e2 0x3ac22483e91a9e 0x2e408d40a991ea 0x2a43f2800b0486) (w 0x1d403c807f02d2 0x25e41a2834705ea 0x2b1451e8a450f1e 0x264010888d0002))) (q (q (w 0x1dc009800d06e2 0x2022006c65b009a 0x39541a485a91d82 0x343bf83431046) (w 0x22340098773147a 0x2e404289f6801b 0x2c130821b0cd6 0x215c42a896f10ba)) (q (w 0x28f415e87cd0f6e 0x3bd408d404d948a 0x2e340b480b900fe 0x134005878f068e) (w 0x28f45228979057a 0x343a88001158a 0x1dc010888d0026 0x1802006c09906e2))))) (q (q (q (q (w 0xdc02c8477017a 0x28f413089fb057a 0x25bc3d288510ee6 0x190400088591046) (w 0x28da026c01300ee 0x38cc10181ed0ac2 0x2b443ff40a980fe 0x26dc07e80ef10e2)) (q (w 0x1dc14d81531bae 0xd1c054816881df 0x28f4522878f057a 0x2a656289790002) (w 0x2e445f3811f0661 0x2ac44e80251732 0x253c4bc80ef0152 0x1dc3208773158a))) (q (q (w 0x34026801306e2 0x397410140a98cb6 0x7ec4fd83e10d36 0x1dcc51882bd068e) (w 0x90c5c8895517fe 0x20b44d68829105e 0x190432d804d0152 0x3e0c006801300ee)) (q (w 0x264621800a801b 0x14e403b8021009b 0x2ac5cc87708153 0x14e44c5828d0322) (w 0x2ae03b80a910a6 0x3be777807303bd 0x2a44298b8d0156 0x3400983710002)))) (q (q (q (w 0x2e340c888368153 0x3405488231062 0xaf404d400d80ee 0x14fc08388528137) (w 0x24f2006c013001a 0x26400582ab091e 0x19468640a98042 0x47a055c8f50892)) (q (w 0x25e4121852f17ce 0x3bbc0394107958a 0x16dc03a868c80e7 0x84444895707aa) (w 0x222c12183710006 0x3403b801310a6 0x56c08e80c88217 0x116c036887d00ca))) (q (q (w 0x3084047808d173e 0xc0e480770216 0x246417583710e1e 0x4c29e888b10a6) (w 0x14bc0da4065801a 0x4c3b9877f1116 0x67405280ea811f 0x3740b58ebf1e16)) (q (w 0x264601800b021a 0xc6448c81c90042 0x56c0b140a585d6 0x222c42980eb90fa) (w 0x42e03288930026 0x42c0528c011119 0x224c04788891842 0x14f43b9877f00ca)))))) (q (q (q (q (q (w 0x90c1b8870f00ee 0x3442980131116 0x2a463a87c280cb 0x224c02680ea811f) (w 0xc0108539011e 0x26409d404d9116 0x92c064408f85d6 0x23d46bd806d0aa2)) (q (w 0xbcc6e18e510716 0xaac08680dd1d7e 0x24640e480130016 0x23c17580ad0632) (w 0xdc403b8021001a 0x2440e980aa814b 0xbac18c8919014a 0x2461b88077001a))) (q (q (w 0x297c15f83c30c41 0x102455483770cca 0x16ac3348a3909fe 0x1efc38687031382) (w 0x223412183310dfa 0x21f40ad80910686 0x1340568893011e 0xbac429888b00ca)) (q (w 0x4c03b80210c82 0x20ac1b8800d0e1e 0x21c4041800a801b 0x1d40e28f27118e) (w 0x235c487898f0fd6 0x3bbc44388d90ee6 0x16241b88021084e 0x14ec006806f117e)))) (q (q (q (w 0x4e4298b8d00ee 0x109c03b82e50019 0x2e44083892c809b 0x23e03a80ba80cb) (w 0x235c3ed84610f92 0x134006885512de 0x4c3e687b7158a 0x274041868c8123)) (q (w 0x20e010846108b2 0xf544ab8c331135 0x90c010800b0106 0x1f2403a878e8107) (w 0x2763e687b70a5e 0x20c04e8b8d1135 0xf34386809103be 0x4c03b800d06e2))) (q (q (w 0x226a041c099009a 0x1dc3208eef00ca 0x20c429888b171a 0x111a009c04d0026) (w 0x1f6c2308c9b011e 0x2ffa032cac511ae 0x1c40fb81371dea 0x1dc2b880650a7a)) (q (w 0x340098309040a 0x2e34443407180ee 0xc2403888530376 0x4e03b800d0026) (w 0x341b883ad00ed 0xa3c5a6881880e3 0xdc446b87db17e2 0x20e0098077001a))))) (q (q (q (q (w 0x21c407b8cdd0411 0x3b423081e10892 0x38444db80750fd6 0xdc40108eef1dba) (w 0x1a84562804d001a 0x2ca047c0770f3a 0x1c340478c2f05ea 0x20c03b800d079a)) (q (w 0x4c00681cb00e2 0x14e4091800480e3 0x11fc17384ce800b 0x18a407b8653013e) (w 0x7d45a685cd042a 0x19446b857d0fb6 0x1340028e3d0042 0x4c03b8371001a))) (q (q (w 0x4039408380e2 0x1c4002888b171a 0xdc40068013009a 0x2cc2002c08300ee) (w 0x18a464f8a1318b2 0x314155848f0c1e 0x8601080990016 0x19409b800101dd)) (q (w 0xdc401083090ae2 0x1dc0068005182a 0x326c22340058026 0x16002882a8027) (w 0x16a41ea8d6115e5 0x7d2010cdeb12ae 0x74c71e804d8b9a 0xe444582430042)))) (q (q (q (w 0xbac18c80031112 0x3a4c48c8e7b08c2 0xdc417588530632 0x3a40028077001a) (w 0x3605b8820800b 0x14010c0b71055 0x291453f873c8073 0x1c6074803880cb)) (q (w 0x1ce3d78ad51975 0x21f423583fb09f5 0x1d2c1ca80d90b0a 0x8a041c2a10f3a) (w 0x3b417982b3058a 0x286c50f80730106 0x2f5c00288630392 0x210417583191112))) (q (q (w 0x8e005853b0002 0x21f41ea816f0e25 0x222c1218d7712ae 0xc00580610046) (w 0x214c5eb800510c6 0x19e44448f490f06 0x210417583190392 0x8e03b800100e2)) (q (w 0x3c2c72880331e9d 0x2f5c011810d01ba 0x1c442082eb0632 0x20aa011c0770002) (w 0x36fc13e40739b06 0x644154083800a 0xa3437f814919c6 0x1cc1ea8773129e))))))) (q (q (q (q (q (q (w 0x661a58f49128a 0x11ac32b805f0c21 0xe5417980ed0b0a 0x224a039cf4911ce) (w 0x68415089830032 0x8c04181f700e6 0x222418c8f4912be 0xa8443182eb10a6)) (q (w 0x1dc00080711082 0x24640384019800a 0xbcc29686e88047 0x14c090407390e6) (w 0x170c0df8dcf03ea 0x8e46358d550b8e 0x1cc0fb820b04f2 0xfcc09f887d08e2))) (q (q (w 0xc0e48ebf0716 0x275c7a4895f0632 0x386c00282a10f9a 0x1dc00c80011082) (w 0x1c45eb806105d6 0xfec63e40538046 0x1d74415874710fa 0x155c2ad85db0b52)) (q (w 0x14c07682f110e6 0xf343c88bd70016 0x218c3ce86a110a6 0x44208e1b076a) (w 0x8c03b888d0032 0x1c4001800505d6 0xc645eb81c90e0a 0xbac03b80011082)))) (q (q (q (w 0x50c159405380e2 0x83c08a802f05e6 0x442081c9000e 0x90c0c78558805f) (w 0xed4029888b0a7a 0x3d244af8e1b005e 0x2f5c01180190006 0xbac18c800510a6)) (q (w 0x1dc00080711082 0x2b241278180805f 0x1da45808a4703ea 0x140978537111e) (w 0x14e00088410392 0x7dc2ab855b1551 0x273c4bc879104f2 0x214c44582430f0e))) (q (q (w 0x310c09f800a80e7 0x372c3f6852d10fa 0x210400183b500e6 0x2f5c00288630002) (w 0x1c4445889310a6 0xe2c03680530cf2 0xbc0568e1b03a6 0x7241758bd70632)) (q (w 0x223400c80011082 0x3a4011807100ee 0x354065819a8033 0x70c6148f068047) (w 0xbe00c81410592 0x40c25183c102ed 0x11c406c87d11df6 0x16dc017887d02b6))))) (q (q (q (q (w 0xe543e283d51832 0x214c0e888891b06 0x1cec29d864117ae 0xa843ce87550e96) (w 0xe4431808b0592 0xbaa017c82b000a 0x401c88411d9e 0xbe1648019005e)) (q (w 0x187c6f1805f182d 0x360c1ea85b708c6 0x3d244a288e70116 0x218c1508889072a) (w 0xbac18c80b3000a 0x6401780011082 0x1616480391232 0xc4c072823703e9))) (q (q (w 0x14c002882a80a7 0x210448c802f05d6 0x6400082c90072 0x16191800181d2) (w 0x6644c866b1151 0x22845d08a011c31 0xf343d88845113e 0x6600c88a2805f)) (q (w 0x201cc35b0001 0x246c0004053849a 0x1c60bd800080bf 0x2039c1790001) (w 0xd04000407782e2 0x23e1b080008107 0x2048c0050491 0xdb4000409d86d6)))) (q (q (q (w 0x29619e8000813f 0x2054c33f0001 0xab400040ad866e 0x3161af8000816f) (w 0x2064c35d0001 0x144a940cb8676 0x36619c800081ab 0x206ecc3f0001)) (q (w 0x1416c40e998fe 0x3be687800081d7 0x377a07bc75f0001 0x32640004103800a) (w 0x42e6658000820f 0x2086c00506ad 0x140b0410f9cee 0x45613a80008227))) (q (q (w 0x208dc9590001 0x31e4000411d9be2 0x4866f08000823f 0x1a52091c9630001) (w 0x24340004127800a 0x4be6e68000825b 0x209ac0050cdd 0x1f3c0004137956e)) (q (w 0x4f632280008277 0x209fcc3b0001 0x311c0004027804e 0x3c600280f08003) (w 0x166a002c005006d 0xde047813b0a22 0x2f405f89f10c01 0x3d7c44c40bd81f6)))))) (q (q (q (q (q (w 0x210c335884a8283 0x51645888208287 0x380c11787750439 0x4c457844882a7) (w 0x51441a41578a5e 0x21140a18846828b 0x6cc00789b68287 0x2a007c79d0d42)) (q (w 0x53a038c07300e2 0x21c443e884108e2 0x4960928840829f 0x226c4508d691dad) (w 0x25c421415b9096 0x9e45228da505fe 0x222204bcf4912be 0x257c11c815f91fa))) (q (q (w 0x37e46d441619e92 0x16d20b1c8311176 0x5a613c827b11fa 0xbc00c88b10285) (w 0x5ae13381b28033 0x162432d80971119 0x5ae0b5807a812f 0x98415e82770319)) (q (w 0x2e410c888d148a 0xd0c013812303ea 0x18c4af80970422 0x25e30e853b1e92) (w 0x7b40b7c21f0bb5 0x322c0b8c2590b52 0x1fc05c86970c76 0xaf41308027010a)))) (q (q (q (w 0x1e441088a450686 0x25c031888d079a 0x25fc16740978c3a 0x257c4a388411112) (w 0xf347a487cd0e1a 0x222445e8ed682eb 0x239c4a3816302ea 0xa844208f490f9a)) (q (w 0x5c46b64097812e 0x5bc4fb41718b42 0xbc00c815b0b56 0x21405c8e3302e2) (w 0xd0c15e80bb004e 0x1e444738211148a 0xf347a48ac500c6 0x223404b861d0a76))) (q (q (w 0x5be328808280c7 0x108c01380230105 0x20a011c5a10ca2 0x8c40a4171851a) (w 0x8e0e4853b039a 0x176a0bbcce91065 0xf343c885ab117a 0x5dc011802f02b6)) (q (w 0x18c150884102c6 0x1f343d888e7128e 0x187404b83cd1e92 0x9c05c8dac8047) (w 0x25e11c827700c7 0xd0c386808702be 0x21451e8a45057a 0x3d244af8ac50176))))) (q (q (q (q (w 0x3064002415b879a 0x1e442ed83030a86 0x3d244af8279079a 0x80c07e85e682bf) (w 0x9e40af825f03da 0x291415e8f4912be 0x2b1405d807f147a 0x7d44388219012e)) (q (w 0x353409182e9107e 0x56c421883b159e 0xa8c05d8075010a 0x196c01186410a76) (w 0x1e743a586a1158a 0x3d244af877313f6 0x28f452282bd0686 0x57e692810282b7))) (q (q (w 0x23f4043817784b6 0x56c41688210402 0x3d244af870d0b12 0xf3451e8a45057a) (w 0x7b410081ea82b7 0x2e434b8dad0ef2 0x19040438161004e 0xaf41a1870d0046)) (q (w 0x1fc0428a3d148a 0x3d244af8ac50176 0xa220b0c3cd0f22 0x26dc41f82390182) (w 0x2e405e8059004e 0x5844f88845000a 0x196c01186410176 0xd0c3b989fb158a)))) (q (q (q (w 0x56c51e8a45057a 0x8e402d8062800b 0x80447e8977010e 0x144168821105e) (w 0x29141a182bd02b6 0x3d24386895f147a 0x48c0fa4005879a 0x974692813480c7)) (q (w 0x5866d6895482b7 0x4146d4805905ee 0xba40fa88710432 0x2b3c6a681231106) (w 0x5ac03a8e23010a 0x1f34350895f128e 0x8c29d879d1e92 0x22ec44b88471062))) (q (q (w 0x2243314179800a 0x3d244fd895f11ce 0x5e4012889d0ee6 0x196c0028847112e) (w 0x7b2002c0230c82 0xd4c0bcc87f19fa 0x4c444d8307136e 0x28f45ff88fd02d2)) (q (w 0x291417b870d010e 0x257c1e68261010a 0x21404b81699e92 0x21c1a182f704c2) (w 0x1c3429d8a3d148a 0x21047a4895f079a 0x5ee3698090812f 0xd4c1a886930082)))))))) (q (q (q (q (w 0x28f4043827904fa 0x20b441088370402 0x3d24386895f012e 0x226a04bc589079a) (w 0x9a04dc8950136 0x23f46d682390172 0xbdc042809b0402 0x291404380bb0686)) (q (w 0x1e443868ac5147a 0x5fe7a4895f079a 0x23a403a80cd1ab5 0x98452f8abd04ee) (w 0x212c4f88143108a 0x1dcc3bf817f1086 0x2092066c3cd0f22 0x10a413e83d51d92))) (q (q (w 0x297c55e838d089a 0x20dc10089ad11d2 0x3344168821105e 0x3d243bf879112be) (w 0x190404b8773079a 0xa4417b82dc812f 0x25541a98102819b 0xf5443b86910dae)) (q (w 0xc1c463888316e2 0x1d4711808500fe 0x1f9c452858902d6 0x3d244af883111ae) (w 0x2240088b908207 0x40c008c025113a 0x257c4738947019a 0x1e747a487cd0d42)))) (q (q (w 0x25c42388971176 0x8c320853b000a 0xcc0688f0a800b 0xbd40318083004e) (w 0x162413c82cf0472 0x257c1e6870d0a76 0x24643e689471e92 0x8045eb808f05d6)) (w 0x11c8411112 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936696433977102327948),(1,1761313),(2,594280738807035950764083011616),(6,927841589400092704),(7,17594266632199),(8,32704466874513887747130802949670599226344553627680),(9,76171219020335036124225678),(10,70427492918818678030581896),(12,5111781310923889784483281413423136),(13,69823804902880045060849817),(14,1139547610426212536),(15,14161666199),(16,13825720352),(17,5132031531062286799406669667131425),(18,8855491124144945102947),(19,56826228947471803238989939),(20,616565172294882412766738841714),(21,9187577556224219463794),(22,4125806661722910745488932868929089597750968326),(23,623996742056138889707431813226),(24,9335174030110902853747),(27,1139531116073803933),(28,16980091061),(29,596753294007457792766359249038),(30,37783064406563713448386600),(31,5050891985803742064346595903783026),(35,58830448975883),(36,4612194984565754224672),(37,70730683825116388485349511),(38,9187564032777866510481),(39,5111783787106199810167836115632335),(40,1040445317067300887),(41,15772000427),(42,8388976672),(43,7261870236195220250834057556320294),(44,409845160357314579),(45,517972787932028935),(46,986398280094212210),(47,98415552807026),(50,136896781615136),(51,886458763679773548575596142614),(52,767614102499545250082788409399),(53,1121523862712033394),(55,139104932995279),(56,14698111110),(57,14698111123),(59,14698127515),(61,17594266599438),(62,76171514199750018095030387),(64,5131991912145547659635698408038515),(65,103366039781530),(67,175925551767584),(68,1360145918250639405),(70,5132066196407619976145780923236467),(71,16980091037),(72,1342130966025822218),(73,1042420474522404676952757035030),(76,14698537099),(77,7464550726654261037894935282950201),(78,183),(79,159),(80,9298240005717674803242),(82,1466523),(83,1139543211708235809),(84,1400987),(85,8523350638984000815243),(86,1548459),(87,9335174024608378724466),(89,1121528812058116210),(90,527426233476203905599208038538),(91,12013690994),(93,238046415151118),(94,916146359717950851494646571027),(98,16980091053),(99,7896026205551422775430),(100,12684992669),(101,12684976283),(102,1396179110094872614),(103,118211728761036),(105,4340958121495338938979303585644689),(106,12684861564),(107,1121520566727778418),(108,139103993290957),(109,136905372786745),(110,120410080436338),(112,9335174030110903517366),(114,9187564043222757023858),(115,139104395567159),(116,136904365744242),(117,168229104672791),(119,120960977617053),(120,130870426294833414276374550),(123,129207314825355),(124,1139532211961094177),(129,389324903307781032057100535114511956623392),(131,139103388999794),(132,114857251103395483030028348),(133,120960977100914),(134,4575067278447493840924),(135,129206375235757),(136,139104932954293),(137,3320540048901900681222),(138,1085496714423672977),(139,35364179619045444489150503),(140,30830486416546749686562822),(141,10537361542),(142,129207784521867),(143,990878789373354017),(144,16980091048),(145,139103993348269),(146,11438098318468906893343),(147,4206091864026900660242),(148,826971452515142071626267508750),(150,132506923581613),(151,124259243548786),(152,30239187271703),(153,15503909071),(154,1342132619454013450),(155,1058466873409642653),(156,3691249689),(157,139102919409821),(158,1139543212648317067),(159,139104597278901),(160,9150639029324633497699),(161,623994323983120690773282439210),(162,1116992773749473310),(166,37783396119155231135227910),(167,8043744286520898011167),(168,175929981067296),(169,487304290122605574296286467690242938953738),(171,59488064575352934304170806822050816103),(173,4021867618219371855882),(174,26296202859673312393682958),(175,11142310830671325888550),(176,91275818022453046447063046),(177,6288161067935538878933655857324087),(178,626472622171607642554435346547),(179,6490997545790706143305672766152736),(180,2810220605137840506753078704188082482120491039),(181,10552001511162200186894),(182,16624648679265192862998538),(183,76171182131347187784040602),(184,103365502779443),(185,1121528813869957273),(186,1117019163639832682),(187,91277810365396296573190182),(188,4665493981526539683044809479774214),(189,1751958532116537354),(190,1139543212648259791),(193,12215058464),(194,8670938105125499658439),(196,436943330585811472800078855681969345478671),(197,1288047087694594070),(201,1288047087694561294),(210,11807033213143613030432),(212,1121524415823773900),(214,1040451924875903126),(216,1040430481513177223),(217,1288047087694594062),(219,7708172355278779772847694530707482),(220,517972787999858726),(224,8671010155020405497970),(243,936862535234707471),(244,8892389116447519326322),(245,111234457600773039487164461),(246,222104838832168),(254,13208413748962376736809),(257,3800263490556664102922),(259,1040445326933696657),(264,1117024661197520928),(269,1612345298024603689),(272,41210936229538909918150507829535121522),(273,76171514199766513923932342),(275,74962256311735307656568946),(278,74960116183138948078551176),(279,23576710133417695275835402),(281,2332742040212665789989130447609878),(282,9150666037732418633760),(287,911161350079068966706804662329),(298,19109944616644284822007526763276951590),(304,2147737614),(306,120410952900755),(336,704545),(337,5301862431),(338,75259875432023017860251670),(339,1558296054712647754),(358,9335174026807401980018),(370,9335174030109292347470),(372,5132066196407472397690141375299699),(373,10604445729),(386,1515552),(387,9298240006267967594703),(389,616549754395036704839307771942),(390,9335169526511208890573),(435,9150287688078612226075),(442,136905372278937),(443,21475328056),(444,1441218405239021600),(445,21475328032),(455,37783175096029308653264927),(460,1288047087694594065),(486,413),(494,12765556771658379026443),(498,26297162157928485549760538),(523,136351656583200),(554,3099417838839076028432),(572,7637663695530825400353),(573,9187564045424532250829),(576,1085485721588998279),(580,120410953375858),(592,921139219441970303187357696050),(602,136355549462560),(606,127007485247511),(608,1540278906820018198),(609,1540279456911474710),(610,1558295504352788506),(611,515045622238861879591110434838),(624,171154380106678286),(626,8388870173),(629,6912663594),(631,1121531011081502901),(641,391843957598208031),(653,563016481593032760),(659,4243233078744013463607),(660,10551929453568162258958),(661,43432857034774),(667,129208120270962),(669,15436898419),(670,15705333875),(672,76171477279255116385763442),(693,61964384938171274156474513),(695,891425031574052344718489354278),(703,111834161457776018038775858),(706,47834259308566),(707,1058466323184050376),(716,391843406298734606),(729,563013732679770189),(742,1121528812594897041),(749,202317723697256),(751,202317723697232),(752,202317723664464),(755,14943150779228091572246),(761,16712007712),(762,981902374229180438),(767,503677388511116232134092336718140674596908),(771,37783396483989136042557480),(772,9187537021624724537458),(774,134155586650226),(776,124258908258418),(784,36272091640008665385730100),(787,139104933027954),(788,136905641074802),(794,76171477279255116050219122),(803,1693419988130267192),(805,1693419987324829752),(816,563012083009683516),(818,1711436585663037500),(822,9335137998013873062076),(824,1058472920454586482),(830,9187577554025263587538),(834,66528037625936),(835,72846488431799449416040480),(840,218254266155014),(841,213308745809960),(843,222652312666118),(844,224851335921670),(848,3514655),(854,936862535503691847),(856,3383583),(860,27506272508047993652527118),(861,3547423),(878,113808983597131),(880,56628540162062),(887,1040455773166624934),(891,3547447),(900,11437499269896189689875),(907,3547457),(914,3318087),(916,139104932995150),(924,111225787635561994417471540),(925,3514703),(926,7584153680),(927,1085494517749325969),(932,3449175),(933,3514711),(938,3514715),(941,10551929453568162258970),(945,1288072926217846806),(948,129207784546474),(950,202324166189164),(953,416),(958,113260302041103),(959,3416427),(961,3481963),(969,136903225057464),(974,428),(975,30790016974870),(977,1035946126091075698),(985,9335038901779036323954),(987,3449191),(988,71032952232058840738758770),(993,76473745587107379573063794),(998,420),(1003,15436529703),(1016,1918659564041710747663),(1017,1035927973544738838),(1020,8671014676762847412338),(1025,1135033560404377661),(1026,136349642858551),(1030,3948013107173992423450),(1054,23878351220444054044270614),(1071,1697887849535553558),(1082,9298244509316563935374),(1083,409868250168680467),(1107,4612167953621134778447),(1112,8120623136),(1116,1058473471284396146),(1117,1080990366620844071),(1118,136354877808745),(1123,1058459725644046478),(1125,270233571908829198),(1131,2147737617),(1134,16643448864),(1136,12617969311018801094687),(1139,3481959),(1140,517972787932479526),(1146,116562259992721),(1156,114363101986887),(1164,10604380193),(1168,127004733890631),(1175,63779392602162),(1177,856757880895007686586643243027),(1182,1139547609016713330),(1183,1139543212648317130),(1186,3481935),(1187,3449143),(1194,491552),(1199,3481903),(1200,1085497266461343889),(1202,224308023312483),(1206,108203325485551235583762470),(1209,1139547610761625714),(1211,6912663566),(1212,3547439),(1214,3416445),(1215,16644489273),(1223,3416411),(1226,139104932921458),(1227,8117414156033902870561),(1233,8486484121853924925523),(1238,8633787858466026315806),(1240,1017933926738837618),(1242,30788406132753),(1243,17594266632214),(1248,3481969),(1259,3449203),(1263,623997044324487282061497999474),(1267,101716705247376),(1272,8634112154473641828406),(1274,1918659564040838266886),(1275,3947837442596651810822),(1276,9298275992726473170974),(1277,3416435),(1280,1117021357562339383),(1283,13651153631026661179442),(1289,132505379938511),(1290,1612345298024710199),(1291,623994324019996184319509495980),(1293,129207784136843),(1297,11807033228536776048672),(1298,1139543212648317098),(1299,1040455772025569414),(1302,116008879734918),(1304,58830449360938),(1306,127008023109782),(1310,7583793184),(1314,7583760416),(1315,130304208887976),(1322,9335174029561348718773),(1327,1657393389933256784),(1329,114363102093451),(1339,9335137993614417010803),(1340,3837386676579871416342),(1348,28521611278),(1352,132505178595344),(1353,120410952876146),(1355,124259646742642),(1356,1017933926604423282),(1360,819734300642762767),(1363,43432857034778),(1364,1657463217445486696),(1374,13356005721448725102666),(1377,819742001720664094),(1378,432),(1383,1139539913509298381),(1394,1657391190910009447),(1396,114363102478471),(1404,13208413754460270772294),(1405,311),(1406,136904701657257),(1413,136905574195431),(1421,1035927979517337616),(1425,11437373169657520209951),(1432,1121528814205984976),(1433,1441214006856777753),(1436,28723617905),(1438,124259109585010),(1441,1085466478122467473),(1443,224858516987944),(1445,26297235985448724523532298),(1451,1139543212648267957),(1453,1121528814205984944),(1463,76171182131349938308202610),(1464,9298240006267967471818),(1465,225331384385924658206408327174),(1467,1666466567536140370),(1476,8855486620552029077654),(1480,458784),(1494,9187537021627811831922),(1496,132506990485703),(1505,1139534962686836850),(1508,9335137998015349203089),(1509,1085496717980950733),(1514,36271648864101102147436584),(1515,10604478497),(1517,127008761258150),(1531,9298244509318174605513),(1532,1558361475654434842),(1535,344102),(1537,121510733349021),(1545,16712106041),(1546,1121528814138876018),(1548,12618090908207934595091),(1552,1121523315976560841),(1553,13208990254245236752422),(1556,1135044011469906035),(1558,9335110971468507898056),(1562,136905372786914),(1568,13208990287230585585702),(1575,1504245711217672223),(1577,171154380106678289),(1579,75264524660120517112094834),(1585,1139547610493132953),(1598,986399382491603098),(1600,114363102224523),(1602,1053936331586150541),(1605,9335169523759611019379),(1606,114363102478351),(1609,1121520566325100658),(1610,1139544862318485692),(1611,1121528264047370354),(1617,1139547609687883890),(1619,626472622171535567917967384691),(1622,113812741644303),(1624,8338910223695174844530),(1626,9335174026812368273522),(1630,136904701190297),(1641,132505379938449),(1643,1040455773166624950),(1645,139104932528309),(1647,1121528813870252205),(1648,9150404802557564420126),(1652,1116992773749678110),(1655,118211392749703),(1662,1824007878944710662),(1663,139102986346675),(1666,113813212414094),(1669,10551947455322220896270),(1676,491576),(1690,9335169526510470668403),(1693,968387729405657226),(1697,1058466322915647630),(1702,1058466322848104590),(1706,129206643695786),(1708,6789217058629136621704),(1709,927841589400092687),(1718,9298240006267967209642),(1722,136901345615986),(1724,128103306305670),(1727,1135041810433212531),(1733,8486430102296889712670),(1736,1035941176207327271),(1737,1139547609687761010),(1740,119860592730187),(1743,1139547607003398258),(1745,175929444237344),(1748,11437373169657520111647),(1750,91276150117890668661719046),(1752,1139531664151781490),(1756,118207768879242),(1759,13825720335),(1770,136901614207129),(1773,139104932405362),(1777,9187537018878160076914),(1780,1040445877024596103),(1781,517973337956999210),(1783,8523413693231168536719),(1785,1058466322915647623),(1789,136905573703833),(1791,1139527816330846322),(1796,932355633516232839),(1797,118211795402866),(1800,238046415151121),(1809,1080977170870697999),(1817,222653185146895),(1829,111829881547431942942285874),(1836,1085497268072161425),(1837,936862535235256395),(1847,1116992773615460380),(1853,1121528812259319953),(1859,1116992772810154000),(1867,12027736552154121953286),(1877,1548320),(1881,136901345615989),(1882,1117005969499996217),(1884,1121530463137374361),(1887,7859141725703172726934),(1899,13208386729564038815799),(1905,138554573144173),(1919,175929444204576),(1926,21476384800),(1940,12765664862997775466522),(1945,517963990832963606),(1950,31435871731116144759070751),(1954,11437526324480443850790),(1956,424),(1960,12322906976431257542670),(1968,995415378242396298),(1969,16644489248),(1975,1630361895557537869),(1978,85214298890254),(1979,17044175241230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23a40dc82551c95 0x80443e80231116 0xbac444808f0102 0xa8400181c917ae) (w 0x1dcc4fd888d1082 0xa3411c816e8047 0x4143eb82e304f2 0x257c42082a10a76)) (q (w 0x20ac3e689471e92 0x2144fb888a8067 0xb8c13e82fb0532 0x1f5c6d480cd04f2) (w 0x257c42082a1020a 0x18e3e689471e92 0xe346c5844d03cd 0x23a452f8abd04fa))) (q (q (w 0x20bc41b89ad0402 0x8c0198063105a 0x3d243bf879112be 0x21041508773079a) (w 0x322a002c005111a 0x14ec51285bd015a 0x5042ff4023800a 0x2e444aa88b104b6)) (q (w 0x3d2447385d709d6 0x226204bc7cd13ae 0x196c04b80d19162 0x16a47558c8a82df) (w 0x9dc05d417f9bd6 0x63623084488303 0xa8c05d883b00ea 0x5fc0c0854b071a)))) (q (q (q (w 0x27c44228e110fb2 0x239c562816f1086 0x8e40b840bb9e92 0x5fc16e834302df) (w 0x20bc5618ce10402 0x2ec4168821106a 0x1401187cd128e 0x20ac15187288047)) (q (w 0x5fe1ba87fc82e3 0x8e00281710045 0x5aa0b8c8b11151 0x5320b5c79d0d42) (w 0xbfc170808501f6 0x1f344a3820102d6 0x27d20c7c02302e2 0x111c1ea887700aa))) (q (q (w 0x8646a68461110a 0x7d443587e9019a 0x22c03f8079031e 0x5c40b58075010a) (w 0x14ec09680230402 0x1563e68947000a 0x146c32383c50079 0x185417f83790432)) (q (w 0x15444c889b03ea 0x175c1e6870d0f62 0x14ec002812d0046 0xf5443b403d828a) (w 0x3534230883f088e 0x1d40428d5b029a 0x212446b87d904c2 0x1401e88211096))))) (q (q (q (q (w 0x5b4119403d8046 0x7f45ff8245047a 0x3d2447388a10a5e 0x1f344a382011e8a) (w 0x275c05e814c80ab 0x63e0b580850f9a 0xb820c8c4611211 0x251c02a82ff031e)) (q (w 0x21aa02ac2010f9a 0xe3403a808b031a 0x235c50a89770fd2 0x3d2447380550282) (w 0x27d20a0c0d100ab 0x28c402d85b10086 0xb82021c6e11bd6 0x10c4fb801719d2))) (q (q (w 0x28542fe8f450532 0x20dc4d6820103fa 0x20b44fc8835105e 0x251c7a488e70282) (w 0x210400bc7cd13ae 0xf60118005007a 0xb8c17a81050615 0x1f344a3820105ba)) (q (w 0xe7410f8da88283 0x28542a3856f077e 0xe34620418d8402 0x21c426784d11afe) (w 0x63e10080ed020a 0x6567a488e71845 0x65e03a8a910891 0x257c04282fb02c1)))) (q (q (q (w 0x504148829902d6 0x3d24473818f05c2 0x58610087cd128e 0x5fe03d80f302fd) (w 0x1e44328e7b0fc5 0x7d40bf81998116 0xf4096802302c2 0x4b6415853b000a)) (q (w 0x14bc3f281910329 0x1a643bc872b031a 0xb8414c82f51c66 0x19042eb818f0282) (w 0x1f344a38f4911ce 0x22c04280750402 0x10a0b0c07900fe 0x30415b821b13ee))) (q (q (w 0x54c4db82e105c6 0x14bc76b88e9077e 0x1fc0b0886710da 0x8040b580850116) (w 0x3d2447386410bae 0x194a021c7cd128e 0x21c42678d7f060a 0x1a8403d852901da)) (q (w 0x99420141538f3a 0x1c0048d790772 0x291c13980270162 0x4c2f7838904e2) (w 0xa042e684470892 0x1f8c0fa887508c2 0x22c03c819910ca 0x20ac021815300ea)))))) (q (q (q (q (q (w 0x1401e8023025a 0x262308156800f 0x53a003c0071081 0x11846a68449071a) (w 0x25dc03a808b10c6 0x1c42080031232 0x15ba009c889000a 0x280429782ff0436)) (q (w 0x1ca40b040238bae 0x38cc3bc88630046 0xb8c14c89770116 0x2104082820105c2) (w 0x251c7a488e70542 0x1400988890f9a 0x27dc5ff4005800e 0x7f456182e101fe))) (q (q (w 0x251c7a488e71e8a 0x804474839b0f9a 0x16002882a800f 0x193c17080ed1711) (w 0x18cc0f88cdb05ea 0x21c46098da88027 0x1f344a382010026 0x156c63140138c66)) (q (w 0x225c59985db0ffa 0x12d408885a90026 0xf343c8870d000a 0x8e0f98d6c8027) (w 0x40a01ec53b02d1 0x225c3ce86a10402 0x4c0118239007a 0x1a4a009c0050a76)))) (q (q (q (w 0x5dc13c403d82f6 0x10e51e8eff05f6 0x4c41688310402 0xf343868005056a) (w 0x4e2c48f4912be 0x16a432c855b0bb5 0x8fc42481110c66 0x80a058c2f50cb6)) (q (w 0x8e41ea827910ee 0x212c0118b7106a6 0x3534463883f0162 0x1d403f8d5b1542) (w 0x211c51e82611dfe 0x162400988431042 0x1c3400282b50a76 0x3d244af83cd0f22))) (q (q (w 0x8e1df822e8027 0x3fe01c8a550969 0x1584151822f0465 0x239c76b83bf048a) (w 0x40e10088e91e92 0x660178019111a 0x96c081807f0079 0x3bfc17d827912ee)) (q (w 0x257c1e6870d147a 0x44017c2011e92 0x80407f80190c82 0x3d24473895f056a) (w 0x26c52a88988023 0x28f477f82ff0686 0x1e443868011112e 0x2fc3004011879a))))) (q (q (q (q (w 0x16c4fb829905c6 0x3b5c2b0827912ee 0x20c441789ad0402 0x257c15a8011105a) (w 0x275c4a38f4911ce 0x396c51840118f9a 0x1a1413b838d089a 0x3d24473896d15f2)) (q (w 0x1ab4474401980ea 0x2af40c0844d07aa 0x2954425814314be 0x1d46ad80191092) (w 0x211451e82610686 0x210c410884713e2 0x1e443c180130022 0x141e68f49158a))) (q (q (w 0x4e5448f488023 0x5e201ecc2909dd 0xd4c432818b1a9a 0x7fc0fc813100ea) (w 0x4c4aa82a30d42 0x1415a879d17fe 0x37ea04dc89b105a 0x4e43fe403d807a)) (q (w 0x26c11c8769007a 0x26e00880050a76 0x1404d85bd0221 0x20a04dc0d10022) (w 0x8e40a0828d1e1a 0x26c1e6870d09d6 0x3fe1a9815e817f 0x8045c8895505f6)))) (q (q (q (w 0x16240b88f4912be 0x44607d87088207 0x1415a80bf0205 0xf43f740bf8136) (w 0x2e4411c82fd0ed2 0x44002853b09d6 0x2fc0a280bf0136 0x40e11c84ea817f)) (q (w 0x14ec04d80bf144a 0x5b204dc8410022 0x1ec11e824503f2 0x3d244af801304fa) (w 0x38c2b5807c817f 0xbf440b83430ffa 0x2e44272895505ea 0xad405f80790fc6))) (q (q (w 0x4400280171136 0x1f604d8895105a 0x2fc045872901a1 0x20b444a807d056a) (w 0x1f604d8011000a 0x14bc048825b06f5 0x1b5c395877b031a 0x21404586910d32)) (q (w 0x190410085d70222 0x156c2f940418082 0x25dc020882f1dae 0x239c1e6870d09d6) (w 0x1f43e689471e92 0x5e008809b002e 0x20ac0b5808b0e51 0x1f400b865b012e))))))) (q (q (q (q (q (q (w 0x80a00bc09b0022 0x1ec122823d017a 0x3d244af801304fa 0x23a203ec7cd13ae) (w 0xf541c685950302 0x2a8423084470892 0xad403e80751ab6 0x210c7a48783158a)) (q (w 0x5c42289f11042 0x4600280110136 0xf546a68f2910f9 0x22c3aa85a710c6) (w 0x1e7411c80750356 0x14ec44484eb12ee 0xf417540178542 0x33a40348d1880fb))) (q (q (w 0x257c4a3876900fa 0x13ac7a487cd0472 0x210429d8017105a 0x5e00280110b12) (w 0x218c23081571115 0x22244bb80750116 0x1a67a488e71232 0xe3441a8d0500f9)) (q (w 0x23a40038075104a 0x26b410089770a4e 0xa84034882d105e 0x140088841002e) (w 0xb4c08f8256800f 0x2d5c67f813f0106 0x7cc0038039014e 0x42003c011000a)))) (q (q (q (w 0x5d200bc0070066 0xb1c67f80f91bf6 0x1401c85890106 0x21040818011002e) (w 0x18c41640179112 0x42019c011002e 0x2092031c01700c6 0x149c55e8a5f0dba)) (q (w 0x18c41789ad106e 0x1e0c1e68791111a 0x1d415080071e92 0x210400b803312ee) (w 0x44434b40338022 0x15840f6839b106a 0x224474824512da 0x58c0ba82791dae))) (q (q (w 0xe44448a550402 0x257c47389470066 0x1c00b8f490f9a 0xad400882a11082) (w 0x467ba8005800a 0xdea00bc9a307c9 0x46c40b88030312 0xe3400b88710902)) (q (w 0x11846a1844910fe 0x4403a80790fc6 0x219444d85d70b12 0x460028149154e) (w 0x286c6778a2d099d 0x52400bc9b701da 0xf405487688067 0x21b43fa814d10d6))))) (q (q (q (q (w 0x3c0b58aa70066 0x5244db80fb01e6 0x239c0c78f628067 0x21c401989b71e92) (w 0x52400889b7020a 0x46415853b000a 0x2102019c0670981 0xd440ad40118022)) (q (w 0x28f40248169010e 0x1c342c4889b112e 0x5c438403d879a 0x5243ce86a10eb6) (w 0x18e0438dac802f 0x388c06680679b46 0x1fc01e8201002e 0x26dc00781b301f6))) (q (q (w 0x1a8400281490a76 0x257c1e6870d0f3a 0x443e689471e92 0x368c04380fe802f) (w 0x20dc4188201019a 0x1c342c48017105a 0x251c7a4895f079a 0x4642080110f9a)) (q (w 0x2ec422480750025 0x3d84257838b1426 0x19dc33984ed082a 0x4f449f82390196) (w 0x5e29d8a250b7a 0x21c17b82db1b59 0x225c01eceff1b46 0xba40398d3a80d3)))) (q (q (q (w 0x1ce29d8a1b159e 0x1cc10880cd00c5 0x1c3400780690402 0x251c7a4895f079a) (w 0x21c407d80ed0f9a 0x4400b89b7020a 0x242031c0050292 0x1b6413c8da304b6)) (q (w 0x18c6c88e231c66 0x257c07d81b300fe 0x3d244db86a10e1a 0x2a9c00b879d079a) (w 0x442c480050292 0x1bec18740639056 0x21c407e80f50d2e 0x21240fa80730432))) (q (q (w 0x28f415e823f0162 0x6cc091807f148a 0x20ec350879101da 0x1e741e689b7001e) (w 0x16240a4853b154e 0x211c42188210cb6 0x18c0028011002e 0x23a42af822e8023)) (q (w 0x8c2a340179dae 0x3d244738025142a 0x10427540238402 0x239c1e6870d00aa) (w 0x22240d989471e92 0x1f340a4879d0d42 0xba012c0050022 0x8040128023019a)))))) (q (q (q (q (q (w 0x26dc0d9807f1112 0x1a840028149154e 0x443e689470f3a 0x1ca404b40259056) (w 0x80400b402f8cb6 0x5c0668042802f 0x2224100802f0046 0x26dc55381b300fe)) (q (w 0x25e41e6870d0292 0x1edc56286f70d76 0x87c01640178f9a 0x275c02d88b11722) (w 0x8f43e687b71dae 0x1bdc10080cd17fe 0x2b144bc827d158a 0x20b441789ad0402))) (q (q (w 0x14012865b002e 0x6425040178022 0x3bfc51e80eb057a 0x1f344eb83cd0e1a) (w 0x329c1d280708033 0x112422380390806 0x118405d8a63061a 0x27c400c884705ca)) (q (w 0xe643ec88451086 0x1bac03a8aa71076 0x26dc05e8e330f56 0x5240d987cd13ae) (w 0x4456286bb000a 0x6632d80171042 0x9dc10d82bd1b59 0x211c0a18eff147a)))) (q (q (q (w 0x2b144bc83cd0e1a 0x210c4f887cd0f6e 0x210c3e687b70012 0x20ec00c8075108a) (w 0x3c0d980bd0fb2 0x20844db8399154e 0x1f3435d89d7002e 0x140088149158a)) (q (w 0x28d401e88688013 0x1d6c07680fb10e2 0x1c340458085136e 0x2b144bc86bb079a) (w 0xf343868066801f 0xb8415b8ac512f2 0x1bdc042811105c6 0x1db42634011958a))) (q (q (w 0x1e7a00bc3cd0f22 0x1fc4fa829105ee 0x660fc81af010a 0x24bc25283bd022d) (w 0x30c60c879f0986 0x16bc2d680190182 0x1d2c0088277002e 0x21c444681af0f3a)) (q (w 0x46004800f0266 0x5e3bc81eb03d9 0x21840138037101d 0x38cc2f380b90296) (w 0xbdc1a18a55002e 0x3bfc4588a3d010e 0x1c340458869046a 0x2b1435d83cd0f22))))) (q (q (q (q (w 0x5a011c1af0292 0x23417b888119fa 0x22c451e80871842 0x4444e8a231dfe) (w 0x14fc00780230266 0x1c34042853d0012 0x9e2008c3cd0f22 0xb8406682fb13ee)) (q (w 0x118412f84c68047 0x22c44aa87e90032 0x1e4042802304ee 0x38456286f712f2) (w 0x221200cc1af0a7a 0x23c0f186ef0102 0x7dc17f88051d0e 0x52c088879f1cde))) (q (q (w 0x6bc00c80c102aa 0x2b1437b80790292 0x12f200cc53d01c2 0x2b1435d89b70eb6) (w 0x21aa00cc0190047 0x288a012c08b1162 0x4407080250032 0x14f400483cd0e1a)) (q (w 0x66098827c8023 0x2104415801104c1 0x1ac438681a48023 0x6b2013c1930a56) (w 0x23c0b2402d9a6a 0x1c343588d0b101e 0xb415181a510c2 0x9c076810510e2)))) (q (q (q (w 0x9e008882b0012 0x325433686130d0d 0x2f240fa402d8b7a 0x3ad472c802d0072) (w 0x9c045877d10d6 0x16f4073882b0012 0x2b46aa40278022 0x18c453b87930716)) (q (w 0xc4327828513ce 0x3845ad8b310ae2 0x4407385bd004e 0x25e400c40278012) (w 0x664158ac500f6 0x62016c59910e1 0x2182012c82b004a 0x5c2f3801d01b2))) (q (q (w 0x6bc17a82fb05ee 0x291451e87910d76 0x14fc1e68ac5001e 0x64711808b0c82) (w 0x240088027004a 0x3a5c470400f9056 0x1c9471984751832 0xbdc3a58791002e)) (q (w 0x28f43ce83cd05f6 0x223400bc085148a 0x4cc438806f005a 0x20ac004853f0c82) (w 0x22012c00f084e 0xb4013c00f0266 0x22c400b402d9056 0x14fc016888d002f)))))))) (q (q (q (q (q (q (q (w 0x3c213882b0012 0xd9a016c02710e2 0x1c5c0a8888502ce 0xb40be8ac5136e) (w 0x940138871020a 0x24008882b001e 0x36fc00c400f9082 0xb6c4fb827e8023)) (q (w 0x14403d401985ee 0x240998010804b 0x22342138016804f 0x9429f802710e2) (w 0x46200bc0090022 0x53c43e83bd00b2 0x2ddc585402d8bea 0x42017c471186a))) (q (q (w 0x44a012c009004a 0x11c4443803189ca 0xe344388c190982 0x6bc0cb8d4d004e) (w 0x1e74011874b0292 0x240078011002e 0x1e4042807f00ea 0x11846f44025804a)) (q (w 0xc2013c7e90016 0x26426e80270172 0x49414c814c804f 0x2b1401186f7004e) (w 0x1ec03c808500fe 0x14f466b8871020a 0x8e29e82231126 0x21c408284270059)))) (q (q (q (w 0x1ec011808500fe 0x41400780170a7e 0x9429e8cd710e2 0x210441580090022) (w 0x3e01c8a548013 0x22008c3f90239 0x15fc60c4009813a 0x7fc089829908ea)) (q (w 0x4c13e804503ee 0x4144318dbf0ec6 0x25e43ce874b0d42 0xa843e689d7158a) (w 0x240e684dd002f 0x4c0a4816e8047 0x3546df8763054a 0x196c5eb886310fa))) (q (q (w 0xa843ce86a1020a 0x156c09a85da804b 0xe3434b85570db2 0x5642c281f703fe) (w 0x11c4499801304fa 0x218c43e8dbf0ec6 0x1d543a586a1020a 0x1e4456289790f3a)) (q (w 0x223401182a1079a 0x8e2c480091082 0x1ae2013c5b31695 0xf7426a8b4b089e) (w 0x3ccc499808b0b0a 0x2294454886d08e2 0x1d543a586a1110e 0x5c420402d8f3a))))) (q (q (q (q (w 0x5e00484dd039a 0x7e4009825b0219 0x36a41bb80318522 0x196c4bf8dbf024a) (w 0x1bdc38b81cd1082 0x9a01bc2a1158a 0x13543b1893302b2 0x218c446887d0c2a)) (q (w 0x1a840018891029e 0xb43ce87550e96 0x4143e68093006e 0x21f2013c2a11082) (w 0x944498863071e 0x9c00482a11116 0x244208023002e 0x4a420682a68047))) (q (q (w 0x961cb8b4b16e6 0xbc01284d51121 0x275c0aa81590b0a 0x11c4799873b0eaa) (w 0x21f43ce87cd1eee 0x8c431808b002e 0x241508841020a 0x4146df8f76802f)) (q (w 0x52400482a11082 0x5e04e8017000a 0x8e03b820718f9 0x3bc242801f0169) (w 0x2640e48c030716 0x7e1758bd71232 0x37a404e853d144d 0xfa400f83a308be)))) (q (q (q (w 0x246400b802307ea 0x12012c00917ae 0x2f5c03b8025013a 0x32404140278012) (w 0x3acc2fd402d80a6 0x6a017c52d03ea 0xa34016802f1baa 0x275c0e48cbd054a)) (q (w 0x16141c688410f9a 0x131200dc2a108e2 0x1e743aa8f77195a 0xbe04a804a805b) (w 0x52400d853d144e 0x4142c2838d005a 0x2f5c48c80171082 0xa8443e847105d6))) (q (q (w 0x6e04e80270012 0x36a41bb81ab0061 0xe3417f802d024a 0x2b140a787170dee) (w 0x11c45eb81870006 0x2104082889110fa 0x115439c40318542 0x185450385b30522)) (q (w 0x3ccc01883bd09aa 0x109c4208105029e 0x21f423889190146 0x275c1e687911122) (w 0xc150888d0f9a 0x9c004801b013a 0xe34016401b802e 0x4140a480318b0a)))))) (q (q (q (q (q (w 0x6c00b8841000a 0xa84013887d08e2 0x5ca002c09d0012 0x7a00dc46119be) (w 0x46200fc3e917ee 0x36a40ac815503fe 0xe341de82ff005a 0x2b140a78f330dee)) (q (w 0x11c444884270006 0x14fc1508841020a 0x5c48c82eb0036 0x24002802510fa) (w 0x11c4018401b813a 0x4140a4807710fa 0x5c1508841000e 0x14004801b17ae))) (q (q (w 0xca002c82b013a 0x27c0024007872a 0x378c2bb8586800b 0x2606b8afd0ff2) (w 0x5e415852b0469 0x3dba00dc0f11589 0x963b28b4b0a66 0x7d41c285790f71)) (q (w 0x14dc0748053142e 0xb6146879e804f 0xc622381850891 0xe8c5ed81b1144d) (w 0x2f0c59e8123185a 0xde002809d0a6e 0x17c0fa83b10381 0xdc08380110246)))) (q (q (q (w 0xc1a008c0050a6e 0x2740c140378a6e 0x3746f9800a8073 0x1404c83f518ae) (w 0x6617d8018807b 0x36a201cc2eb0071 0x27c01c404195f6 0x14ac07888648073)) (q (w 0x6a022c005158a 0x274004401b800a 0x17a004c0050a6e 0x12244d8867101ee) (w 0x2cf2025c0050a6e 0x2102028ca99014a 0x4400bc017020a 0x14e02588711056))) (q (q (w 0x20ac0298037002d 0x5e0258871000a 0x1445e581e90715 0x5c01bc0050a6e) (w 0x25ca00bc09d0012 0x376c6cf81210b8a 0x12e01c80051aea 0x122454980f71b71)) (q (w 0x1382028c0050072 0x5c41587d71b7e 0x14c082882a80a7 0x4da029c05110e2) (w 0x14c00640558a1e 0x2ba42268064801b 0x1406e80990016 0x314a029c00d07ea))))) (q (q (q (q (w 0x20c445d87e7020a 0x23d4028887100a6 0x2c5748017192e 0xfd400280dd0132) (w 0x235c4104053801a 0x325c47a80530fb2 0x26406e800b15d2 0x5c002800d07ea)) (q (w 0x2c6c08a81f4801b 0x1f7403a803a80a7 0x14c41e815d1baa 0x2cc17a831d136a) (w 0xe4002807700aa 0x1444388105007a 0x36fc1aa88ca8077 0x41401d88151126))) (q (q (w 0x20ac0288871007a 0x12c01c80051aea 0x210400b809d001a 0xbdc021400d813a) (w 0x3d8a00bc95f0e1a 0x414022400d801a 0x274006403b90e2 0x2c1f98de2801b)) (q (w 0x19c40978cbd0716 0x1429b8039175a 0x1da40d487f8807b 0x18a401e802715fa) (w 0x1465a85370056 0x308465e8028804f 0x3401c8537004e 0x1d4018400d800a)))) (q (q (q (w 0x223439e8261089a 0x7d418e86570ab6 0x33c1f58d75021e 0xe40108005192e) (w 0x6a010c82b001a 0x21c44208889020a 0x291410080168057 0x20b441883cd1e92)) (q (w 0x34010802b1042 0x27444684170b12 0x5e0028c14801b 0x1df2010c16b1111) (w 0x1e8c6ba8021009a 0x5c002803906ea 0x3400b803b001a 0xa044b040219082))) (q (q (w 0x235c2e087e30057 0x382c018403b83ea 0x15c03a80791522 0x1edc01d820102d6) (w 0xdd400b87cd128e 0x3400280391aea 0xac00d87e28063 0xc6c4da81f50b82)) (q (w 0x41405982f5063a 0xe4018887108f6 0x1400680170042 0x2747b1882b1082) (w 0xe400282cc801b 0xae42f864a8043 0xc62de80a70ced 0x22e46f780150441))))))) (q (q (q (q (q (q (w 0x5600285370072 0x89411680c7028d 0x41c0fa8015041a 0x14dc00882270246) (w 0x246400181c90072 0x2f5c04780310042 0x1152008c005001a 0x270457285e1081e)) (q (w 0x3cf41c986f309aa 0x22f453c82e10056 0xbfc00888890fae 0x210448c80a3020a) (w 0x223401088910542 0x345eb808f0062 0x1edc01940119056 0x182401440158e92))) (q (q (w 0x3d244af827d03ee 0x8600285371842 0xe2c1ea8bf91925 0x1d40d588c716de) (w 0x263c0138c210042 0x2464004887d0ee6 0x1429b800d0022 0x15046ac4009802e)) (q (w 0x89c3cf828d0c6a 0x445eb81c90072 0x1442082a1020a 0x5e006800912fe) (w 0x184465880df01a5 0x14dc01c86350a82 0x5c01b802d000a 0xc0e4800912fe)))) (q (q (q (w 0xa8408280111232 0x52004c00d1082 0xe5413e86df128e 0x5615088631b7e) (w 0x353406e809508f1 0x145eb807707ea 0x188200bc00d1232 0x176c27f85010abe)) (q (w 0xdcc0ad81b70cca 0x8e46d482fb05ee 0x1e444a3807f0356 0x25dc275875512fa) (w 0x2ce43b983cd0f9a 0x1400a801710fa 0x41400888930b12 0x22243eb88410542))) (q (q (w 0x46320800d0012 0x141ba8d7503e9 0x4444681150072 0x46006891917ae) (w 0x1f5c008897f0081 0x3415088410012 0x2232004c09d1056 0x3677188930092)) (q (w 0x2d0a008c0db1721 0x15c403589df01ca 0x328a00ac039000a 0x140a00bc08f0a22) (w 0x19f449e8871051a 0x15dc1c58a970952 0x108400e899505ea 0x7d46c980c512e6))))) (q (q (q (q (w 0xe400786271d72 0x14fc004800d000a 0x1fc400c400d8022 0x3ec08082fb05ee) (w 0x222400d80891722 0x247a4895f1116 0x23744158841001a 0x334c39f400d9082)) (q (w 0x3604e800c801f 0x37fc05785390f85 0xe40028017011e 0xbd475f40118006) (w 0x2c8c23c812b0156 0x5e14680b700be 0x44c17b80c10f3d 0x9140ff81f917aa))) (q (q (w 0x1d8c009827d047a 0x257c08288631b7e 0xa843ce86a11e92 0x17401a83d28033) (w 0xfc6f4800b0882 0x113400c80990046 0x2aa452f855b0786 0xe429f8015111a)) (q (w 0x1e4432081871232 0x2f5c0088893079a 0x2104004888b000a 0x42200cc4dd001a) (w 0xdcc306804f0c26 0x1c6d4828d10c6 0x22243eb87f301ae 0x41400180190a72)))) (q (q (q (w 0x251c44983cd0f7e 0x443e687b70e92 0x2104004800517ae 0x2d2a003c00d0542) (w 0x24cc2278c4f048a 0x218c6cc80a1114e 0x1dcc4c788931116 0x3d244a287cd0e92)) (q (w 0x21f4150879d0d42 0xd0c3304019911a 0x8e422a808309fe 0x9f200dc5911ede) (w 0x1d940fb80b91c66 0x14b429985551962 0x3d244af80050036 0xbc08d80170a7e))) (q (q (w 0x156c1e18019084e 0x22347718aa914be 0xc0e48039002a 0xf343c889190146) (w 0x1dcc3bf888b1126 0x2f5c00887cd128e 0xa844208009000a 0x46006800710fa)) (q (w 0xbec65880b9024d 0x2246d4828d056e 0x14e444487d70fe6 0x251c4af80070022) (w 0xc08287cd1e92 0xa8442080091116 0xe4158005001a 0x1ecc20080951c11)))))) (q (q (q (q (w 0x265c030806d0016 0x23c288813b0216 0x2f5c03b89190012 0x3dba003c005001a) (w 0xddc3038b4712ca 0x144468ee314be 0x1c343b9877f1116 0x224c00483cd0f22)) (q (w 0x2104001889105fe 0x11c4908c4e8023 0x1d8c060811307be 0x7a00acf49128a) (w 0x54431802308c2 0x7e410087d70022 0x4946d481f703fe 0x222c26e800705fe))) (q (q (w 0x22445eb81871232 0x1f344a381050006 0x2104004879d0d42 0x3662003c00d0542) (w 0x4c22683d5191a 0x97c11e85df0b26 0x1c341bb82b9021a 0x3a009c3cd0f22)) (q (w 0x29c6d881f51bfe 0x1f5c009888d01ce 0xbfc0928da903f2 0x2464445865b011e) (w 0x22440028bd7030e 0x251c3b9877f0006 0xa8442080090f9a 0x92007c007001a)))) (q (q (q (w 0x3d44627815919fa 0x366440688a71266 0xa8400288631b7e 0x1dcc3bf898f1116) (w 0x3d244a287cd0e92 0x21f4004879d0d42 0x40054005801a 0xe40418c851902)) (q (w 0x41a183768003 0x1401784610236 0x7e410087d70022 0x4946d4828d03fe) (w 0x1c007889305fe 0xf343e6870d128e 0x2448c8bd70392 0xc44882a11082))) (w 0x27c04e882b001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h23 h24 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3936,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z935 23),(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z315,Z4128,Z315,Z315⟩,Z1224,Z2094,(R u63 Z3266 63)⟩,⟨Z529,Z1403,Z2337,Z3593⟩,⟨Z667,(R u34 Z1720 34),Z2693,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z995 u24 24),(R u98 Z1948 98),(R Z2989 u50 50)⟩,⟨⟨(R Z350 u87 87),Z4161,(R Z350 u87 87),(R Z350 u87 87)⟩,(R Z1260 u17 17),(R u34 Z2125 34),Z3337⟩,⟨Z557,(R Z1442 u96 96),(R u63 Z2394 63),Z3639⟩,⟨Z721,Z1777,(R (R Z2748 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4041 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1037 23),Z1997,Z3071⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R Z2191 u59 59),Z3488⟩,⟨(R Z614 u108 108),(R Z1498 u125 125),Z2598,Z3691⟩,⟨(R u95 Z762 95),(R u34 Z1810 34),Z2783,Z3874⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,(R u18 Z1095 18),Z2047,Z3196⟩,⟨Z489,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3540⟩,⟨Z643,Z1536,Z2654,Z3765⟩,⟨Z808,Z1872,(R (R Z2884 u24 24) u55 55),(R (R Z3909 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3940,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u34 Z1910 34),Z2958⟩,⟨⟨(R u23 Z319 23),(R (R Z4135 u48 48) u112 112),(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R Z1232 u87 87) u96 96),Z2102,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z534,(R u32 Z1411 32),Z2361,Z3602⟩,⟨Z695,(R u98 Z1739 98),Z2700,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z1959,Z2994⟩,⟨⟨Z391,Z4167,Z391,Z391⟩,Z1271,(R u98 Z2148 98),Z3424⟩,⟨Z562,Z1455,(R u63 Z2401 63),Z3649⟩,⟨Z725,Z1781,Z2753,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1048 u17 17),(R (R Z2009 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2211,Z3495⟩,⟨Z618,(R u32 Z1503 32),(R (R Z2619 u55 55) u59 59),Z3719⟩,⟨Z777,(R u98 Z1828 98),Z2793,Z3881⟩⟩,⟨⟨⟨Z282,Z4110,Z282,Z282⟩,(R u82 Z1113 82),(R Z2059 u112 112),(R Z3201 u61 61)⟩,⟨(R Z509 u66 66),(R u95 Z1372 95),Z2307,Z3559⟩,⟨Z650,(R Z1548 u96 96),Z2665,Z3784⟩,⟨(R (R Z829 u96 96) u112 112),Z1880,(R (R Z2906 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3950,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z964 u81 81) u87 87),(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z330,(R (R Z4139 u48 48) u112 112),Z330,Z330⟩,Z1239,(R Z2111 u97 97),Z3321⟩,⟨Z543,Z1423,Z2365,Z3616⟩,⟨Z705,Z1752,(R (R Z2722 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨Z176,Z3977,Z176,Z176⟩,(R u82 Z1010 82),Z1971,Z3003⟩,⟨Z402,(R Z1285 u81 81),(R u98 Z2161 98),Z3460⟩,⟨Z584,(R (R Z1471 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3668⟩,⟨(R Z747 u31 31),Z1791,Z2762,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z2017,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨Z628,(R u32 Z1513 32),Z2636,Z3735⟩,⟨(R u32 Z783 32),(R u98 Z1841 98),(R Z2802 u114 114),Z3885⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4115 u48 48) u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨Z515,(R u95 Z1384 95),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨Z654,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2678,Z3791⟩,⟨(R u82 Z907 82),Z1887,(R (R Z2910 u119 119) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u98 Z1938 98),Z2969⟩,⟨⟨Z341,Z4156,Z341,Z341⟩,Z1251,(R Z2116 u97 97),Z3327⟩,⟨Z548,Z1430,(R Z2377 u112 112),Z3620⟩,⟨Z716,Z1765,Z2733,Z3832⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R Z1984 u55 55),(R Z3013 u114 114)⟩,⟨Z406,(R u18 Z1293 18),Z2172,Z3465⟩,⟨Z597,(R u95 Z1476 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3684⟩,⟨(R u95 Z753 95),(R Z1796 u97 97),(R Z2778 u50 50),Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1076,Z2040,(R (R Z3123 u108 108) u128 128)⟩,⟨(R u65 Z452 65),Z1344,Z2233,Z3524⟩,⟨Z633,Z1532,(R (R Z2646 u119 119) u123 123),Z3745⟩,⟨(R u32 Z794 32),Z1860,(R Z2880 u55 55),Z3901⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4121,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R Z2086 u33 33),(R Z3229 u128 128)⟩,⟨Z522,Z1398,(R Z2327 u125 125),Z3582⟩,⟨Z663,(R u32 (R Z1629 u31 31) 32),Z2682,Z3799⟩,⟨(R u23 Z922 23),Z1894,Z2932,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3937,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u23 Z936 23),(R Z1903 u97 97),Z2946⟩,⟨⟨(R u23 Z316 23),Z4129,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1227,Z2096,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z530,Z1404,Z2339,Z3594⟩,⟨Z668,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2696 u114 114),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),(R Z2990 u50 50)⟩,⟨⟨Z353,Z4163,Z353,Z353⟩,Z1265,(R u34 Z2128 34),Z3339⟩,⟨Z558,Z1447,(R u63 Z2396 63),Z3641⟩,⟨Z722,Z1778,(R Z2749 u119 119),Z3840⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1038 23),(R (R Z2005 u111 111) u119 119),Z3091⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),(R Z2193 u59 59),Z3489⟩,⟨(R Z615 u108 108),Z1500,Z2604,Z3696⟩,⟨(R u95 Z764 95),(R u34 Z1811 34),Z2787,Z3875⟩⟩,⟨⟨⟨Z276,(R (R Z4105 u48 48) u112 112),Z276,Z276⟩,(R u82 Z1103 82),Z2053,(R Z3198 u61 61)⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3542⟩,⟨Z645,Z1545,Z2655,Z3771⟩,⟨Z814,(R Z1874 u33 33),Z2897,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3944,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z952,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u23 Z320 23),(R (R Z4136 u48 48) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1233 u87 87) u96 96),Z2103,Z3317⟩,⟨Z539,(R u32 Z1412 32),Z2362,Z3613⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3813⟩⟩,⟨⟨⟨Z139,(R (R Z3972 u48 48) u112 112),Z139,Z139⟩,(R u82 Z1007 82),Z1962,Z2995⟩,⟨Z398,Z1277,(R u98 Z2151 98),Z3427⟩,⟨Z564,Z1464,(R u63 Z2402 63),Z3651⟩,⟨Z726,Z1782,Z2755,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4049,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R (R Z2010 u111 111) u119 119),(R Z3096 u59 59)⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3496⟩,⟨Z619,(R u32 Z1504 32),(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨Z779,(R u98 Z1829 98),Z2794,Z3882⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,(R u82 Z1114 82),Z2064,Z3220⟩,⟨(R Z510 u66 66),(R u95 Z1373 95),Z2309,Z3560⟩,⟨Z651,(R u127 (R u95 Z1592 95) 127),(R Z2670 u50 50),Z3786⟩,⟨(R u18 Z890 18),Z1881,(R (R Z2907 u119 119) u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z965 u81 81) u87 87),(R u98 Z1932 98),Z2965⟩,⟨⟨Z331,(R (R Z4140 u48 48) u112 112),Z331,Z331⟩,Z1242,(R Z2112 u97 97),Z3323⟩,⟨Z545,Z1424,Z2374,Z3617⟩,⟨Z706,Z1754,(R (R Z2724 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R u82 Z1011 82),(R Z1979 u55 55),Z3004⟩,⟨Z403,(R Z1286 u81 81),(R u98 Z2163 98),Z3462⟩,⟨Z592,(R (R Z1473 u31 31) u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3670⟩,⟨(R Z748 u31 31),Z1792,Z2767,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4056 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1070 u81 81) u87 87),Z2021,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3512⟩,⟨Z630,(R u32 Z1515 32),(R (R Z2641 u119 119) u123 123),Z3737⟩,⟨(R u32 Z785 32),(R Z1850 u108 108),(R Z2804 u114 114),Z3886⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1121 82),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨Z518,(R Z1391 u123 123),(R Z2324 u111 111),Z3577⟩,⟨Z657,(R u32 Z1618 32),Z2679,Z3792⟩,⟨(R u82 Z910 82),Z1888,(R Z2911 u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u98 Z1942 98),Z2971⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,Z1254,Z2117,Z3328⟩,⟨Z551,Z1436,(R Z2378 u112 112),Z3632⟩,⟨Z718,Z1766,Z2736,Z3833⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1025 23),Z1985,(R Z3015 u114 114)⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2174,Z3467⟩,⟨Z599,Z1481,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3686⟩,⟨(R u95 Z756 95),Z1799,(R Z2779 u50 50),Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2041,Z3177⟩,⟨Z455,Z1349,(R Z2249 u48 48),Z3536⟩,⟨Z634,Z1533,Z2647,Z3747⟩,⟨(R Z799 u48 48),Z1866,(R (R Z2881 u24 24) u55 55),Z3902⟩⟩,⟨⟨⟨Z309,Z4123,Z309,Z309⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R Z2089 u33 33),(R u63 Z3235 63)⟩,⟨Z524,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3586⟩,⟨Z664,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2690,Z3800⟩,⟨(R u23 Z924 23),Z1898,(R (R Z2933 u59 59) u61 61),(R (R Z3931 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,Z1905,Z2947⟩,⟨⟨(R u23 Z317 23),Z4131,(R u23 Z317 23),(R u23 Z317 23)⟩,(R (R Z1229 u87 87) u96 96),Z2097,(R u63 Z3269 63)⟩,⟨Z531,(R u32 Z1406 32),(R Z2351 u48 48),Z3595⟩,⟨Z670,(R u98 Z1735 98),(R Z2697 u114 114),Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z1955,(R Z2991 u50 50)⟩,⟨⟨Z380,Z4164,Z380,Z380⟩,Z1267,(R u34 Z2131 34),Z3341⟩,⟨Z559,Z1452,(R u63 Z2398 63),Z3642⟩,⟨Z723,Z1779,(R (R Z2750 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1039 23),(R Z2006 u111 111),(R Z3092 u59 59)⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R Z2195 u59 59),Z3491⟩,⟨(R Z616 u108 108),(R u32 Z1501 32),(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨(R u95 Z767 95),(R u34 Z1813 34),Z2788,Z3879⟩⟩,⟨⟨⟨Z277,Z4108,Z277,Z277⟩,(R u82 Z1107 82),Z2056,(R Z3199 u61 61)⟩,⟨Z498,(R u95 Z1368 95),(R Z2300 u61 61),Z3543⟩,⟨Z646,Z1546,Z2656,Z3773⟩,⟨(R (R Z827 u96 96) u112 112),(R Z1875 u33 33),Z2898,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z953,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z322,(R (R Z4137 u48 48) u112 112),Z322,Z322⟩,Z1235,Z2106,Z3318⟩,⟨Z541,(R u32 Z1413 32),Z2363,Z3614⟩,⟨Z702,Z1746,Z2719,Z3816⟩⟩,⟨⟨⟨Z158,Z3975,Z158,Z158⟩,(R u82 Z1008 82),Z1965,Z2997⟩,⟨Z400,Z1280,(R u98 Z2152 98),Z3445⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),Z2488,Z3661⟩,⟨Z729,Z1789,Z2756,Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4053,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2011,Z3112⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R (R Z2218 u108 108) u111 111),Z3498⟩,⟨Z621,Z1509,Z2623,Z3725⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),Z2795,Z3883⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,(R u82 Z1115 82),Z2065,Z3222⟩,⟨Z512,(R u95 Z1379 95),Z2311,Z3572⟩,⟨Z652,(R u127 (R u95 Z1595 95) 127),(R Z2671 u50 50),Z3787⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1882,(R Z2908 u119 119),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3952 u48 48) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z966 u81 81) u87 87),(R u98 Z1936 98),Z2966⟩,⟨⟨Z333,Z4153,Z333,Z333⟩,Z1247,(R Z2114 u97 97),Z3324⟩,⟨Z546,Z1428,Z2375,Z3618⟩,⟨Z710,Z1763,(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨Z185,Z3979,Z185,Z185⟩,(R u82 Z1012 82),(R Z1982 u55 55),Z3007⟩,⟨Z404,Z1288,(R Z2166 u108 108),Z3463⟩,⟨Z593,(R u95 Z1474 95),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3680⟩,⟨(R Z749 u31 31),(R Z1794 u97 97),Z2768,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4059,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1071 u81 81) u87 87),(R Z2033 u48 48),(R (R Z3121 u108 108) u123 123)⟩,⟨(R u65 Z449 65),Z1341,Z2226,Z3517⟩,⟨Z631,(R u32 Z1516 32),(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨(R u32 Z789 32),Z1852,(R Z2805 u114 114),Z3896⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1126,Z2080,(R (R Z3226 u125 125) u128 128)⟩,⟨Z519,Z1394,(R (R Z2325 u111 111) u125 125),Z3578⟩,⟨Z659,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z2680,Z3793⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1892,Z2912,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z974 18),(R u98 Z1943 98),Z2977⟩,⟨⟨(R Z347 u87 87),Z4158,(R Z347 u87 87),(R Z347 u87 87)⟩,(R Z1256 u17 17),(R u34 Z2119 34),Z3333⟩,⟨Z554,Z1440,(R Z2379 u112 112),Z3633⟩,⟨Z719,(R Z1768 u33 33),Z2745,Z3835⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,(R u23 Z1027 23),Z1988,(R Z3016 u114 114)⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),Z2179,Z3469⟩,⟨Z612,(R u95 Z1485 95),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3688⟩,⟨(R u95 Z758 95),(R u34 Z1801 34),Z2781,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2043,Z3194⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),Z2276,Z3538⟩,⟨Z637,Z1534,Z2652,Z3756⟩,⟨Z804,Z1867,(R (R Z2882 u24 24) u55 55),Z3906⟩⟩,⟨⟨⟨(R u23 Z310 23),(R (R Z4124 u48 48) u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2091,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z525,(R u32 Z1400 32),Z2329,Z3589⟩,⟨Z665,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2691,Z3801⟩,⟨Z926,(R Z1899 u97 97),(R (R Z2934 u59 59) u61 61),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u17 17),(R u34 Z1906 34),Z2948⟩,⟨⟨Z318,Z4132,Z318,Z318⟩,(R (R Z1230 u87 87) u96 96),Z2100,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z532,(R u32 Z1407 32),(R Z2355 u48 48),Z3596⟩,⟨Z671,(R u98 Z1736 98),(R Z2699 u114 114),Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z1958,Z2992⟩,⟨⟨Z382,Z4166,Z382,Z382⟩,Z1268,(R u34 Z2134 34),Z3384⟩,⟨Z560,Z1453,(R u63 Z2399 63),Z3644⟩,⟨Z724,Z1780,(R (R Z2752 u119 119) u125 125),Z3845⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,(R (R Z2008 u111 111) u119 119),(R Z3093 u59 59)⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R Z2196 u59 59),Z3493⟩,⟨(R Z617 u108 108),(R u32 Z1502 32),(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),Z2789,Z3880⟩⟩,⟨⟨⟨Z281,Z4109,Z281,Z281⟩,(R u82 Z1109 82),(R Z2058 u112 112),(R Z3200 u61 61)⟩,⟨(R Z506 u66 66),Z1370,(R Z2302 u61 61),Z3553⟩,⟨Z648,(R Z1547 u96 96),Z2664,Z3774⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1877 u33 33),Z2904,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3949,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z328,(R (R Z4138 u48 48) u112 112),Z328,Z328⟩,Z1236,Z2109,Z3319⟩,⟨Z542,Z1418,Z2364,Z3615⟩,⟨Z703,Z1751,(R (R Z2721 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,(R u82 Z1009 82),Z1967,Z2998⟩,⟨Z401,(R Z1282 u81 81),(R u98 Z2160 98),Z3452⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2499,Z3665⟩,⟨Z735,Z1790,Z2757,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2014,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3500⟩,⟨Z622,Z1510,Z2630,Z3733⟩,⟨Z782,(R u98 Z1838 98),(R Z2801 u114 114),Z3884⟩⟩,⟨⟨⟨Z293,Z4114,Z293,Z293⟩,(R u82 Z1119 82),Z2067,Z3223⟩,⟨Z513,Z1381,Z2320,Z3574⟩,⟨Z653,(R u127 (R u95 Z1598 95) 127),(R Z2673 u50 50),Z3789⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2909 u119 119) u128 128),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z969 u81 81) u87 87),(R u98 Z1937 98),Z2968⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,Z1248,(R Z2115 u97 97),Z3325⟩,⟨Z547,Z1429,(R Z2376 u112 112),Z3619⟩,⟨Z715,Z1764,Z2732,Z3830⟩⟩,⟨⟨⟨Z186,Z3980,Z186,Z186⟩,Z1021,(R Z1983 u55 55),Z3010⟩,⟨Z405,(R u18 Z1290 18),Z2170,Z3464⟩,⟨Z594,(R u95 Z1475 95),Z2525,Z3683⟩,⟨(R Z750 u31 31),(R Z1795 u97 97),(R Z2776 u50 50),Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1072 u81 81) u87 87),(R Z2037 u48 48),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1343,Z2231,Z3521⟩,⟨Z632,Z1525,(R (R Z2645 u119 119) u123 123),Z3742⟩,⟨(R u32 Z791 32),Z1854,Z2859,Z3897⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4120,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u23 Z1141 23),Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨Z520,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3579⟩,⟨Z660,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2681,Z3794⟩,⟨Z917,Z1893,Z2922,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3960,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z2978⟩,⟨⟨(R Z349 u87 87),Z4160,(R Z349 u87 87),(R Z349 u87 87)⟩,(R Z1259 u17 17),(R u34 Z2122 34),Z3335⟩,⟨Z556,(R Z1441 u96 96),(R Z2381 u112 112),Z3635⟩,⟨Z720,(R Z1769 u33 33),(R (R Z2747 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1032,Z1991,(R Z3017 u114 114)⟩,⟨(R u1 Z421 1),(R u18 Z1303 18),Z2185,Z3471⟩,⟨(R Z613 u108 108),(R u95 Z1487 95),Z2594,Z3690⟩,⟨Z761,(R u34 Z1802 34),Z2782,Z3873⟩⟩,⟨⟨⟨Z244,Z4103,Z244,Z244⟩,(R u18 Z1094 18),Z2044,Z3195⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),Z2281,Z3539⟩,⟨Z638,Z1535,Z2653,Z3763⟩,⟨Z805,Z1868,(R (R Z2883 u24 24) u55 55),Z3908⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4127,(R u23 Z314 23),(R u23 Z314 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2093,(R u63 Z3265 63)⟩,⟨Z528,(R u32 Z1401 32),Z2335,Z3591⟩,⟨Z666,(R u34 Z1719 34),Z2692,Z3803⟩,⟨(R u23 Z934 23),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
