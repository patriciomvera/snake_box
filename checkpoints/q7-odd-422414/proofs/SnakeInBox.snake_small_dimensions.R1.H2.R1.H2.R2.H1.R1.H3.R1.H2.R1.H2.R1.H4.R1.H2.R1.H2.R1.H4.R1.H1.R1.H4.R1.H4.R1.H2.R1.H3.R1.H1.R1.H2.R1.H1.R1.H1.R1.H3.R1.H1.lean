import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577927 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (lf 3288702989) (lf 15906611405) (lf 62129722712109)) (node (node (lf 3422773267) (lf 102265050841116) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 1744981) (lf 1693419988130267192)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399583387) (lf 120960977617098) (lf 3490079)) (node (node (lf 1482921) (lf 136354475212896) (lf 1482921) (lf 1482921)) (lf 1876173) (lf 63229100089443) (lf 3408207))) (node (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (lf 11142112670088899674150) (lf 113813078204559) (lf 62129722695761)) (node (node (lf 30238247673863) (lf 100066161770526) (lf 30238247673863) (lf 30238247673863)) (lf 12685058197) (lf 16443482325) (lf 16980549853)) (node (node (lf 720663361889681550) (lf 12483076154) (lf 720663361889681550) (lf 720663361889681550)) (lf 8389107765) (lf 68725987057741) (lf 3408175)) (node (node (lf 88859811120682653817520134) (lf 136354877866086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973286983) (lf 2007269) (lf 3490139))) (node (node (node (lf 25840603750411) (lf 113259361976336) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 62127843418129) (lf 1666395641519685682)) (node (node (lf 7969714099905612644488) (lf 12482723875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 66526426865689) (lf 3219847)) (node (node (lf 6509830173) (lf 15705071722) (lf 6509830173) (lf 6509830173)) (lf 4228341807) (lf 139103322218701) (lf 3522871)) (node (lf 11879653543) (lf 50033081294923) (lf 66528037642343) (lf 3408231))) (node (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 123709085556881) (lf 66528305913909)) (node (node (lf 85232590957988797898440714) (lf 15704809578) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614297257) (lf 136903762026649) (lf 3457297)) (node (node (lf 319523) (lf 136353267253326) (lf 319523) (lf 319523)) (lf 614467) (lf 6375989279) (lf 3547567)) (node (lf 90067113590792198824411146) (lf 1053962173263995074) (lf 1925227) (lf 3342701)))) (node (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (lf 12684992683) (lf 52232238784587) (lf 68727060930605)) (node (node (lf 29138736029715) (lf 119857237147676) (lf 29138736029715) (lf 29138736029715)) (lf 3825639445) (lf 6241853525) (lf 16712114361)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 990912328639266970) (lf 3227941)) (node (node (lf 1876149) (lf 15704342629) (lf 1876149) (lf 1876149)) (lf 56630151028807) (lf 133606435250403) (lf 3244369))) (node (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 114363102445710) (lf 1657386792527921232)) (node (node (lf 100615985504407) (lf 119857371365406) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 14564352151) (lf 778303)) (node (node (lf 87421510402190) (lf 131953878499386) (lf 87421510402190) (lf 87421510402190)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3522863)) (node (node (lf 127005875364007) (lf 136355146301546) (lf 127005875364007) (lf 127005875364007)) (lf 5436416009) (lf 1612345848116297798) (lf 3318163))) (node (node (node (lf 43432789794823) (lf 15369109520) (lf 43432789794823) (lf 43432789794823)) (lf 7583703081) (lf 62128917192721) (lf 134156727894194)) (node (node (lf 1269787) (lf 1597603) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 66526426767385) (lf 3293443)) (node (node (lf 6509830161) (lf 16643981379) (lf 6509830161) (lf 6509830161)) (lf 4228243487) (lf 139103053652125) (lf 3473723)) (node (lf 11879653513) (lf 50033081278475) (lf 66527500754985) (lf 3178857))) (node (node (node (lf 6493974569610265067656) (lf 123155503644696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610002451) (lf 8855378520966094717072) (lf 139104933028083)) (node (node (lf 120409073901723) (lf 16643981347) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 52233044189267) (lf 3211543)) (node (node (lf 1368227) (lf 15369715802) (lf 1368227) (lf 1368227)) (lf 1663171) (lf 53332555800609) (lf 3260741)) (node (lf 129204361732267) (lf 6241755211) (lf 1630362445917470762) (lf 3441009)))) (node (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 12322848423588720623686) (lf 139104396091627)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593337364) (lf 6241820693) (lf 1121530463204868280)) (node (node (lf 86441664369572614550798358) (lf 128655075131446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 53332555817037) (lf 3162407)) (node (node (lf 56628003282983) (lf 16242221170) (lf 56628003282983) (lf 56628003282983)) (lf 12027736542807803314182) (lf 1876069) (lf 3195219))) (node (node (node (lf 94568470151309) (lf 86871082516496) (lf 94568470151309) (lf 94568470151309)) (lf 96768768688270) (lf 62127843434573) (lf 16175145137)) (node (node (lf 100066162573463) (lf 126454441230366) (lf 100066162573463) (lf 100066162573463)) (lf 11437260579666835947542) (lf 118761350283414) (lf 2072801)) (node (node (lf 2214846489) (lf 13826023502) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 123709890977949) (lf 3277107)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 14564270279) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 81605370723237347941498886) (lf 133050571571216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849709) (lf 132505178595533) (lf 2007157)) (node (node (lf 50031738724379) (lf 14631067738) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 14564368537) (lf 3482023)) (node (node (lf 88521357598865) (lf 119860592590926) (lf 88521357598865) (lf 88521357598865)) (lf 3825606689) (lf 9298167940976811278492) (lf 3326269)) (node (lf 1400875) (lf 99740291179273090748661770) (lf 108807751456828358694338600) (lf 3359083))) (node (node (node (lf 7674638256168252833928) (lf 128653061865496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031319405306755432466) (lf 63228026183699) (lf 139104664576181)) (node (node (lf 119859250970779) (lf 13087653934) (lf 119859250970779) (lf 119859250970779)) (lf 32439015923739) (lf 12765570287955625001034) (lf 3162395)) (node (node (lf 368675) (lf 133055537627226) (lf 368675) (lf 368675)) (lf 827477) (lf 12986944728738332016672) (lf 3211591)) (node (lf 1053937981860438178) (lf 5436448781) (lf 129758144512202) (lf 3539313)))) (node (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 12322848423038629232654) (lf 9298240007368016167084)) (node (node (lf 17044108140563) (lf 136349911810076) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 88521357615255) (lf 13087752250) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860085) (lf 68725718605901) (lf 3244331)) (node (node (lf 56628003266567) (lf 16913309820) (lf 56628003266567) (lf 56628003266567)) (lf 15503843527) (lf 958565) (lf 3211609))) (node (node (node (lf 43431850270727) (lf 100065222246416) (lf 43431850270727) (lf 43431850270727)) (lf 3288719405) (lf 53331750412305) (lf 64329148424243)) (node (node (lf 84628054252200188107210772) (lf 138549069316126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 100617327796375) (lf 14094483606) (lf 138555110064352)) (node (node (lf 6509830175) (lf 1597541) (lf 6509830175) (lf 6509830175)) (lf 516151) (lf 121510733389981) (lf 3359031)) (node (lf 3825606697) (lf 15638077641) (lf 1044962122311188646) (lf 3162467))) (node (node (node (lf 113811198828687) (lf 86871619387416) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 114912858284177) (lf 68727329415253)) (node (node (lf 50029859659787) (lf 1876131) (lf 50029859659787) (lf 50029859659787)) (lf 8120639529) (lf 16711885001) (lf 3178765)) (node (node (lf 123705863938201) (lf 126457662455886) (lf 123705863938201) (lf 123705863938201)) (lf 1441185969377509408) (lf 6510338127) (lf 3440961)) (node (lf 32438747488267) (lf 129207314784459) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (lf 837769598330101922) (lf 16309199059) (lf 66528306077785)) (node (node (lf 121506572230805) (lf 131953073193006) (lf 121506572230805) (lf 121506572230805)) (lf 11584834534455803985946) (lf 121510733439179) (lf 3359007)) (node (node (lf 1384611) (lf 15369764960) (lf 1384611) (lf 1384611)) (lf 1745091) (lf 15101304993) (lf 3244363)) (node (lf 4094009387) (lf 15906480331) (lf 129207784521898) (lf 3277173))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (lf 7315267629) (lf 8707854109071898132620) (lf 68726792478797)) (node (node (lf 5570256915) (lf 10469531676) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 5973385299) (lf 1693419988130136120)) (node (node (lf 8117414157133615939732) (lf 13087719478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 990912328639266970) (lf 3522847)) (node (node (lf 1876137) (lf 138553498501216) (lf 1876137) (lf 1876137)) (lf 1876181) (lf 106993846205060452603936802) (lf 3457359))) (node (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (lf 11142112670088899674126) (lf 114363102478534) (lf 62129722695729)) (node (node (lf 30238650327059) (lf 102265185058846) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 14832803989) (lf 16980549821)) (node (node (lf 87971601793174) (lf 15369453626) (lf 87971601793174) (lf 87971601793174)) (lf 8389107757) (lf 53332555702301) (lf 3440943)) (node (node (lf 100617059377319) (lf 138553901154406) (lf 100617059377319) (lf 100617059377319)) (lf 7047028807) (lf 1892455) (lf 3244381))) (node (node (node (lf 43432789794827) (lf 119856431841296) (lf 43432789794827) (lf 43432789794827)) (lf 3288702993) (lf 62128917192777) (lf 1666395090623021106)) (node (node (lf 7969822190145161576596) (lf 12483584058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617260679318) (lf 66526963769417) (lf 3227907)) (node (node (lf 2214797329) (lf 16107044931) (lf 2214797329) (lf 2214797329)) (lf 4228341791) (lf 123709890863261) (lf 3211577)) (node (lf 11342766217) (lf 58829174317131) (lf 62129454243913) (lf 3424615))) (node (node (node (lf 82209907429036952849072140) (lf 13087473688) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225475784723) (lf 123709085524113) (lf 112434528969722038816768052)) (node (node (lf 102815008792731) (lf 16107044899) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 123709622395033) (lf 3424531)) (node (node (lf 352291) (lf 138552290541646) (lf 352291) (lf 352291)) (lf 680003) (lf 12913153249393756454942) (lf 3178821)) (node (lf 90068884478223274941366282) (lf 1053962173398212802) (lf 59930564976683) (lf 3285391)))) (node (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (lf 11611234445) (lf 44535523139599) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 7852204085) (lf 7852466261) (lf 16712016089)) (node (node (lf 18144022454295) (lf 12214640694) (lf 18144022454295) (lf 18144022454295)) (lf 846779546229620890) (lf 120410617757850) (lf 3260709)) (node (node (lf 1026919682631073954) (lf 15705350250) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 56629748359175) (lf 8634112179769926238370) (lf 3260753))) (node (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 113813011087502) (lf 1657386792527921200)) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (lf 31339772698647) (lf 14564253847) (lf 25636356158)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 123709890978005) (lf 3178801)) (node (node (lf 819750800968704162) (lf 138554169589866) (lf 819750800968704162) (lf 819750800968704162)) (lf 7047159881) (lf 1612345848116297766) (lf 3375457))) (node (node (node (lf 43433863536647) (lf 126453501706256) (lf 43433863536647) (lf 43433863536647)) (lf 7583703057) (lf 101553310987325458780586000) (lf 134156727763122)) (node (node (lf 32437673631771) (lf 13825064995) (lf 32437673631771) (lf 32437673631771)) (lf 3825655833) (lf 12691900403601361141784) (lf 3326211)) (node (node (lf 88521357631641) (lf 16644595832) (lf 88521357631641) (lf 88521357631641)) (lf 4228358193) (lf 9298167940976811344076) (lf 3506491)) (node (lf 15637815465) (lf 58829174300683) (lf 66528037642313) (lf 3211625))) (node (node (node (lf 7674566190327676371080) (lf 10201374744) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878437907) (lf 1728595) (lf 136905641320661)) (node (node (lf 102265185861787) (lf 16644333688) (lf 102265185861787) (lf 102265185861787)) (lf 33539064487979) (lf 52233044189259) (lf 3375385)) (node (node (lf 1400995) (lf 126458467762266) (lf 1400995) (lf 1400995)) (lf 1728707) (lf 12986944728738600517712) (lf 3293509)) (node (lf 129205167038635) (lf 7315497035) (lf 1630362445917274154) (lf 3457393)))) (node (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 100948774286038799349235726) (lf 132507057873101)) (node (node (lf 116560313385109) (lf 128653330300956) (lf 116560313385109) (lf 116560313385109)) (lf 12416622771) (lf 7852433429) (lf 2072701)) (node (node (lf 86441664369572614550798350) (lf 131953610063926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4094124077) (lf 68725987057755) (lf 3211559)) (node (node (lf 56628540153895) (lf 16643981413) (lf 56628540153895) (lf 56628540153895)) (lf 13893181639) (lf 827491) (lf 3277139))) (node (node (node (lf 1171471) (lf 9663963152) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 53331750412361) (lf 1085497268139327664)) (node (node (lf 1253401) (lf 128653464518686) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 14497235094) (lf 2040049)) (node (node (lf 53328528793625) (lf 14630469699) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022429913260) (lf 139103053766869) (lf 3309875)) (node (node (lf 3288670247) (lf 136355683172466) (lf 3288670247) (lf 3288670247)) (lf 15638012103) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 96217938927759) (lf 136349106503696) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 114912858316945) (lf 68727597867123)) (node (node (lf 32437673615379) (lf 15033172003) (lf 32437673615379) (lf 32437673615379)) (lf 3825639449) (lf 15101272265) (lf 3514795)) (node (node (lf 123705863954585) (lf 123159127523406) (lf 123705863954585) (lf 123705863954585)) (lf 1441185969646010416) (lf 9298154428528259072156) (lf 3350935)) (node (lf 32438747504683) (lf 99740291233316286277107722) (lf 108807751488355205353373736) (lf 3391851))) (node (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 12470404363979179180050) (lf 9298262528114529304756)) (node (node (lf 1286173) (lf 113261375242286) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 12765570287955625000986) (lf 3244315)) (node (node (lf 434211) (lf 136354072559706) (lf 434211) (lf 434211)) (lf 11953940565911115726914) (lf 123709890961617) (lf 3342663)) (node (lf 1053944578930204834) (lf 7315628109) (lf 129758144512170) (lf 3359091)))) (node (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 114912858300615) (lf 9298226494919463764140)) (node (node (lf 30238247673875) (lf 138548935098396) (lf 30238247673875) (lf 30238247673875)) (lf 12685090997) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 88521357615247) (lf 113262180548666) (lf 88521357615247) (lf 88521357615247)) (lf 68723570860077) (lf 68725718605853) (lf 3309867)) (node (node (lf 56628540137479) (lf 128658296356966) (lf 56628540137479) (lf 56628540137479)) (lf 1035941177416278210) (lf 1876195) (lf 3359067))) (node (node (node (lf 25840603766799) (lf 102264245534736) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 62127843434513) (lf 63228563054643)) (node (node (lf 84628054252200188107210760) (lf 11678277678) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 1777753) (lf 3162371)) (node (node (lf 2214830105) (lf 1876163) (lf 2214830105) (lf 2214830105)) (lf 516143) (lf 139103053766813) (lf 3408183)) (node (lf 3288670217) (lf 14027399305) (lf 127558852591782) (lf 3309923))) (node (node (node (lf 95668115996815) (lf 10200834072) (lf 95668115996815) (lf 95668115996815)) (lf 32439284441139) (lf 132506252353743) (lf 68727329415221)) (node (node (lf 50031738740763) (lf 15435874339) (lf 50031738740763) (lf 50031738740763)) (lf 8120639513) (lf 14564270233) (lf 3162383)) (node (node (lf 123705863938193) (lf 128656685744206) (lf 123705863938193) (lf 123705863938193)) (lf 1441184869865881632) (lf 6510338079) (lf 3473729)) (node (lf 58827831894059) (lf 129207314800843) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 1812127763) (lf 86871887822876) (lf 1812127763) (lf 1812127763)) (lf 1089971177462849698) (lf 133605361361107) (lf 66528305946681)) (node (node (lf 103914386186381) (lf 136351119769646) (lf 103914386186381) (lf 103914386186381)) (lf 11584834533905444192282) (lf 121510733439131) (lf 3408159)) (node (node (lf 1417379) (lf 126458870415456) (lf 1417379) (lf 1417379)) (lf 1679561) (lf 15101272273) (lf 3293515)) (node (lf 3020251149) (lf 13758980237) (lf 1941613) (lf 3309941))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3424633) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 1695823) (lf 68726792478765)) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 6241820755) (lf 1693419987324829752)) (node (node (lf 8117414157133615939724) (lf 113261912113206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643826858) (lf 120960977617050) (lf 3178789)) (node (node (lf 1482925) (lf 15435874405) (lf 1482925) (lf 1482925)) (lf 1026937276964864194) (lf 106994141352965631956762658) (lf 3490127))) (node (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (lf 11142112670088899641358) (lf 936862535504150670) (lf 62129722499121)) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 9003002018649834406036) (lf 16980484317)) (node (node (lf 87971601793166) (lf 126456320278586) (lf 87971601793166) (lf 87971601793166)) (lf 8389107741) (lf 68725987057693) (lf 3457327)) (node (node (lf 127005338443943) (lf 131957099724906) (lf 127005338443943) (lf 127005338443943)) (lf 5973352521) (lf 57731273482279) (lf 3342685))) (node (node (node (lf 43433863536651) (lf 123154966773776) (lf 43433863536651) (lf 43433863536651)) (lf 7583703085) (lf 53331750363153) (lf 133605898215603)) (node (node (lf 7969822190145161576584) (lf 1597475) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 53332287234073) (lf 3260675)) (node (node (lf 53328528744465) (lf 16107724912) (lf 53328528744465) (lf 53328528744465)) (lf 4228309039) (lf 139103322218653) (lf 3359035)) (node (lf 15637749927) (lf 58829979623499) (lf 62129454243881) (lf 3457383))) (node (node (node (lf 114908697059465) (lf 113259898847256) (lf 114908697059465) (lf 114908697059465)) (lf 32439284424723) (lf 132506252353681) (lf 112434676543674628493180980)) (node (node (lf 120407194837147) (lf 16107462768) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3178773)) (node (node (lf 417827) (lf 123159932829786) (lf 417827) (lf 417827)) (lf 811075) (lf 1843297) (lf 3195205)) (node (lf 90068884532266470469812234) (lf 1679437) (lf 58830516477995) (lf 3375473)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 44535523106831) (lf 110016824868412175078228012)) (node (node (lf 10182981059645553156114) (lf 10469810204) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074901) (lf 5973385237) (lf 16712016057)) (node (node (lf 18144022454287) (lf 15369420854) (lf 18144022454287) (lf 18144022454287)) (lf 102816283967642) (lf 1810525) (lf 3309861)) (node (node (lf 1368103) (lf 16107044965) (lf 1368103) (lf 1368103)) (lf 56630151012359) (lf 8929260084949279064226) (lf 3342673))) (node (node (node (lf 9887797121271134789642) (lf 83572547584016) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768688294) (lf 1712209) (lf 1657386792527724592)) (node (node (lf 12282175639) (lf 10604027934) (lf 12282175639) (lf 12282175639)) (lf 30239992635415) (lf 14161600663) (lf 2072825)) (node (node (lf 2214846493) (lf 138550948364346) (lf 2214846493) (lf 2214846493)) (lf 103916399599773) (lf 123709890977997) (lf 3211569)) (node (node (lf 1035923583082487970) (lf 133057014022256) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7047028745) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 43433863667727) (lf 128652524994576) (lf 43433863667727) (lf 43433863667727)) (lf 91882494582086001678942224) (lf 101553901283135817486237712) (lf 1099011914909499570)) (node (node (lf 50029859676187) (lf 13825761358) (lf 50029859676187) (lf 50029859676187)) (lf 8120639543) (lf 15101272277) (lf 3350935)) (node (node (lf 88521357631633) (lf 16912449603) (lf 88521357631633) (lf 88521357631633)) (lf 4094107697) (lf 8265136760400524181660) (lf 3522875)) (node (lf 12416524425) (lf 58829979607051) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 7674638256168252850316) (lf 15369175064) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92484965266054652776169490) (lf 63228026200147) (lf 136905641320629)) (node (node (lf 119857371906203) (lf 16912449571) (lf 119857371906203) (lf 119857371906203)) (lf 33539064487963) (lf 51133398278219) (lf 3490073)) (node (node (lf 1466531) (lf 128657491050586) (lf 1466531) (lf 1466531)) (lf 1859779) (lf 12986944728738600517664) (lf 3342661)) (node (lf 129205167055019) (lf 6241787981) (lf 1630361895557480490) (lf 3482023)))) (node (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 12322848423588720623630) (lf 139104127639757)) (node (node (lf 116560313417877) (lf 131951865233436) (lf 116560313417877) (lf 116560313417877)) (lf 12685058227) (lf 14564368595) (lf 68727329366077)) (node (node (lf 86441664369572614550765582) (lf 136351656640566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4094124061) (lf 53332555816989) (lf 3309863)) (node (node (lf 30239724199943) (lf 16644874360) (lf 30239724199943) (lf 30239724199943)) (lf 127007486189767) (lf 860261) (lf 3293523))) (node (node (node (lf 17043571204107) (lf 10939924496) (lf 17043571204107) (lf 17043571204107)) (lf 96218677297294) (lf 62127843434569) (lf 1990771)) (node (node (lf 48932092846103) (lf 131951999451166) (lf 48932092846103) (lf 48932092846103)) (lf 11437260579116744491030) (lf 118761350283414) (lf 2040033)) (node (node (lf 2214846481) (lf 14631329882) (lf 2214846481) (lf 2214846481)) (lf 1135011022027194524) (lf 121510733455517) (lf 3326259)) (node (node (lf 3825541159) (lf 138554706460786) (lf 3825541159) (lf 3825541159)) (lf 13490512009) (lf 127558852821190) (lf 3514795))) (node (node (node (lf 113810124972175) (lf 138548129792016) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 123709085573321) (lf 66528306159701)) (node (node (lf 50029859659795) (lf 15033720928) (lf 50029859659795) (lf 50029859659795)) (lf 8120639541) (lf 16711950553) (lf 3547567)) (node (node (lf 123705863954577) (lf 13825253454) (lf 123705863954577) (lf 123705863954577)) (lf 1441185969646010400) (lf 9298167940976408625308) (lf 3375425)) (node (lf 58827026571307) (lf 120410416455883) (lf 136905372803303) (lf 3441003))) (node (node (node (lf 1812111379) (lf 133051108442136) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 12470512450370236071954) (lf 9298276040562678857908)) (node (node (lf 85837127663781805736280084) (lf 119858445107246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051498) (lf 12765570287955624935450) (lf 3391773)) (node (node (lf 368681) (lf 138553095848026) (lf 368681) (lf 368681)) (lf 1646787) (lf 15101305049) (lf 3162443)) (node (lf 1053944579064422562) (lf 14027432139) (lf 1062978719843958954) (lf 3391859)))) (node (node (node (node (lf 109962438246537) (lf 3539325) (lf 109962438246537) (lf 109962438246537)) (lf 26941189316623) (lf 114912858300559) (lf 9298240007367613317292)) (node (node (lf 17044108140551) (lf 10603487262) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 88521357582479) (lf 119859250413626) (lf 88521357582479) (lf 88521357582479)) (lf 68723570860061) (lf 68725987057749) (lf 3326251)) (node (node (lf 88858040197222780681601030) (lf 131956831289446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1646665) (lf 1908965) (lf 3391835))) (node (node (node (lf 43432789811215) (lf 9664225296) (lf 43432789811215) (lf 43432789811215)) (lf 3288719377) (lf 62128917192781) (lf 1666395641519816786)) (node (node (lf 119307280507029) (lf 12214255651) (lf 119307280507029) (lf 119307280507029)) (lf 101167352135846) (lf 66526963769429) (lf 3187075)) (node (node (lf 53328528777241) (lf 15436636262) (lf 53328528777241) (lf 53328528777241)) (lf 516127) (lf 139103322218709) (lf 3424567)) (node (lf 7046832169) (lf 15638143177) (lf 127008761233574) (lf 3342691))) (node (node (node (lf 113260302041231) (lf 10939990040) (lf 113260302041231) (lf 113260302041231)) (lf 63225610018867) (lf 123709085573265) (lf 68727597867093)) (node (node (lf 50031738707987) (lf 15436374118) (lf 50031738707987) (lf 50031738707987)) (lf 94300641405253634983526424) (lf 16711884953) (lf 3211535)) (node (node (lf 123705863905425) (lf 131955220676686) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 6376087631) (lf 3506497)) (node (lf 58827026554891) (lf 981897982156300482) (lf 8855486620552901755048) (lf 3244397))) (node (node (node (lf 3422740499) (lf 10940022812) (lf 3422740499) (lf 3422740499)) (lf 1089973376486105250) (lf 16309248211) (lf 66527500640313)) (node (node (lf 121508719730843) (lf 138550143057966) (lf 121508719730843) (lf 121508719730843)) (lf 103916399648939) (lf 121510733373595) (lf 3440927)) (node (node (lf 1482915) (lf 128657893703776) (lf 1482915) (lf 1482915)) (lf 1745097) (lf 1013430876934635680) (lf 3342667)) (node (lf 7315234859) (lf 14832771277) (lf 68727060930667) (lf 3342709))))) (node (node (node (node (node (lf 1589410) (lf 3449251) (lf 1589410) (lf 1589410)) (lf 11879686315) (lf 44535523139655) (lf 68727060930637)) (node (node (lf 82814444134824463330082835) (lf 113260167282716) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094107701) (lf 7852433491) (lf 16712114393)) (node (node (lf 8117414157133615890572) (lf 119858981978166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643826842) (lf 120960977551514) (lf 3195173)) (node (node (lf 1876141) (lf 15436914790) (lf 1876141) (lf 1876141)) (lf 1630279) (lf 106994141370980030466244642) (lf 3539279))) (node (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (lf 11142112669538808283150) (lf 114363102478478) (lf 62129454063665)) (node (node (lf 10256632912558071889926) (lf 113260301500446) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772796967) (lf 14564352199) (lf 139104664395965)) (node (node (lf 87971601760398) (lf 128655343566906) (lf 87971601760398) (lf 87971601760398)) (lf 95509714816837451367415836) (lf 105180088500219139439820828) (lf 3506479)) (node (node (lf 127005875314855) (lf 133056611369066) (lf 127005875314855) (lf 127005875314855)) (lf 7047094345) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 25840603750407) (lf 9664503824) (lf 25840603750407) (lf 25840603750407)) (lf 3288670225) (lf 62127843385361) (lf 134156727894226)) (node (node (lf 7969822190145161560200) (lf 1335363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655861) (lf 66526963769369) (lf 3285391)) (node (node (lf 6509830169) (lf 16241942642) (lf 6509830169) (lf 6509830169)) (lf 4228309023) (lf 139103053717661) (lf 3391803)) (node (lf 12416589993) (lf 58829979639883) (lf 66527500755017) (lf 3539303))) (node (node (node (lf 114908697043081) (lf 119856968712216) (lf 114908697043081) (lf 114908697043081)) (lf 63225878470707) (lf 8855446076609906966728) (lf 112434676557187076642734132)) (node (node (lf 120409073885339) (lf 16241680498) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424494424216) (lf 1794139) (lf 3277077)) (node (node (lf 811043) (lf 14630559834) (lf 811043) (lf 811043)) (lf 1630403) (lf 53332555800657) (lf 3227973)) (node (lf 102816082665643) (lf 5436448843) (lf 1630362445917470794) (lf 3408241)))) (node (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 43435743043599) (lf 110016824881924623227781164)) (node (node (lf 99516339658901) (lf 15369207836) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 7852499029) (lf 16711884985)) (node (node (lf 17044242358287) (lf 126456051843126) (lf 17044242358287) (lf 17044242358287)) (lf 1548349) (lf 53332555817045) (lf 3326245)) (node (node (lf 30239724216359) (lf 16108003440) (lf 30239724216359) (lf 30239724216359)) (lf 12027628456416746422278) (lf 8929278099347788546210) (lf 3162451))) (node (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 53331750412365) (lf 1657386792259289136)) (node (node (lf 12282224791) (lf 15369224222) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835947558) (lf 14497235142) (lf 2072817)) (node (node (lf 53328528793629) (lf 13825065027) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021037) (lf 139103322218715) (lf 3162419)) (node (node (lf 1035927981128999074) (lf 136355548954736) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027399367) (lf 1612345298024710182) (lf 3440993))) (node (node (node (lf 81605370651179753903570950) (lf 131951059927056) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524526737) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 50029725442067) (lf 14630469667) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136297) (lf 16711885013) (lf 3449251)) (node (node (lf 123705863954589) (lf 16913031292) (lf 123705863954589) (lf 123705863954589)) (lf 4094042145) (lf 9298167940976811344028) (lf 3277117)) (node (lf 15637881001) (lf 99739700883462732043010058) (lf 108807456308923179341512744) (lf 3342697))) (node (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031301390908245950482) (lf 63227623530515) (lf 139104664576213)) (node (node (lf 119859250954395) (lf 16912769148) (lf 119859250954395) (lf 119859250954395)) (lf 33539064422427) (lf 51133398212635) (lf 3522841)) (node (node (lf 1859747) (lf 131956025983066) (lf 1859747) (lf 1859747)) (lf 630857) (lf 12986944728738600452128) (lf 3162439)) (node (lf 837765199746654370) (lf 7315529805) (lf 129207851638955) (lf 3506545)))) (node (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 12322848423588720590862) (lf 139104127639725)) (node (node (lf 1237015) (lf 133051376877596) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 14832804051) (lf 68726792364093)) (node (node (lf 86441664369572064459407374) (lf 138550679928886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8389107771) (lf 68725718605909) (lf 3162411)) (node (node (lf 56628540203047) (lf 16912449637) (lf 56628540203047) (lf 56628540203047)) (lf 15503794375) (lf 893029) (lf 3342675))) (node (node (node (lf 17043571204103) (lf 95667175669776) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 62128917192783) (lf 64329148555315)) (node (node (lf 48932092911641) (lf 136350046027806) (lf 48932092911641) (lf 48932092911641)) (lf 101717107957911) (lf 14497136790) (lf 1974497)) (node (node (lf 53328528793617) (lf 15033983072) (lf 53328528793617) (lf 53328528793617)) (lf 516155) (lf 139103053766861) (lf 3391797)) (node (node (lf 7046766631) (lf 138555109113976) (lf 7046766631) (lf 7046766631)) (lf 14564335817) (lf 127558852821158) (lf 3539297))) (node (node (node (lf 113811198713999) (lf 85772107743256) (lf 113811198713999) (lf 113811198713999)) (lf 1080961229026328744) (lf 132505178595529) (lf 66528306159669)) (node (node (lf 32437673615371) (lf 1335397) (lf 32437673615371) (lf 32437673615371)) (lf 3825541145) (lf 15101272217) (lf 3383707)) (node (node (lf 88521223381137) (lf 15369617486) (lf 88521223381137) (lf 88521223381137)) (lf 1441185969645944864) (lf 6510338139) (lf 3408193)) (node (lf 58827831877675) (lf 129206509478091) (lf 132506789404873) (lf 3457387))) (node (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (lf 133603213631667) (lf 14698586323) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 15369355310) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3490077)) (node (node (lf 10773348927599370633250) (lf 15033213024) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1679555) (lf 15101305041) (lf 3195211)) (node (lf 3288703019) (lf 14832738507) (lf 129758144315562) (lf 3424627)))) (node (node (node (node (lf 109962438312073) (lf 3359103) (lf 109962438312073) (lf 109962438312073)) (lf 25841409253391) (lf 114912858267791) (lf 1974385)) (node (node (lf 30238650343447) (lf 10940039198) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 87421577519247) (lf 123157785346106) (lf 87421577519247) (lf 87421577519247)) (lf 4094074909) (lf 53332555767837) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 133056342933606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436416071) (lf 1941733) (lf 3473755))) (node (node (node (lf 43433863553039) (lf 13087408144) (lf 43433863553039) (lf 43433863553039)) (lf 7583703087) (lf 53331750395921) (lf 1666395641519816754)) (node (node (lf 119307280490633) (lf 12215148598) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135830) (lf 53332287332377) (lf 3195139)) (node (node (lf 2214830097) (lf 15704342595) (lf 2214830097) (lf 2214830097)) (lf 4228341815) (lf 123709890928797) (lf 3506487)) (node (lf 7046897705) (lf 1663051) (lf 1908841) (lf 3359079))) (node (node (node (lf 113261375783055) (lf 100065759117336) (lf 113261375783055) (lf 113261375783055)) (lf 32439150206995) (lf 132505178595473) (lf 68727597867061)) (node (node (lf 85232590831888008332066826) (lf 15704342563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 136901614297269) (lf 123709622493337) (lf 3244303)) (node (node (lf 1335331) (lf 133054732320846) (lf 1335331) (lf 1335331)) (lf 581699) (lf 6376087583) (lf 3522881)) (node (lf 58827831861259) (lf 1053955576194228418) (lf 9150666052578913616040) (lf 3309933))) (node (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 1089990970819895490) (lf 1693419988130267224)) (node (node (lf 121506572181645) (lf 102266795671606) (lf 121506572181645) (lf 121506572181645)) (lf 103916399648923) (lf 120410684874907) (lf 3473695)) (node (node (lf 1417385) (lf 131956428636256) (lf 1417385) (lf 1417385)) (lf 1745101) (lf 1859683) (lf 3359055)) (node (lf 4094042157) (lf 15906513101) (lf 62129722712141) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18324dcc47d095d 0x8fc41b49bb8b2e 0x156420849bd8496 0xd942d449bf886e) (w 0x59c2d549c186be 0xedc1c249c382c2 0x271e01d8222938b 0x1be24e4c8210f7d)) (q (w 0x27363aa89cb9042 0x26024e7c8070e45 0x21ba4e8c97b0b82 0x27562e089d3898e) (w 0x21ca4ebc8210ea9 0x27664d7897f098e 0x276e19e80db0221 0x22dc49585570272))) (q (q (w 0x114c21349dd92e6 0x1d7e36a875e93bf 0x274c4bd49e186b2 0x1b4c3ae49d39342) (w 0xc1a4f1c70106b2 0x201c40249e58192 0x1fa24f4c75913cf 0xd623f4c805100e)) (q (w 0x36c48f49eb8496 0x27be2c485b493db 0x1c7a4f8c4db0709 0x201c3d7471f9042) (w 0x1a0c2b88805900a 0x4e42ad857093e7 0x27de2e0867e93eb 0x1aaa4fcc9cb0f55)))) (q (q (q (w 0x27ee36988299052 0x27fe08a89fd8e02 0x280636b881f0d55 0x20844004a039002) (w 0x281e41087aa940b 0x207a504c9f913e9 0x1aac505c7ab1042 0x2002507c571141b)) (q (w 0x17044fb85a91392 0x284e41087449423 0x285645a84491061 0x5dc3b587a90e19) (w 0x1a0a50cc373142f 0x1b443e24a1b9406 0x44250ec5af0f8b 0x281439c4a099412))) (q (q (w 0x287e1ed8500940b 0x28861b4836d0be1 0x23864a088e1000d 0x1402511c1c50bbd) (w 0xfd44e24a2588fa 0x1f92514c429144f 0x28b640f8a2b9042 0x28be2e086ab0c5e)) (q (w 0x116622984590709 0x1f72381c6d50e05 0x18343848a318ffe 0x183451887669467) (w 0x7b411a460d86e6 0x28d60cb82209463 0xc1251bc71f0fc9 0x8fc1ac4a3984ee))))) (q (q (q (q (w 0x1c943f686fe9477 0x28fe18a8894947b 0x29061aa83151111 0x23fa521c097057d) (w 0x44a522c3370672 0x292609c8a4781b6 0x88a514ca290855 0x4d44224a4b83b6)) (q (w 0x19f43174a4d8272 0x1f941ac8571149f 0x1a528c7550f56 0x11742144a5382da) (w 0x295e0aa812694ab 0x1c14397c80d0e5d 0x4a252cc17704de 0xb341574a5b815e))) (q (q (w 0x297e18b835294bb 0x12da530c29f0ce9 0x1efa531c3af076e 0x1fa431547bf9456) (w 0x29962fe85c10d0a 0x2792533c4510709 0x27c08a49e5861e 0x9e2534c3470266)) (q (w 0x284c3aa4a6b8526 0xc5c1aa82f514db 0x1c941124a6f8272 0x45437f8a718da2) (w 0x1e8c3ff876694e7 0x16da53ac52706e6 0x1abc4c14a778352 0x29ee30885f094f3)))) (q (q (q (w 0xcf41ab89cd0229 0x204c40a87ac94fb 0x1b043cc84ca94ff 0x2a0605581228d83) (w 0x1a541c0ab024d 0x1a45fc903117e 0x302477c8ef129e 0xd5a542c0ab09b6)) (q (w 0x1ed43d94a87866e 0x15bc545c75d1513 0x1e0e3f68782951b 0x1cf23c2c7b50f09) (w 0x27e42b746cf8d9e 0x204c40a8756951f 0x1e6a549c3571523 0x2a5e3d58a959042))) (q (q (w 0x1bec54cc8150e8d 0x246446180069537 0x24d44688006953b 0x2a7e54e80e711a3) (w 0x2042540c14b1501 0x24dc0034aa1952a 0x11541c24aa391aa 0x2a9e1cc8422954b)) (q (w 0x1aaa552c52d1549 0x14f41c24825904a 0xf54283453d8a82 0x13444f84aa98a6e) (w 0x2aae368872493e3 0x1a02538ca710eb5 0x113c1c24aad8b2a 0x236646c8006955f)))))) (q (q (q (q (q (w 0xdac2804ab1870a 0x208439c4ab386d2 0x2ad64f486828e73 0xacc55bc7390ea9) (w 0x2aee12c82f69573 0x1bf237cca2b0df1 0x1fb44134a2b8d9e 0x894392c6ab0e4a)) (q (w 0x1ca636a8728957b 0x6a41614abf844a 0x2b0e29b83849583 0x1c02562c8151025) (w 0x1d1417b46d38da6 0x2602380c7550dae 0x1c1a3a2c909059a 0x1d0e0bb8743101e))) (q (q (w 0x1cc2563c0590461 0x1b1e38582710d8e 0x1c3a564c76306e5 0x285a366c1770d9a) (w 0x2282387c3730512 0x28342b74a178672 0x2a8c2ab88d09597 0x2b3e5458356959b)) (q (w 0x2b460b4816d0585 0x12e2569c0e911a1 0x22fa56ac36706d6 0x7b42fb4ad78672) (w 0x28ce519817695b3 0xd5a334c6690c91 0x20843bf4adb94e2 0x1e7256ec7ab0eff)))) (q (q (q (w 0xe4c2144adf902a 0x2b8e31d85ae95c3 0x1cf237fc7830dfd 0x1b043b2473d939e) (w 0x6a411a46c186e6 0xc5c18a889a939f 0xd5c4eb881e95cb 0xdb42de49d78d56)) (q (w 0x17042d64ae786ce 0xcf44f1811495d3 0x1efe3df862e95d7 0xb764c9874305b9) (w 0x1d0e45d88f1000d 0x22ee56a8ad1000d 0x233649888cd000d 0x25f2478c5811165))) (q (q (w 0xa5c04a4ad18b02 0x23542ad889e852f 0x166c2d0864691ab 0x29ce1a48a7295db) (w 0x1faa0d6c1690359 0x146c4b24aef8da2 0x1872578c88b1306 0x1f421ffc59f07fe)) (q (w 0x2bce40087d19042 0x2bd631487e90d09 0x2bde18e81db05f1 0xd6257cc23d06b1) (w 0x29c6354823d14e2 0x2bee1df846b0a15 0x1fca3fbc8070fed 0x20863aa87f39042))))) (q (q (q (q (w 0xb9257ec14b0245 0x12c257fc17f030a 0xd52580c36706d6 0x2c1634e8b039522) (w 0x65c4b54b07864a 0x65c5384b09920e 0x2c2e3e8881094e3 0xe12586c7f30fc9)) (q (w 0x205439d4b0f88ee 0x20043424b118fea 0x2c5621684289627 0x2bd230dc59f0c35) (w 0x200a57ac5fd0b82 0x1a0434c8803958a 0x1c063808354962f 0x1aea39ec73d044d))) (q (q (w 0x143828b19901a 0x7540ee8b1b82ee 0x2c7e32a8682963b 0x22da590c4c70d05) (w 0x20543fa4b238ca6 0x2c9e0ed8226964b 0x1f063fa88150f81 0x22e23fac2cd1351)) (q (w 0x96415d4b239646 0x1aec00242bb831a 0x2b143f346bb8d7a 0x2ca632986408d7b) (w 0x21da595c20703e5 0x23ea596c2cb059a 0x12c2597c92b03b6 0x115c1c244b1870e)))) (q (q (q (w 0x2cce0cb82269663 0x2c8236ac6d50e99 0x25c094474d85a2 0x2cd60cb85ae9643) (w 0x16360b7859b0b19 0x10aa59bca131021 0xb341ac4b3987b6 0x2cf62e086849677)) (q (w 0x1d6a59fc6110be5 0xc5438046d18da2 0x1b443f54b418d52 0x1fae1338b408da3) (w 0x2b0a5a1c2cd1295 0x14dc5584ac38a66 0x1aa459945338a66 0x2a8c2ad88a49667))) (q (q (w 0xac246ac8d5000e 0x1f5a5a2c355156e 0x83c11847d78fda 0x7041184b478412) (w 0x2d2613382f68383 0x23323e9c8150fa5 0xbd25a5caa30ab2 0x28dc1114b4d8daa)) (q (w 0xda41b5850a946f 0x1e3e406878e969f 0x20343ba4b518ec6 0x2d4e32989628eeb) (w 0x2a925aac94b000d 0x1643a14aa58a56 0x5ac18688c296af 0x1aa44f548c3800e))))))) (q (q (q (q (q (q (w 0x23e411e884e93d7 0x2d6610b823f11f3 0xaca47cc9bd11f1 0x17f434f49bd831a) (w 0xe4c266838496b7 0x12da5aec4b90966 0x2d862698b5f8726 0x1f0a5b1c5fd0c59)) (q (w 0xe6421547c3900e 0x2d9e296850696cb 0x14025b4c52d0709 0x12741c24b6b8a5a) (w 0x2dbe1c9842296db 0x14125b8c3b10965 0x134c1c24b7387ee 0x14ac5b44b75899a))) (q (q (w 0x2afe55f880a96ef 0x12ba5bcc5790249 0x1f5c2f5441b8836 0x2abe22a8aae96f7) (w 0x2df622e80550849 0x108a5bfc0590855 0x2afc59e4b8188b6 0x6aa55fc6a9032e)) (q (w 0x24f457385b5038a 0x218c4a582d1157e 0x2ac25d84d51206 0x232456a84af015e) (w 0xcc3a1836d06ce 0x2e044a282410856 0x2df441f8b7f0e86 0x21740034abf86ce)))) (q (q (q (w 0xdac55f485d90c6 0x204434f4abf86d2 0x2c643b146d78dae 0x2c6a3b1c373000a) (w 0x16aa58cc25b04ca 0x1efe2e081970f7e 0x2df635382a30ce9 0x23320bcc179000d)) (q (w 0x19225c1c8d10aba 0x9dc1614b858afe 0x2e2613b830c970f 0x2e2e2fe851b0d3d) (w 0x15b22c5c59b0b15 0xdfc2a84acf959e 0x11242b8454f8a9e 0x2e363da87ee8aa3))) (q (q (w 0x141a5c7c47d0965 0x191a29bc53707b2 0xf6c2114b918942 0x2e5629885049727) (w 0x20e25b8cb710971 0x1b1c0bb4b978076 0x8dc11888f88d8f 0x2dce5b9850a9733)) (q (w 0x1bea5cdc2770c9d 0x2a6c0894b9d902a 0xd0c18b813505ee 0x2e863298a1a973f) (w 0x208a506ca0d0ad9 0x1aac2788ba395be 0x2e9e2ab8513174b 0xf261e083c90ec5))))) (q (q (q (q (w 0x4525d4c3df0a01 0xd525d5c2b11456 0x2ad41aa4bad864a 0x17b41788642956b) (w 0x13c436b879a975f 0x1e6e2fe85e68daf 0x1e725d8c3b5003d 0x137c1c2479d973a)) (q (w 0x33427a44df89c6 0x32c08844e3878e 0x11dc1ee4b9d8686 0x1c25d9c369070a) (w 0xe6425c4bb5803e 0x2ee628984f4976f 0xcd20e0c1c10469 0x2a5c2b64bbb8d62))) (q (q (w 0x725dfc4f3177b 0x1d4c3be41cd839a 0x2f0600283d10d96 0xf5c5e1c6150be1) (w 0x2f1e0a88126978b 0x2e343d94bc980aa 0x2e36124862a8f67 0x18a25e5c2770c91)) (q (w 0x2e325e6c5c30886 0x3940924b8d8b9a 0x2f460558bc8979f 0x2f4e32882590c95) (w 0x15c25eac4370c51 0x27f44ed4bd78866 0x2f6641186aa93fb 0x28325edc5251419)))) (q (q (q (w 0x20544114bdd8a26 0x208e35588139026 0x1db41b94bdf8d32 0x2f86408869a8edb) (w 0x1aaa4fdc9fb0f41 0x4ac0914827904e 0x207c503856a97c7 0x1aac409869e903f)) (q (w 0xbec36a882a9027 0x1fa43144a078d56 0x1d7c5d647e993ee 0x1d843a04be58f6e) (w 0x1aac158882b0e83 0x2fa60a38a0c97cf 0x12ba5f5c39b095d 0x10dc3164bed8976))) (q (q (w 0x280e50189f697df 0x1aaa0d6c1ad0579 0x17042d44a2d945a 0x2fce0d385b697e3) (w 0x16f23b3c76706e5 0x2f62511c5b51446 0xbe43a3c747102a 0x2fde06d82fa97eb)) (q (w 0x17725b5c3d916d5 0x15fc2d445dd838a 0x2fee06d84f497f3 0x12bc25c80ad09c9) (w 0x1dae3b5837297fb 0x191a5ffc55f0d55 0xa6433a4c018afe 0x1832601c6470c9e)))))) (q (q (q (q (q (w 0x201433f4c058406 0x16bc0db85d2980f 0x207c35541b78b52 0x2d465a88372903f) (w 0x12923d0c7b50f41 0x13345f544a58122 0x2f965f2856c9813 0xbda605c3dd0be1)) (q (w 0x27a41aa47478e8e 0x2ffc505856e981b 0x3242794a0b8a26 0x1aac5d184f297ff) (w 0x303e1cc84ae9747 0x44a59bcb370d39 0xb2c1ac4c11807a 0x16361b6858c9827))) (q (q (w 0x9f22c5c16f0b15 0x5a40d5427d82da 0x19ce2d086728357 0x9ea2c7c16f0b1d) (w 0xdac23f427b82da 0x7be0b581ee88ff 0x7c20f9c16b03e5 0xda41ee41f182d6)) (q (w 0x6be0b481ae87bb 0x9e21cdc3670735 0x1684530427982da 0x19d62d0867494c3) (w 0xf820fac16b03e9 0xda41ef43e186d2 0xf8e1b483e287bf 0x177a513c369144d)))) (q (q (q (w 0x167c30e45df8b3a 0x18662cf86188c3b 0x2caa0b6c16d14d5 0x12845be4a6b82d6) (w 0x78e0b181e29657 0x19922e7c5950b9d 0xd7c1c846658b32 0xf4e1b083d28723)) (q (w 0xf3a1e8c36107a1 0x58c0f243cf86c2 0x17462ca85d083cb 0x199a2e9c5950ba5) (w 0x166433146678b32 0x9c60b282708cc7 0x9b2137c16504dd 0x5840ce426d82ca))) (q (q (w 0x183e2cb860e833b 0x11ca305c5970c15 0xd8c23a447386c6 0x7860b181e088eb) (w 0x67a0d0c1610341 0xd7c1c7419f82c2 0x16160b38584871f 0x161a2c1c1670b05)) (q (w 0x156c534458782ce 0x276e2af89da94d3 0x297a5bec5571771 0xce452e4a5f866e) (w 0x23ae4758b5494bb 0x2962524c55b1491 0x23a416e4a5982ca 0x5ae0b5800685bb))))) (q (q (q (q (w 0x29ba5aac3611781 0x2b545ae4a6f867a 0x2c760b18b1c96bb 0xf225d5c3471755) (w 0x155c5ee43c986c2 0x28262ad8a089773 0x1a5dfc557177d 0x156c505417b82f6)) (q (w 0x1b2636480049417 0x12365c6cb0009 0x1b0c00246bf8d7e 0x1636280048d87) (w 0x5da043c6e3010d 0x1c1c0bb46c58e0a 0x1c1638481768dc7 0x5da383c70b02ed))) (q (q (w 0x1cdc14841778e1a 0x1c263b283728523 0x158a1b9c76906e5 0x20ac35545638f4e) (w 0x1bd640a86f48d57 0x21a148c8150521 0x1fb43704087900e 0x1bb63da86ec8dc3)) (q (w 0x1bba37bc7b50ded 0x20343dc46ef8ec2 0x1c36406876e8e17 0x1bc236dc80d0db5) (w 0x203438846f1901a 0x1c5e40687168e23 0x1e4239bc80f0eed 0x203c35f4761901e)))) (q (q (q (w 0x1b8e40786e28d7f 0x1b0a384c80f0e11 0x1ffc38246c38ffe 0x1d963ff87668e0b) (w 0x123b3c7e30f15 0x1f8c38340058fc6 0xdce3f183728e0f 0x1e523b4c7a90ef5)) (q (w 0x1ea4364476f8f52 0x1dae3d4876a8d93 0x1cd238ec7530e39 0x1d4c3a847358ea6) (w 0x1b2e3a986ca8ea3 0x1a0b4c169000d 0x5bc003417d82fa 0x57e0af800682df))) (q (q (w 0x1a3a9c8c7000d 0x227c003477791ae 0x1e2e46e80068ef7 0x1a3c8c8e7000d) (w 0x21f4003479591ca 0x1e41a80068f4f 0x16120c5c8c90315 0xd942c1458586ca)) (q (w 0x161e1b285868b07 0x160a2c2c5930b09 0x164c2c345838b26 0x1ea649d88d88b0f) (w 0x163a2c5c36d0b15 0x1684595458f8b36 0x5be1b6816e8f6b 0x1d4a0afc8c502bd)))))))) (q (q (q (q (q (q (q (w 0x24e43bb435d86ba 0x62e49d818a8ea7 0x1e2a3bbc8a50ef5 0x251c3c8477b927a) (w 0x1e464a287948f17 0x1a3cac8850f4d 0xd0c5244007907e 0xd061a08af68f4f)) (q (w 0x16da3dcc3870845 0xadc0b647e382d2 0x1fb618a835482db 0x28623ffc3a51431) (w 0x7c2403c5c70b92 0x203618683070412 0x18b2407ca010ea9 0x1b443164815945a))) (q (q (w 0x20d636487329057 0x193a43ec4971721 0x44a44fc6490932 0x49237fc4190dfe) (w 0xf8421148c78192 0x235e19186cc9193 0x236618b86d1150d 0x18b246ec46b1801)) (q (w 0x15fc32748e595de 0x20ae415835691cf 0x1a1249dc80f06b1 0x192a4f4c35913d2) (w 0xb6452c4a4988d6 0x96423588e695ef 0x2cae0eb8a1891cf 0x204a5c2c2591709)))) (q (q (q (w 0x17f440a48138bfa 0x3242358504902b 0x2f061fa85009723 0x2f7641486d30221) (w 0xe601c838d082d 0xd52600c4710791 0xf1c36b4c158ebe 0x203c1aa4c178bfa)) (q (w 0x20743af835a9833 0x306e31c869c86b7 0x17e460ec20d0c39 0x12da610c5f1183f) (w 0x9645214c23812e 0x182c3b587de9487 0x1f2c2e747df840a 0x2bcc3cd4c258dc6))) (q (q (w 0x27de329858113ee 0x2a0a579c3151831 0x181c50c4a8382a6 0x28b43144c278c12) (w 0x30a62fe8628945b 0x3082615c0c90a0d 0x11ac2594c2d87b6 0xd64368862e985f)) (q (w 0xc945498b8a9863 0x24c0834a938d52 0x2e2e0a08ace820f 0x13c25a8cb5108e9) (w 0xf1c5d24c33878e 0x30d60088390974b 0x207a61bca890ad5 0x2ac259481f886e))))) (q (q (q (q (w 0x151c2a483849873 0x30f623584f09877 0xd523f0c6cd0fc1 0x17f434c4c3f828e) (w 0xe1c23584ae9883 0x12ba621c9bf09e2 0x1f743054c4588fe 0xe5c2eb85b48c17)) (q (w 0x31262bf863e988f 0x11d2625c3970b69 0x2ac25b44758f26 0x105461a8410989b) (w 0x313e2c48c02986b 0x12da628c5890be1 0xa2c3324c53872e 0x11e43234c558d0a))) (q (q (w 0x315a24fc49f18af 0x315433f4c578cde 0x316605684b698ab 0x104262dc3970b75) (w 0x1b2a62ec3ed07d2 0x105c2088025001a 0x3186154826c98bf 0x14a2624c2591891)) (q (w 0x11ca3d1c7650f46 0x318e31f863d010a 0xf642f84c658fe6 0x941e94c678c26) (w 0x3012634c4170822 0x1704314862f07e6 0x31b61c384b698d7 0x31be1f983e90bcd)))) (q (q (q (w 0x12ba638c6cd0f9d 0x29fc2b64c73872e 0x31de3298c4098eb 0x31e62de83b30b6d) (w 0xcbe186832f03e1 0x1a9e32586a7060d 0x19d25c5c3151715 0xfdc60542a38546)) (q (w 0x12e2605c58918a2 0xa5413d4c7b812e 0x44263ec30d0612 0x9d43244c7f951e) (w 0x1d541ac46718ce2 0x320e1c385b49903 0x321618b880f150d 0x1a7261ec3bf1879))) (q (q (w 0x9241a94c878cf6 0x197c32e8c2705b2 0x1872644c69f0d3a 0x322e2fc85f103d6) (w 0x3112646c8230d39 0x30ba647c37d072e 0xefc2834c91812e 0x325613b82bc9927)) (q (w 0xe1264bc6cd0ff9 0x307264cc5390a6a 0x30762f885f90802 0x326e382871903c5) (w 0x190264ec4371595 0xcc0924c9f84d6 0xb04149827c9943 0x12545134ca38586)))))) (q (q (q (q (q (w 0x13642678384944f 0x32962ec85b489b3 0x27122ecc5d91895 0xd524e2c49d07fa) (w 0x16c41604c4b862e 0xc5c5434ca7896e 0x2f0e1ec8bc29953 0x782655c27b0609)) (q (w 0x18f2656c6c50e2e 0x16d2657c8250fee 0x11ac61c4cb18b7e 0x32d623584b49967) (w 0x17ca46cc8d90c5d 0x11b46004cb78afe 0x2b3e18b8ace9803 0x310a65cc0c90245))) (q (q (w 0xe12621c77f152a 0x14346154cbb87fa 0x32f621b8c289857 0x1ee20d6c2770359) (w 0x53409247b9877e 0xe642da4cbf80aa 0x330e24a8a1e9983 0x1cb2662c20d03dd)) (q (w 0xf42396c24d0dc6 0x1a42663cac90eea 0x141a664c651058a 0x97431f4ccb9932) (w 0x12746614ccd8cb6 0x333e329869c9987 0x1dc2668c8050ad9 0xdf42a64cd38e12)))) (q (q (q (w 0x91412486cc99ab 0x17240c985aa99af 0x336e1df842699b3 0x4a266ec3870b51) (w 0x1fec3314cdf96ae 0x325c3314ce18ed6 0xa3c2458ce0992f 0x277a671c69f0d32)) (q (w 0x129c21149df87ae 0x339e1eb842299cb 0x2dba598c4511661 0x27843db445788ae) (w 0x2dbe1f08aa693c3 0x9b2674c3931191 0x7442f64ceb8e62 0x33be3b587fa99db))) (q (q (w 0x17b2678c2671689 0x125423f4cf383be 0x16d41de8a2299eb 0x301e603857099ef) (w 0xd62652c3951949 0x1d542b886850c4e 0x20945008a8913ce 0x1ecc3174cf99052)) (q (w 0x31364f88c4c99f7 0x2ad252ac39914a9 0x294c1834cfd8ca6 0x108c27c84ae99ff) (w 0x34061c989b889f3 0x2eaa681c393095d 0x134c29e4bab813e 0x197c32e8c268a7b))))) (q (q (q (q (w 0x341e06884f29a0b 0x792684c7450d01 0x245a685c6c50e2e 0x21fa686c87f0a4a) (w 0x144c28a89170662 0x2b3e2898ace9a1f 0x1c3a659ccb309e5 0x6e410083f1091a)) (q (w 0x12da07bc0f701ea 0x14945f2420189ae 0x123616d891487e3 0x32a2387c1ed0619) (w 0x17e2546c513151a 0xc9448b4be58b12 0x344e18e869e9a23 0x245268ac4ff0855))) (q (q (w 0x1b445b14d178d5a 0x34c06b86ca9a33 0xb5419083549a37 0xd54145869c9a3b) (w 0x8ec3624d1f8642 0x3643644d218472 0x14fc1c24d2381aa 0xb4c1aa4d258a86)) (q (w 0x8ec0bb4d278622 0x3a42854d298472 0xc2414a830c9a57 0x1504688887e9a5b) (w 0x15fc65845418a86 0x34be35b89089a23 0xc22698c2550461 0x162424f4d3383da)))) (q (q (q (w 0x34d63578912893f 0x34de0e081af0469 0x29ae1198a6b0469 0x49269cc1a50b6d) (w 0x34f60718d3b829e 0xf8269fc0590851 0xfe41ee4d4187ea 0x31526a1c5f90be6)) (q (w 0xcf44144c5599de 0x1b40e48bb099df 0x17044f44bb180d6 0x7140d749e9847e) (w 0x31442c48c1e9a8b 0x9d43368648983f 0x351e33c86988cdb 0x8b246ec8dd0f35))) (q (q (w 0x157c0894d49834a 0xe541c24d4b819a 0x1d1426e88689a9b 0x1abc45a4d4f8596) (w 0x63411b822e9aa3 0x2b0e56185049aa7 0x18f2586cb0d0c51 0x194434847c18f82)) (q (w 0x1de638287789aab 0x299a6abc5fb0c59 0x28da22bc42308ae 0x260a51bcb6303b6) (w 0xb2c5a24a678f36 0xa5419a4b458d52 0xc545a24d59841e 0x356e55c8358968b))))))) (q (q (q (q (q (q (w 0x142c28384971975 0x5fc0f94cbb875e 0x35765358d37035e 0x193c323829904f1) (w 0x358617182be9abf 0x12da6a0cd410851 0x1a6a513c429144e 0x2ae41aa4d638c0a)) (q (w 0x1aa418a82cb1573 0x12cc1d8839a9acb 0x11f43274d678972 0x191c14c864e9ad3) (w 0x7e458d4d6b88fa 0x35ac13c864e9adb 0x34646544d6b88fa 0x35c62248d6f8496))) (q (q (w 0xb026b9c0af1175 0x2cb455c4d758352 0x5a411a4ab98d52 0xda45bf4d7782d6) (w 0x1646bb4d7986ce 0x2d2c6becd791af7 0xb2c6ad4d7f91aa 0x16f40e281aa9b03)) (q (w 0x51c43341ab8b6a 0xc5409f8a869b07 0x353e6a789089b0b 0x17c26c3c14313d5) (w 0x1e2a662c5f9198a 0x362e0b78d899ad6 0x16f26c6c0af11a9 0x29c43bd8d8f8732)))) (q (q (q (w 0x2d5c0b7800702d2 0x364646a80550066 0x2a8c0a38d938596 0x22fc566811f169e) (w 0x363646a8b4b1b1a 0x36346cac0ab10b9 0xe4c00e4d8d91aa 0x23ac26e84b7018a)) (q (w 0x5246c882c5059a 0x5e402a80071546 0x2d2c45f88d515aa 0x363442e88bb1b1a) (w 0x22ec6c988be9b23 0x36440038ad5028a 0x23545a580551b1a 0x23540938d8d9546))) (q (q (w 0x364e1c385ae9b23 0x32ee2158cbb084d 0x1e5454e813d1ac9 0x65c0928bcf01d2) (w 0x22fc2de813d8ef6 0x4f26b2c16902de 0x217404b8d650732 0x1d0c05788bf0156)) (q (w 0xd9c1b4842a827b 0xe1209ec13d1acb 0x4f45a54d97872e 0x2b346bf88d51b22) (w 0x6aa09ecd8d1546 0xf6c2fc4d8d8732 0x16046ccc8e11b23 0xbdc3a487c50b5e))))) (q (q (q (q (w 0x99c0b786a9062a 0x345425c4749832e 0xe643a4877a9a2b 0x35ac3c58d15070e) (w 0x2a740b588bb117e 0x3943a1879502de 0x1d2656a80c901d2 0x34560cc81911635)) (q (w 0x4f408c87491599 0x18f23a4c8d51afe 0x1c5c3624d9b8b02 0xd7c669838e9b3b) (w 0x334e11f8d8086bf 0x296c45f4d9f832e 0x19026d0c8d50e92 0x9043df4da3964a))) (q (q (w 0x369639482208f7f 0x2ac3a18d9f10b9 0x4ac6bf86a9012e 0x367e6d088d5027a) (w 0x4a26d0c267055d 0x367e3a488d51b3e 0x166c2ce8cc1130d 0xe640b781aa9b4f)) (q (w 0x35fc52d877b1b53 0x367e3a488d51b3e 0x2eda609c23f1825 0x289e1cc8b65144e) (w 0x36ae24a84a71451 0xd961b285931635 0xc5c55c81970e85 0x1abc3598a9d11de)))) (q (q (q (w 0x5ac3bd8791061a 0x25c0558da914a6 0x296c45f8b4f0252 0x4ac3a48d9f159a) (w 0x4a646a8d7f027a 0x1d261de83b3096d 0x2d2a52dc6ad12c5 0x2bec32141298252)) (q (w 0x1c843e98b250bda 0x31b2390c5811666 0x76c3904afb8976 0x2cce32986808e43) (w 0x31b61cc816f0b79 0x362c6cc82670e41 0x3634186877b153a 0x5bc0b58b57117e))) (q (q (w 0xcc6bf88bb14a6 0x4f408e8ad50236 0x2b3446a81291696 0xdec5318ce88253) (w 0x8f418b8356827b 0xcbe19783068e43 0xaf246ac42d19b5 0x200c34d4acd94a6)) (q (w 0x2d2e0cb897a9007 0xcfc12d831905e9 0xcfe1338b448633 0x17e25a2c5810c7d) (w 0x20c2674c5f307f2 0x21026bfc03f009a 0x35fe6bf88a70076 0x27fa6ccc43b0c5d)))))) (q (q (q (q (q (w 0x2d2c4844d9f809a 0x36a6192888a9697 0x191a5b3c3d916cd 0x38c0914dad88fa) (w 0x229c06588869b5f 0x32c44a4db19236 0x10526d9c929116a 0x2d343554db5886e)) (q (w 0x1c6a6dbc317169b 0xc326dcc1e10d92 0x5a41164dbb81d2 0x30e26dfc16b1b7b) (w 0xcf450b4dc18976 0x370e24b847e942f 0xd6c5ad4dc589f6 0xd6e192813f0a36))) (q (q (w 0x2982401c8030d01 0x1dda530c649113e 0x33443414dc7867a 0x37262c485bc99a3) (w 0x17ca6e5c3870b79 0x2d1c18446178c2e 0x11244ae4b4783ce 0x145444d4dcd8872)) (q (w 0x1ac44a74dcf8a26 0x374e56a816a9ba3 0x375644c84c710ad 0x375e4b984c710cd) (w 0x376636687bd0b09 0x1a6edc3c70821 0x2dcc1ef4ddd80a6 0x2d3c0b54ddf8a16)))) (q (q (q (w 0x35cc56b4de181d2 0x37963f986409bc7 0x373c444852512e9 0x379e5a9895e9b9f) (w 0x21426f4c653134d 0x243a6f5c8550ca6 0x7b46a14ded8b02 0x29263288a489a87)) (q (w 0x154a6f7c339120d 0x2bc26f8c37b06fa 0x17f44594af19b9e 0x37d605884b29be7) (w 0x118e23084630709 0x6e414383ed0ffd 0x1a6c34c862903fe 0x10dc2b747ff8c56))) (q (q (w 0x37e62e0862a9bef 0x1f46304dfb847e 0x1c343624c618502 0x4a419c8be89bfb) (w 0xf1c4544dff8aca 0x380e1e384f49c03 0x16a2702c0e70a09 0xe6c62247c18f82)) (q (w 0x28b62fe8a2c9c0f 0x2b3e2b28129159d 0x22a2704c1db0bd1 0xec44f74e0b8a26) (w 0x176c2db43bd877a 0x383653082be93df 0x1992707c6b71155 0x85c0d54e118ffa))))) (q (q (q (q (w 0x38561ed84269c27 0x385e22e8057084d 0x38660a382cb1275 0x28762c08a1d104d) (w 0x386e1be837f08d1 0xaf270ec3c71355 0xcc115427d84fa 0x11946bf422b83a2)) (q (w 0xcdc5c54e1f88b6 0x20c40a488aa9717 0x10dc4824e21949a 0x14b45ba4e239226) (w 0x389e02689049c4b 0x5a22c7c36d0b1d 0x2afc0944e2986d6 0x17762ce85dc957f))) (q (q (w 0x1dda715c0570e85 0x157c5fd4e2d80aa 0x138e2ae84e297f7 0x3042717c36b14a5) (w 0x157c5234c118ac2 0x349e19b8d26948f 0xd92677c55b19dd 0x2acc5d4436582ce)) (q (w 0x300e5768c029c63 0x33825a8c36316a1 0xd846634ce18b32 0x1c8619d872086c3) (w 0x304a663c1631b71 0x4ec19f4c138672 0x36ae1b58daa867f 0x2a32613c597184d)))) (q (q (q (w 0x165c6824a8d8aae 0x321619b8c849a0b 0x36da6c0c3391b01 0x58468a4db7866e) (w 0x201e2ca88069a2b 0x334a6dcc3391c31 0xcec4f44cd38676 0x38660c58a5293d3)) (q (w 0x36d21a1c343148d 0x15646fb4a478ab2 0x207e2ac881e9b6b 0xd6a5d2c55d1749) (w 0xc544eb435b8496 0x1b0c36f80509bef 0x13f627e83e09c67 0x19d644f86750c91))) (q (q (w 0x141271ac4630af9 0x16042d54e378a1a 0x32ee1ed8cba9c73 0x38ee30085ff1431) (w 0x21526a2c5b11a89 0xf7271ec9630872 0xe6c25b4e3f87ea 0x1eb45628b5a9c83)) (q (w 0x16dc63c85de9c87 0x268c2e089b69c8b 0x392602b84289c8f 0x672725c1ef0be5) (w 0x31c42e84e4d8e26 0x39460b48acc9c9f 0x394e422843b12a5 0x187252bc05314ad))))))))) (q (q (q (q (q (q (q (q (w 0x26ca72ac5f319d2 0x26a272bc99f0b82 0x355a72cc99b0b82 0x2bc6ba4d5795de) (w 0x39760578ad49cb7 0x186a72fc3c70bd9 0x2b415f461b87f2 0x398e13b8a609cc3)) (q (w 0x325433a81a70b15 0x11dc5d44e6584ee 0x39a62a18b749ccf 0x2662735c4c106bd) (w 0x39b64ca89910ca6 0x23ac47786530f15 0x9ce1398e189cdf 0x19ca738c18b02d1))) (q (q (w 0x10ec4af44998932 0x194c4d6467390a2 0x7e4656495f9362 0x1d3e383874e9ce7) (w 0x2dd273ac6531229 0x17043404e7787aa 0xda41bb8c8a9cf3 0x390c6da4c8b86da)) (q (w 0x39ee04e86ca9c87 0x2d8a73ec32516b5 0x9ca35ecb5b0d7a 0x9ce1868309065a) (w 0x1db273fc0b305cd 0xec45b64e8199ae 0xec625984b915aa 0x84672a82110be5)))) (q (q (q (w 0xaf25b6c6e31c99 0x11ac71b4e4d8352 0x3a164118cce9d07 0x29262798a490d39) (w 0x20a450087a11022 0x3a0e74186409d0f 0xc1a744c2670561 0x1adc094432b8656)) (q (w 0x356e3548d5a9d17 0x2412746c5770251 0x2222747c959032e 0xf1c4b24e918196) (w 0x36c7484e9392a6 0xdac1b384ae9d23 0x23fc0ed89109d2b 0x21842638a0c9d2f))) (q (q (w 0x234274cc129123e 0x3a6e3ca8aa30a2a 0x21ea6d0c3371b41 0x21ba74ec0d101b6) (w 0x17aa74fc197013e 0x2b7c2714ea18fa6 0x3a961df85ea9d47 0x26826d2cda50d55)) (q (w 0x1412753c915032e 0x3aa623e8b730762 0xede1d783b71371 0x209a37fc5610dfd) (w 0x8c6b64eab866e 0x1d1a756c2250442 0x19445c24747866e 0x1f0c3408a5d0b56))))) (q (q (q (q (w 0x185a5c2c9e70d9e 0x1a245e5461783d6 0x8fc1ab46899cc6 0x3ac61ec85f69d5f) (w 0x3ace165813106a9 0x29ca75ac04d12a5 0xec5754eb7809a 0xd243bb4eb9847a)) (q (w 0xeec032801c9d77 0x3af60e3825680cb 0x300a49dc2cd1275 0x3afe1b6836b06f2) (w 0x1daa760c2770c95 0xc8446b4ec38a3a 0x143425d857c91af 0x109c0e88ea49d8b))) (q (q (w 0x1ff2752c0570462 0x8c0f24ec799ae 0x148428e876c9d93 0xa2c76386629d97) (w 0x88476482249d9b 0x32567148c949d93 0x3b0a5ebc4c317ad 0x197c6ec4ec38a42)) (q (w 0x3c0d0465f8ca6 0x67a6ecc2210446 0x351c2b54ecf8026 0x3b460718cbe9a8f) (w 0x6a472281cf1599 0x38c67f4ed394ee 0x1a0434a862a9dab 0x1b143888dd89daf)))) (q (q (q (w 0x3b6602b8e149bb3 0x49276dc03319b5 0x1c440cf4edd80a6 0xfcc3064edf8d8a) (w 0x3b863eb85e88c1b 0x309a771c5130add 0x1aea772c4bd0986 0x6944f74ee781ae)) (q (w 0x182e382860a834b 0x27be2fe8ee11d55 0x3ba62ad81391831 0x184c775c3d70bed) (w 0x3bbe1d085a89ddb 0x3662309c6131d61 0x178c27a4eb18496 0x2b7c5244ef18d3e))) (q (q (w 0xcc1194a49958a 0x3b8e2248ee29de7 0x1aea77ac18d14b9 0x7441174ef7814a) (w 0x3be65a884f2845f 0x8b277dc43d1d01 0x14546834efd831a 0x199e24386669dff)) (q (w 0x2d22780c7110d89 0x14545654b49866e 0xe8c2e94f03866e 0xad2782c5ab0b5e) (w 0x3b9a783c227021e 0x3c263628ee781a6 0x3c1c18d8195031e 0x1ca450382f50632)))))) (q (q (q (q (q (w 0xcdc35586d50e82 0x3bde0518ef6832b 0x15aa785c5870b55 0x76c5a64f0d8986) (w 0x1dbc2394b4d866e 0x3c463aa83529e1f 0x199e31f86670c85 0x1b3438587fd0b06)) (q (w 0x195c31f4f138d8a 0x3c563dd81770b06 0x3c5e02380410d91 0x17420e9c1d30441) (w 0x814316862b074e 0x122c7084f1983fe 0x36c5244e118d9a 0xcdc06d8abb0a26))) (q (q (w 0x2aee1e38bfa9493 0x104278dc1db05e9 0x1db41e983890866 0x6a45664f1d8efa) (w 0x3c7e16c8a32959b 0x19920e7c1cf17e5 0x199634086850916 0x10923f0c7e10c1d)) (q (w 0x1f3c7824bf3877e 0xaf2791c6cd1e43 0x321214ac2950536 0x1341a1429b847e) (w 0x3c9e19b8a009e4b 0x17aa794cf171a51 0x194c44d4edb9db6 0xb3443f4f2b912e)))) (q (q (q (w 0x20d641a82709e5b 0x3cbe4db851312e5 0x382798c23d1675 0x89a070c6c30de6) (w 0x1d0a379c115147a 0x63410e8a3d8466 0x20d2799c2370066 0x1092040c1650102)) (q (w 0x91c1ac4835870e 0xc9a79bc2c91e6b 0x3ce6141874f8e9e 0x221a79dc5130d39) (w 0xb1c3624f3d864a 0x10c02480e09e7f 0x210421b884e9e83 0x10e44a84dcd9b9a))) (q (q (w 0x3d0e2b685710a26 0x8c2646c5131919 0x22827a2c1e7049e 0x123442f4e279c4e) (w 0x233c070448d965a 0x3d2602681149e8f 0x94e12981a30465 0x5aa7a5c23f13ad)) (q (w 0x18547754f4d8316 0x2af60cb8abc8c2b 0x3bae42982cd1071 0x3d3e1ab8355047a) (w 0x36d25f7c23f17dd 0x2df23d9cbef0f66 0x144c4214bef878e 0x382c45c4f5190aa))))) (q (q (q (q (w 0x225419289b09c17 0x2254066896e9ea7 0x36d45458a3a9eab 0x38647a6830c9eaf) (w 0x3d6e4b387a29eb3 0x147e291851f0ed9 0xd8c4998ba5127d 0x3d7616c88d68a47)) (q (w 0x221a7afc2590e8d 0x9f27b0c95101a2 0x86c1a141a7834e 0x20a46428bf50da6) (w 0x19fa13ec0db062e 0x39827b1c5990b2a 0xfbc3ef4f6584b2 0x16d23efc6990d3a))) (q (q (w 0x13d27b3c36d06ce 0x2f645658adf07ce 0x144c4774f698a22 0xd5451d8f529ed7) (w 0x3dbe46b8eca9edb 0x3dc644c8325136d 0x4027b9c0db11fd 0x70c1604f75805e)) (q (w 0x2cbe59789a89eef 0xdb47bcc3670355 0x3df637480a69ef7 0x24ea7bfc3a719c1) (w 0x1c440d04f81847e 0x1cf415a4f839a42 0x9f619e827c8e7b 0x1d1a7c2c0f10209)))) (q (q (q (w 0x25c5f34f8784ce 0x10cc7864f8984b2 0x13d460084f29e1b 0x3e2e01186c89803) (w 0x3e364ad85fd12b9 0x2582796cf2d1131 0x23aa7c7c905059a 0x3e4e45f8f91859a)) (q (w 0x2b6a7cac2cd136d 0x5044434adb8676 0x37de0a08df69f2f 0x259c46789331431) (w 0x26344a18a189f33 0x144c4b64a1991c6 0x84c0804f9b9356 0x3ddc06242138666))) (q (q (w 0xe1c6588bd49eef 0x3e7601984249963 0x14342844f9f885a 0x2fde0ed8bf68a13) (w 0x32d27d0c51509c5 0xf3427b4cb58976 0x81c7a64fa381b2 0x249c7d088809f4b)) (q (w 0x3ea60cb8e389f4f 0x266c4d28e791351 0x24a473c892a9f57 0x2a3c6a54fad924a) (w 0x32c1a04a8f8a2a 0x24ac4db8899116e 0x24a40ed89a49a97 0x24b41a188b89f5f))))))) (q (q (q (q (q (q (w 0x3ece25d84b49f63 0x3ed648d804d1145 0x2d6a7dbc12f1739 0x16047044fb99022) (w 0x3eee0a388729c13 0x3ef609c814710b1 0x3efe43284c712c1 0x20b27e0c4c71255)) (q (w 0x3efc21c8853098e 0x31427e1c56d0ade 0x26da5f2cbe5041a 0x2182628c879098e) (w 0x14944b14fc19f82 0x144c71e4fc5910e 0x314271ec5710ada 0x38f671e8fc30a26))) (q (q (w 0x15bc7df843713b1 0x258a4ecc5650ada 0x3e3434f4fc79f1a 0x123c62a4fc992c6) (w 0x18463088e4a9f97 0x454088804d1b61 0x3f3621b8a0e9c97 0xe64607816f19ed)) (q (w 0x25d46eb8f429f9f 0x38f67e18e3d1ea2 0x25d27a1cfb112e9 0x392a7d8c92d01b6) (w 0x352c4d44e4b9d76 0x26c45d089ac9a97 0x24b40ed89aa9f87 0x33dc7148c0e9fa3)))) (q (q (q (w 0x39142d183991b4e 0x69e0c081a69fa7 0x215441d85fd1c11 0x3826426884f10a2) (w 0x26ba7eac59d0b69 0x28045894fc39f86 0x3ed406d89509627 0x3aec08a8111009a)) (q (w 0x3f662e08b129faf 0x3f3a7edc3691451 0x110c7e54fcf88fa 0x28345018801087a) (w 0x3f2e2e08a01141e 0xa5a7edcfdb0855 0x398425980c30936 0xf6c6624297815a))) (q (q (w 0x26944af8b449fbb 0x17f46f44fdf935a 0x3f862248b629bd3 0x2e765ce89db1111) (w 0x17e27f1c5fd17bd 0xda47284fe582d6 0x20bc22488949fcf 0x3fae5ad896e9fd3)) (q (w 0x3dde0628f770039 0x1a403683bb003d 0xeee1fb84fc80d3 0xbda27ec0590eed) (w 0xcdc17c42f7866e 0xbee19b82fa85f3 0xbd2179c33705e5 0xcdc52542f5866e))))) (q (q (q (q (w 0x376e2ae8dda9497 0x3eda77fc5571dfd 0x157c7d14fb78ab6 0x3ade2b08eb69f47) (w 0x2f5a759c3391d65 0x2bc3bb4bd78ab2 0x3b8e2ab8ee29fdb 0x3cda57cc33b15f1)) (q (w 0xcdc5674f378672 0x393e2ca8e4e959f 0x39ca656c1631959 0xcdc51b4e7382c6) (w 0x197e0b3865e946f 0x1832305c5970c15 0x24cc7a3460d8b2e 0x3cc619d8f309e8f))) (q (q (w 0x3d6a55ec3451579 0x4d475c4f5b9266 0x3e061a28f809d73 0x332a3f0c5970fc1) (w 0xcdc5034ccb969e 0x156e2ad8c7e940f 0x3c6249dc3391275 0x59458c4c7f82ea)) (q (w 0x367e2b08d9e9633 0x1cf25fac33717e9 0x155c547473d868a 0x39960c08e64951f) (w 0x3152783c3491e0d 0x155c5244c559ec6 0x3a2619b8e889493 0x3c3251dc33b1475)))) (q (q (q (w 0x15747014f0d8ab2 0x3c6619b8f1a9c07 0x2fda32fc5990cbd 0xcf47744bf7866e) (w 0x155e2ab8c8c9dd3 0xfc2646c33b1ead 0xd246cf43f18282 0x2a3e0978a8e9b3f)) (q (w 0x3c722aec55d1801 0x10e420a45598ab2 0x26bc7ef899c9803 0x81e10381f09e37) (w 0x391a78ec5fd12f9 0x28da7abcb131742 0x194c72b4fdf8876 0x6a47224fef9c8e))) (q (q (w 0x7b46458dbc9fe3 0x33ae0028cea9917 0x395e5898f571cad 0x2b327abc7ff0d01) (w 0x3f0a7f9c1a915ce 0x5c1af4e579cae 0xde45fe4fc38b56 0x17043bd4ff586ce)) (q (w 0x39be3c88e6f0d02 0x222a611c3871845 0x309c3ff4dd59baa 0x363c0e28fd28fff) (w 0x9047ef4fd39982 0x3fde06582f69fbf 0x31cc1c24ff9863a 0x3fee25d8c2e98e7)))))) (q (q (q (q (q (w 0x10aa7fec87d1805 0x3ffe1b3836900b6 0x380a800c51512e5 0xdac7fa500381a2) (w 0x5ac72a4ff586ea 0x27a616d89e89cab 0x3772802c23f0441 0x51c42e50078292)) (q (w 0x5ec0be8334a013 0x40360a38860a017 0x16041c3846b0f81 0x309a3e0c5c10ca6) (w 0x22ea613c8df127e 0x4e43bb500f815a 0x5bc7318e50a023 0x14c5e350139d7e))) (q (q (w 0x337280bcdcd202b 0x378c3bb4cdd9392 0x5ac11a4de3867a 0xe4c5548384a033) (w 0x406e1988ed49553 0x1e5280ec0971175 0x8146fc501f81c6 0x1db466b86cd13ae)) (q (w 0x280c16c82d5091e 0x17044e089c31fb2 0x3d8c41287c30fca 0x19924e0ca011002) (w 0x110c4e04ec79d8e 0x27065078a0d087a 0x39427b1c4790c95 0x403c42e5021858a)))) (q (q (q (w 0x1dec4e084c72047 0x5ac18649c19bc6 0x5e40be8e7ea04b 0x3fd473fd0231ca2) (w 0x50409c887a9feb 0x409e09c88a6a047 0x3fd2814c53b0a09 0x347c5502b8aca)) (q (w 0xb640fb811302ee 0x3ba45fa86d305aa 0xc544148bdd1bee 0x120c1408e809f17) (w 0x28347b487470886 0x3447818eff06aa 0x1d5418a85151bee 0xcdc41487a11402))) (q (q (w 0x3a0629d88989bef 0x1e845068ffb09e5 0x3c0e5ee80971052 0x2be619d880f15f1) (w 0x11fc1be84951c81 0x5940b38642a05b 0x40b68168d66a05f 0x3cd2818c6af1259)) (q (w 0x2cfc33a4f3585b2 0x5bc0b5817d14a6 0xcbe529832ea067 0x3f9281ac3b50735) (w 0x51c4164fe59566 0x5043ca50378292 0x40ee2c08e5ea073 0x34c281ec87d0a95))))) (q (q (q (q (w 0x4e4457503f80ae 0x410622f8428915f 0x2192821c6b10251 0x15ec21450458262) (w 0x41261928cfca08f 0x2d064968b411135 0x279c2d48e6b0d09 0x111c3aa87591392)) (q (w 0x92c61889eb0882 0x110616d86a90b82 0x2382223c8211651 0x20863c888ef1882) (w 0x14bc29586b51805 0x4a415b8fe70a02 0x294a15bc47d0c9e 0x11f432782b715aa))) (q (q (w 0x1ddc2b088cc856f 0xade0b782b68ac3 0x157e3bb855f11a1 0x3d8a735caaf0845) (w 0x12b4735466f8cde 0x200476b83529cd7 0x1f1c4e4875f0fca 0x170416d8c309daf)) (q (w 0xadc057855e9ec7 0x3d8e3548f62856f 0x113c557847916b9 0xade15b88ba96bb) (w 0x279c3f288111ead 0x1e6c26087d50fa2 0x16042fe85c113ee 0x140423b8e6a8fab)))) (q (q (q (w 0x2fb2735c1291566 0x366c33f838708d6 0x27243f989e717e2 0x17042c08811102e) (w 0x21741df87d4902f 0x57c3d480ad1cd6 0x22ec329835d0ea6 0x194c40b88210a1a)) (q (w 0x2086470879111de 0x23aa20dc41b0a01 0x1dec2b088210d6a 0x410c15b81290f16) (w 0x14bc30e48218abe 0x5ac10683771566 0x15841ed85f90be2 0xadc2c6820d8252))) (q (q (w 0x31da15bc55f1042 0x39b44ca861d902e 0x263c4c8898b1332 0x205c34c4821930e) (w 0x17f44c88e6d132a 0x194c30e48179332 0x27dc3dc8a108c3b 0x26444c58e6d0b02)) (q (w 0xd9c1b484228f73 0x39b42fe87e89423 0x1fa62e0898b1332 0x2c362fe8b0d1b35) (w 0x394416180a905cd 0x5f40bc816914a6 0xade6b982b697db 0x17042d68afb1679)))))))) (q (q (q (q (q (q (q (w 0x1d644f387551392 0x4a435b82b69393 0x33de7ea8cf6856f 0xda4636c16918d9) (w 0x366e2b082b7154e 0x366a735c23f0c55 0x116c2b04d9b9ae6 0x2aba7abcd9b0252)) (q (w 0x11dc6074fd588ee 0x113c5598aaf16ea 0x168c6d381291b36 0x3f9e2b0855f056e) (w 0x303c74a8aa51b85 0x15cc15b85a31b4e 0x3f9c2b08d9b0252 0x3f3c26a89b8954b))) (q (q (w 0x369c5528f570252 0x158415b83990b46 0x69a15bcd730abe 0x1aa467841a7839e) (w 0x16e60c685b8839f 0x2a963548b030d35 0x3792581c16918f1 0x1a0c5b5880108d6)) (q (w 0x303e09484bb16ea 0x12cc3f9846b1651 0x73c1aa80970eaa 0xc5c607857d0256) (w 0x194c09486a904ce 0x2f045d441cf859a 0x99c2238a5e9753 0xda473b4447859a)))) (q (q (q (w 0x261c3f4898e9783 0xb340cb8d5a8fd3 0x26643dc8994981f 0x12ec5e08987131e) (w 0x33c62c78fd30252 0x33c4672cce50a01 0x158474581290d6a 0x287a678c1290d62)) (q (w 0x15846788b93094e 0x1e2c3e088e0894f 0x23bc475877b0f22 0x37d23e0c5010846) (w 0x194c3ea4b93856e 0xd743a988e110ba 0x1dec3c8878b02be 0x31b409486b711de))) (q (q (w 0x1412678cab30ac2 0x92c2234d5b81d6 0x22fc3c580071b37 0x356c23588ef0f22) (w 0xadc678815d02b2 0x370e17481290d6e 0xc140bd817d1775 0x4a46ad8a5302d6)) (q (w 0x294c4614bbb9566 0x370c0ac8bbb09fe 0x1f041df88eb19e2 0x1ac435b857d0d6a) (w 0x4a4253856118da 0x31b42c6820d1566 0x2acc2b081290d6e 0x30b47e987e8841b))))) (q (q (q (q (w 0x13545ba859b132a 0x2c32253c1290976 0x39b44c589870b82 0x263c4cc8991132a) (w 0x230e2358477155e 0x30b423b859b155d 0x2abe227845b143e 0x1ad47e988c30835)) (q (w 0x2acc2538aaf0b1e 0x834227845b085a 0x4a435881290ac2 0x5645dd420d8abe) (w 0x15845e0857d1726 0x11f42808aed0252 0x2f0420d44a7841a 0x2bb428084a71752))) (q (q (w 0x834559812908fa 0x11f450f8560894f 0x8362af84a7041a 0x31b2253c70f0e85) (w 0x252c1c248c39d2a 0x287e26a84d3132a 0x16341c28c2d1041 0x3a5427c88c30726)) (q (w 0x143435a86b70aea 0x4a4295852d0a5e 0x2abe106856109f3 0x2bb45ba8d010709) (w 0x135474a4b9388fa 0x15845c98ebf1777 0x14ac296852f155e 0x8322b0c129041a)))) (q (q (q (w 0x157c2b081290aee 0x157e2ba8128841b 0x267c44890491345 0x257c7a98ab48ac3) (w 0x8340a7812b0d52 0xfc7ef45778252 0x1e444708007119a 0x3a43a188ef153a)) (q (w 0x2abe2fe8c26933f 0x26c47a9813b19f9 0x33fa613c9ad10e6 0x2b94192892d01d2) (w 0x2392678c20d061e 0x37ac3ad843b0496 0x1aa455a83551bce 0x356e09f882c91cb))) (q (q (w 0x1a142b085bf0fc5 0xd543ac89e7167a 0x309c678813b0d52 0x4a426b84bb0d52) (w 0x2bd420489f68ac3 0x5a44708e450ef6 0x23343c581790f22 0x163c55984bb11de)) (q (w 0x11f40b78c028813 0x4a426688eb0812 0x1adc45f8b2d1706 0x4a426b82b70d62) (w 0x100c10580308813 0x15843ca40318bee 0x11f4072885d02de 0x4a426b8b6b16ce)))))) (q (q (q (q (q (w 0x39522b0c20d1566 0x15845ba859b030e 0x1ac426b848d1566 0x61e09482b70d6e) (w 0x24ac44c813b0fd5 0x32407480e51366 0x21dc5b58b6708fa 0x123445f8187143e)) (q (w 0x133426b820d056e 0x157c5c184090252 0xadc16688be830f 0x2ad46f488e48813) (w 0x55409586a9064a 0x38ea2afc129041a 0x1a0c58f862d0cae 0x279c57785cd0b96))) (q (q (w 0x10ec3ac875b1862 0x21544b1824b1b0e 0x26ac476894d132e 0x1aa42bb855f136a) (w 0x4a410681550256 0x16043f1899c8abf 0x16fc564878f18c6 0x333c3408aa507e6)) (q (w 0x250c4c689a512be 0x15862c784e7135a 0x17f42c18c63134d 0x2b24552870b0f1e) (w 0x15de2ca86790b82 0x37a432986730c51 0x24fc2bb46738d02 0x19e455285fd0c0e)))) (q (q (q (w 0x279c57785610ce6 0x1d643ad87f3158a 0x2eb419287550eae 0x29722b0c4e70d52) (w 0x1dac0bb857784ba 0x16dc2ff8601031a 0x16fc72385cd0c5a 0x1d6c618873915de)) (q (w 0x92c6c3843b0eaa 0x265c4d8885512c6 0x26d44d588ed129a 0x157c26084c90ac2) (w 0x8340aa812b0d52 0x2a92260c58f0252 0x21d42fe83250ca6 0x1304438887910e6))) (q (q (w 0x4a410681530256 0x132621d8d188983 0x215c449824b1b0e 0x225444d8887105e) (w 0x46608c85048abf 0x157c260847d171e 0x22fc0a7815302aa 0xadc094857d0d6e)) (q (w 0x61c74a8409041a 0x30e427d81228983 0x4ac09d886d0156 0x36b41928e6d160a) (w 0x166c2d08999111e 0x14b42958531070a 0x4a435484c10a1a 0x61c74a8409041a))))) (q (q (q (q (w 0x2da2260c1290d62 0x54c061857d0946 0x4a4162848d0156 0x252c4ca820d056e) (w 0x2eb412584c88947 0x5544d7889910a6 0x15f435b812b029e 0x2ddc10681290d52)) (q (w 0x26a482189b70946 0x13044b089951296 0x1412260c1870252 0x24a40748b67161e) (w 0x4a44c789ad039e 0x37aa264cab3041a 0x2a9433c8de71d62 0x8340aa812b11ca))) (q (q (w 0xf6401844fb8252 0x83408c84b28063 0x17ec0188ab08233 0x2eb43ad8aef09f6) (w 0x2acc20486a9064a 0x11dc0aa814f0256 0x22fc264857d0232 0x4a435b82b7041a)) (q (w 0x2202264c1870982 0xe140e78b6701d2 0x2acc264888f112e 0x8340a782b7117e) (w 0x4a42be811908ee 0x24b20e7c1870982 0x2d9c06480e90fd6 0x26644da889b070a)))) (q (q (q (w 0x22fc5598409039e 0x8340a7812b056e 0x4a42be811908ee 0x46423e81870982) (w 0x73e0c381290afa 0x22fc04b833f1b29 0x2d3c5698a9d0f2a 0x1ea41c28b01128e)) (q (w 0xcfe273820d056e 0x3afc5768c4f17d5 0x14ac298833f08fa 0x130409481cf0a5a) (w 0x355c01841cf830e 0x92c21d83850eb6 0x22644298477175a 0x53c0aa8119135e))) (q (q (w 0x1aa42be86b70256 0x252c4ca820d0252 0x2ddc82189b70946 0x73c4b089951296) (w 0x61c09484c12086 0x61e05590148063 0xc45c141cf8e86 0x30e46e281228063)) (q (w 0x11ec718433f8156 0xd6c42544a386fe 0x4ec0a1882e8983 0x294c0be86748993) (w 0x303c04b89c889f7 0x16de55f820c8ac3 0x257c4d3835b12e1 0x173679586531bd6))))))) (q (q (q (q (q (q (w 0x22442fe85c1162d 0x2c141928f531126 0x832339c6a90b9a 0x36023f1c5b71af6) (w 0x92c220819b0142 0x54c0aa886d1092 0x164410681290256 0x1e42050c2b7121a)) (q (w 0x164609484418d6e 0x25ac4d184c11121 0x1d0c5ab8d768983 0x28ea3f5c5b7041a) (w 0x1adc0cb8b590ac2 0x158609482b7117e 0x16442b084c11335 0x5540a7812b0d62))) (q (q (w 0x83445f8153165a 0x16dc0948c6d056e 0x226454989ae911f 0x223c4b989b71352) (w 0x1adc35887eb16b2 0x8340aa814f0256 0x19ca3f5c0310252 0x26c44b786738a36)) (q (w 0x27ac417488f912a 0x200c40583250ebe 0x17362fe85cd0d02 0x361c69f8cdd0ea9) (w 0x21e442a88fd0b02 0x17042b085cd136a 0x1adc447820d0982 0x25b2260c1290d62)))) (q (q (q (w 0x130444989ab0ce6 0x130609486b70d62 0x2264429835b135d 0x15864b989b71352) (w 0x16dc27dc16f09f5 0x19ce09486b10b9b 0xcfc10648038062 0xb3426484c0867f)) (q (w 0x109a447c2b7117e 0x225e10681250776 0x2cb402a888f0ac1 0x349419f885d112e) (w 0x22fc35885b70afa 0x3f4c3f582b7041a 0x163c09486b70062 0x356c42b433f9006))) (q (q (w 0x130644784c10ac3 0x1a0c3428fef12bd 0x223e09486b70d62 0x225e427814310e5) (w 0x21c443c8a6510dd 0x212c704883691cb 0x3b5444b88e51b0e 0x13041ac8353061e)) (q (w 0x16dc10686a911f2 0x130609486b70d62 0x83409384ab1451 0x130241bc129099a) (w 0x202c400875f0fa2 0x163c35b8fd3111e 0x4a415b88bf165a 0x23ec0a18a708983))))) (q (q (q (q (w 0x130443b88531342 0x2cb441b803300aa 0xcfc25d84d70fc6 0x16dc401858f1fa6) (w 0x83445f86b70062 0xcfe3f58129056e 0x19cc4108ec50f71 0x26646d3898f16de)) (q (w 0x1fac19f8381132a 0xc409486b10d6e 0x2154583882e867f 0x3952260c6a91bd6) (w 0x13ec2c6867382f6 0x16dc35886b718da 0xc419f87e38252 0x1f041ea8ab0867f))) (q (q (w 0x46463684fb08ee 0x16dc3f18b770afa 0x4a435b86b1067e 0x160463241198062) (w 0x264473688010912 0x330473788170f72 0x30b47c98dad11c2 0x26546d38999131e)) (q (w 0x166c2d083810b3a 0x139c2b18761056e 0x4240948565080a 0x2f046724381841a) (w 0x1adc1c08b770232 0x4a42db833f0d62 0x5e472240318062 0xcfe0b781690233)))) (q (q (q (w 0x2d821c0c37509f5 0x232208ec429023a 0xc41bd83930fc6 0x92c35e45639706) (w 0x130626088528d7b 0x141a3b0c24b1ec5 0x35dc4cf47b987be 0xdec1ba87b90236)) (q (w 0x15e435b820d02aa 0x5bc339411b8252 0xdd435b811b0ce7 0x4a401885632086) (w 0x31e430e877a8237 0x23bc0b4878b0f22 0x163c1ba88eb11c2 0x4a428686b70702))) (q (q (w 0x46c2be86b70ce6 0xdd409484d32086 0x474106411b8062 0xc408d83930252) (w 0x47427c857c823b 0xdd409484d31726 0x158c018837d06f6 0x50c00340318236)) (q (w 0x26e474a8d968237 0x24a473e892c823b 0xc21c0c881124e 0x2c1a018c1290d6a) (w 0x10b43b044f98d52 0x3a3401845638062 0x92c68c8d868ec3 0x266a3e0c031085a)))))) (q (q (q (q (q (w 0x391c3e089a90ac6 0x10b4354824b1862 0xadc059848d0062 0x17362e68b828ac7) (w 0x4a45c1845b0f21 0x50c2b146a98062 0x187427587d48ac7 0x21544288deb1096)) (q (w 0x20f44268843108e 0x11742b188531066 0x116c2e6858f1fa6 0x1aa401881291706) (w 0x2dd43f48a1e89d7 0x113c21684bb099a 0x4a422d858f1fa6 0x2cb41ad47d58062))) (q (q (w 0x21c442f882d10e6 0x54c42b887910ce 0x116c10682b7029e 0xc40948b8308ba) (w 0x18742748b0c86b7 0x21c443a85c10ca6 0x21dc43c886f10ce 0x116c2c78fd3085a)) (q (w 0x173427580310252 0x107c54144e99706 0x113c35484e9189a 0x4a45c185b70062) (w 0x2ac06244e9841a 0x60c43682e5003a 0x13ac1ad84e90312 0x83415b85cd0faa)))) (q (q (q (w 0xc4094845508ba 0x4a43588b830b6e 0xc421687be803b 0x4a435a801c8307) (w 0xd6e1f0842a803b 0x11f475f8b771751 0x740188129076e 0x3a542b98ab2876f)) (q (w 0x141c1fa83de89d3 0x269c3e0887487bf 0x194c4d444eb90a2 0x13ac26084f90f82) (w 0x217424684c90abe 0x2ddc23183af189a 0x14341fe852b0a62 0xc410682b70252))) (q (q (w 0xedc2c8861f003a 0x1f0422388608983 0xadc45f80070496 0x5a408c839a888f) (w 0x111c055820114c6 0x187c018820d0252 0x21346cd89268233 0x102408c82b71222)) (q (w 0x741ef80308233 0x226409f8d6e87bf 0x4644d488531256 0x1e2c1ef80e901ca) (w 0x2ea4235847708c6 0x10b410681290982 0xedc2c7801d0062 0xc409484e90b22))))) (q (q (q (q (w 0x16e42b14119803a 0x313404b885d1572 0x298c42a813f19e2 0x118c44d83b9075e) (w 0xff4295853116ee 0x74018820d0252 0xebe15b8917129e 0x2d0409f846310a9)) (q (w 0x11dc06480e51136 0x24b41338ba907be 0x74018820d0252 0x245c16689b5129e) (w 0x26dc2c783af056e 0xee62c883b70232 0xebc1dc80e907bd 0x163c2c8801d041a))) (q (q (w 0x1ac43d48119076e 0x16dc5bb41198252 0xebe018812908aa 0xe145ba84770835) (w 0x4a422a844f0b6e 0x46400e83af0062 0x4940748d5c875f 0x2840c188f700b2)) (q (w 0x1e2c66089870b02 0x262c4c788491b5a 0x16842ce8995121a 0x116c22e83af0b36) (w 0xadc0948119080a 0x1ad400e8031041a 0x1b441a9401d8252 0xdb41b58d5e8143)))) (q (q (q (w 0x60e35b86728233 0x2e0c00e8ab30252 0x16dc339420d8ec2 0xc4094845b003a) (w 0xa7404a401d841a 0x72018c0c1018a 0x158200ec1290d62 0x380c4ba40958992)) (q (w 0x25b2094c9ab12c6 0x4a4279820d9fd6 0xa7600e8ac515be 0xade09a812d105d) (w 0x22a44538ba51165 0x7406d84f2875f 0xee64ed879d076f 0x3c0a1efc0af1c81))) (q (q (w 0x409c4a9440981b6 0x111e09c897c8837 0x211418b8e530d79 0x296222ac97f12fa) (w 0x2a845ad44c180fa 0x3a4c455831717f6 0x13264bf896512fa 0xa72274c3371895)) (q (w 0x22a214ec097185e 0x111c45944eb8272 0x157e54a8e0289f3 0x1586454812d1111) (w 0x2d6a2b1c13110ad 0x20442f58e0305de 0x20a450087d70f42 0x742fe83371d56)))))))))) (q (q (q (q (q (q (w 0x16460a388708ae7 0x26342438605192d 0x3cec34f81b911c6 0xc5c68f84e916b6) (w 0xf1c2788acf066e 0x1eac54a87b70ebe 0x742b687ad158a 0x16de18b820c8b3b)) (q (w 0x10dc2dccc371035 0x173600e896f0b6e 0x187600e83371419 0x22d421b85b916b5) (w 0x13e400e83170272 0x22d227cc5650c3a 0x3a1a2dcc96f1576 0x187600e83371ebe))) (q (q (w 0x1624200887d0aa5 0x7464246a99816 0xdec1be854a8d7b 0x17b447384f08da3) (w 0x284c1e381db1e32 0x1d8600e87d1152a 0x13a23cec46b1749 0x7419b848d101e)) (q (w 0x5bc33a47bf9ae6 0x1efc61c817d1c5e 0x50c42247bf8d66 0x2a8a3e0d03710d2) (w 0x48c3eacd95028e 0x187446847e38256 0xc5c3df87e30192 0x2faa3dfc6b70a1a)))) (q (q (q (w 0x23ba3f1c9630f3a 0x2b1464347bf8f7e 0x745ec8a0d1dd2 0x65c39282268fd3) (w 0x180c5a84725803a 0x13ac4b247eb9e1a 0x1624200903c9007 0x272c792480b9816)) (q (w 0x102c5fd480f8eaa 0x1ddc06d861c902f 0x1fac34f481b862e 0x2b1454480dd0cba) (w 0x20a41d7861d0aae 0x22b419b863517b2 0x22ac45b801d1166 0x143440d465d862e))) (q (q (w 0xc5c3f447eb8f7e 0x259445484eb12e6 0xcdc28686b30fd6 0x3ff23f5c7bf0d6e) (w 0x27ec094481b8afe 0x2b7c40b8f429043 0x1aac5ec8acb0e06 0x22e44ba82e9066e)) (q (w 0x260c2868139003a 0x1efc45c89630d6e 0xc5c7e447bf8fd6 0x187618b861c8fd7) (w 0x21322b9c3c70ae5 0x15cc47048178496 0x2f6456287eb0f22 0x7428687bf066e))))) (q (q (q (q (w 0x20f65768c72906f 0x16da424c01d182d 0xcdc28688371046 0xeba41bc01d0f7e) (w 0x30f460f4851876e 0x20da436c01d189e 0xaca3dfc7bf0ce6 0x204241bc2cf0326)) (q (w 0x344243acb5b0ec2 0x376c2f38cbd070e 0x20643bf87d115de 0x2d6c2fe84371022) (w 0x2a847014819878e 0x2a64524488f96b6 0x22d2464c6fb112f 0x21b44d548e59be6))) (q (q (w 0x26645ec8ba515be 0x74621486d803a 0x1efe3df88ee91cf 0x158a47bc9fb1a0d) (w 0x15d43df4563825a 0x132627c84c891f7 0x2ac09180c90c39 0x106c3f444f98296)) (q (w 0x254c19b84f9114e 0x197247ec961062e 0x23f427c861d01b6 0x1394405854f0a1a) (w 0x1efc47d86d1093a 0x51c63a44f991a2 0x744a988650fd6 0x197678e897e8c3b)))) (q (q (q (w 0x19745f4881f10e5 0x745ec8ac50d3e 0x25fc43a897c8fd7 0x1d847dc8fba90eb) (w 0x2a323b0c6350b3a 0x21c421b823f028e 0xc5c43a8761134a 0x17362e689648ec3)) (q (w 0x223c0a68053118d 0x11564bf845512fa 0x16762ce88191f75 0x1edc3af82cb187d) (w 0x269443884370ad6 0x396c45f84550b3a 0xc5c3b087430d1e 0x1acc30e84c90b9a))) (q (q (w 0x202c27c867709ba 0x12ec19b86350a1a 0x7447d87bf0a9e 0x1944529864888ab) (w 0xc5c5ec8ac50d3a 0x132600e83370b16 0x143426490330d71 0x187222ac45511f6)) (q (w 0xc5c3f544c98d66 0x137425d83370a1a 0x115426e84c90d66 0x14343df84bb11f6) (w 0x13e661988b28993 0x19ca2b5c0531aed 0x1154264859d8d66 0x132601f800688ab)))))) (q (q (q (q (q (w 0x25442e6c43712dd 0x21cc09988b48c3b 0x1a3e00e8a0d103e 0x1e6a2dcc5b91349) (w 0x1e746014761878e 0x20823f5c9ab0b16 0x52c05581230192 0x2ef45fd4821803a)) (q (w 0x208243ac01d0272 0xf1c43a88b9066e 0x25d44c189631356 0x207c81989b09043) (w 0xcdc28684e51042 0x260c2a789630976 0x11543df849d0da2 0xcdc5f4482191f6))) (q (q (w 0x12ec28684dd10f2 0x23ec3df89831042 0x224a22ac01d08aa 0x7419b8ba51a0e) (w 0x12cc0578d5e8f7f 0x2f6456f87be9043 0x2bca3dfc01d066e 0x2584443886505b6)) (q (w 0x2e7243ac01d066e 0x11ac45984b3012e 0x2b7c74e87bf1c06 0xcdc41486d317b2) (w 0x4d442048c7803a 0x1ac422a48fb914e 0x25946eb8a0c91fb 0x2fa4432490d803a)))) (q (q (q (w 0x16462c8897c9287 0x251e2868ba511c1 0x37da4a6c6af08a9 0x2544443895d0282) (w 0x254c4aa892f1196 0x400c445495f803a 0x2a244ec897d12e3 0xcdc5ec882915be)) (q (w 0x11ac3df4987803a 0x261e4af89871872 0x26464b28c9d12dd 0x744af8337130e) (w 0x22544df888a930f 0x380c25780d1070e 0x1efc56f878508d6 0xf1c19b8bd91052))) (q (q (w 0x30e42c84999803a 0x1efe3df899908d6 0x1efc444814112c9 0x221a3dfc95f130e) (w 0x257e4a989511dfe 0x253447e850d0f7d 0x31347df89428f7f 0x254c4ab8c3b072e)) (q (w 0x261e00e85490a1a 0x36d41cb8c4d0b21 0x262c4be89a51876 0x14344148ba51512) (w 0x20f4235801d0a92 0xcdc4c385490a8e 0x24366c1890c8b23 0x259461d8397189a))))) (q (q (q (q (w 0xcdc286859112d2 0x1efc2a4894d11fa 0x251c466459188aa 0x162c410846b066e) (w 0x164646882e90b22 0x25f444584e31155 0x231c5ec902315be 0x25723dfc01d066e)) (q (w 0x232c443841b1bee 0x744a98955125e 0x222c09688aa9043 0x1efc41048c7a046) (w 0x1efc4c889508f7f 0xcdc286894d118e 0x1efe00e859111fa 0x25f47498bfb1155))) (q (q (w 0x12cc0568d5e9043 0xcdc428494788d6 0x2b42c58d5e90a3 0x214423584b3107a) (w 0x2b7c544882113b2 0xba419b8bd91052 0xedc27c4987803a 0x14344c344f9803a)) (q (w 0x261e22a85470a92 0x20f423589fb09f1 0x151c2a483370a1a 0x251c7de44f9803a) (w 0x2f6456f882110a2 0x162c00e82e9066e 0x14344c3841b09f2 0x1efc2c888fd08aa)))) (q (q (w 0x13ac64e44f9929a 0x13e44a8896512de 0x143447e8591129a 0x2082275c01d066e) (w 0x13e600e833713f6 0x3e2c5ee807d0e8d 0x151e00e8315066e 0x21d22c8c6a51815)) (q (w 0x1efe00e8f611966 0xa2403c82cd15ed 0x7dc07a8d0706aa 0x275c37a8adf0ebe) (w 0x2f64355874717ea 0x260444580d1062a 0x18d428688fd12ee 0x3cc01d066e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,1179664),(14,95),(24,65289816399338940839149704),(28,100949106390483070995275783),(50,114910240563337),(52,53198934889711963091353740),(60,337600487768895249106292402672294972317728),(64,282270278373146871828672757766),(67,127242468005662085500534803),(74,85772108693537),(80,1661862351387164720),(112,1825580289944514897476308764278790),(123,212523165492200682788326650029407069528578917757329434),(131,544757697290793403921059741836),(140,133603750527158),(141,9663946777),(142,73450766964291902237212876),(148,856730678146176996341057290266),(158,1053962173465305238),(175,35),(180,1589415),(181,1589419),(182,102266997989527),(183,227),(187,14905419600110310195234),(188,1589417),(189,1589421),(190,1589429),(193,138554237526210),(195,96217938993297),(197,107214464712872),(202,170157800717126471842226497721177003540511),(206,10846928735012546469894),(207,10847144907794660253702),(208,10847144912192706764806),(210,1121523315976298665),(211,8929264587446643253417),(213,1040455772025569454),(214,73450729886136926427529384),(215,126456052383911),(219,7302553858654636807934968194465862),(224,96218677321870),(230,109963579097225),(231,87421443252270),(233,91276187042908412123127846),(240,10994520702001000833034),(241,10994736874783114616842),(242,10994736881380184383498),(247,102266259734699),(248,128654538801323),(249,128655344107691),(250,128655344124075),(256,123708346933398),(259,128654740144299),(262,940906974040123966614305194044),(264,9298240006267967250602),(265,5111711970866114490478215791067284),(277,792729752825061391),(279,792729752825872427),(297,824254950418817166),(310,11289668611578937106450),(311,11289920813158069854226),(312,11289920815357093109778),(313,6899906535768945041562),(316,102266796671155),(317,133053122248883),(318,37782400260703023943385119),(328,126034796609696959604080660),(330,103916131229862),(331,7969822202790015107225),(333,4612194976866287083552),(334,567632863574350308616118865063818654072855),(337,1135043461982617789),(347,85771570913311),(349,828762946816860199),(366,614054529363309102598229131288),(377,11584825526706189451290),(378,1414163272303001642),(379,1414163272303001626),(380,1414163272302936090),(381,1414162721943142426),(396,11585118260682304167978),(405,1139513522210095258),(407,9335106450275016491162),(415,136355549864130),(416,94905289007684416478355482),(417,10551947470165694996494),(429,8634058125027982229646),(430,67),(431,30226244894692669781499910),(432,262473514573395310948597170186),(434,29922832695026112912244742),(441,14794739153262386675778),(448,940910601039015830519781490746),(455,1468216364308684806),(456,1468229558448218118),(461,126457663258823),(471,579421832443497143635309740062),(472,1026942225169875094),(475,12765561280206010277919),(476,27808651527885493341773846),(477,128657693171867),(478,1094503917571219657),(484,2028466290842674116885172300431366),(487,12175256455500821782538),(488,12175328513094859710474),(489,12175328519691929477130),(494,119860593524939),(495,8486475164689026703519),(496,128657491853515),(497,128657491869899),(504,37782510954694209008238621),(511,1135039063399211180),(516,240188780772735488333504053279),(525,1008919576832491553),(544,1843312),(547,1053965465220816927),(554,76171292748756839090896955),(555,72846193301955953345216706),(556,8412670175645416308881),(561,8412728724089973784721),(569,1522266157712302098),(570,1801502528748806162),(575,133055538430163),(582,136351656902713),(588,1135041812513841332),(591,1094503917571219669),(593,8966171583096624423118),(594,73752592536779443454320793),(595,1058448728715903022),(600,118761349890119),(608,282280554095039643588122443799),(612,79170139185167),(620,1121521666105114818),(623,8412728726838417309849),(625,104576031414278396255133725),(628,1441220604195176480),(629,5030639291295021850192385484013627),(636,4746638510286148668743993822765115),(637,138555110088898),(638,113811198697502),(644,986403780672307293),(655,123314123386407213708361757),(657,8634058061797673951294),(665,1139532216458084546),(667,1139539913039519898),(670,9335079445721964552386),(672,8302030241399103266870),(675,20106601917387534818968831903005909018),(679,1135030266232520860),(680,106389641527148872540094481),(683,4612208489316584243260),(684,4549806655356813774617112663118893514687528970),(685,240188175866973202366140203030),(686,57491443542417847953778846112267059206),(687,15237492540627860709402),(688,981871590655082529),(689,85772107784223),(693,106664373248145),(697,37783101309053563839307835),(699,11437526324480443850790),(705,194620672491619),(706,194621209362531),(707,194621209395299),(709,15705358563),(710,16242229475),(711,16242262243),(712,626471110792954175489398390978),(718,138555177132226),(731,940906974040123966614305194043),(732,7018308004812538888719964559761467),(742,8855418993431705952335),(743,13282160193960348811304),(744,13282196222757367775272),(745,13282196226605859799080),(748,136904701657289),(750,1080992019110232231),(751,1117024664621220008),(773,277331515939561726010775109666),(774,307042076882487431396084695084),(775,13429788193594314162220),(776,76473450479738993033724076),(777,1085496717511073962),(778,1139539912234213546),(779,1139539913509134509),(780,1135039063399415980),(781,1135037413930393772),(782,8855419053355559501905),(814,8855491120847081283680),(815,37783396502000237560561704),(817,13724918087124272185396),(818,931043344219167655751412285492),(819,921139219441970303187357696050),(820,1139547611231699122),(822,1121529913046163637),(823,139104530112690),(824,1139544311555645621),(825,138554573152450),(826,9298276039463032750258),(836,9298253512116429856951),(839,594258977035104407958980255806),(851,76473524203656097062863002),(852,5111768930012228935185204367605916),(853,28991799358),(861,14351864145614343323654),(862,68723436552224),(863,14499438098204019736582),(864,297135835857880420980431011864),(865,14647012050793696149510),(866,14315123789751604543522),(867,2312442300355490579888528234397714),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3449143),(872,1135030266232520905),(873,3514655),(874,3547451),(875,309517654286876930768894509116),(877,3186959),(880,3481873),(881,14499591230488700059682),(886,3514649),(887,3547417),(888,3186971),(889,1906700021514556485133593624100878),(891,3514653),(892,3023135),(895,195616893917576365164294520846),(896,18740564079058765050282010),(897,3547423),(898,14647165183078376472610),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,3187015),(903,1058448728716075162),(904,3186983),(907,3186987),(910,3350827),(911,3383599),(912,11806479189566281744401),(914,3800308532600788828174),(916,3547439),(918,2271877479334687806636249575604240),(919,3186995),(922,3350835),(923,3219787),(924,3383607),(926,16624574905800796888285198),(928,3547447),(929,1425454),(930,1117015865104793657),(931,423371354281492506),(932,15638012054),(934,13872496542762679066649),(935,2515266397298923014271456770277404),(936,3350845),(937,101),(943,3547457),(944,109412398870107956041179215),(945,2028448957264014187361744988487686),(946,14647165200672710262850),(947,3285329),(948,3318091),(949,14942313105852063088706),(950,15052993570294320398402),(951,3318099),(954,3187019),(955,1294366),(956,12212194965348715659298),(957,1884262),(959,3383631),(961,3481935),(962,3514703),(965,1982578),(967,3187027),(968,1966192),(970,1277980),(973,13356005721448725102666),(974,7785007934849201856574),(976,3514715),(977,2515266406971510306941989988876316),(979,10551974509357457203214),(980,229),(985,34156139337732942140399648),(986,136355885326525),(988,8634067138824441004186),(991,3858366515679627770134137968923940817763524640),(992,123155504037921),(993,3449191),(994,3481959),(1000,3383659),(1001,3416427),(1002,123155973857313),(1003,3481963),(1007,517249969260297448407461202620828797698114),(1008,307042983687456028022492430370),(1009,343042845542695353640822852927312016138302),(1012,309521583406471126811574272031),(1013,343045836853380262709939699123293732331582),(1014,11806195462790361382941),(1017,3383667),(1018,1117021357562339383),(1019,3449203),(1023,2329668603827925542803029412029136331589442111276283396130),(1025,1008926173902356513),(1026,3088737),(1027,2454431560583041301546289728946210),(1029,5111768930012228948697653322563778),(1030,1053945129088696474),(1031,97019654687312215718232095),(1033,37783101309054663417905212),(1034,37783101309054662612598832),(1035,1053921485226065969),(1036,4685546137609459657245335354990652),(1037,9298276039462697451619),(1039,4169401060405654708286),(1041,25569247294),(1042,28186492990),(1043,28454928446),(1044,28723363902),(1045,34156139261155254525624352),(1050,936862535503691847),(1051,93696215596104448922165270),(1054,73450766910244858015350978),(1060,309519165923766794971811274812),(1070,1245208),(1078,23021416411160680931764887186919375017833946275902),(1086,133605831188693),(1095,309519165923766794971609792538),(1099,1032515439619671655611281924127),(1103,133605831123122),(1111,125904685375521),(1117,1499286),(1119,1490998),(1121,15503917263),(1123,123155906789409),(1124,710651029405472784137509625887),(1126,1687630),(1128,1785946),(1130,113808983597131),(1131,15089999657227509891106),(1132,37783101295536165739692064),(1134,896342341883292443312474710090),(1136,1917034),(1138,8855491084563197567006),(1139,1022603758613384357447966777418),(1141,2031736),(1143,2064508),(1144,8633787858466026315806),(1147,28413151371725998391779357),(1148,131953073455153),(1149,927828394321231905),(1158,614085967374912052196962680894),(1181,544987235649716256),(1185,510077238945813768415144951870),(1190,73451135867647628609601595),(1199,856722215075089812891990868027),(1208,7018268367153132817647363280199739),(1244,133605361385670),(1245,13429788191944845393964),(1246,11437733460926311882774),(1247,12322934001327489499206),(1248,69519986681169839070625824),(1249,196819561537571),(1250,1026942225639678146),(1251,91276186993368266130579473),(1253,3383583),(1254,2629919),(1255,1040432130981970062),(1256,9150621011627119288416),(1257,9150621011629736509529),(1258,69518842983037269615321177),(1259,423372453860212768),(1260,7140022271288023457882377219178528),(1261,10551947470165694996502),(1262,708176663915671796788658708502),(1263,1058459725644046478),(1264,1589804757080735776),(1265,1292567181674283040),(1266,102816283074587),(1267,3449209),(1268,36574175471422334178689049),(1270,8264979067335235330075),(1271,37783101309056862575353898),(1272,1026940025743884441),(1273,299616551934922587820161171488),(1274,1585320401054597151),(1276,2892063),(1278,28413114347620815381717014),(1279,3468267126628559273998),(1280,27716730942),(1281,36574286196931022201487422),(1282,3088695),(1283,423370803921633306),(1284,240186966941153587736965496854),(1285,37782510941179012079419423),(1286,3579091739248066805792),(1287,3579091737048506679328),(1288,13960339651),(1289,3383611),(1290,8855148803293056737310),(1291,12215107647),(1292,594245071879327059109264850984),(1293,4464634535077439062072),(1294,34760565381074805980643366),(1295,1013429227398725752),(1296,15839617219),(1297,74962256293719262832951494),(1298,133605428519114),(1299,1040456872140914830),(1301,2547999),(1302,37783101309060161110409278),(1303,36574175471425634928410672),(1304,1058448728514674830),(1305,2515288693821595256373964144181282),(1306,91277699689437103546294314),(1307,309519165923712734181814820878),(1308,1094478076094898346),(1309,1441214006924009504),(1310,96768164479022),(1311,1080949679992578107),(1312,792347517355601882278124781600),(1313,101167351095319),(1314,12483739711),(1315,12322934001327489499150),(1317,11142315338119512449038),(1318,123154966257695),(1319,111225640025567413313937456),(1320,8356652372349728772538716555444256),(1321,1589427),(1322,1040455222873432206),(1323,1013406134097330321),(1325,136903023099982),(1326,1396182408629731366),(1327,1441220604195176496),(1328,9298276039463032791218),(1329,14027399318),(1331,896344759033901351275193958474),(1332,10551974489564368805902),(1333,1053944579131490446),(1334,2629947),(1335,37782510797050629058805791),(1337,232747236229651964539936358414),(1338,2028478672963555933725056765018140),(1339,1044962122311065775),(1340,132506184548448),(1341,1139543212648317130),(1342,28411970586423007132172302),(1343,3121505),(1344,87421711761561),(1345,123705729687694),(1346,7416311780993062305928),(1347,1441184870067208224),(1348,3514721),(1349,2892097),(1350,37782510941179011878223904),(1351,29319808793398229755731982),(1352,3121473),(1354,3383643),(1355,2892123),(1356,3416379),(1357,2580767),(1358,1523770),(1359,86322065391674),(1361,1835104),(1363,127007553347786),(1364,626466576730749234180510990490),(1365,3481903),(1366,1693419988130242616),(1367,579393721486876025016562384936),(1368,116561924391106),(1369,14765744323),(1371,2629943),(1374,3800452647788931833870),(1376,1040432131183337622),(1377,76472970792326687394119834),(1378,3416445),(1379,932341891634380959),(1380,14315123807345938333762),(1381,3579091739247529934880),(1382,1040438178900009135),(1384,8634085096041432768608),(1385,102815008776282),(1386,1597590),(1387,1491007),(1388,1062978718233223343),(1389,2213825487468333629454),(1390,2892111),(1391,3416411),(1392,114363102470286),(1393,108203104070562660382826534),(1394,138548934582331),(1395,15503745190),(1396,13208413754460270542886),(1397,28411823012470417455759374),(1398,16309330130),(1399,3481969),(1400,1135030266030686301),(1404,423369154452783121),(1405,10067058759),(1406,716158662750707862),(1407,136351858475181),(1408,14497112214),(1409,127008761258178),(1410,37783211921947516931080224),(1412,8486484158686758821927),(1413,3121515),(1416,3039543),(1417,4464580491881910616120),(1418,113812742193233),(1420,2028404386284037923462673126735878),(1421,2028404384168011861222355525255174),(1422,2170465435547780508135207559380998),(1423,13872496542212319518776),(1424,87421510336535),(1425,9298275992726473170974),(1426,3416435),(1427,91277847263391892178780174),(1428,13651153631026661179442),(1429,145657470096019569166547312004427082432546),(1430,136349642858551),(1431,9150639005139001606187),(1432,8892357580805304344770),(1433,13872514559911175979064),(1434,13208332681418425950255),(1435,1418702609883824188),(1436,1058466322848465038),(1437,11806461176817576706080),(1439,1139543212648317098),(1441,136352528539703),(1442,13651113095330943262770),(1443,842269349196808334),(1444,11585073225236054728730),(1445,8486511180284925698087),(1446,3948026603128125538351),(1447,14698438810),(1448,34458075586179676921987090),(1449,9298086821201158496334),(1450,262466865186225991416331452422),(1451,113810124955694),(1452,131951059410991),(1453,14020088508102268911676),(1454,73450656270311162935525526),(1455,118761148981398),(1456,123708951306390),(1457,13577366650333239574576),(1458,127007486197902),(1462,2028374673607142817089751238328326),(1464,14094508182),(1465,120410617782426),(1466,1026944424662892738),(1467,8412728729038447247554),(1468,1013431422864801934),(1469,1914089222441615402),(1470,12765709902292852490266),(1471,932356186829086879),(1472,1085491219147604166),(1474,1042418959786412277014991396902),(1475,1094477526070509718),(1476,1094477526070542490),(1477,29319919527920163071852573),(1478,1657391190910009385),(1479,133605361385622),(1480,120960976576539),(1482,1013430326775750810),(1483,6715263390866586460175),(1484,1080957378722119729),(1485,1094498968359362743),(1487,309513421755047010233657466894),(1488,37783396492988639521259576),(1489,3468402267056396288026),(1490,3948017612972844769342),(1491,4612122917624525439038),(1493,232749654376493142173167067150),(1494,11806479191216153165853),(1495,7505387856700126030729720984199195),(1496,62871485144761566481203340),(1497,8412665670396320243912),(1498,515043509127709532471063355532),(1499,127007687565462),(1500,4612122917624927993888),(1501,16711950531),(1503,29319845736440270149648410),(1504,8412728727938801459403),(1505,1139539913509396685),(1506,1139539913509298381),(1507,716156463458951310),(1508,932332544308986001),(1509,1099011914909311159),(1510,13577312604388663763017),(1511,986376289995956366),(1512,113810125037713),(1513,133604756594739),(1514,13577312604388730871887),(1515,12987052816778052313120),(1516,27918057534),(1517,37782510954694209008042013),(1518,3468267126628559306774),(1519,4612208495364099768382),(1520,1855551773738893372),(1521,87421510402081),(1522,1094503917571096749),(1523,3468267139824309649430),(1525,8486475166888452751554),(1526,136352462463135),(1527,104576695564622343550132250),(1528,13208413754460270772294),(1529,936862535235256395),(1530,423371354281426970),(1531,94904624852840169098043423),(1532,1612413468148555846),(1533,12765561280205473407007),(1534,74961665912330613857763511),(1535,12765845008632473411666),(1536,100948885029553636389298190),(1537,9298276039463033012434),(1538,2515288693821595292415957181939761),(1539,299616552193190518950048956448),(1540,69521536622056530020729026),(1541,601710194387062244390360170690),(1542,1697891148406128672),(1544,86441110967250403264249873),(1545,11806425144171730042905),(1546,1950092727538876448),(1548,423372453860278304),(1549,114852565067372739238002739),(1550,9298240006267967611082),(1552,9298240006267967471818),(1553,14496096279),(1554,2271889873848535090615370251567138),(1556,13577366650333239771216),(1557,120410079993883),(1560,34155991687202664580775968),(1562,827042477460491789297842208840),(1564,118761349963929),(1565,9335079443521531822237),(1567,11806353090426855424025),(1568,14020088509751939129436),(1570,1089990971088339142),(1571,132506655146185),(1572,1666456668710273139),(1574,8412634140800210690201),(1576,9298275989428407902297),(1577,127008090169494),(1578,62476231120297846563851675032787419202),(1579,139104530219221),(1580,118760544854169),(1581,127558852616358),(1582,12322848430735546228806),(1583,67963555842068352477073370509482319890),(1584,1378133375638200343),(1585,111838108835827811588194388),(1587,1085496717980950733),(1588,6775141880085588885621298107613254),(1589,4103505916690493054526937070523963172245274690),(1590,15503843522),(1591,1630361895557636173),(1592,13318999609771288756258),(1595,114852565094406983399596124),(1596,127008761258150),(1597,14094483479),(1598,1089973926376063130),(1599,111234457600773039487164461),(1600,1855517135095595040),(1601,127558852821063),(1604,4237577169922119083631047376055497164075794466),(1605,9298240006265349996719),(1606,34155733486838174024327200),(1607,1089998118048170185),(1608,14496194583),(1609,120960977158219),(1610,1094490720478625975),(1612,8412710713539151020189),(1613,2150183021712667094620374800023562),(1615,13651113095329265180691),(1616,87971601793039),(1617,1089973376687325334),(1618,1121523315976560841),(1619,8597223188622178967702),(1620,1441220604195110944),(1621,8929070911221921120426),(1622,247605539200129040543652315146),(1623,4280162592940142247998),(1624,911193692718559914615343013959),(1626,108861718208595),(1627,129758144053347),(1628,87971601760283),(1629,71032804604059206437519502),(1630,111225787599529900205940815),(1631,932332544577454225),(1632,127558852821199),(1633,1058466323519676623),(1634,1058470170803519662),(1635,163425616307353245215308726278),(1636,1121523865060548665),(1637,8412701696994047139994),(1638,13651153627726985224245),(1639,14020088512500852293692),(1640,299616551934922590019721297952),(1641,34154183757651457591156758),(1642,8265136760399987286172),(1643,15089945614031377539106),(1644,13208413748962376736809),(1645,114363101986891),(1647,932332544376094766),(1648,297140974714950986839901093940),(1649,517249969341432039186687935647780430217282),(1651,1058460275534569670),(1652,129207784546474),(1653,1338782651207984607975840436797446),(1654,1630397080533745738),(1655,28723388447),(1657,13355924648406880313355),(1658,133055538471123),(1659,9150666051479267909830),(1660,299615645240557876847072182304),(1661,1589832797848731696),(1662,309521584070535899066608844832),(1663,106665245892762),(1664,1094495120471482569),(1665,118761350357193),(1666,2535600817311215543840439949131810),(1667,104575551798932480008347677),(1668,931005871208383140415272714336),(1669,2150183023526277184971203076702218),(1670,9297978754050212732982),(1671,57128644878783260614418486),(1673,14020088505352482938909),(1674,2089335797133173826439968242941962),(1675,139100435710006),(1677,123615100291544634567647238),(1678,11806479223652149010464),(1679,114859759342597480827494432),(1680,14315123789751940145186),(1681,122407096840658888262115334),(1682,8412728729037172129949),(1683,1441184319908610073),(1684,14905419600110645796898),(1685,986403780672577695),(1686,102816485294234),(1687,132503365746742),(1688,1085463728873414798),(1689,1058449279075868826),(1690,139100435644470),(1691,1035927981598785678),(1692,1044962122311000233),(1693,1013397337870123150),(1694,1013412731167154318),(1695,936862535235526815),(1696,8634058125027915120782),(1697,8670987648019868377263),(1698,128106460790951),(1699,63145469517485573163278127267844948048),(1700,1040428282691272873),(1701,6369300612288459074867893543829551),(1702,69823878752919380542677186),(1703,1008925625757204537),(1704,139098825031710),(1705,788223402808057895),(1706,1121523865061097589),(1708,1135011021960126620),(1711,1094498968359354550),(1712,1121496924475826326),(1713,14020088509751536091181),(1714,13893132430),(1715,126457931743382),(1716,133605831172274),(1717,1094498968963334326),(1718,16616688737389691836617105506075492358),(1720,37783101309056310470508561),(1721,1499295),(1722,1040432681274695830),(1723,13020553358),(1724,113812541137055),(1726,13892968607),(1727,927828394320977935),(1730,1441184319573041169),(1732,1017933924792713330),(1733,120409006981234),(1734,1040455772629549230),(1735,127008761307302),(1736,1058470171944542378),(1737,1612398074918617126),(1738,10671546392),(1740,13577312602188029493265),(1742,11031603344631304355874),(1743,355810211233259542),(1744,11437499272096421175334),(1745,1878064824006098994),(1746,3468267135425726201894),(1747,15369625702),(1748,1008892086827352125),(1749,1026940026213752974),(1751,842261101920100502),(1752,7600896314770914394139),(1753,8855274911783164182555),(1754,12987016787981905813536),(1755,563001634427650090),(1756,436900844592824345),(1757,986391134678106271),(1758,106664440488106),(1759,13020561583),(1760,115459392479321),(1762,133055739748507),(1763,1294399),(1764,1094503917571063974),(1765,127008760971335),(1766,1080977169931051089),(1767,1135026963334570077),(1768,15101091964),(1769,1400982),(1770,9150593952648576835612),(1771,9150566928848098377817),(1772,3367551376800435427685103380448792050972033058),(1773,12322906976431257542726),(1774,96217938911248),(1775,1053962723422486682),(1776,120409074000031),(1777,63),(1779,9298248997517256466510),(1782,8486321992267675230262),(1783,119858981978175),(1784,1135028616763613340),(1786,972892980448051352),(1787,18777373921611082607538077996043993117),(1788,13577348635934797389872),(1789,13577348635934797389871),(1790,12064621012759039246370),(1791,436899747295846425),(1792,8043492043707663343646),(1793,12765628834750780792858),(1794,990912328639144093),(1795,73148498570862451714801864),(1797,9298140884736309698590),(1798,76171477315281164491440278),(1799,132501755133982),(1800,2515308503280075520234416035397666),(1801,1040455772025569327),(1802,1058466322915647630),(1803,1013423729169260689),(1804,98968060395688),(1805,1080981022584717456),(1806,9298212923638247186507),(1807,8892344068353730928655),(1808,123155906691105),(1809,8855364996965891448886),(1810,8412728729038447386818),(1811,7600878300365559554063),(1812,1728679),(1813,113809185431598),(1814,113809185431582),(1816,8634067138824709456076),(1817,1582191371073917348503010435743750),(1818,564568668109027014758045581457),(1819,120410617364573),(1820,13208386729564038815782),(1822,58491143595840572172175143682689450016),(1823,119860794867915),(1825,309519165923789313519502458912),(1826,9150666051479267508390),(1827,9298276032309361516649),(1828,936862535235526801),(1829,47524079486250547640262190856686264342),(1830,1040432681274720431),(1831,297137347494716228791800496162),(1832,13020627127),(1833,8265069165717538734161),(1835,41875712504042078660083253263066447928),(1836,9150639029324163661929),(1838,13087727775),(1839,13355924648408021327914),(1840,101167352135833),(1841,76171477315281164759933111),(1842,623996742166819330510323900585),(1843,70730278001253669131616450),(1844,8412728729038312980637),(1845,1657386792527921199),(1848,98967590600871),(1849,247606446115881703097323814922),(1850,9150404784419448447030),(1852,13872496542763753201720),(1853,1012654900665982928595003260938),(1854,14020088508102268911645),(1855,16644587703),(1856,9335169515515353694236),(1857,111833718681875605451677746),(1858,37783396492988639789695036),(1860,11437499272096421175318),(1863,8486430115490425069607),(1864,981870484633411611),(1865,8265123242997524987979),(1866,1769667),(1867,8633913996085943459883),(1868,554653358258817627955743113248),(1869,123159933321309),(1870,711654509138894875),(1871,69518842685763405895426071),(1872,1878060425422651434),(1873,126034464712438064106168349),(1874,896331460222980056011221336171),(1875,9150620988537844391975),(1876,1094500068474699926),(1877,28454928443),(1878,27586958531725566733702461551460960173513735553030),(1879,11806425148020893278240),(1880,1657386792259280913),(1881,1441184869798633497),(1882,8265069139324829949967),(1883,23878056036510077672480790),(1884,3468240113277132259345),(1885,10603716655),(1886,1080965627274182828),(1887,138555110088899),(1888,1099011913835569335),(1889,122408351372412926619615298),(1891,511805285337479961771746383858466466177058),(1892,6126025544605040431963892701560870),(1893,123315045737123898500644930),(1894,2434178864865948503441732438204450),(1895,10847144907794660253719),(1896,932347937874485393),(1897,74962256293718161173700783),(1898,873801694353547421),(1899,888878731603387024313650970672),(1900,8670956117324985655441),(1901,109415461452963107158966287),(1902,788217906391629969),(1903,2069053383298060412922936460328966),(1904,1914089222441812010),(1905,106390084321065885076029457),(1906,20771641885508748052392930660361502754),(1907,117570471193471488694116358),(1908,53330340937759),(1909,1116992772810154000),(1910,1085496716705767594),(1911,13208337187768711716937),(1912,63145347823023719496319548222385512474),(1913,96768768655375),(1914,1396207701826396210),(1915,117570471175457090184601610),(1916,470969739345992489385703566724623493185554),(1917,18777373921608059924081185396179214370),(1918,96768768688167),(1920,10884029392041627942946),(1922,891425031574052344718489354278),(1923,6288294709540321106910483858055195),(1924,16616688732437931716369072554770653190),(1925,108211921663782136115421222),(1926,12987052816778924777545),(1927,1824007332746125330),(1928,1855517135364096048),(1929,4125806661722910743014263376384913609589063714),(1930,549957784193497929607120731413282958934050),(1931,122406174417886809864421391),(1933,7505115550093248009750285254524978),(1935,20605488376131206670254114306051637282),(1936,1010267275345448851108805279782),(1937,487304290122605574901487157182466651111458),(1938,86441553765684210439553055),(1939,27716730939),(1940,2028404384168196360188290884845583),(1942,1116992773615460380),(1943,9298276025712023183453),(1944,11806461172968749006865),(1945,3288653839),(1946,11806461176816637050897),(1947,1441182120080048145),(1948,2515266397298923009767857142906908),(1949,14020088509750865256508),(1950,927827293534535741),(1951,117269494108169190139822114),(1952,14955417426364607916704153666395979791),(1953,708177872841491411418101317646),(1954,842269349196734606),(1955,539769060099315557196938428422),(1956,708130115142863273691581767702),(1957,4169387533112218869792),(1958,98967590625448),(1959,792356585258722878209776803872),(1960,9298140877039728304144),(1961,1135039057962598461),(1962,8855419025868774957083),(1964,842272097908883610),(1965,539779337260333621221463228444),(1966,123617277286604795088936994),(1970,101167351930931),(1971,15571148995),(1972,29319919523410516331724826),(1973,138544975421531),(1974,792357796324418848584519508000),(1975,2535548817784198423396314847182882),(1976,1135043456009175101),(1977,6863008500583537827867),(1978,66498483964537087903039633),(1979,534850550051491076043279876240),(1980,1040455771824242862),(1981,127006680727726),(1982,14462490561363849658374),(1983,2434178864865653283477311055216692),(1984,4464621024276342235168),(1985,16949685320931284633034605010952142854),(1986,544759510679549847462653173900),(1987,4243174508307478405146),(1988,6604614473612960137271),(1990,8855491110951476633678),(1991,1117005969499996217),(1992,16643465271),(1993,16644489273),(1994,1135043453861175351),(1995,927827291655487521),(1996,539769061058762446553242501160),(1997,9298212975316300472413),(1998,936862535504150543),(1999,932356186828316687),(2000,104576031436796394391986205),(2001,12765628834200420605963),(2002,98967926169768),(2003,7018293135022669957784852675117087),(2004,108203104088588605979025455),(2005,931005871798913197877985361976),(2006,931005871798895159290219675704),(2007,8855491099955487432747),(2008,9298140900131283918875),(2009,115462009700441),(2010,7600896314764337471503),(2011,10551974491763392094230),(2013,1080947480969617441),(2014,86871619936289),(2015,9150512885652569923662),(2016,9150422813660022513722),(2017,59485062437019639940388342522091995207),(2018,9298086840441269624910),(2019,9298240005716868702286),(2020,940910601039015841510602686524),(2021,1382810917918279476257669451221791443729760288),(2022,34155733495850322625019936),(2024,9298212957725321977899),(2025,1117024664487215311),(2026,68917073739271363154796738),(2027,47524322924691855586246767918727815190),(2028,36574175471425635465281592),(2029,8412692695292820635790),(2030,8670987648569691291822),(2032,111225787599529899735777297),(2033,37783212016547850399481918),(2034,1058470172011749578),(2036,8855139796093801996316),(2038,12282159134),(2040,74962256293718160435437736),(2041,127005942538415),(2042,16644833463),(2043,11584825526706189361181),(2044,11585118260681968443421),(2045,10067058771),(2047,932352336927637648),(2048,9150566911255912357917),(2050,11142342361366476963878),(2051,788217355561607201),(2052,10201341985),(2053,138551485767836),(2054,837753100084658209),(2055,1499289),(2056,10603995169),(2057,1135043461848195255),(2058,788217356233130129),(2059,594273484993769267615878619217),(2060,106664373305486),(2061,1139517370903290013),(2062,1499159),(2063,102815008776220),(2064,13020618809),(2066,106665178710170),(2068,1139531116342124698),(2069,16644497505),(2070,1089997568292274326),(2071,203417369329699),(2072,132503634411578),(2073,1117026314425819330),(2074,126457663250569),(2076,10469777441),(2077,109412029908202684592807978),(2079,1085481321395208337),(2080,1085481322938507406),(2082,927825091356794911),(2083,1013429227063132302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577927,get4 s2577927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc04b89fd0eed 0x2f6456f84f308d6 0xa2600e8e9d066e 0x1abc4bf89d11d8d) (w 0xcdc1aa83590622 0x260446989770d26 0xb1472887448deb 0x28043af88010dea)) (q (w 0xcdc31a85910d56 0x7422a854509d6 0x315c2a6407980f2 0x1bd660585890802) (w 0x1e4410c6b112c9 0x1abc44a407988aa 0x2a243df8d071b6a 0x11ac5ec882915be))) (q (q (w 0x7419b850d17d6 0x21461bd8cd48f7f 0x2a243578db512dd 0xc5416683550eba) (w 0x25444b98889120e 0xcdc28683df0f7e 0x115427586f510a2 0x151a3dfc0790aca)) (q (w 0x25cc44488a91d22 0xa244998967119e 0xa2603c850d0f7e 0x166c2d082790c91) (w 0x6261ef8c3b0312 0x3fc57f8ebd00e1 0x35cc542856b018a 0x37340a580ab0036)))) (q (q (q (w 0x10b454486af13b2 0x742868acb1052 0xba419b85910312 0x1154144807909d6) (w 0x52e2c8845480e3 0x9e600e83370811 0xa2645384371169 0xcdc56586af04f2)) (q (w 0x1abc2e64279803a 0x7419b850d1596 0x102616a86c487bf 0x143413c83df12a1) (w 0x1c603c807108aa 0x7419b88f71115 0x2fac23586b100f3 0x1ac442842798a1a))) (q (q (w 0x13ac22a859104f2 0x28bc2068ae884f3 0x242411f8abd032e 0x1f0c2b58d730e86) (w 0xf7e00e8337104a 0x2b41c38bf91abd 0x11ac43484b3095e 0xf7c45583b70262)) (q (w 0x25fc4e88eb1108a 0x1f943d087c30d5e 0x25ec5008829104a 0x15144a989810296) (w 0xba419b850d04f2 0x7403884eb08aa 0x18ba0a5c4551042 0x170425e8bd5180a))))) (q (q (q (q (w 0x22447868437103e 0x22644468883112a 0x1f943d08d0712be 0xcdc50088290f56) (w 0x222213cc01d0aca 0x15341f282790282 0x21445f5846b092e 0x1a4c28686af0b22)) (q (w 0x115427580710bc2 0x62213cc14b0aca 0x30ec2cf88af1816 0xf7e11f83528313) (w 0xed407c80c110b9 0x4ac6ca84b70246 0x9e41748189028e 0x115427580710296))) (q (q (w 0x1ab4038814b2022 0x37fc432407188aa 0x1e744c540f9920a 0x254a0a5c95715da) (w 0x14f456f897d12e2 0xcdc286814b17b2 0x62622a8071003a 0x3e5c40f81411129)) (q (w 0x62413cc01d141a 0x253425d83370a1a 0x2f4c3a3418980e2 0x34418a846b1406) (w 0x222c4bf807912f6 0x9e400e83371302 0xcdc28681890dea 0x11542ba894d0976)))) (q (q (q (w 0x35d44e0407980e2 0xb141668907015a 0x1edc3a1875f06aa 0xc545c5856d047e) (w 0x2594444896f0282 0x2144272807912e6 0x12ec19b850d0aea 0x744a68071093a)) (q (w 0x9645f3890880f3 0xec43258097015e 0x2e9450d846b0ca2 0x25e419b850d09f2) (w 0xb6c00e897d12a6 0x25ea0c4c98110d2 0xb6c0c483bd1fb2 0x25fc61d89f110d2))) (q (q (w 0x12ec19b89791302 0x15242a2894d00e2 0x62600e845500f2 0x28347dd881f1285) (w 0x263a275c01d0976 0x13ac4f88957103e 0xcdc28681890976 0x1e42a4894d00e2)) (q (w 0x27c4486418988aa 0x15240c4896912ca 0xcdc28680790a8a 0x1154356807108aa) (w 0x3afc5dd854a80e3 0x191c350837706f2 0x1c403cc36d06d6 0x26a427188b680e3)))))) (q (q (q (q (q (w 0x24ec54a89611132 0x12341ac85410eaa 0x2f620c4c01d0a1a 0x1adc2a744559d46) (w 0x300c2bf876089d7 0x2124408846b0fa2 0x220449483250702 0xe0648d8927125a)) (q (w 0x13e600e848d1831 0x3d4c2a08f811ee1 0x4ec42e453d803a 0x4ec43d45478f2a) (w 0x224a2a4c56310b2 0x13cc0668887174a 0x285c1d78bd915be 0xc944774563803a))) (q (q (w 0x13e41878cff203e 0x258a2b5cd7315ae 0x115445c45919e7a 0x167e00e83251356) (w 0xf1c2fe8ea117b1 0x16442cf889b1126 0x8dc3a18dbd03a2 0x13e40c4853d1ea6)) (q (w 0x404c00e850d15ae 0x13ac1c085530ad6 0x151c2a7850d00e2 0x2334192888e8313) (w 0x1e4480f88ef11c2 0x54c05581230192 0x13e62bc854e82a7 0x14f600e88231f91)))) (q (q (q (w 0x745ec829d17b9 0x226c4098892853b 0x1ddc14e8f55019a 0x197c3cd429d803a) (w 0x2f647f182490fa6 0x224c191893b078e 0x16442cf889b1132 0x2b5c14e85411ea6)) (q (w 0x150600e854f0a1a 0xb0c25b85b31c19 0x168c2a08277015a 0x14342a7815309ae) (w 0x158c73182968a83 0x15042c58beb08d6 0x135c2a98df109f2 0x1c41c0818902a6))) (q (q (w 0xa5e286854f09d6 0x22cc45a88231cf9 0x13e600e812d1172 0x2e943e9865111b9) (w 0x15061e38bd91fc6 0x226c4438893112a 0x13e600e8ad709f2 0x12dc70685b30735)) (q (w 0x13e413b80ad0586 0x62426b8153052e 0x37c4038850d0702 0x39f20c4c4eb0a9e) (w 0x220449487611616 0xa5e48d8927125a 0x21fa1c0c56b1be9 0x16442cf8f2d17ce))))) (q (q (q (q (w 0x2b5c1c08153053a 0x30e42a34153803a 0xa5c760815309f2 0x192c2bf809704b2) (w 0x128443e84cd0762 0x6241c1837f092e 0x153c038850d09d6 0x62624b8c0882a7)) (q (w 0xa5e1fb816b0bed 0x6242a9829d8802 0x54c6f8854f0d52 0xe06096889a82a7) (w 0x48a1d8c33b1d5d 0x22a443380ab15a6 0x2f62250c12d0276 0x13ac1068ac51bc6))) (q (q (w 0x25d444483250a1a 0x3d2a275c01d02a6 0x13e600e833b0256 0xcec27c84a11e95) (w 0x10041fb8ad90e86 0x1adc0c4896f0aa6 0x222419284eb0d52 0x1c40a98975123a)) (q (w 0x54e00e854f1be2 0x26aa0c4c01d0a81 0x2a441d844018fc6 0x13ae02687248943) (w 0x13e642581971071 0x54e2a786b502a5 0x15064a98fbf01f1 0x203227dc6b309f5)))) (q (q (q (w 0x11ac258454f94a6 0x158e25e8b508963 0x25f22b5c16b1471 0x38c5404579974a) (w 0x1a645c6865e8b3f 0x2bbc3eb88110ec2 0x13c4191879f152a 0x742fe83c71092)) (q (w 0x150c734883c8b43 0x351c65e45cd8a7e 0x1f4454487e51022 0x7421b85fd0fb2) (w 0x197c40d87608cbf 0x168423585cd123e 0x249c49689291256 0x168c28689231236))) (q (q (w 0xc1c56f8bfe8b9b 0x7429e830f17b2 0x13cc4f28c888cbf 0x280456f8ac50eaa) (w 0x26244d489a517b2 0x21b45d2893f11be 0x1914692839d0cbe 0x150c29f850d0b36)) (q (w 0x3bd22cdc01d08d6 0x209412c8c790d9e 0x2584482865f1a4a 0x191600e850d12ae) (w 0x265232fcb031a49 0x197c4c5898f0b42 0x11ac2cd864510da 0x404c2ba8ad7107a))))))) (q (q (q (q (q (q (w 0x150c29f85a30a1a 0x54c27d85cd0d72 0x10dc4d2457580e2 0x36d41a78b628b37) (w 0x1f643e88a890fca 0x157c3f245a1886e 0x335c0f08b63004e 0x17ac2c287bd0e3a)) (q (w 0xc8c19085a10f36 0xf1c40c85fd086e 0x24844968929123e 0x168c460891b124e) (w 0x5ac182455f842e 0x6947ac45a194a6 0x19b42d080fd065a 0x18d4286855f02de))) (q (q (w 0x15d435a84fb00e2 0xf1c2cd41a582a6 0x157e00e8419082e 0x48a2cdc65d1305) (w 0x137447345cd9b2a 0x2d8c3d987e5201a 0xf1c11f84370bfa 0x24b4494891f0e86)) (q (w 0x2d6a2f5c91b124e 0x16842f544a18942 0x153a322c50d0d6a 0x1ad42f5864501fa) (w 0x1c42ba81a50a1a 0x69646884fb02a6 0x1e7c577834b1bf1 0x17f44248ba509e2)))) (q (q (q (w 0x24a44958925078e 0x143448d8927125a 0x11ac2d0834b803a 0x6942c5887d1806) (w 0x26922bac07109f6 0x1a7446f89a91a0a 0x2e941ce81b10d3e 0x148c6928e19158a)) (q (w 0x52c5ec853d0fd6 0x1ed433a8bcb15ae 0x14341878329065a 0x162c43e8c0308d6) (w 0x11ac1a58575003a 0x6942c5887d1806 0x52e0a9807109f6 0x52e0a584fb0d71))) (q (q (w 0x2f2c4088def1401 0x143418787b5041a 0x25d42c585a1003a 0x13ec038814b123a) (w 0x83635a814b834a 0x3e4506859f0835 0x2b143f28bcd19c6 0x241419c8bd91402)) (q (w 0x258c7c6895d12b2 0x744a98955125e 0x25fc7dd856c81f3 0x7441481891512) (w 0x38c52990248313 0x12ec50b81888697 0x106e347897c8313 0x6244d8881f1305))))) (q (q (q (q (w 0x285c25d84dd0836 0x106e50b8ba48313 0x269422384371415 0x11ac2bc83af0836) (w 0x285c0c48beb0802 0xf9407c86d10696 0x8342c5887d0a96 0x52c33b8071153a)) (q (w 0x18d40a984fb034a 0x3f481240f98a1a 0x39420c4c2770ad6 0x2a7407c858b0d12) (w 0x338a07cc1a500e2 0x207c5168ac50b86 0x259c4998def17b2 0x62400e84370bfa))) (q (q (w 0x8342a5896507ca 0x21f40a986350a1a 0x25b44ba89510cee 0x24744b584fb12de) (w 0x162c0a5807101f2 0x1c454e40f9834a 0x52e33980f880e3 0x54e24b849d17d5)) (q (w 0x24ec0c4c2371b79 0x1adc0a541a5803a 0x8361668b848297 0xd2e0cb8e9f1161) (w 0xebe4ce81971225 0x267448984eb1169 0x54c14e854a8803 0x52c36880f91016)))) (q (q (q (w 0x22da0a5c6b101f3 0x7444c89a908aa 0x2b7c0518ef8853b 0x2f747b483a5097a) (w 0x745658a0d17b2 0x111e35780f88837 0x2b2c055901711e5 0x25742a08f971f02)) (q (w 0x127600e895312c2 0x1eac13c8dc113b1 0x11ac7c08a0112fe 0x25f213cc01d174a) (w 0xb3413c89a5191a 0x6940e88e5e84f3 0x209c32387d70afe 0x238400e8ba508d6))) (q (q (w 0x143413c87430d42 0x1a9c7c48122834b 0x2f6456f8e030192 0x742868ba508d6) (w 0x224c0a0897c84f3 0xb340d2812b04f2 0x10dc0a08aca834b 0x7444c89af1302)) (q (w 0x92c6ee8d7684f3 0x1edc47a875f06b2 0x10dc0a0856f191a 0x694444896f12ca) (w 0x3e42868279059a 0x1c4286849d003a 0x106a0d2c4470296 0x258444388a7019a)))))) (q (q (q (q (q (w 0x9e64a9895512a2 0x222c4be84551155 0x138c44a441b803a 0x2b2c56f84370512) (w 0x1b1222ac01d17b2 0xd541228249063e 0x10c3af8ef706b2 0x36d42ad8a8f0f6e)) (q (w 0x22cc4d280cd086e 0x115446f89891126 0x231c14e82cd0836 0x8dc6df429d8a46) (w 0x23d43db875f06b2 0x25941668c8d1b6a 0xa74463897312de 0x111c0d288c704f2))) (q (q (w 0x22fc0a586350a1a 0x1ac437a41a595ae 0x4fc418427981f2 0x2ac5e3429d90f6) (w 0x6260c483588837 0x21440a982970a99 0x3e435282790296 0x3e044bf41a5834a)) (q (w 0x22da13cc01d1302 0x168214bc9810272 0x1c407c84478662 0x745d14071834a) (w 0x115670088b2834b 0x1c607c86ad00e1 0x1276358902b123d 0x1ab4038814b1fe9)))) (q (q (q (w 0x25c7d9407181f2 0x1c603c807081f3 0x381a03cc2b70539 0x25820a5c07102a6) (w 0x39a4647429d9bce 0x7466842b79a4a 0xb1412c870089c7 0x13ae0d48d750586)) (q (w 0x452088c01d0221 0x742b84115803a 0x148e00e856c89f7 0x45a089c01d0225) (w 0x7427a4117803a 0x13ce00e84f289eb 0x15ba278c01d09e1 0x7427b453d803a))) (q (q (w 0x150600e8a5089ef 0x105a20ac01d0829 0x742094417803a 0x104600e84108827) (w 0x29f220cc01d0831 0x744ff454b803a 0x15ae00e8a728a9b 0x1b5a2b6c01d15d5)) (q (w 0x74506456f803a 0x15d600e8b9e8ae3 0x2e822a8c01d0aa1 0x745f34579803a) (w 0x191600e8a008bd7 0x1aaa32ec01d1435 0x74412465f803a 0x1a8600e8bd88d1f))))) (q (q (q (q (w 0x209a353c01d1051 0x7463446a9803a 0x1b4600e8c348d57 0x281a36bc01d18bd) (w 0x745ee46f5803a 0xe600e80388e03 0x3c9a3cec01d18b9 0x74507479f803a)) (q (w 0x1efe00e8db68f6b 0x28723e8c01d1459 0x7465747d9803a 0x1fae00e8c068fc7) (w 0x36e2405c01d13e5 0x745654813803a 0x206e00e8a029033 0x3a1240fc01d17bd))) (q (q (w 0x743a34821803a 0x208e00e893a8e8f 0x27ba412c01d1d55 0x747784827803a) (w 0x20f600e8b4c9053 0xa6a40ac01d1029 0x744eb429b803a 0x65600e81949093)) (q (w 0x2af2428c01d1b49 0x741f8486d803a 0x21d600e8f6887e3 0x3ae243ec01d17e9) (w 0x744ec4883803a 0x9f600e827c911f 0x2eaa457c01d1f01 0x747a548dd803a)))) (q (q (q (w 0x23ce00e8f8691cf 0x395a47ac01d1f95 0x747ec48f7803a 0x1bce00e86f291fb) (w 0x38f2486c01d1801 0x745894923803a 0x24ce00e8e4a925f 0x2f6a49dc01d1fad)) (q (w 0x7457c493f803a 0x251e00e89c09287 0x33e24a6c01d1f99 0x745174957803a) (w 0x25a600e89fc92bf 0x37da4b8c01d1e91 0x1e84353401d803a 0x52e5bb814a92f3))) (q (q (w 0x2d3a39ec1970e79 0x2b7c279498781d6 0xf408a498b8df6 0x18b41028e4e931f) (w 0xf5455349918c5e 0x26666118416932b 0xada4cfc9f90a79 0x13143b642b78a62)) (q (w 0xe1c20b49a7897e 0x26ce54584fa935b 0x27061a189cd09d1 0xd541628acd0e85) (w 0x273408949c98762 0x2d424ebc0cb1b0a 0xfcc31644838906 0x10f43d587e50a7a)))))))) (q (q (q (q (q (q (q (w 0x2796026841693b3 0x27ae21785110a79 0xafc25982990931 0x148a14cc6910d5a) (w 0x44a15fc75d1512 0x26436544998196 0x272c3d584fa8d23 0x1214041876293df)) (q (w 0x27de0da822093e7 0x124624880750ec5 0x9c00981b51ad9 0x44c112822300f6) (w 0xa1c3818729022a 0x4c01386ca93f7 0x44c112822300f6 0x1344e5871f12e2))) (q (q (w 0x27fe56e853c93fb 0x2806071814d0245 0x26ee0ed8ca91375 0x3762501c1bf1c9d) (w 0x27ec1ab49f793ee 0x4424fdc75f06b2 0x1d604c80b900ea 0xa641d985dd0581)) (q (w 0x281e26e82e3096e 0x45c505c7030cbd 0x283656286a0822f 0x21f2507c4d70af9) (w 0x19147884a1b862e 0x28a60f681c0943b 0x239a4d9c4371365 0x1e9429348e78676)))) (q (q (q (w 0x28be0ed86f4945b 0x10dc27d8add082d 0x294619283b09493 0x42475d8241138d) (w 0x29660a78dae938f 0x16f2532cd410855 0x16044d44a718352 0x29f61fb83dc94e7)) (q (w 0x2a163c387030225 0x3d9a548c2671251 0x7f417c45d58baa 0x14347014a93840a) (w 0x2a1654284149543 0x3202552cc910c81 0x1fb44454ab58c8a 0x50c4a14ab9923e))) (q (q (w 0x2af6286853c9577 0x1aa255fc1ed0311 0x92c3164acb95de 0x2ad45778a4e959b) (w 0x368c3504a4f8d52 0x2b6660a865e959f 0x1aa256ec3db0a15 0x150c7ba4aeb96f6)) (q (w 0x2bce289852295db 0x44a57ac9cd0221 0x61412b49e393c6 0x1f5c35441858302) (w 0x17f43228be095ef 0x2bfe0d7822c95f3 0x3532581c5131b69 0x1164213842907aa))))) (q (q (q (q (w 0x2c2e224853c960f 0xa0c586c07d0d8d 0x1d041aa82af0566 0x197c12482450ebe) (w 0xa0c3634b0f956a 0x2c4e21b84fa8d8f 0x309258bc24b1fc1 0xa9c7824b3d837a)) (q (w 0x2d363c286a69683 0x2baa5b3c0550851 0x144c40c4aeb878e 0x2dae1e384f696d3) (w 0x2c6a5b7ca0d0d3d 0xbe4011800d03ae 0x1a9c36987010226 0x2dde19b86a11532))) (q (q (w 0x10c621a84310ed9 0x2c6a21ac5251031 0x6ec00481ff051a 0x2ec1ac80750172) (w 0xc5c5b74075822a 0xa36329881e8377 0xd5412182470811 0x4b43f6440986ae)) (q (w 0xd5258dc1091b8e 0x2bd41aa407580ea 0x2dbe6e386a095eb 0x24aa57bcaf70bd9) (w 0x371c55a4b7b859a 0x2e1602b8d769707 0x2e2e0bd817904ad 0x371c48e85611481)))) (q (q (q (w 0x2e1435b8b8a8ac3 0x25bc06d89289483 0x2e361f9860a970b 0x99c37a4b938d36) (w 0x3a2455b84e8973b 0x275e19b89d6956f 0x6ec34d848f0cc5 0x198e3228811062e)) (q (w 0x44a5cfc31102ed 0xb1c16483131e12 0x2ad44248703014a 0x1b125d0c65f0a9a) (w 0x43c77b82f70622 0x17ac7738f3e9747 0x1b5458c8ba30e02 0x6346c74ba38cbe))) (q (q (w 0x2e361018b8c9753 0xb2402180491745 0xd5c1ac8ba10626 0xd525d0c6450eaa) (w 0x6cc0dc82af05d6 0xd1e1a387769757 0xc224d6c9ad096d 0x49a5ddc33101c6)) (q (w 0x13420c4bbd8256 0x2f2e01d856a978f 0x28f25e9c3bf1855 0x1dda5ecc237047e) (w 0x1ad449b4bdb8a9a 0x25c6e38bdb2022 0x2f6e057803314a6 0x2a8c46690111b3d)))))) (q (q (q (q (q (w 0x25c3a186b50856 0x2f6c529836906ce 0x10dc40a4bdd8eee 0x2a8c477823717bf) (w 0x1ab41198dc70f22 0x238446686b30d6a 0xae45ee8a310856 0x2f6c529836906ce)) (q (w 0x4c44554bdb9ae6 0x25ea5eecfbd10d2 0x32f445c4ad195a2 0x2f8645988a7116a) (w 0x1a9a5f3c23f16c5 0x145440c4be98676 0x2fe611f89b097eb 0x22aa5ffc23f12b9))) (q (q (w 0x1344584c019c16 0x3734729897e980b 0x30266008818980f 0x20ba506ca0d16b5) (w 0x27e4291482f864a 0x226c24c88b893f3 0x282c1a14c0b925a 0x30565088930981f)) (q (w 0x45a60bc3a71405 0x10a208bc109068e 0x3cea1a3c42b07ea 0xbdc1dbc3b70c72) (w 0x1bec54c8adf158a 0xfd6289834301b6 0x290e3808a430e8d 0xb022d8c5b10bb9)))) (q (q (q (w 0x411445345dd97b6 0x1924351868897b7 0xdac5cd468984ee 0x28e4351c16b02de) (w 0x2e6c3448c949473 0x36f2344ca3902de 0x177415e43018602 0xdf423b8ac28bbb)) (q (w 0x306635789a49473 0x3a405581510245 0x118c22e8e66983f 0x309611f8fae9847) (w 0x25c250fc4cd143d 0xd1451a49718692 0x2bb60ad8aec946b 0x5a224cc3370931))) (q (q (w 0xcdc3f64c279d2a 0x30ae19d90048fdb 0x2faa1c1c3831471 0xd243794a399d2a) (w 0x24ce08489328de7 0x25a249dc1091275 0xd9c5544969866e 0x54e1be81529553)) (q (w 0x326a5f5c18b1aed 0x4b44eb4c2d82c6 0x2cf62ca8b3c93af 0x27ca0ddc3370375) (w 0xcec7a7436386c6 0x30be19d8f6c93e7 0x52a4ddc1fd1375 0xcdc275414b9d2a))))) (q (q (q (q (w 0x27ee19e89fa89d7 0x109a00ec1410039 0x40aa619c45d00aa 0xd143924c358cee) (w 0x54e1bc8152868b 0x27f2392c0ad140d 0xcf43f443498692 0x100675d8400867b)) (q (w 0x1d0a3f4c67711ed 0x39457e48f7809a 0x281e16688a093fb 0x358a57ec2371de5) (w 0x18ec72f431b8636 0xecc2d84c3789ee 0x141c54f88808767 0x16c6273850d0a4a))) (q (q (w 0x232618b88c90f4d 0x30f6433809f120d 0x4a645c8fb10251 0x24aa109c2130205) (w 0x3522621c86105b6 0x246a0e5cd390396 0x312e453895101b6 0x30225b5c0db16d5)) (q (w 0x38744ba4a17942e 0x25f42cd8aea9813 0x2062627c96512a6 0x120a09bc1370872) (w 0x2b7c5b544838106 0x317e1258a4e98bb 0x25fc4c089d11a11 0x31a650388b698cb)))) (q (q (q (w 0x26ba5bdcb7b11fd 0x22da639c913059a 0x26ba63ac8b11cf2 0x2a243534c79929a) (w 0xb342744c81911e 0x20c2643c973190b 0x44a644c8b50496 0x285c45549ef93de)) (q (w 0x32561258848942f 0x27a264bceb51155 0x257443289611f7e 0x144c4b149e992b2) (w 0x22d4026895c9937 0x32be0198a68993b 0x2b9444083251259 0x32ce18b833c95cb))) (q (q (w 0x2542668c0f10205 0xbc0824c9b9936 0x3376019834499ab 0xbec18b82671369) (w 0xcc20c42fb85f2 0x339621b8928936b 0x11f4529816f0c9d 0x25646fc896099e3)) (q (w 0x212267cc62d086e 0x10cc7654d0591f2 0x1b12683c52309f6 0x6e434f8d1f0406) (w 0x30b234fc35706aa 0xbd40138d0983ee 0xe9407b4d1185ee 0x346635888c681ef))))))) (q (q (q (q (q (q (w 0x29d269cc6b117b9 0xb8c6534a7587e6 0x2cec4d44ca7815a 0x25e47014b3b9222) (w 0x351e1e384149a83 0x24740668e9d1101 0x262c0884d499d22 0x353618a88869317)) (q (w 0x21f26abc12d1109 0xb2c4334d5b83b6 0x358e09a88429abb 0x18b26b6cf73120d) (w 0x10ec56640a18142 0x35ee11f862c9adf 0x26026c0cfc30b51 0x21f263cc96118f2))) (q (q (w 0x36160688d83862a 0x361e1b683690bf1 0x366e55f8d9783da 0xb2469081d30d89) (w 0x1141a241d3858e 0xfbc2f34da383b2 0x6d42d543e787ce 0x134425941b5837e)) (q (w 0x294c44f4da588f2 0x2cb461f4dad86f2 0xa9c52f4c3f90ee 0x191441e88510eaa) (w 0x24926d7c31703b6 0x24426dbc9270b02 0x16469b4db99bda 0x36fe0ed8a3480b3)))) (q (q (q (w 0xbe26e0c3a90921 0x1c6c0f24b37966e 0x1c3e529870e9b87 0x397c013838d0ec5) (w 0xf9c1cf847108da 0x2e942c08e030832 0x1f5c3c183c71a8e 0x1d8e35387a10d52)) (q (w 0x371e42781351169 0x16d62da868b19ed 0xef624f83bd0709 0x18ba082c2a10209) (w 0x1de41e742a19596 0xf3e2cb83eb040a 0x127e11e803b13f5 0x299a060c4950181))) (q (q (w 0x1a2e4bf897d15a2 0x1de64d183251121 0x22a2346c68d0bb9 0x2c8c63a4a679ac6) (w 0x23e647c8ab49597 0x358e43b8131116d 0x260a24fc49f0cbd 0x373648f897f0536)) (q (w 0x273627489cd13b5 0x1e52060c49b0181 0x18940dd4de5825a 0x15326f3c6bd1032) (w 0x8fc55a4de98066 0xcec52787b49bd7 0x19ec2ab4ded847e 0x1ffa6f7cad90ae2))))) (q (q (q (q (w 0x1ffe16a82d90cfa 0x29524d9c9b31475 0x24045bb4a5580ae 0x58c03e82a91216) (w 0x1d1c38082470502 0xcdc35e8ad910fa 0x3a46b54901862e 0x2f8a5bbcea902de)) (q (w 0x5140034be38192 0xd1c1c241459b2a 0x133c23c8a38870b 0x92c42a437d86fa) (w 0x23bc14d87909ad7 0xe646d383849be7 0x369e0aa8edc870b 0x237a6fac6b7123d))) (q (q (w 0x37de0b181671cbe 0x37fe4be8d4112a5 0x198a67dccfb0a79 0x335c31b86638ffa) (w 0x17f418c85e90f7e 0x197c36a88250fae 0x380619b831715f2 0x198e19b8cd70cc5)) (q (w 0x13a43a3810b0561 0x1d043af82c704b6 0x42e18b83370cbe 0x110c7fc80db0a4d) (w 0x1e943b682671692 0x197c36a8cd70cc6 0x6ec1f68317066e 0x3dfc31545278216)))) (q (q (q (w 0x17a43df8e010c6e 0x20943eb8aef0632 0x2be4247865f0daa 0x6ec1f68337062e) (w 0xe9c59546378bfa 0x18ac16483ed0c6e 0x20945778a5f102a 0x2be4247865f0ebe)) (q (w 0x17f40dd8337062e 0x10447e989608c6f 0x11ca2f2c7850bca 0x190c3cd84ed0106) (w 0xe8c2e189a10bca 0x1a9c4c989490eda 0x1a8459288250fae 0xc5c57c848f0c3e))) (q (q (w 0x24ac2fe81bb066e 0x160472744ed8f2e 0x189c276836f18de 0x335c0dd88250fae) (w 0x91449585fd0cc6 0x13b64c9824911d2 0x10c445b8ac712c1 0x163c27687d10a4e)) (q (w 0x74431a82671692 0x380466b86630e86 0x23a431b8237047e 0x197c36a89931292) (w 0xcdc18b8af9091e 0x24ac4d485fd0376 0x22dc04b8be28863 0x42c27482b10e8e)))))) (q (q (q (q (q (w 0x1d7c21882c704b6 0xc5c19b865f0e82 0xdc773410b9256 0xde19b81150222) (w 0x188c3128ee50fd5 0x10c66938f08866f 0x8460f682111915 0x2a02276cde30cbd)) (q (w 0x1f5c76d452781ca 0x37aa2f2c6a90a9a 0x10cc3b647eb9bc6 0x269c2b887b50a1e) (w 0x20963538a8913d6 0x2cae11d82d71569 0x13da063c0ff018d 0x1e8406a870100fe))) (q (q (w 0x2cf434040ff8d4e 0x14344ff841497c7 0x27fe2858505077e 0xefc3d58abd0a01) (w 0x3240898a851396 0x1d7c276450193fe 0x2b6437b80f693ff 0x1494353893f086a)) (q (w 0xfbe1f78a32927f 0x27c38082ed0561 0x2b62519c65f0e82 0x2a6c24c4a858596) (w 0x10d254dcff90933 0xa4c5604abd886e 0x5060a08bf49917 0x2b62348c691134d)))) (q (q (q (w 0x335c46b8af90516 0x235c1668ad88517 0x38061d38b3c97eb 0x3b0c3b584bd0ae1) (w 0x90c222843f02ee 0x19143aa8d1d1e6a 0x8cc6a28428888b 0x381e2278ce69a8b)) (q (w 0x1c0456c82ed0bd5 0x263c01e89989c13 0x141c1df8bae931f 0x2666814853b08d6) (w 0x1d94131846f0c85 0x1f843ed87dd0d76 0x80c0de86230c1e 0x21441d180250022))) (q (q (w 0x197c3948e39044e 0x1a8459286a90f8a 0x98e2c08af707d6 0x206a237c22d0e85) (w 0x194c57c460f9bc6 0x6b673281ac8fb7 0x376a3f0c2591c99 0x4d435e481b969a)) (q (w 0xb147f94b4d8496 0x38362c08760975f 0x2b226e4cdc90f15 0x182a70cc50f0a22) (w 0x2ec270ec2390476 0x114e2298347005e 0x4720cac1db0329 0x2ec629c853509b2))))) (q (q (q (q (w 0x2b3a6b4cd690f15 0x2e461338b9d1722 0x258244bc8970f15 0x2172717c853007a) (w 0xe1c5f94e3b813e 0x390629785049c7b 0x24c2327c64f0f15 0x2e061b383691702)) (q (w 0x2aca725c2171b19 0x2c6417a452f8a5e 0x393626a8a389633 0x3c4a727c36b06ea) (w 0x19d43c54e538fee 0x1926324878a8ceb 0xb9a505ca0b0225 0x1ac44db4e55815a))) (q (q (w 0x31a46448b829caf 0x6944088c1a9707 0x1dda60dc6450e8e 0x1345054e5b9bca) (w 0x254413e891a9417 0x228a732ca0b12c6 0x182a733c8b914be 0x4c44164e6d8406)) (q (w 0x4d442c4e6f9062 0x2702737ce6f0286 0x39644d249c18066 0x36c18b82f69cb3) (w 0x1464303881e9cef 0x24a45f889248c0f 0x99c1638d109d0b 0x13244664e878372)))) (q (q (q (w 0x229402689308993 0x11f623e878a9d17 0x1e2a13ac2750f15 0x192c3c546478c8e) (w 0x1936326878a8c97 0x163a2c4c5890f15 0x18d413d458f8c6a 0x11fe31a847e84f7)) (q (w 0x1e2a23cc4790f15 0x9dc3c5447b88f6 0x19ae335878a84ef 0x1e2a2c6c6350b19) (w 0x300c3c54b9b9736 0x2e1e5c3878a9807 0x1e2a622c6351889 0x227c3c54c5798ae))) (q (q (w 0x323e31a8c8e913f 0x1e2a4dcc9b90f15 0x18d46514d019a02 0x19b6336878a9947) (w 0x1e2a6e2c6351b89 0x19a43c54a6194c2 0x398e731878a8cd3 0x1e2a746cebf0f15)) (q (w 0x2e3c3c54d5f9abe 0x3a46754878a971f 0x1e2a338c6710f15 0x18d43f44be597ca) (w 0x3a7631a8f1a8fd3 0x1e2a337c66f0f15 0x2d743c54ea1a066 0x3a8e31a902c96bb))))))))) (q (q (q (q (q (q (q (q (w 0x1e2a0d3c635034d 0x128c3c5407180e2 0x2896512878a8947 0x1e2a08ec11d0f15) (w 0x4643c5420d841a 0xa7631a829c8233 0xa625c4cb890f15 0x18d439242998c6a)) (q (w 0x32ae31a8caa8e4b 0x1e2a344c6890f15 0x18d463e46a38d46 0x33d631a8cf498fb) (w 0xbea678ccf10f15 0x23243c542fb8c6a 0x2dde5bb878a9193 0x1e2a1dec3bd0f15))) (q (q (w 0x36943c54dad9b5a 0xdf61be878a9b4b 0x1e2a15bc635056d 0x2ec43c541ad835a) (w 0x1e2e0fe8a348c6b 0x1dac3e681770ba2 0x35ec31783f30756 0x25244748aef1556)) (q (w 0xd5a4a4c23f1326 0x1b1418982f303ee 0x1d7c16482c70552 0x28fc49442f38daa) (w 0x25b40ed8c2a947f 0x26025d8c91d12de 0xf1c61b4ea9a002 0x3aae749868a986f)))) (q (q (q (w 0x35066f1851b1a81 0x2b5c235897909ed 0xf1c0648d730c9e 0x350c4708ad3119a) (w 0x294c0b780e91afa 0xb2c09d8ad892f3 0x3fb46ca88bf15ae 0x35f480f81091d46)) (q (w 0x25e6187897901d2 0x1abc4bc86ad1c89 0x5f40b780e3066a 0xc140bd816902f2) (w 0x2b524bcc16b14a6 0x18c42da4ad7823e 0x8c469b8f671d2a 0x25e41b3816f15ae))) (q (q (w 0xb2c2f542319ae6 0x1e843eb8c368b6b 0xb2c35386a90bd6 0x2b5432780971b2a) (w 0x32411881d10606 0x350c4708ad3119a 0xdac0b780e91afa 0x35cc45f833912f2)) (q (w 0xb2c4de85bc8463 0x160404b8d950ef6 0x5ac57b836715aa 0x8c41e38c7d03a2) (w 0x1a3c367816f054a 0x18c619c8d7d119a 0x18c44688de118f9 0x377a318c2a50462))))) (q (q (q (q (w 0x16d46ca497988fa 0x9645298ad5012e 0x193c1b5816a8b6b 0x8c431885b5061a) (w 0x1c3a19cc16f0672 0x8c419c88e11b2e 0xce66b988be8463 0x20a417c42318462)) (q (w 0xbe6068851b063a 0x5a218ec13b0f29 0x123455a451b95aa 0x18c6356848c8b6b) (w 0x20a605582cb10b9 0x2a744dec2670bd5 0x2bc52280971052 0x160477048298462))) (q (q (w 0x25644ad8a458d52 0xc5c34d4ad79bc6 0x37862e08e38986f 0x6340d48bb10e85) (w 0x18b460b862a9763 0x24947d488fe982f 0x110c77d4eaf924e 0x3ad68048aa29d63)) (q (w 0x246a75cc7f90ccd 0x3aee494891f129a 0x1a6a517c267145d 0x29d63298ccf14ea) (w 0x15f275ec6b11211 0x38d2063c4df018e 0x6c6928091017e 0x19c26f857c8123)))) (q (q (q (w 0x19e00d8d25005e 0x1bc01781c7018d 0x1a6a05fc01900d6 0x842063c757158a) (w 0x186c31944df8b12 0x15c22f84271a8a 0x351606488f28c37 0x218a09fc13f000d)) (q (w 0x268271ac8850276 0x21b275fc92b1b7e 0x2d043334ec18076 0x1c1c36687f90f9e) (w 0x3c8a3fcc2c70592 0x79c57f4b418476 0x1d1455c4aff82fe 0x3b1606889729573))) (q (q (w 0x30361668c0d0d01 0x282a762cec51131 0xaba096c12d019a 0x2282763c2b11d9e) (w 0x3b3e47f8907181e 0x1e5276dd011126d 0x30e2097caa3025e 0x4bc4524ee189ae)) (q (w 0x3bc616284e89dcb 0x313a779d0071545 0x5245514c4f9bc6 0xc4c7894ef5800e) (w 0x211416589429df3 0x1f063e088691212 0xd5277dcf2f1301 0x8c43a14eff859a)))))) (q (q (q (q (q (w 0x3c162fe8a449e07 0x290a784c5c90d01 0x14c47024a43858a 0x3c666f18ad89e23) (w 0x2b3278dceb11031 0x9047604acd8892 0x3ac2988ab29d83 0x3c9e8088aa29e3b)) (q (w 0x15b2795cde30a99 0x394411682c5046e 0x1c01d8f2a9e7b 0x25c3bb80ad1cde) (w 0x1d0c1b58d769e7f 0x3cf402d4f3f9e7e 0x3cfc0198e2902d6 0x1ddc1b580971cde))) (q (q (w 0x1acc3c8405b815a 0xcc715856d047e 0x1d0c6f587909e7b 0x378c2148d7708be) (w 0x4c479e836b058a 0x5e40be885d05ce 0x2b43bb836b012e 0x24a202dc2c500b6)) (q (w 0x16c72842e79bd6 0x14f202dc4ad06d6 0x18a279ec8451ea2 0x17043f28033162a) (w 0x23ac322854d0bf6 0x1abc35687910be6 0x15ba58ac16f1bc6 0xc2c2fd83bf061e)))) (q (q (q (w 0x32454e85f30bf2 0x23bc289898b0772 0x2a8c468877b162a 0x1ddc0b78a5318da) (w 0xdac04b8de302d6 0xc2e79384ad08d6 0xf6c0b5816f0bf1 0x452185c36b0616)) (q (w 0xcc3bb8aa32022 0x3b0400343b9812e 0x1ddc45f87910ef6 0x1b4c1dc842a8adf) (w 0x262e2568de30d4e 0xee480c856f0e85 0xdac6f186a70da6 0xc2c2c78e291b1e))) (q (q (w 0x37a22b7c47d00b6 0x15bc5988429149a 0x12b41b580971bc6 0x10a22b7c7a908ee) (w 0x116435386d30772 0x11dc2568de30ade 0x228a1dcc7a906d6 0x17b413381d118fa)) (q (w 0x23c43fb87d30c86 0x22cc458868f0d42 0x38a46c783b91142 0x163c4c583bf09fe) (w 0x16c2358de308fa 0x281c63a43b98616 0xcc215456f916e 0x26c47e889c69317))))) (q (q (q (q (w 0x31d6356892c962b 0x15346f4c03314c9 0xee425680971bc6 0xc2e79387770616) (w 0x13f400381350a99 0x25c6f1803300ae 0x13f67ea84288773 0x12b41b583b914ca)) (q (w 0x13f21dcc7a90616 0xd6a27ec7a906d6 0xd6e27e8429089e 0x76c064880d1539) (w 0x22fc3bd8345022e 0x31b4470877714a6 0xee43a1835b0066 0x12b402d836b012e))) (q (q (w 0x1ac40c1405b8616 0xdac185805b06b7 0x22d46348dea80b7 0x170476b8fa88617) (w 0x8fc7c986750ef6 0x5bc475833f0e86 0x1e44529817d11c2 0xdac6f18d7d11de)) (q (w 0x1ad435b835b00b6 0x2bc1b588bf0d62 0x2bc02d43b980b6 0x13f61dc8aa2889f) (w 0x2cc4228847707c1 0x1a2a6c7a906d6 0x34fc5b387431286 0x153602d84ad0a9a)))) (q (q (q (w 0x113c2a686b30919 0x2cfc5d388ee8a9b 0xf6c468816b02de 0x11ac1b58de30a9a) (w 0x334a27ec4fd077e 0x22fc3bd8743032e 0x1e446368d951afa 0x16c227836b012e)) (q (w 0x13f602d80ab09fa 0x2dfc0b7844f0355 0x153602d84fd095a 0x238454e81db0689) (w 0xcc08f85f9061a 0x5ac0b78a530856 0x1dec22788bf06d6 0x12b45bf87430a9a))) (q (q (w 0x69227ec05b09fa 0x234406480e31d36 0x23422a6cdbb061a 0x10ac1df84ff09ee) (w 0x16c23580c9023e 0x2c9c66288e0823f 0x47c0928033083a 0x197c3d08729095a)) (q (w 0x11ac2a68a9d0d4e 0x5bc529812b0772 0x22fc0cb836b02d6 0x35f43a1844f09fa) (w 0x51208fcde300b6 0x13f408f84ad16ce 0x47e02d83b91546 0x113c08f8d8d0ef5))))))) (q (q (q (q (q (q (w 0x16e0b7805b1afa 0x1dec47081970fb1 0x13447ed411f917e 0x340a0a2c7a90956) (w 0x16c25743b980b6 0x113e23f8070883b 0x2dd2255c7a913e1 0x1ea45d944fd8f52)) (q (w 0x20363d48a228a9b 0x271226cc7a909b1 0x1ea464c49c58f52 0x288e3d48c4c93e3) (w 0x289a5b3c7a91875 0x1ea45614a278f52 0x2dd63d48daa9587 0x2cc2231c7a908c5))) (q (q (w 0x1ea47484b318f52 0x2ece3d48cca96ff 0x2d7222bc7a908ad 0x1ea45544b5d8f52) (w 0x2f063d48bc09553 0x39a208ec7a90239 0x1ea46924c3b8f52 0x52e3d4814a989b)) (q (w 0x308a22cc7a908b1 0x1ea45834c238f52 0x32663d48cba960f 0xef25bbc7a916ed) (w 0x1ea431a43bd8f52 0xade3d482b68c6b 0x19a048c7a90121 0x1ea405f40678f52)))) (q (q (q (w 0x1ea63d48e24817f 0x2b64424848f1d99 0x2ea247caf9141a 0x32ee1f680b91b82) (w 0x2ad2665cc89150d 0x12ec4614cd38556 0x136626c88c29a07 0x115a692c3171dfd)) (q (w 0xf6c46183991986 0x34fe5298d689987 0x230a685c1f91a15 0x16246c64d6989aa) (w 0x72c7388e449b57 0x7b435686710c2e 0x13f20e5c58909be 0x5bc76944df9c0e))) (q (q (w 0x19c618a8ff68c2f 0x370604b8033144d 0xf661ec854d0a09 0x153646189c5154d) (w 0x27164618cf5176d 0x1c0c1ac8afd0229 0x411c4614afd8ebe 0x33dc6134cf58732)) (q (w 0x1ad435b8dc90b12 0x33de1cb8ab0984f 0xd9c1ca83d71561 0x309c1b3835a872b) (w 0x37262aa8e30984f 0x381e02180d90225 0x2661ae80991cf5 0x83e5da820f04ad))))) (q (q (q (q (w 0xbc1bd821702f2 0x95e1bb86b702b6 0x41c0c081851769 0x85c0ad86b704ae) (w 0x41e017837f06f6 0x56e12581351569 0x6162d484b10c85 0x1a1434186571679)) (q (w 0x12c6217853c84af 0x247a5dac4630af9 0x3ac2834e258d62 0x1ddc6bb88f681d7) (w 0x6ba714c033119a 0x3a3a718ca311452 0x34b45f54c05980a 0x28a60f68a29168e))) (q (q (w 0x218a5a3cc571561 0x1682734c8a50262 0x1a6273dc30f126e 0x29fe2898af314fe) (w 0x244c42781491045 0x27845854e91935e 0xd3c78d41498292 0x1d3c28a834f86ba)) (q (w 0x1b324f0c2450492 0x2b6459582390506 0xb2c40988250bd6 0x22e2760c35d028e) (w 0xef46294ecd8262 0x33a2629cad51562 0x34944944dd39ba6 0x34964d88913135e)))) (q (q (q (w 0xef462984790965 0x314e2c48dd315aa 0x1d541d88c7315b1 0x37aa19dc33b0c8a) (w 0x27ea6e9c95d1f1e 0x8940b08cd31216 0x2aac32f8d9f009a 0x22fa32fc35d0d52)) (q (w 0x2aac1128ea71046 0x3cb276bc23f0d52 0xa6c528892b1a7a 0x252278dc6b1136e) (w 0x31e421b8db50912 0x22bc1648f1b0e8a 0x31a476b8033117e 0x37ac11f82870cbe))) (q (q (w 0x1d543538a890d52 0x25266e9833b0c8a 0xd7402580450d75 0x282c0138ef69bd7) (w 0xc144944ed786ba 0x37ac11381d105d6 0x96403e82831a42 0x31cc15982af1046)) (q (w 0x238c48983af135e 0x1b3c6e98949131a 0xc3c3548aab0d1e 0x25c51349498676) (w 0x16a41d0867e9e37 0x194432445a98b8e 0x378c5218ad88b8f 0x381c77b8e188cff)))))) (q (q (q (q (q (w 0x1ed42b886d30866 0x290e6f1835d0d4e 0x159c70c83a11035 0x44279fc35d1bc6) (w 0x28ae6f182b11456 0x1a9a3a4c74918b5 0x378c5d346a79bc6 0x230c26e8fd2974f)) (q (w 0x27943c28be898b7 0x3d2e358897e9e93 0x28fe6f18a3f15b1 0x8b256cc7cf0b9d) (w 0x3ca44284f4f8bde 0xd743548aab164e 0x4c455b4f299bc6 0x2a127aac2cb013e))) (q (q (w 0x16044d24a859bc6 0x19166f186449eaf 0x4860a880550241 0x3b722b8cde30ae1) (w 0x19c0364edd829a 0x19e22e8a4100de 0x28aa520c6b11361 0x3d664948b8504ce)) (q (w 0x1e2470380350899 0x143c70c87651dee 0x8923b2c35d1bc6 0x378c11142259bc6) (w 0x8866f182208447 0xd62113cde3044d 0x378c1ab43599bc6 0xd4e6f1835286af)))) (q (q (q (w 0x452088cde30221 0x378c08941159bc6 0xac66f182b08227 0xd52159cde30565) (w 0x378c2a043559bc6 0xabe6f182ae8a83 0x2c7215acde30569 0x378c5d6478986ba)) (q (w 0x15e66f18578963b 0x17aa5d6cde31771 0x378c50445eb9bc6 0x19766f1865c9413) (w 0x1a82347cde30d1d 0x378c35446a19bc6 0x2e966f18ba48d53 0x12361c35d0d85))) (q (q (w 0xd74364400586ba 0x1b2e1ae86ca8d93 0x1e8a5dcc35d18d5 0xd741b947a386ba) (w 0x1dae1ae876a86e7 0x1db2564c35d1591 0xd74384476d86ba 0x1aee1ae86ba8e13)) (q (w 0x1b5a35fc35d0d7d 0x378c38046d786ba 0x30466f18c108e03 0x3382635c35d19c5) (w 0x378c5824ce186ba 0x338e1ae8d22960b 0x347268fcde31a3d 0x378c67e4d1d9bc6))))) (q (q (q (q (w 0x346e1ae8d1a99fb 0x331a3dacde30f69 0xd7462a4cc786ba 0x34561ae8d1498ab) (w 0x1f42403c35d100d 0x378c3ec47d19bc6 0x1f8e6f187e28fb3 0x156a40ccde31031)) (q (w 0x378c764455b9bc6 0x3b0e1ae8ec29a47 0x3ab240fcde3103d 0x3a62756cde306ba) (w 0x378c4104e999bc6 0x1bfe6f186fe9043 0x2052764c35d1d95 0x378c42448159bc6))) (q (q (w 0x15661ae85589093 0x3bda765c35d1e2d 0xd747734ef786ba 0x18361ae860c9dcf) (w 0x155a428cde310a1 0xd7428f45579bc6 0x3861ae80e08a3f 0xfc23efc35d0fbd)) (q (w 0x378c43a43f19bc6 0x2061ae808090eb 0x2a3a78bc35d1e81 0x378c47a4a8f9bc6) (w 0x378c3f448f586ba 0x23f66f188fc8fd3 0x24ba6eccde31bb1 0x378c618492f9bc6)))) (q (q (q (w 0x25366f1894c9863 0x257a4abcde312ad 0xd7400e495f9bc6 0x6266f18188803b) (w 0x20da0d2cde30349 0xd744fd48379bc6 0x27de6f189f693f7 0x269a4e4cde31391)) (q (w 0x378c55a49a786ba 0x12461ae8490956b 0x2c3a1a4c35d0691 0xd745d14b0f9bc6) (w 0xd7403a4ba39bc6 0x378c14640759bc6 0x293e6f18a4e851b 0x102279acde31e69))) (q (q (w 0x378c5d044099bc6 0xd743604ba186ba 0x2eae6f18baa8d83 0x2bda57ccde315f1) (w 0x378c5754af79bc6 0x2afe6f18abe95d7 0x38ca21acde30869 0x378c6054e3386ba)) (q (w 0x2b3e6f18ace9817 0x366a4f7cde313dd 0x378c63c4d9b9bc6 0x32066f18c8098f3) (w 0x3252682cde31a09 0x378c62f4c959bc6 0x3ac61ae8eb098bf 0x20aa07bc35d01ed)))))))) (q (q (q (q (q (q (q (w 0x378c607482b9bc6 0x341e1ae8d06981f 0x1a7a050cde30141 0x378c59d469f9bc6) (w 0x74e6f181d29677 0x127a595cde31655 0x37fa24fcde306ba 0x378c47c4dff9bc6)) (q (w 0x378c1ae876291f3 0x379e6f18de68ec7 0x18da09bcde3026d 0xd743ff463786ba) (w 0x37be6f18dee8fff 0x20961ae8de31049 0xa8261fcde3187d 0xd7421842a19bc6))) (q (q (w 0xcde1ae83368863 0x36ba675c35d19d5 0x378c49f4daf9bc6 0xd7401b493f86ba) (w 0x17966f185e4806f 0x1402519cde31465 0x378c07f45019bc6 0x2af66f18abc81ff)) (q (w 0x502732cde31cc9 0x378c60d41419bc6 0x2f7e6f18bde9837 0x98a303cde30c0d) (w 0x1112131c35d1bc6 0x282a222c35d1bc6 0x378c1794a0b9bc6 0xa2e6f1828a85e7)))) (q (q (q (w 0x2c627a0c35d1edd 0xd7470c4b1986ba 0x1a461ae86909c33 0x2e42704cde31c11) (w 0x378c40d4b919bc6 0x263e6f1898e9037 0xf7a3edcde30fb5 0xd740ca43df9bc6)) (q (w 0x2fd66f18bf4832b 0xc2a08fcde3023d 0x378c2da430b9bc6 0x30366f18c0c8b6b) (w 0x3c1277fcde31dfd 0x378c7674f059bc6 0x29d61ae8a749d9f 0x3aea4decde31379))) (q (q (w 0x378c5b44ebb9bc6 0x28366f18a0c96d3 0x2c9a522cde31489 0x378c50e4b279bc6) (w 0x3b1e6f18ec6943b 0xb9a096cde30259 0x378c24742e79bc6 0xd761ae8cba891f)) (q (w 0x2bf265dcde319a5 0x378c7034afd9bc6 0x2bd66f18af499a7 0x278a0adcde302b5) (w 0x378c55c49e39bc6 0x5266f181489573 0x27821a7cde3069d 0x378c76049e19bc6))))) (q (q (q (q (w 0x34966f18d249c0f 0x197a6e9cde31ba5 0x378c76b465f9bc6 0x25266f189489d83) (w 0x378e27687410565 0x3b5e3a182370465 0x35227afc4dd0161 0x1c0c2764d498212)) (q (w 0xd5c17782229ec3 0x1d7c394811305df 0x3d8e5f484ed0da6 0x21f27b4c2371091) (w 0x5fc0d74f6d8196 0xd541258eea9edf 0x3dc6276875f1092 0x126c06081cd0185))) (q (q (w 0x32144d441cd892a 0x3dce4d58911124e 0x22ac43d84351171 0x3dfe18a88f29eeb) (w 0x3f927c0c2690569 0x25c08a4f8782de 0x3e2e0ff8b3c9f13 0x2b227cbc47d0a09)) (q (w 0xac458f82690d76 0x31345da8854963f 0x21e426b8381026a 0x22e4095894f1d9a) (w 0x331a1c0c37f06f6 0xf1c72f85e703fa 0x8f401f822283fb 0x38e43e286a8976b)))) (q (q (q (w 0x6fc18889909c73 0xa8455a88490fca 0x2c2c42a49918c8a 0x399e6448e669cbf) (w 0x2ad419182d90d89 0x19143aa8d1d1092 0x3ee6746835a9f67 0xa42679c3cb19e5)) (q (w 0xb54330808b04be 0x1afc38486e30622 0xbda045c19d0e26 0x1c0212fc2f5004e) (w 0x1fe2148c7470552 0x160418987c50fee 0x2124354868f156a 0x26344d288230d7a))) (q (q (w 0x27c7ac42a991c6 0x3c6c7ac42f78596 0x3eee0118c2c8cc3 0x1d040ef8bab1745) (w 0x13b45ce8c0f0eaa 0x26741548fbd8f3e 0x3efe4d288e3131a 0x316c4ae8fbd1741)) (q (w 0x2694471898d1f7e 0xc4c78c4fbd8b1e 0xbdc439896f1f7a 0x24a45c28f59014a) (w 0x24288849085ef 0x2e429184fb0752 0x1cfc3768a890176 0x23741588a2b0042)))))) (q (q (q (q (q (w 0xd721d4c09f0266 0x148c27d800901b2 0x2a2405d811114d2 0x27c09986ed0da6) (w 0x144431c8bbe8013 0x1aec1b9827101b2 0x23437286e70e5e 0xeb400580770926)) (q (w 0xa1409980bb0172 0xe9c58f80808017 0x13ec06c800f0a22 0x1edc0888a690a46) (w 0x2c37586ef1396 0x1d3434282b3050a 0xea400488090e7e 0x262638133013e))) (q (q (w 0x3e1a005c6bb0d89 0xd9c406407787b6 0x4e4451408d86ea 0x2ee0f681aa8173) (w 0x2b52099c11902d5 0xd7615a8285812e 0x2a74133868f0d9e 0x5ac1b385bd031a)) (q (w 0x33140fa43a782de 0xe9c4818a710753 0x5ac1b4836702de 0x7d45f281ee874f) (w 0x5bc1d3813314e2 0x7be0b5836906ce 0x1bca0facb811289 0xcc04b80ad1cd2)))) (q (q (q (w 0x363c5b28bb7031a 0x29c43a1836906d6 0x1ca427643a786ce 0x2b9c0c68227075b) (w 0x29c43a183a71d16 0x39743bb816f06ce 0x20321d3c16b03a2 0xd9c35686af02de)) (q (w 0x39c2248c16b06ea 0x3d9c2de81e7038a 0x14020e2c3670356 0x1b960268493886e) (w 0x60435a86b70bbd 0x15541ba81c51ece 0x5bc5a78ab301ce 0x12441d3837706f2))) (q (q (w 0x193a2aac16b03de 0x18ec1ae427584ea 0x2e943478af70d9e 0x359446683c704ea) (w 0x16f4470818d0452 0x74405d81c50356 0x5ac1b3836b02de 0x144c1d388bf03de)) (q (w 0x23bc2aa88d11546 0x135c05840bb8922 0xd7656a81c59d2a 0x2ec084816b074e) (w 0x229411881aa8177 0x5ac1b3816f0176 0x291205dc3a703de 0x10ac49841ab84c6))))) (q (q (q (q (w 0xd1457b8033081e 0x744470811f0b02 0x22fc0b5836906ce 0x47e3a180bb0ef6) (w 0x144c14686b31295 0x34ac46886b71546 0xd140198d651d16 0x1d0c1b58a7b11de)) (q (w 0xda40b785f10bf6 0x1d0c11f885083df 0x7bc3c88743032e 0x1dec0e888bf023e) (w 0x5ac1b483a90176 0x117c60a411f82de 0x8fc11e8945107e 0x2aac6b280330446))) (q (q (w 0x7be3a184050d52 0x1b4c734901d12e1 0xce43bb86a7201e 0x47c0f788cd054a) (w 0x47e0e8816b0e86 0x1a8c45f81d10689 0x5bc0b583690752 0x1d0c05d877b023e)) (q (w 0x191c34384e483df 0xdd40b7841b1d2a 0x1a2131c36b06f2 0x132413181550836) (w 0x82c0f780331d16 0x1d0c0f8820702fe 0x1a6202811f02d6 0x55409283030c9d)))) (q (q (q (w 0xdac0198e8b0992 0x5bc1b483a9080a 0xd140b58743023e 0xda41d486a3117e) (w 0x1dec3a1811f02de 0x5560e8816b0176 0x193c04b82590e79 0xdac0b78e8b15aa)) (q (w 0x7be2028743117e 0x5bc53d8c2b0f21 0x2c8415a41f186d2 0x1b3c32682590606) (w 0x144c40f868f0ca2 0xcc1d681f111de 0x7bc69588d1068a 0x17c42fd81551546))) (q (q (w 0x65c1b581d100d2 0xda41d486a3117e 0x1dec08f816f02d6 0x3592034c7430176) (w 0x1a8c45f81d119ba 0x47c0b783690752 0x24c43a180bb0ef6 0x20fa034c16b00d2)) (q (w 0xa14795411f826a 0x15c08f81558eee 0x35e43bb8d650066 0x47e034816b1262) (w 0x7be289899f0685 0x24da053c825014d 0x1ba405383171ba2 0x21f413586bf0d96))))))) (q (q (q (q (q (q (w 0x36c4b48b9d0dea 0x40ec4a081ed153a 0x57c0e886a90fae 0x47c034816b0ea6) (w 0x29e46880bb0ef6 0x7c608482a506b9 0x36c48c86a306b9 0x193a103c10902d6)) (q (w 0x1a8c54e86f504b2 0x74410381f11206 0x23440b5836b02de 0x47c0248043014e) (w 0xbf405e810283e3 0x193c74a8d670606 0x218c0ab836b00e2 0x3fc3ca86cb104a))) (q (q (w 0x365c47083c71f42 0x10140b7875302be 0x5ac03486a70f42 0x2f6468811f0176) (w 0x290c081c4bb1601 0xa0c002873104de 0x1bd443e809700fa 0x2f454e80db12d2)) (q (w 0x47c3a9815f03a2 0x7c4551816b11a2 0x124021883f014e 0x29e0b5811f007a) (w 0x2f60f98f6f14d5 0x3974099823100d1 0x4ce0b580a7114a 0x2a04365882510b9)))) (q (q (q (w 0x2a8c59082b50336 0x37406887951a76 0x2e7413380c90042 0x7b454e8d73117e) (w 0x1f5c367903b1282 0x229409986a90d1e 0x1d4c0af81d1014e 0xcc05d877b023e)) (q (w 0x29e0b5806911a2 0x462068c12b1941 0x3240718a9d173a 0x5ac0e888bf01a2) (w 0x24da068cd73014e 0x5ac81c8e351506 0x346053803301a2 0x3e1206ec35d1db5))) (q (q (w 0x82c10488e11542 0x47c03481e903ce 0x1514668413391a2 0x21f418b830f129e) (w 0x40ec47041f1953a 0x23c0f886a31b2e 0x39a46f281330316 0x1e843eb80dd04a6)) (q (w 0x74476d86a70d52 0x234405d877b023e 0x1ddc095816b00d2 0x1ddc01e810d107e) (w 0x47c0b580a701a2 0x286c477408f8066 0x29e54e8edb0a5e 0x29c76d8f111aad))))) (q (q (q (q (w 0x29e3bb836b021a 0x1a7c38080730d75 0x2044064850d01ea 0x2acc19286f70eaa) (w 0x1e5435386451bbe 0x57c2978f1111de 0x2122039c36b0ea6 0x2512068c325127e)) (q (w 0x2acc2868db50d5e 0x1a9c54480d1129e 0x2a8c3a9815f0f2a 0x1a40538d9700e6) (w 0x1ddc024804303a2 0x5ac08f8405011e 0x1cc54f8b4e80e7 0x5ac04782e909ce))) (q (q (w 0x1cc0648b4e80e7 0x1f62039c16b011e 0x25c08140dd831a 0x1434380857101eb) (w 0x29c5a78ab30192 0x7440b5808f0eee 0x40e78e8b4e814f 0x23c03980a7126e)) (q (w 0x360c3ca407382d6 0x7445a780c901ca 0x1cc053cd2b153a 0x5ac047836906d6) (w 0xda41b580a680e7 0x14ec4c3408f82d6 0x404408940a79566 0x1a9c3698b4f0192)))) (q (q (q (w 0x40c551877700e6 0x3722086c16b011e 0xde41b58b4f01ce 0x15946cb840506ee) (w 0x3cac07c85708267 0x2acc286853b1dca 0xd9c1b585650266 0x434047877700e6)) (q (w 0x3e608f816b00d2 0x2d3c0648d570225 0x1b4c07c89371e22 0x1ddc039836b0d4e) (w 0x23e0b5810d011e 0x1cc118901102a9 0x229207cc06902d6 0x1b4c03987a71cba))) (q (q (w 0x234407c8a9d0d4e 0x5bc6af816b011e 0x4360b580f906d6 0x4ce3bb90110685) (w 0x35cc03781c3035d 0x377411b814d0466 0x10dc6b7862d107e 0x28843c884670bf6)) (q (w 0xda41ba816f14f6 0x5562b2840506ee 0x23bc3df82670671 0x4cc6c2879502aa) (w 0x1f5c086903b1282 0x191435486d30fca 0x74407c8a9d0d4e 0x1cc05d877b023e)))))) (q (q (q (q (q (w 0x5ac034808f11a2 0x252c0a18c8480e7 0xdd472683391b2a 0x369c091883f06d6) (w 0x32406d88a5029e 0x19143aa831710fa 0x8c41ae40f9880a 0x365c470903b0d46)) (q (w 0x1aa43eb88d103a2 0x1a40478073126e 0x2ec3bd811f02d6 0x1e5407c8dd0821b) (w 0x24dc0868a9d1b0a 0x47c04788d100e6 0x7440b580bb00d2 0x1ce3a084ec80d3))) (q (q (w 0x280a05dca911225 0x2c4c14380f98756 0x1d543d5835706b2 0x4ce2d2863e821b) (w 0x53e168809f1455 0x53a0aacc8b1ae9 0x29b477f414f84ce 0x3bdc70c418b9692)) (q (w 0x2a246698bd70387 0x144c47689970da6 0x212437b80f683e3 0x33bc2b888191dd2) (w 0x10541f4881881ef 0x7ce3538785085e 0x3cac4b4804919d5 0x81e35386d319a6)))) (q (q (q (w 0x1572104c58f188d 0xc9a105c1130092 0x269c348875102e6 0x5ce04e85130a22) (w 0xe441e0870d1591 0x1eac3bf8417082a 0xd5412281730a7a 0x45404e80b506b2)) (q (w 0x1d7c3818cd30686 0x10dc54784c5097e 0x17443068bd482e7 0x432129c249048a) (w 0x98e317862d040a 0xc3aa825306ae 0x1f2c08983911396 0x1c2428984ef0e1a))) (q (q (w 0x351c4f5853d1592 0x1edc3f88417082a 0x131425f81730f0e 0x18343164003886e) (w 0x5ce3c387f11bb6 0xb4c05a89db064d 0x1d7c381835706b2 0x1be408840b582e6)) (q (w 0x1b2c2e880d50c5e 0x2d40b881750132 0x1c343a887cb0722 0x144470c89a70e12) (w 0x131425f85130a2a 0xc0248043086e 0x14f454b855c816b 0x22404386fc82e3))))) (q (q (q (w 0x334c04c8110810f 0x34a47f987428113 0x5d64fd87b682e7 0x94e024838d0831) (w 0x9be2af861d082d 0x1c0408987650415 0xe8435d8e188417 0x13bc20884150022)) (q (w 0x3df2142ccd301aa 0x276c02482d18d7e 0x2b2217eccd30686 0x334c77b8a43097a) (w 0x82a181c6a70da6 0x1b4c2178433086e 0x1cb2105c6a70f42 0x297418883130366))) (q (q (w 0x1d0a193ceff1046 0xa4c32543a7847e 0x2d3c5294293853e 0xddc50f8e94853f) (w 0xeb635f87708753 0x19721e0c46b0c9d 0x63415a43e98ad2 0x289c0a288c28823)) (w 0x28b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338198536491371080083545055883648822577143822),(2,1805962143481282566),(3,1179664),(4,164713282907300581937537245383196120678425),(5,247603725516224686323537100806),(14,34155844189827211689476125),(24,65289816399338940839149704),(27,963203790936997240536834424849),(28,12322888955985366491143),(44,8486434619096563007647),(45,14161666199),(50,114910240563337),(51,557135586747643543626013876366),(52,171),(56,121510666289266),(57,311),(58,3568508561317665567574710873074544053856681994),(59,129207382008015),(60,86871888756769),(64,34456525915544701768908806),(67,710602367484690443780088840211),(68,8296213657101981575848109505986585),(69,312047499297970129331802322202770304161591971738107910),(70,1117024664487215299),(71,1794219),(72,557131656484337686070772768905),(74,85772108693537),(76,15089589791725851959306),(80,4169450593402606780464),(83,1139531115335729310),(90,10962522410937311888049353462788049042969142222873),(92,837756398619541537),(93,8855274924974552252467),(94,70730646787499311108546702),(95,4564057202517106535051180687630478),(96,7859263322892843270280),(99,1445724207648178236),(104,37782621648639761320222746),(110,752164366870962246),(112,222846737750257574251306500102),(117,8117553791813754798236),(122,13086957591),(123,2028481148540296019733353320390682),(124,297137347494792792734781767714),(127,409868250168680467),(129,1013430325769355422),(130,66497598520821549844570252),(131,557139516273268787217863680047),(133,74962034730071763123576887),(134,560805281397815644977811022251331831480352),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,247715023680618510),(140,107214867447922),(141,9663946777),(142,8523382169133691535474),(143,1400910),(144,7637668203529170501777),(148,7018337715373481954060030612308060),(150,409870999954382877),(151,123155771564063),(153,111829918476949987696984103),(155,436899746691670033),(158,1053962173465305238),(159,9663946781),(160,53332421509149),(162,127007485796494),(164,4169401060403506970641),(165,8486515705333084176584),(167,299616248301339463385859964953),(169,126458669998286),(170,1040432131384664214),(173,62126165319697),(175,35),(180,1589415),(181,1589419),(182,102266997989527),(183,227),(184,1282428977981034861928598644399261375155879942),(185,1000325373997896039789326901282),(186,874015892652067958760598134798),(187,14905419600110310195234),(188,1589417),(189,1589421),(190,1589429),(193,138554237526210),(194,7505377983706775189520537713655858),(195,96217938993297),(196,11806790001720499306528),(197,36574249064727902658232346),(202,2535566149850188328264132368547871),(206,10846928735012546469894),(207,10847144907794660253702),(208,10847144912192706764806),(210,50583642456090),(211,8523413677836462268531),(213,20605366676720917908702815054700265506),(214,5111781309110353287455068074131570),(215,126456052383911),(218,1612345298024603689),(219,7302553858654636807934968194465862),(221,68726725247035),(224,96218677321870),(225,16617317571327355649384538369299767306),(226,1013417130757177495),(229,8855495628299160641650),(230,64383085321286005657092240),(231,87421443252270),(233,7870322672225898957079418149060642),(240,10994520702001000833034),(241,10994736874783114616842),(242,10994736881380184383498),(247,309514329630138465305336471566),(248,583966414772609378673503750622413647503383),(249,436892599731879950),(250,123708145270862),(254,60149737269758787654810196241998233606),(256,123708346933398),(259,15121570896125348696441392511888572434),(260,1085496168560533619),(261,156546506101198065766588267816342144671770),(262,127243907139973097386860582),(263,39881059109978179613914924384286548108),(264,9298240006267967332527),(265,623988277582909994478114914452),(272,1360113478899417126),(273,1360113478899417102),(274,1360113478899384334),(275,1360112928808026126),(277,792729752825061391),(279,792729752825872427),(280,12550791327),(297,12322888955435275247623),(299,511804786755282129721090455014657052999714),(303,1414163272303001611),(305,4594454426482128090202614201080814515964362784),(310,11289668611578937106450),(311,6774919089568719059797132448415758),(312,11289920815357093109778),(313,6899906535768945041562),(314,1017928977057489010),(315,102816619585650),(316,74962256262121486197055520),(317,100067639189619),(318,4612095878432226017311),(322,30512035821975053840924863109280808301809214152731),(324,8855364983771751915550),(325,8295815047059457006195102043095072),(326,563016481593196636),(328,18136064266755552825303066),(329,115461137539186),(330,103916131229862),(331,1117015863494377505),(332,75264192533139554221342835),(333,563012079788089376),(334,9298276019114752237646),(335,14698307738),(336,62129386946608),(337,1135043461982617789),(340,4868357695575536308212293714706464),(343,1396146674501828646),(344,1396146674501828630),(345,1396146674501730326),(346,1396146124410372118),(347,8523409193479026483315),(349,828762946816860199),(351,1445708812874612768),(360,16321753051493542756696070),(366,614054529363309102598229131288),(371,8855274856800871374880),(375,792372901218956279758641651726),(377,71952335094390630085134960507564015639),(378,1414163272303001642),(379,39881586497192807100286866479332458527),(380,940939013525403961419945697309),(381,94909974516707936260407322),(382,47521746744197034613650580761506676754),(384,7158187983745028841627),(385,1349331213576606419231832020547063060069867543),(389,74962256073004386170961950),(396,11585118260682304167978),(397,14020088509751536082989),(398,10469253145),(403,3568541202006726980068712615176941253043683344),(405,1139513522210095258),(407,9335106450275016491162),(411,170161290386944800003544725980745203728416),(412,1302582),(413,9150666024530091565088),(414,37783396411922744837668895),(415,136355549864130),(416,94905289007684416478355482),(417,10551947470165694996494),(418,463901001343385614),(419,113813212414094),(420,1022662088029581465168818470943),(421,69519064483545852848431127),(423,2292159902540341538861246558117922),(425,175925887434800),(426,175925887434784),(427,175925887369248),(428,175925618933792),(429,15772426434),(430,123708145844382),(431,30226244894692669781499910),(432,262473514573395310948597170186),(433,2028471242300489109506482273075206),(434,29922832695026112912244742),(441,1805998431794724936),(446,1121522765348323442),(448,9298172435776318439457),(449,1139531116543754394),(450,69823288434587174737920102),(455,1468216364308684806),(456,1468229558448218118),(458,8671010162719537586375),(461,126457663258823),(467,11677868081),(468,15101091960),(470,1472695771055865862),(471,8855473083357954695207),(472,1441214007192444960),(473,131957033328807),(475,517286689366230118061172669833153459150879),(476,118761148981399),(477,128657693171867),(478,8671010165468115255410),(480,124256760250451),(484,2028466290842674116885172300431366),(487,2211005499581924213504224828604426),(488,12175328513094859710474),(489,12175328519691929477130),(492,71032509456153477933236378),(494,119860593524939),(495,1441214007192518703),(496,128657491853515),(497,128657491869899),(499,1630361895557537869),(500,4464634536727041998881),(503,2515288693821595278891962281033762),(504,563003285641297949),(506,2535585955985303143781221217329166),(511,1135039063399211180),(512,594280738806936846278479700010),(516,960738189015586722443776229393),(520,1396207697397170198),(521,12322785372643846045710),(522,1504246261309063182),(523,1504246261309030414),(525,87421443252366),(526,118761148956823),(536,435578046205519662110949182453532078579718),(538,563003285104230429),(544,1843312),(546,2535600812172690388554471153336337),(547,139101241565341),(551,995415378645115086),(553,62569475050789542951002254),(554,8634058098081557733406),(555,8892285520462017511618),(556,954878033860771985),(561,1013426478418247825),(567,96768433111086),(569,1522266157712302098),(570,1801502528748806162),(572,14295916658),(573,120410819158130),(574,14698569842),(575,119860996235379),(577,34458075608697675058839579),(582,136351656902713),(583,2535598340524442599377111775199264),(585,542281209981927381692559122446),(588,11621714496409299034126),(590,1139547057650327610),(591,3689560502618242146321),(592,37783101309053561758670880),(593,8634067138824910782578),(594,73752592536779443454320793),(595,1058448728715903022),(597,119310703411353),(600,12986944727638216384544),(608,282280554095039643588122443799),(612,113259361722383),(620,1121523314701467842),(623,8670983143870552391874),(625,36574286124867380446691360),(628,1441220604195176480),(629,571983612963129055019895357466),(630,432),(632,1558296054712647754),(633,1558296054712647706),(634,1558296054712582170),(635,1558295504352788506),(636,8486322008206566809616),(637,1585320401054597152),(638,123709622419650),(640,542281209391555010140188172302),(644,986403780672307293),(653,1368214),(655,15052993577442286829597),(657,1585320401323098144),(659,120407194837145),(663,139103322202307),(665,1139532216458084546),(667,1139539913039519898),(670,1585320401323032608),(672,124523824041332732282142752),(675,10470228001),(676,86871888822305),(677,2213825479221526577166),(678,1040453023850643650),(679,1053948977983373466),(680,12987016787981636993041),(683,563013731606028348),(684,555396320233986056471815510634630555992074),(685,29319845686869884500394006),(688,96722109187342873920225336),(689,2454453842597533747582325095989266),(693,14508844000472858901004302),(694,2066251526631850164238),(695,931005871429744089640752521246),(696,53332488683552),(697,37783101309053563839307835),(698,37781108803954884980383758),(699,11437526324480443850790),(700,563016481593032760),(705,194620672491619),(706,194621209362531),(707,194621209395299),(708,129208120270962),(709,15705358563),(710,15436898419),(711,15705333875),(712,1135020366264647741),(717,9298240005718076661856),(718,138555177132226),(719,102815008792729),(720,13020659899),(724,113652235457531251960594505),(728,66196141946244982651985978),(730,1116992773346951200),(731,940906974040123966614305194043),(732,7018308004812538888719964559761467),(739,124256760275058),(742,87971601793048),(743,13282160193960348811304),(744,13282196222757367775272),(745,13282196226605859799080),(746,136905372786883),(748,136904701657289),(750,1121499123901980838),(754,515045622238861879591110434838),(757,30790016974870),(771,563013732679770189),(773,277331515939561726010775109666),(774,37480722275694266527842348),(775,544999334170386520),(776,76473450479738993033724076),(777,1085496717511073962),(778,1139539912234213546),(779,9150666051477120147631),(780,1135039063399415980),(781,5111763977948954719381432126767249),(782,8855419053355559501905),(792,139100435972153),(794,75264155662188647130833010),(795,20771621603098540048358049804645171234),(802,413),(803,134155586912370),(804,134155586650226),(807,124258908258418),(814,66528238829624),(815,6714970653592272502815),(816,2676403880956371528608055507274922307856105503),(817,20771621605576233810990787261303758882),(818,931043344219167655751412285492),(819,921139219441970303187357696050),(820,1139547610090455154),(821,136905641074802),(822,1121520564580032626),(823,139102516559986),(824,1414162721943052317),(825,138554573152450),(826,9298276030114096889970),(831,6751778579393078878234),(836,12550856818),(837,7342856270845887814182767992504394),(838,1121524412870746278),(839,420),(840,16617317561419300461217300369379508230),(847,7870515857365382719099762496520224),(848,416),(851,428),(852,424),(853,827043686533867342118183862342),(861,1751918947952836614),(862,68723436552224),(863,1769933346462318598),(864,36271464338120168576712728),(865,1787947744971800582),(866,14315123789751604543522),(867,2312442301262406305528384630046738),(868,1823976541990764550),(869,1841990940500246534),(870,15089887040847405711394),(871,3449143),(872,100957333674368742474727496),(873,3514655),(874,3547451),(875,1012735900393213761052850970642),(877,3186959),(880,3481873),(881,14499591230488700059682),(882,542281209981927381693565763615),(886,3514649),(888,3186971),(889,14206428078128464511811598),(890,32438948806682),(895,23879015370781403396653070),(896,17594266632214),(897,3547423),(898,14647165183078376472610),(899,14794739135668052885538),(900,1769969634775760968),(901,3187043),(903,1058452577610752154),(904,3186983),(907,3186987),(910,3350827),(911,3383599),(912,11806479189566281744401),(914,9187559539074044993651),(916,3547439),(918,2271877479334687806636249575604240),(919,3186995),(922,3350835),(923,3219787),(924,3383607),(928,3547447),(929,1425454),(930,1117015865104793657),(931,32989308665882),(932,127007083249814),(935,2515266397298923014271456770277404),(937,101),(943,3547457),(944,109412398870107956041179215),(945,2332742054721878788405404268511246),(947,3285329),(948,3318091),(949,1824012830304206920),(950,1837523629186318408),(951,3318099),(954,3187019),(955,1294366),(956,1135033560404377661),(957,1884262),(959,3383631),(961,3481935),(962,3514703),(964,264949393471234821048244518918),(965,91277921235013572783104045),(967,3187027),(968,1966192),(970,1277980),(973,13356005721448725102666),(974,1504253408134668358),(975,3383355),(976,3514715),(977,307039356319764441765379637276),(980,1013431426891849922),(985,34156139337732942140399648),(986,53332220182560),(988,8634067138824441004186),(991,68723436568618),(992,8264961083726608728111),(993,3449191),(994,3481959),(1000,563012083009781840),(1001,3416427),(1002,123155973857313),(1003,3481963),(1004,517972787932479526),(1005,4612231017211802509372),(1007,63140865388219903370051416335550390344),(1008,1040432681274695731),(1009,63779392733266),(1012,76171182108771461058199608),(1013,62126165450784),(1014,1441184320109936669),(1017,3383667),(1018,1117021357562339383),(1019,3449203),(1020,33801217365467661710479232388333880489371964375074),(1023,4237642504136567911247601883830629527078772770),(1025,1008926173902356513),(1026,3088737),(1027,299613227610234533879222730786),(1029,36574286124865180886564896),(1031,97019654687312215718232095),(1033,53330005327897),(1034,563012083009585200),(1035,1053921485226065969),(1036,53332488618016),(1037,481935193277063238),(1039,68727262249052),(1040,563016481593065532),(1041,66524144861216),(1042,123314123386406114666217497),(1043,4612194984015730008106),(1044,788217356098625591),(1045,4169450593402606714912),(1047,702640715096104976),(1050,936862535503691847),(1051,11437526317883373985814),(1054,481918149437308975),(1060,4026925088),(1064,26391433527334),(1070,1245208),(1078,463901001410535438),(1082,436899196801646618),(1086,32989308600346),(1089,252227419736555537),(1095,871584749913088801011032358944),(1099,1032479775902164654429017956383),(1103,124259109585010),(1111,544997681010171936),(1117,1499286),(1119,1490998),(1121,15503917263),(1123,123155906789409),(1124,37783138157505163081015310),(1126,1687630),(1128,1785946),(1130,113808983597131),(1131,15089999657227509891106),(1132,37783101295536165739692064),(1136,1917034),(1138,8855491084563197567006),(1139,62126433886240),(1141,2031736),(1143,2064508),(1144,8633787858466026315806),(1145,517946946456313882),(1146,2515318406800869481699318296150048),(1147,95662813470735),(1148,1080959577744670752),(1149,927828394321231905),(1150,544997684231733304),(1152,450647957179610338971116322833),(1158,12322861933837510909966),(1169,7140032177226632345236223594078240),(1175,66527433523256),(1177,708163969013839053447290413078),(1181,708167596529302768272017711126),(1185,30789479956497),(1187,8486326499166240120864),(1188,74962256289203565623631904),(1190,508960090113040416),(1195,4464621025927824343072),(1199,544997684231667760),(1204,409860003831472150),(1208,10551893420373096783894),(1212,1053962723153625202),(1219,986395533261389980),(1221,113813011087375),(1223,827030392408090240864179445777),(1224,2434168957717639150332246824861728),(1226,1040451924406165709),(1228,503678055741790088286143465109240276279323),(1235,15052993577442018426905),(1238,12323397901226233946126),(1241,34155733468823775514845216),(1242,1504280895925338182),(1244,120411020378226),(1245,7383589410300383433029353218596896),(1246,517946396499173398),(1247,12322934001327489499206),(1248,43223710147101425825742879),(1249,196819561537571),(1250,1040451374582775923),(1251,11142342353119804121105),(1252,96722588838731328396951584),(1253,3383583),(1254,37782289436121743336136726),(1255,1040432130981970062),(1256,9150621011627119288416),(1257,9150621011629736509529),(1258,69518842983037269615321177),(1259,2176931990524217401358),(1260,15200626076826045120544),(1261,10551947470165694996502),(1262,708176663915671796788658708502),(1263,1058459725644046478),(1264,168798831366707088053488701717602577555490),(1265,2066251526631850197006),(1266,12322785372643577421855),(1267,3449209),(1268,5030631862445306618670890688569376),(1269,12986944727088460570656),(1270,8264979067335235330075),(1271,29319698112917294823981070),(1272,995415927595483293),(1273,96723215973965194959642656),(1274,1585320401054597151),(1275,411078048925822023393198867443441444667426),(1276,1292586425544015904),(1277,1072086298937728802744458010638),(1278,986375740105891990),(1279,321),(1280,842260552030011537),(1282,3088695),(1283,819742001720664094),(1284,29319698112917294823981078),(1285,355810211233259546),(1286,563012083009683516),(1287,1013430876397371545),(1288,13960339651),(1289,3383611),(1290,8855148803293056737310),(1291,623989487689330235919275655198),(1292,594245071879327059109264850984),(1294,4026990640),(1297,918843188655153305),(1298,120960977551474),(1299,127007485771918),(1300,1058448728514576526),(1301,16926990841650492131721238),(1302,123313975794438577060413468),(1303,4243233054552609906714),(1304,1058448728514674830),(1305,18438295717155610491609113),(1306,11142297321521979711530),(1307,309519165923712734181814820878),(1308,1035946675645563080),(1309,1441214006924009504),(1310,96768164479022),(1311,8855274910680699306016),(1312,131956495843440),(1313,16617317566374689056132723329823137815),(1314,517973337956999210),(1315,12322934001327489499150),(1316,34155733468823776454246414),(1317,11142315338119512449038),(1318,123154966257695),(1319,4464621021529240895520),(1320,11806479219253095694365),(1321,1589427),(1322,1040455222873677969),(1323,1013406134097330321),(1324,1013412731167154326),(1325,136903023099982),(1326,1396182408629731366),(1327,1441220604195176496),(1328,9298276030114432434290),(1329,14027399318),(1330,1053962173465280654),(1331,981871589849776161),(1333,1053944579131490446),(1335,37782510797050629058805791),(1336,1040455772025577647),(1337,9150638968851158327395),(1338,517249969361716922252418954640481151582236),(1339,1044962122311065775),(1340,132506184548448),(1342,121510666289355),(1343,37783211994024354503131168),(1345,123705729687694),(1346,32989040082969),(1347,1441184870067208224),(1348,3514721),(1349,2892097),(1350,37782510941179011878223904),(1353,1414190210337841178),(1354,3383643),(1356,3416379),(1357,37781108803955435071840270),(1358,1523770),(1359,86322065391674),(1361,1835104),(1362,13651563455843972562967),(1363,127007553347786),(1364,9335038906177552965786),(1365,3481903),(1366,1693419988130242616),(1367,579393721486876025016562384936),(1368,116561924391106),(1369,14765744323),(1370,3758489632),(1371,37783174879837282938126358),(1372,792356586808438597562869219360),(1373,30789479899153),(1374,4612194978516896579613),(1375,96722736412686121257336864),(1376,1040432131183337622),(1377,9335038905077571535002),(1378,3416445),(1379,932341891634380959),(1380,1747451636638908488),(1381,7626810007714714941075601494573086),(1382,1657386792527863825),(1383,63779392602162),(1384,8634112177563386011744),(1385,102815008776282),(1386,1597590),(1387,70730646877534465519370282),(1388,15053047625036465766440),(1389,2213825487468333629454),(1390,1058466323049865370),(1391,3416411),(1392,114363102470286),(1393,108203104070562660382826534),(1394,138550948626493),(1395,15503745190),(1396,13208413754460270542886),(1397,486447589735653418),(1398,8301958157414907936913),(1399,3481969),(1400,1135030266030686301),(1401,12987070831177367224352),(1402,2213861508018545573910),(1403,58830449360938),(1404,563013732679901244),(1405,10067058759),(1406,130872677081337733121826838),(1407,8486344547104082747565),(1408,14497112214),(1409,106390084321065885076414496),(1410,4612208486565724749856),(1411,69823546711526053099217038),(1412,8486484158686758821927),(1413,12987016787981905428497),(1414,2312442300355490579888528234397719),(1415,2312474499490454489182211777249312),(1416,3039543),(1417,12987016787981637378080),(1418,6125911694626787390532569165717521),(1419,13577366650333239713809),(1420,52174227224088951577941800193437548550),(1421,1441184320109928477),(1422,1441220603993653277),(1425,9298275992726473170974),(1426,3416435),(1427,11142315338119445266446),(1428,13651153631026661179442),(1429,25841274978329),(1430,136349642858551),(1431,9150639005139001606187),(1432,1085484072456282306),(1433,13872514559911175979064),(1434,13208332681418425950255),(1435,37783211921946417352228890),(1436,1058466322848465038),(1437,96723216208173269390852128),(1438,277330306866150144393750085666),(1439,1139543212648317098),(1440,3991996744684384869592982791661288652735299618),(1441,136352528539703),(1442,13651113095330943262770),(1443,9335070426976428245106),(1444,11585073225236054728730),(1445,8486511180284925698087),(1446,563012079787958289),(1447,14698438810),(1448,34458075586179676921987090),(1449,9298086821201158496334),(1450,262466865186225991416331452422),(1451,113810124955694),(1452,131951059410991),(1453,14020088508102268911676),(1454,8301976199303892484210),(1455,118761148981398),(1456,123708951306390),(1457,13577366650333239574576),(1459,1139532215182966941),(1460,563003285842821152),(1461,104576031409769848825667615),(1462,2028374673607142817089751238328326),(1463,3408030),(1464,14094508182),(1465,120410617782426),(1466,119311173279886),(1467,986388384623804530),(1468,1013431422864801934),(1469,1116994974383554617),(1470,12765709902292852490266),(1471,120406859235442),(1472,132506252238926),(1473,74962256073004392680521758),(1474,8855419042361449373723),(1475,842273746773524594),(1476,842273747041992818),(1477,131954415902894),(1478,277331515939638287204775952418),(1479,120411019985010),(1480,66499000275189672045895722),(1481,517249969260297448407202804071014118785058),(1482,1013430326775750810),(1483,6715263390866586460175),(1484,1080957378722119729),(1485,1017928977057505394),(1486,517946396431958042),(1487,122105197404644304371384354),(1488,247611886318976968973818789919),(1489,136122750940485778154724214206602305159174),(1490,481935743771099215),(1491,563003285842837578),(1492,127008761307175),(1493,792375319070627035314632597536),(1494,563003285842886688),(1495,127005875363897),(1496,6125881982252345275668867631603802),(1497,986399382491603098),(1498,1360130521329647633),(1499,127007687565462),(1500,500916249596007452945182747866694723174472),(1501,1139513521471742109),(1502,87421241901089),(1504,1013430327245922507),(1505,1139539913509396685),(1506,1139539913509298381),(1507,12322780866295170981919),(1508,932332544308986001),(1509,14508844000472858901004305),(1510,13577312604388663763017),(1511,986376289995956366),(1512,113810125037713),(1513,120402764980251),(1514,13577312604388730871887),(1515,12987052816778052313120),(1516,91268995489841),(1517,927828394858102817),(1518,123155906756641),(1519,4612194984015663063088),(1520,7464550728467797728603775821422622),(1521,511804786775564539324151757568452537450530),(1523,13577366650333239574575),(1524,3506223),(1525,810744151738220686),(1526,136352462463135),(1527,104576695564622343550132250),(1528,13208413754460270772294),(1529,936862535235256395),(1530,1012672735531866478068896120864),(1531,94904624852840169098043423),(1532,1135039055814598703),(1533,12765561280205473407007),(1534,74961665912330613857763511),(1535,1080977165501472815),(1536,9298167939323516395550),(1537,9298276030116244635762),(1538,569514684466311547505743290383),(1539,1080987069696835665),(1540,9298212975317508284491),(1541,708177871660773688811612012558),(1542,4464634540573118095392),(1543,409860003831472142),(1544,10551893412126692425745),(1545,11806425144171730042905),(1547,61146921975065661993044060364001869858),(1548,139103925305450),(1549,37783175028475312430604314),(1550,9298240006267967611082),(1551,986391133402898577),(1552,9298240006267967471818),(1553,579423948580465087207121109137),(1554,8855491099951259574315),(1555,129208120254578),(1556,13577366650333239771216),(1557,1360149213027319846),(1558,262473513392659557448776220682),(1559,96723363809133159824875552),(1560,4169432579003828797472),(1561,1013423729169129617),(1562,12281913441),(1563,1711436585663037499),(1564,118761349963929),(1565,1013431426757443741),(1566,8043600154838469697559),(1567,96723215838844014482128951),(1568,14020088509751939129436),(1569,1116994972370288697),(1570,981903480251269235),(1571,132506655146185),(1572,1666456668710273139),(1573,8043708259925788049435),(1574,1013431425616593053),(1575,623994323983093688972834766890),(1576,9298275989428407902297),(1577,129208119640178),(1578,7626493056676983223126425174900808),(1579,139103389261938),(1580,118760544854169),(1581,1080990919330226329),(1582,126034464707929516676702239),(1583,4464621021529240764433),(1584,1378133375638200343),(1585,111838108835827811588194388),(1586,931005871798895180185370263648),(1587,1085496717980950733),(1588,1116992773749678110),(1589,63140865398124028221031242144504447048),(1590,15503843522),(1591,1630361895557636173),(1592,13318999609771288756258),(1593,1117024661197946937),(1594,136901680922682),(1595,114852565094406983399596124),(1596,74962256262181963698995232),(1597,14094483479),(1598,842273197286178931),(1599,111234457600773039487164461),(1600,74962256181087482048905248),(1601,127558852821063),(1602,11806479223651947700256),(1603,792356586586802898517040226336),(1604,1080950781651591198),(1606,34155733486838174024327200),(1607,1040451375187173491),(1608,14496194583),(1609,120960977158219),(1610,62126433763345),(1611,8265069173412978876431),(1612,8670956116774357254286),(1613,9298140911124588765262),(1614,8855364983772758269967),(1615,13651113095329265180691),(1617,837770147146154099),(1618,1121523315976560841),(1619,9187528014428624052377),(1620,1441220604195110944),(1621,6936818044912748806259),(1622,247605539200129040543652315146),(1623,10552181678238582693913),(1624,911193692718559914615343013959),(1625,37783396411922744770560031),(1626,108861718208595),(1627,129758144053347),(1628,87971601760283),(1629,247724370401951767),(1630,111225787599529900205940815),(1631,932332544577454225),(1632,127558852821199),(1633,8892389116448727490754),(1635,17531121683048928624328710),(1636,1121523865060548665),(1637,792354166521639932313790054430),(1638,13651153627726985224245),(1639,14020088512500852293692),(1640,544759510679549847462653173908),(1641,10551947481160811274251),(1642,66498484090639526938230929),(1643,15089945614031377539106),(1644,13208413748962376736809),(1645,114363101986891),(1647,932332544376094766),(1648,36272091640008665385730100),(1649,14942272545964605792262),(1650,8855274878243026100282),(1651,1058460275534569670),(1652,129207784546474),(1653,143617366974359995321851920390),(1654,1630397080533745738),(1656,14698430578),(1657,13355924648407215857675),(1658,127008694198414),(1659,1040448075846967490),(1660,911198830801286066893874798640),(1661,34155991763780352531103776),(1662,37783396492985339107278880),(1663,106665245892762),(1664,986407079543119986),(1665,15503843417),(1666,1080959577744703520),(1667,1010265462141132823407404638240),(1668,262473513392673069347169959946),(1669,2150183024433192946639856491315210),(1670,9297978754050212732982),(1671,57128644878783260614418486),(1672,52174349017582079009859655311515041832),(1673,14020088505352482938909),(1674,255045873156951779398740230154),(1675,139100435710006),(1676,139098825392161),(1677,15089702383366206349318),(1678,1441220608355901472),(1679,14020966716625668972576),(1680,14315123789751940145186),(1681,747805852612901954708832616486),(1682,792357796619945124310748626976),(1683,1441184319908610073),(1684,14905419600110645796898),(1685,986403780672577695),(1686,102816485294234),(1687,132503365746742),(1688,1085463728873414798),(1689,1058449279075868826),(1690,139100435644470),(1691,1035927981598785678),(1692,139098825359393),(1694,1013412731167154318),(1695,124259512369266),(1696,4612167953620597448730),(1697,8670987648019868377263),(1698,698121168188039223),(1699,12322906976431257542670),(1700,981886983817388059),(1701,6369300612288459074867893543829551),(1702,927827290380279867),(1703,1008925625757204537),(1704,139098825031710),(1705,788223402808057895),(1706,1121523865061097589),(1708,1135011021960126620),(1709,481918149437284378),(1710,981868287690743863),(1711,1017928976990388338),(1712,1121496924475826326),(1713,1116979579208007713),(1714,13893132430),(1716,136904701649103),(1717,1134986279256989745),(1718,8043618185727237677083),(1719,1657386792527716369),(1720,37783101309056310470508561),(1721,1499295),(1722,1040432681274695830),(1723,13020553358),(1724,113812541137055),(1725,1657386792527724591),(1726,13892968607),(1727,927828394320977935),(1728,7261360160768999016160686343028808),(1731,15772180650),(1732,1017933924792713330),(1733,120409006981234),(1734,1040455772629549230),(1735,127008761307302),(1736,1058470171944542378),(1737,1612398074918617126),(1738,10671546392),(1739,129205704024239),(1740,13577312602188029493265),(1741,11806974655902626807840),(1742,11031603344631304355874),(1743,355810211233259542),(1744,11437499272096421175334),(1745,3800385095994014294027),(1746,117108257243250),(1748,1008892086827352125),(1749,8671010159969080557682),(1750,15168348274),(1751,4612167936026800947247),(1752,7600896314770914394139),(1753,8855274911783164182555),(1754,12987016787981905813536),(1755,8634112156672665083962),(1756,8634112154473641828406),(1757,986391134678106271),(1758,106664440488106),(1759,91277847448039477437923375),(1760,127007484731407),(1761,14905446625006609326090),(1762,121510196109427),(1763,1080950781652107297),(1765,127008760971335),(1766,76171182081785596146475040),(1767,1135026963334570077),(1768,15101091964),(1769,74962256181103973447884832),(1770,9150593952648576835612),(1771,9150566928848098377817),(1772,411078048925814595148352666896638757109794),(1773,12322906976431257542726),(1774,96217938911248),(1776,108203325485551235583762470),(1777,30790016876566),(1778,10469253151),(1779,4612194978517769216032),(1780,1053962173465280527),(1781,14351922699557398528015),(1782,4464621025927287398432),(1783,37783396411922746918273056),(1784,1135028616763613340),(1785,1135039051452506144),(1786,132503634182202),(1787,1630431714076123171),(1788,13577348635934797389872),(1789,13577348635934797389871),(1790,12064621012759039246370),(1791,70730425516595134570651674),(1792,277330306866190676790396420130),(1793,12765628834750780792858),(1794,990912328639144093),(1795,2028481148238765635688335702958102),(1796,2176968032515577339926),(1797,9298140884736309698590),(1798,896306371617738378730550288463),(1799,132501755133982),(1800,2515308503280075520234416035397666),(1801,1040455772025569327),(1802,1058466322915647630),(1803,1013423729169260689),(1804,14315123814493904920648),(1805,1080981022584717456),(1806,277331515939561726011110711330),(1807,8892344068353730928655),(1808,123155906691105),(1809,8855364996965891448886),(1810,139100703948858),(1811,7600878300365559554063),(1812,113262718074895),(1813,113809185431598),(1814,113809185431582),(1815,9150512881256066441231),(1816,8671005645374336917646),(1817,193132550029904561722414415878),(1819,120410617364573),(1820,517972787999858726),(1821,83566574952471),(1822,936862531476611143),(1823,119860794867915),(1824,1139534415481421978),(1825,309519165923789313519502458912),(1826,9150666051479267508390),(1827,9298276032309361516649),(1828,936862535235526801),(1829,1040455772629549103),(1831,1121522766153629891),(1832,13020627127),(1833,4694475664285441633123424192337446827991564322),(1834,9150418327108396056727),(1835,136354542354552),(1836,9150666053128802877545),(1837,10604478497),(1838,13087727775),(1839,871585955296764236878052032544),(1840,101167352135833),(1841,76171477238698530483658866),(1842,623987673857896909578877263898),(1843,792357796324554009355804409886),(1844,107212988153889),(1845,1657386792527921199),(1846,277331515939561726011110653986),(1847,86871620321313),(1849,247606446115881703097323814922),(1850,9150404784419448447030),(1851,11585118278274758623263),(1852,13872496542763753201720),(1853,123157852454973),(1854,14020088508102268911645),(1855,16644587703),(1856,9335169515515353694236),(1857,111833718681875605451677746),(1858,886437612163849164542370693178),(1859,52174531574135881641439197620817240110),(1860,11437499272096421175318),(1861,927848736225615887),(1862,138555109695602),(1863,8486430115490425069607),(1864,74962256072996693952176176),(1865,8265123242997524987979),(1866,1769667),(1867,8633913996085943459883),(1868,67706708771828323725033504),(1869,123159933321309),(1870,7505115550093174195750185911320626),(1871,69518842685763405895426071),(1872,1117025214511202418),(1873,1035947774888296563),(1874,896331460222980056011221336171),(1875,9150620988537844391975),(1876,9150593986731289845789),(1877,492770742851743850281249112283767907377248),(1878,411077715827796721407849408258558233034758),(1879,7261682063565781206096727329161263),(1880,279804675603033005058632851490),(1881,1441184869798633497),(1882,15033630753),(1883,23878056036510077672480790),(1884,990463861641951598581708652594),(1885,72543814246066556087255072),(1886,139100435513398),(1887,6125901788082387373775800200724527),(1888,7890052946971171092316472484290583),(1889,14942425704640249831496),(1890,9150566931048664883227),(1891,767611684168065468537604784168),(1892,15053106169082507141192),(1893,14942074387581001416719),(1894,1134993975837728793),(1895,65893320177534707198853134),(1896,932347937874485393),(1897,74962256293718161173700783),(1898,873801694353547421),(1899,91268994965550),(1900,8670956117324985655441),(1902,788217356501598353),(1903,2069053383298060412922936460328966),(1904,123709152288921),(1905,106390084321065885076029457),(1907,14351832620417824284678),(1908,53330340937759),(1909,1116992772810154000),(1910,1085496716705767594),(1911,13208337187768711716937),(1912,1441253593973219360),(1913,1008902534469902369),(1914,15033565217),(1915,14351814606019314769930),(1916,33798608172834084806772845579677294219875745857570),(1917,9298276029017134923869),(1918,96768768688167),(1919,1441218405239021600),(1920,10884029392041627942946),(1921,12550660142),(1922,4612203994514123972650),(1923,6288294709540321106910483858055195),(1924,13872496542763081728041),(1925,108211921663782136115421222),(1926,12987052816778924777545),(1927,1824007332746125330),(1928,1013430326775996573),(1929,4125806661722910743014263376384913609589063714),(1930,549957784193497929607120731413282958934050),(1931,1825612476385536330874805383479311),(1932,4026990624),(1933,127007485706263),(1935,20605488376131206670254114306051637282),(1936,1010267275345448851108805279782),(1937,487304290122605574901487157182466651111458),(1938,86441553765684210439553055),(1939,15033679905),(1940,17780452830676257372643791779796344850),(1941,17594266599438),(1942,1116992773615460380),(1943,9298276025712023183453),(1944,11806461172968749006865),(1945,3288653839),(1946,1441218403963764753),(1947,1441182120080048145),(1948,2515266397298923009767857142906908),(1949,14020088509750865256508),(1950,871585958248666644077842006032),(1951,960673812940915499691307376719),(1952,309515236545922659105659748386),(1953,708177872841491411418101317646),(1954,842269349196734606),(1955,539769060099315557196938428422),(1956,360331405596942367),(1957,139104327958624),(1958,98967590625448),(1959,8670992143371145175206),(1960,9298140877039728304144),(1961,1135039057962598461),(1962,4612203964823819771929),(1963,8855491060922825105507),(1964,39881261899389527615064919489227513878),(1965,539779337260333621221463228444),(1966,123617277286604795088936994),(1967,1121515616441974935),(1968,287),(1969,2176931999320511864846),(1970,101167351930931),(1972,11878760480),(1973,138544975421531),(1974,270248416054075421),(1976,9150404794864540024864),(1977,792357796619918102712984354848),(1978,76170591488721168286089246),(1979,534850550051491076043279876240),(1980,1040455771824242862),(1981,127006680727726),(1983,517946396431851546),(1984,11437499269896189689875),(1985,16949685320931284633034605010952142854),(1986,544759510679549847462653173900),(1987,129207382008010),(1988,1288112508703596558),(1989,277330306866150149341753778210),(1990,8855491110951476633678),(1991,1117005969499996217),(1992,16643465271),(1993,16644489273),(1994,1135043453861175351),(1995,120960977158258),(1996,539769061058762446553242501160),(1997,9298212975316300472413),(1998,936862535504150543),(1999,932356186828316687),(2001,12765628834200420605963),(2002,98967926169768),(2003,7018293135022669957784852675117087),(2004,108203104088588605979025455),(2005,931005871798913197877985361976),(2006,931005871798895159290219675704),(2007,8855491099955487432747),(2008,9298140900131283918875),(2009,117270416733627991049125920),(2010,7600896314764337471503),(2011,10551974491763392094230),(2012,1135043461311635570),(2013,262473513392659557448776220687),(2016,9150422813660022513722),(2018,9298086840441269624910),(2019,9298240005716868702286),(2020,940910601039015841510602686524),(2025,1117024664487215311),(2030,8670987648569691291822),(2036,8855139796093801996316),(2040,74962256293718160435437736),(2041,127005942538415),(2042,16644833463),(2045,10067058771),(2047,932352336927637648),(2052,10201341985),(2053,138551485767836),(2058,788217356233130129),(2061,1139517370903290013),(2062,1499159),(2063,102815008776220),(2064,13020618809),(2068,1139531116342124698),(2069,16644497505),(2071,203417369329699),(2072,132503634411578),(2074,126457663250569),(2076,10469777441),(2077,109412029908202684592807978),(2079,1085481321395208337),(2080,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da20cca4d1149 0xf040d244679d86 0x294c33a43c182de 0x107c201449182de) (w 0x3714091441f8842 0x1516535874289cb 0x416017810515d9 0x22d205cc0b9123d)) (q (w 0x71c7d245559596 0x1f6a0e3c233046a 0x19cc6114233861e 0x15f423084650206) (w 0x1c42e84d70d62 0x4ac3bb81350262 0x118672d8f270a62 0x2ac42e8b950639))) (q (q (w 0x21722aec12b0246 0x3943ca813b1dc2 0x3dfc45f455d8aba 0x3946b98a9d0f2a) (w 0x157e2ae847d0192 0x4ac3ca813b0b99 0x24c35882128277 0x4ec0be85270a62)) (q (w 0x15741b584770abe 0x36544fe413b8256 0x4ec551814710ba 0x40e4551421388c2) (w 0x118409d82130a4f 0x84e57288f28277 0x3692230c459084d 0x238442e8743145e)))) (q (q (q (w 0x32454e81471de6 0x22fc0958123024e 0x40220a3caa31ae6 0x1a42fc455d8156) (w 0x51c1bf83dd02de 0x51e551813b0aba 0x51c02a87d5024d 0x1545de41478256)) (q (w 0x72400f437f8aba 0xf0200fc06b00da 0x1ae4758f9307d2 0x2cdc62981db11c1) (w 0x23bc1cd8513062e 0x1ac26e8669096e 0x171c80a874302de 0x5bc468837b1ae6))) (q (q (w 0x3912035c37714a6 0x238426e88ef0c22 0x23cc5178c39062e 0x4ec035847f1d46) (w 0x5a40b78d73117e 0xddc0bc817b153a 0x32e480a874306fe 0x51c2ae90090256)) (q (w 0x2b545b88ab080d7 0xf7c1f58e1c8393 0x6ec5d38a5f174a 0x96c4778513062e) (w 0x1d543a082af0d5a 0xb940cb864509da 0x11ac062877b058a 0x5e42558397076a))))) (q (q (q (q (w 0x288c0e48ab102fa 0x402480a874315aa 0x4ac468815f119a 0xdfc6b988bf0276) (w 0x1ac0a3855d153a 0x2ac2035cef51546 0x288c2598393039a 0x51e25580ab0256)) (q (w 0x20fc770814310b9 0x3b8404a41c986d6 0x113a0e6c553092e 0x46c42e8ee1028e) (w 0x13f42be81cd0a7e 0x21720a3c12b0d62 0x150c2be84d70236 0x3bc09141cd8256))) (q (q (w 0x25609580950156 0x72404a81cd028d 0x31435a82e4812b 0x365426b8a8300ca) (w 0x5f40bc814310ba 0x4ac0e48d73000e 0x196035813b012a 0x646b9817d05c9)) (q (w 0x30e424d80c10186 0x2c0409586b508c6 0x3b8200cc0ab09ae 0x15f45e4807109ca) (w 0x4ac05584d70032 0x25618b88208033 0x1c447788eb153a 0x15f435a86b10a1a)))) (q (q (q (w 0x15e46af40c18256 0x5bc24686b111de 0x12ec05788eb0952 0x41c18e40af89aa) (w 0x21740388ad509fa 0x3040578a570e86 0x1ac447740af8032 0x23ac246857901df)) (q (w 0x12ec26a80af1ae6 0x7a057c0190182 0x4ac26984fd07f6 0xeec5bc401f86d2) (w 0xda400f857d06b6 0x4ac05780551866 0x2f6440a401f8032 0x1e441ff85f511c2))) (q (q (w 0x1a40b4817b11de 0x1ac4232842d02de 0x28dc2fa88e0815f 0x23bc3c8823f07fe) (w 0x5bc0348a9d02f6 0x2bc01980530e86 0x3a54232842d0d62 0x7c22e8e3f0af6)) (q (w 0x7e032806b0276 0x19654e831701dd 0x8dc1a88efd1b41 0x1ae6bd862d0e86) (w 0x8fc6d08efd0e85 0x26da057c23706a2 0x1ad42fb80c18216 0x2bc1a982cd0d62)))))) (q (q (q (q (q (w 0xbd40e8806b0bf6 0x1f943a086d500ca 0x99c32284ed0eaa 0x39fa032ca9d085a) (w 0x135c74a406b8d6a 0x36b2035c06b1cd2 0x1ac1ae846302de 0x1943c840af803e)) (q (w 0x119400f806b117e 0x19609d8e3f015e 0x1ae3bb8135000d 0x11fc40d8c271099) (w 0x80425983870736 0x298c70d84d7085a 0xcc0e88b98815f 0xc5c08b887d143a))) (q (q (w 0x1ad43588eeb10aa 0x20ec06d80af012e 0x1adc09d8a67026a 0x7c03288fb1cde) (w 0x27fc73340af854a 0x2bc35a86b118d2 0xa9400f80650d6e 0x1e0462e8c88815f)) (q (w 0xc5c2fe8ddb0142 0x1ddc09a884c8143 0x20ec09a88a281df 0xe0416280ef0142) (w 0x11fc61386b11eee 0x11a41c3839b08d6 0x2b453184b70966 0x386c6e380af117e)))) (q (q (q (w 0x299c47d84d70d6e 0x4ec09580651cde 0x13c2032c42d003e 0x1e0456f8b6b1802) (w 0x3c9a050cddb078e 0x12ba032c01f00ca 0x92436240af88f2 0x41e00f8f2681df)) (q (w 0x19422e801f00d5 0xee45b04065820e 0x3a5409acc4d0217 0x388403c84d70afa) (w 0x379203cc12b1cde 0x15f40858777189a 0x42e00f80650256 0x3c9a0a3d03f0e85))) (q (q (w 0x194508801f0216 0x72626b8f268217 0xcca085c01f0216 0x15c107818102fe) (w 0x150c01784531f0a 0x4d42be417f86f6 0x1adc0bf84fd026b 0x2f7473485490d62)) (q (w 0x4ec09580790216 0x15e203cc065003e 0x15cc2dc410b85b6 0x3eb47d5850d0b6e) (w 0x42c25d80b70afa 0x19143d08ac51002 0x4ac32986a716de 0x41404940b78d6e))))) (q (q (q (q (w 0x13f401780f10202 0x2dc038857d099a 0x21747668bdb0276 0x152409580650d62) (w 0x1e45ee8e691cde 0x19ca049c01f1ac6 0x39a41ad40b78d62 0x24e049801f17ba)) (q (w 0x3c62be8a7d1839 0x1bc0d78a6b1715 0x36c54e40bf817e 0x1ddc08b88d10203) (w 0x1ac07880bf0066 0x3a8c04b80ad117e 0x3a546f88c45076a 0x1adc358814b02a6))) (q (q (w 0x4ec09584d70afa 0x24c03c8065003e 0x194c61b406b8b1a 0x3c6366876c817f) (w 0x1ae00f806b1e4d 0x1ac0388a0f020d 0x4ec09580790126 0x1ad4793406b80ca)) (q (w 0x396a035c06b003e 0x4ac2be8071056e 0x230c032801f0276 0x328a03cc06b1d2a) (w 0x316417182990766 0x329c14c4093815a 0x1d0a082c0ad05c6 0x1e4793410784aa)))) (q (q (q (w 0x42e00f81c9003e 0xf8c20182150c31 0x3e1416d8579184e 0x30ec01786b702fe) (w 0x13f47668d630976 0x217435a86b100f2 0x2f7473485491cde 0x7c032806b0216)) (q (w 0x5f200fc12b0276 0x19679384d71d2a 0x19d4182823311c1 0x1adc1ad88eb0f22) (w 0x1a452988ef0d6a 0x7c74a86b102de 0x1960328f2709ae 0x19442e81310eed))) (q (q (w 0x50c541885c80cb 0x194118800700be 0x307c00c405f803e 0x391200cc065003e) (w 0x5bc0bc81690d6a 0x5bc436877b1ef2 0x8c43a1823f1ae6 0x34f401983390f22)) (q (w 0x19400f80190a8e 0x365202fc6b700be 0x17c52c8ed10236 0x4fa02fc01f00ca) (w 0x17c2a387950032 0x3ad202fc5270033 0x19400c805f0b3e 0xa7c6dd4019803e))))))) (q (q (q (q (q (q (w 0x1d0c04b8e06803f 0x22fc2cf885d0462 0x23340af87531ae6 0x38c00f88d11da2) (w 0x7e5518a0100d2 0x378a02fc17d0921 0x25c6ca81970596 0x36343a181270ef6)) (q (w 0x5bc45f8d7d00aa 0x365470388d080cb 0x1d4c0938bcf012e 0x1acc475406b82be) (w 0x2cfc03cc8ef190a 0x8fc0ed879111c2 0x191443683450eaa 0x1dec034816f0032))) (q (q (w 0x42c019806a8217 0x2332085c8cd153a 0x35cc45f806500d6 0xe8420b406b829a) (w 0x8fc21b894d1322 0x46e3538785115e 0x1e44357801900f1 0xcc32287550236)) (q (w 0x1d0c08585a300d6 0x57c54e88bf0032 0x35cc0a68065119a 0x1d046a982b280cb) (w 0x13b41658813012e 0x61c029885d024e 0x2a8c45f806900ca 0x7e00f8d73029a)))) (q (q (q (w 0x347c219848b19c1 0x2eb479d8c1b1bde 0x21d418b851316d2 0x19143aa86a1158a) (w 0x8fc4fd84ec80cb 0x12dc5ba84b880d7 0x42e27f83e080f3 0x46e3808c910349)) (q (w 0x1eac4b489eb0605 0xc0c38041278c8a 0x1b4c3c28511050a 0x10dc35384c31032) (w 0x262446f895b129a 0x2062095c9a50032 0x12468d4131886e 0x18343148c188277))) (q (q (w 0x1f9433c86531356 0x159c25e84c30c8a 0x36842d28582827f 0x147c288874f18c6) (w 0x1b343b7876b0f7a 0x2a94158414382ee 0x6f47a0814304ba 0x262446f813f0d02)) (q (w 0x1a8459286451002 0x130c25d84ed0e82 0x26aa09fc1ff097a 0x26943ef814b8d5e) (w 0x5364c486810c4e 0xd3c4d286530295 0x4fc40c814d0cae 0x130c25e8b3b1e32))))) (q (q (q (q (w 0x1d54152898911be 0x19dc32288111002 0x52e06a8700827f 0x3e00780110fb1) (w 0x536013802915ed 0x1d0a0a9cce31a51 0xc5c542417f83ce 0x6be1898a868303)) (q (w 0x1d0a0c4c1890e85 0x72c3a141c99452 0x7360a681128397 0x1d0a0f3cdf30e85) (w 0x3d0454242019b36 0x8563648714841f 0x3a1a118c9ed12c9 0xa667448233869a))) (q (q (w 0x1afc02180d7022d 0xad4167819f0e26 0x13b43a082671d12 0x69e0d38ff0822f) (w 0x368214fcef906ad 0xade2df8685140a 0x22dc63489571169 0x9461288afe859f)) (q (w 0xb964ac894d1339 0x247218ec4430f69 0x22a44ba8843169a 0x1af411984e88667) (w 0x1a8454c86450eaa 0x89a1a9c29b06a3 0x35d21abc16302c2 0x23d448a435d838e)))) (q (q (q (w 0x123a1bbc90f1216 0x15d4429437f862e 0x3b1a1c0c92b116e 0x347469043b39e02) (w 0x89c6128224876b 0x6a40aa835c8773 0x206420584f482ab 0xf0604b8c5286bb)) (q (w 0xf8e04b803302a9 0x1a9c36987010226 0x3a640568ca287d3 0x24ac3578fb10a26) (w 0xfa411881a901b6 0x25d45d784e887d7 0x1d7c1f5891d0d5e 0x2f5c18143eb89da))) (q (q (w 0x27ac490892b11fe 0x3cfa1ffc6a71512 0x26a452184039dee 0x1b4c6698993122a) (w 0x99c193440b8d4e 0x114e1918be2889f 0x194c68e8ab517ae 0x23045bd892b1dfe)) (q (w 0x8c406d8d6d1f62 0x13b43af86a71512 0x245a22ec6451002 0xd7477d851303e2) (w 0x1a9c36981130e02 0x2424642898283e3 0x247c234c98108cb 0x1abc22e849783e2)))))) (q (q (q (q (q (w 0x2dbc56f861f0b46 0xfac276875f0212 0x12a625d898e88bb 0x7fc19382570872) (w 0xb345eb82671dfe 0x24744b989071742 0x1174467896712ca 0x1b4c30f85a307d6)) (q (w 0x1d7c3538a890f0a 0x191440084ed0e82 0x1db212bc019042e 0x2eb46f788d7097a) (w 0x8ec3578f430a26 0x24ac4f58bd713f6 0x282c1a182311242 0x1a9c54486d30212))) (q (q (w 0x95c3a1804d06ae 0xc9e00c84ed0e52 0x19541888c0d0341 0x1db469087130b9e) (w 0x1b2c35d86bf0f9e 0x2f1a1f5c23b0026 0x1da436483d3002a 0xbc611382f11e2a)) (q (w 0x8ec11c83eb164e 0x24ec17780d701a6 0x25cc5eb81f31416 0x259c4b28803123a) (w 0x1d0c0268357064e 0x2a243af872904ae 0x13b459286d30f0a 0x168c0848b6f0d4e)))) (q (q (q (w 0x298212bc4050c3e 0x3fcc2c48c5302da 0x247c5f7892682db 0xf4e1ff891e864f) (w 0xf1c1ffc0ff0d75 0x334c48589111592 0x125a22ec6a70da6 0x2b7c12b816d0202)) (q (w 0x13b43af810916de 0x158c5d241018d5e 0x248449589271e1a 0x3ec44f5851315e6) (w 0x5b611880db01aa 0xfa40f8846907a5 0x4046fb816d0e02 0x2dbc3e98adf04ae))) (q (q (w 0x1d7c3538a890212 0x5b2080c6af09da 0x1d0c5058d9f0782 0x1abc3538a890202) (w 0x5ca080c01904ae 0x347416289071d86 0x3ba477f833d17ae 0x1af418b8a890ebe)) (q (w 0x1abc4ba86a709da 0x2594401891d12e6 0x42408088cf12ce 0x26dc18b8b488203) (w 0x242c6844173922a 0x11a604b84ea84af 0x121423ac00508e9 0x2dac701849781fe))))) (q (q (q (q (w 0x1adc08044cd878e 0x134e02e81548203 0x273473b82c50fc1 0x13564ed86fb1532) (w 0x1352272c3170315 0x135606d831708d2 0x9540d480690459 0x149e6e089da89fb)) (q (w 0x14fe4b48dc1181d 0x312c1f48e650e85 0x15c22a1c1010212 0x24b448f85131a06) (w 0x1adc35785430a7e 0x241464289628a87 0x24b22a3c91b12c2 0x15264958b7b0af2))) (q (q (w 0x151c46184bb0a7e 0x1abc2a184ed0ebe 0xc4c5cf45538202 0x1aec36484091e6a) (w 0x9f426a87428813 0x1b4c293834284fb 0x149e06d81730e96 0x13442558b3119cd)) (q (w 0x363a2aec94f10f2 0x117c7ff455f82d2 0x9f44b145639422 0x159c7c78f188acf) (w 0x40448d8963062e 0x294c56041018d5e 0x159e0d48afd012e 0x158a2b4c16f14e1)))) (q (q (q (w 0x158e1b6836714e2 0x2cc422b83f90c65 0x134425582370b7e 0x279c43083590d0a) (w 0x1edc3d780090ebe 0x248425d8af307e2 0x23fc5bd8df51182 0x2fea004c92b125a)) (q (w 0x1bec56f8aa31ed6 0x10a41df80330686 0x260a1a1c399154e 0x2edc04b8a09139a) (w 0x2cc42558479091a 0x12ec1a1842d08a2 0x2435b80db1186 0x1abc2a988c30732))) (q (q (w 0x1d12004c5430202 0x2d0c4e0434396fa 0x24646b28903129e 0x1abc08085430012) (w 0x4061cc85688013 0xada004c00911a1 0x363c66084bb031a 0xc5c78c42b79186)) (q (w 0x2600c800887e3 0x1e143a1828507d1 0x1a9c6f688190da6 0x247c4948437129a) (w 0x2484460891b1256 0x36c1f443f9923a 0x115e505874288a3 0x27ba228c0db08a2)))))))) (q (q (q (q (q (q (q (w 0x185a1f1ca0907c6 0x69a23cc1a915ce 0x36c22b84d182de 0x150e1e880fe88af) (w 0xb443ba855383b6 0xc4c39486c513ee 0x11c16d82d505b2 0x25a427688750082)) (q (w 0x8fc03587eb11ce 0x232c4b084d10e86 0x168c22b895d12aa 0x1d0a22bc0db054a) (w 0x254c2b4ca0b07d2 0x328a22bc0db08ae 0x375c3a180ad0352 0x259421b894d1bda))) (q (q (w 0x115c4a8897312de 0x27821fcc00907f2 0x3c642f58b6904ba 0x12f421b882307a6) (w 0x23fc5bd891f1252 0x230475d891b1256 0x3bdc36244579242 0xc4401182490ae7)) (q (w 0x2e8460789690626 0x26bc13387470dea 0x36c4c988e9122a 0x49c2618a428aeb) (w 0x11fc24d8cd0824f 0x3d6223fc1570966 0x238c4c68c73024e 0x126e00485751226)))) (q (q (q (w 0x165433c8c9f0791 0x26fc817860d17aa 0x12cc1c3846b1036 0x12404b8245096e) (w 0x293c3c287e5164a 0x206425d84c3097a 0x19145b78c0f12d2 0x126c21b894d0d4e)) (q (w 0x242ba81090d26 0x1a9c3d081f08793 0x70a0f8c0db0792 0x92c4f18149006a) (w 0x323c5b3847f1082 0x258c25d84c3012e 0x28ac432830f1a9a 0x53c0c584e512ae))) (q (q (w 0x25844828f8f04ce 0x257449889551196 0x115c06d810903e2 0x2e8a0a4c00907f2) (w 0x208c021814f8492 0x28ac18980a5181e 0x26044bf82670316 0x24243a288d312ee)) (q (w 0x115c06d814912a6 0x11fa0a4c3f90012 0x210c2868097061e 0x375c2f58f190ac2) (w 0x1d7c12588190976 0x10dc4a68267059a 0x259448384ed1046 0x254448e897312de))))) (q (q (q (q (w 0x2408483f90292 0x18fc2bf81a68293 0xa946cf82070e86 0x2b020e1c56901aa) (w 0x1ac3a181a71892 0x34740e18097021e 0x15a4358892d0ca6 0x13b45b7875f164a)) (q (w 0x230448d892b1252 0x52400481091242 0x7c635889628387 0x70c228820784fa) (w 0x13bc38041c38292 0x188c77b86d1051a 0x1b143b985cb0c4e 0x194c19088d70d02))) (q (q (w 0x200466986b1125a 0x1b4c3c282450492 0x1a9c41186451e32 0x24ac47f8b7b1252) (w 0xf2649088c11236 0x36c48984e51481 0x240a481c30792 0x53c41143f98b46)) (q (w 0xc5c48b88ed132e 0x23cc45f414f8626 0x124358814f08af 0x15d41fc8c0f0086) (w 0x5240e183c901b6 0x7c20a7c5a30012 0x53c4b0890509ca 0x168c0e183c901b6)))) (q (q (q (w 0x25d20a7c1490012 0x272418b81c38d62 0x25bc48e893503e3 0x70a1e4c4ed0ebe) (w 0xf240e1c907190a 0x24744b984ed0ebe 0x5260048149029e 0x53e12584490a81)) (q (w 0x21846218fc100e9 0x24847958033028a 0x1a9c36986ed1182 0x55203ac4ed0ebe) (w 0x43c035874300ae 0x248406c8075012e 0x19140a7883b1182 0x370408940759256))) (q (q (w 0x1a9c36980750e02 0x1d0a03ac929123e 0x20ec24f815b175e 0x55649488c11242) (w 0x163c1e4c5ef139d 0xfe670b81a700ae 0x1ac40ae806715c9 0x1fac0198c4300cf)) (q (w 0x5541fc874300d6 0x2464276875f1392 0x1d449488c11242 0x1d60a48009123a) (w 0x255a0aacdc112d1 0x14fc0a443f99a06 0x12041ca447f80ea 0x109c7cc896d072b)))))) (q (q (q (q (q (w 0x10b422181db0852 0xcc16c89f713b2 0x1ac3f5823f1bda 0xc4c18884d10e86) (w 0x19143af87291392 0xa940a485a309da 0x24d44b388cf00ea 0x2594004896f12e6)) (q (w 0x9f4520449b88fe 0x13b43af81f084fb 0x11fc0f8c96f126a 0x1d600480750936) (w 0x31cc3308033181d 0x52400489131252 0x255c48f447f80ea 0x14fc24dc92b16f6))) (q (q (w 0x1d40a488c30976 0x340c24d44d188fe 0x241c16683f88a83 0x13444b9896f12ca) (w 0xfe603a81490012 0x134649586b10a4d 0x137e461839909bd 0x1d0c0ad8a551075)) (q (w 0x23fc5bd88af0a4f 0x1d41fc847f09a2 0xcc67a447f8292 0x52423f8c0f09a3) (w 0x56c4b7447f87f2 0x158452a88428ac3 0x241c16688af0e86 0xfe423f897312de)))) (q (q (q (w 0x64004814900ea 0x49e093896880eb 0x25744bf85691226 0x25bc4c688e31252) (w 0x5260048b85135e 0x1d7c1fcc6b11a49 0x2e140a4856909da 0x18ba0a4c00912ba)) (q (w 0x3b4a086c437021a 0x1144495447f8b12 0x1e14142456192c2 0x1a9c4a688190e06) (w 0x247c21b856909da 0x15ee22889211182 0x37643b485531d95 0xb5416c831302ee))) (q (q (w 0x1fac473823f0082 0x13b443a87430e52 0x312c4a98c0f07d2 0x15ec4aa88cb1236) (w 0xa942d181090ac2 0xa0c4f0455391a2 0x208c78c85eb097a 0x2304490894d07a6)) (q (w 0x10dc5b488ff1256 0x102a2bdcb7b123e 0x4aa205c8e90782 0x37dc235845d16d6) (w 0x102c5eb8c530966 0x21d46da84bb0912 0x303c02480db129a 0x19143d58969012e))))) (q (q (q (q (w 0x3ba095c6a70f42 0x2ad477b83130622 0x25dc3a289091e32 0x10c3e9812b11a6) (w 0x15ec607896916de 0x1d40a485530212 0x3e8c71940ef8012 0x28c5a887a112b6)) (q (w 0x1a9c0ad800d0782 0x2554607896910ea 0x130c25e891b1196 0x24146e98f8f12ae) (w 0x3bc625896112a6 0x1d40a485530212 0xe1c3ce40ef8012 0xc5c18a84b71eb6))) (q (q (w 0x12ec26184bd012e 0x20647048f190f0a 0xb3448e86a7129a 0x25cc4b289070c3a) (w 0x242a980ef12a2 0x335c7d940ef8292 0x34742c287bd0e16 0xf1c358892d0f36)) (q (w 0x37dc06d8921124e 0x13b43af85a30ad2 0x81c48d412b984e 0x2dbc2b087d30256) (w 0x1d407781490212 0x29410a412b91a2 0x3fc36385eb1d8e 0x22bc1e382450492)))) (q (q (q (w 0x2dec49388231dfe 0x1d7c490892b11fe 0x13b43818cd30e82 0x4245b787d31bee) (w 0x13343588f72840f 0x81c06d8c0f0092 0x1c0c3af8cd31bee 0x1f4c35387a109da)) (q (w 0x25ca103c10916de 0x13b43af891d0386 0x151a0e1c0ef0256 0x1d7c0e182070d62) (w 0x3bc613812b09da 0x3be03a85a30292 0x143c70c836107fd 0x11c020843d0886))) (q (q (w 0x1d0c0358ded0ae2 0x24ac48f8d0308fe 0x101448c89211182 0x2b9c23f412b8bc2) (w 0xf044b441498352 0x7e42f4412b8256 0x1c2c36686210b0a 0x2b243b68c551392)) (q (w 0x143c3af88010fa6 0xb5416c843d0886 0x13b43228b6f175a 0x249c4ab87b50ae2) (w 0x2304495891f1a06 0x70e2d189191242 0x1d0c11f81551ec5 0x1e4409581c30202))))))) (q (q (q (q (q (q (w 0x3bc03a80090212 0x4ae13e89288203 0x2d8c04b842d0bc9 0x24b46ba8e730bfa) (w 0xb1416a82d9069a 0xfa42b380d90d62 0x1f944938921042e 0x13b43af89c90c8a)) (q (w 0x19c41d41559232 0x27ec01d8c430066 0x5543a187eb047e 0x24ac276875f1392) (w 0x309c48c89211182 0x1d407781010256 0x165c31540678012 0x13447b141558b2a))) (q (q (w 0x36c1f48743047e 0x24080812b00ce 0xe547cc406781de 0x10f42218429084e) (w 0xb641898033085a 0x8fc7b18ded05aa 0x5243a187eb11ce 0x29aa080c96f12e6)) (q (w 0x76c4fb412b80ae 0x4ac3a187eb047e 0x2ec442183130622 0x1d7c394814f1392) (w 0x4044b684ed0c8a 0x3bc15280750b46 0x247449a8967119e 0x24033896f12e6)))) (q (q (q (w 0x1d40f8896480eb 0x19e0048067123a 0x24a445785270a81 0x2449588ff16f6) (w 0x3ba03ac06701de 0x289a03ac0750a7e 0x1d0c04b884300ae 0xb344578e0902b6)) (q (w 0x24744b9896f120e 0x24077806700ea 0x2f4c48640098032 0x20ec2b4803d026e) (w 0x1a9c3c2891b123e 0xcc04789ce80cf 0x42426980971e56 0x34c1f582f080eb))) (q (q (w 0x3cac353878501ae 0x8ec276872906ae 0x2f5c0f98a0b0472 0x2104429884701df) (w 0x35fc7b1823d108a 0x2c9403380750e86 0x4243228b6f0f56 0x242f084e70b46)) (q (w 0x148429e40678c3e 0x269c6834075885e 0x1d416986cd0203 0x6846948ada8257) (w 0x341a09bc2d705a6 0x1d7454480750d22 0x1b24389813709d2 0xc5c04e80990d7e))))) (q (q (q (q (w 0xd547c58680826f 0xb143298d1d06b2 0x168c3578ff3125a 0x20820a4c8c10c3e) (w 0x24b44408ae50a4a 0x182c761828c8387 0x1abc4968d1d1a52 0x27ec0f9823b0472)) (q (w 0x2f5c0a487431f6a 0x230448d892b123e 0x187c2f081091242 0x20043d584ed0ebe) (w 0x3bc44db41498c8a 0x347a0f8c6af1fe6 0xb7432d82611d06 0x8ec11c84e9026e))) (q (q (w 0x367c0268f63136e 0x34c0f887430d5e 0x26042b480c901ae 0x168c4c988e912c2) (w 0x2044276875f054a 0x4245b78b250c8a 0x7c610d887c826f 0x1eac4b1899701dd)) (q (w 0x148430540ef8c8a 0x194c68e88210d36 0x8ec11c80ef062e 0x1ca43af835705de) (w 0x3be322881109da 0x258c77383b50d79 0x13402389551196 0x34745c98820840f)))) (q (q (q (w 0x8e44c183170ca6 0xd5c17780ef0476 0x13b4394875f040e 0x1af2077c6451022) (w 0x44c4b1831703e2 0x1d0c35780ef0ad2 0x2c940a4813709fa 0x19c2768b6f0e06)) (q (w 0x2427385a30212 0x318a033c61f0bc2 0xefc2d841378b06 0x2a241c3853d0826) (w 0x1d543ae84b70efe 0x5262b68359012e 0x2cf429e88050d01 0x202c26183211e82))) (q (q (w 0x173c76187cc83e3 0x91c0f88c0d160a 0x12ec26181490486 0x168c49686531016) (w 0x24ac46089210012 0x10e401e8b7b11fe 0x20ec357891f1236 0xb20a4c0670c3e)) (q (w 0x18c03a86d903f6 0x1b845448ef705ea 0x1d6c3ae80d71426 0x32a41c0854b0eaa) (w 0x99c21c89d7062e 0x24544298e2f136e 0x245a016c10911d2 0x4da031c6bd1046)))))) (q (q (q (q (q (w 0xdcc3b587930f76 0xb6031802c83e3 0xb6016806312c1 0x1b143698ef7006d) (w 0x90c11982c70e96 0x1b2438d4037848e 0x294130c1e303f7 0x34c01b8ab714de)) (q (w 0x99c121838101ae 0x24544298e2f136e 0xde084899311d2 0x1ed438187850951) (w 0x3b1a13ec4ed0d4e 0xb5e38a8f151622 0x22fa13ec43904f9 0x3b0c16b42dd80ce))) (q (q (w 0x6f41d5816303ee 0x29bc67e8b050b2a 0xb7413382cd181a 0x168c47783170ca6) (w 0x524357802d006e 0x29d2016c5e100ce 0x1d5c24483ab158a 0x33f45828c0d006f)) (q (w 0x194c1338c851536 0x24243a2803d062e 0x26044a988451306 0x127c42942dd92ee) (w 0x3ba178c99311d2 0x4245058b6f164a 0x232c24f884081df 0xb417880ef12aa)))) (q (q (q (w 0x168c0a486af05ba 0x187c2f0800909ce 0x1e3c09b402d80ce 0x7c209bcac90f76) (w 0x1a0c03a8bd7097a 0x1d743f989e71512 0x168c1ac87550eb2 0x246c490800909ce)) (q (w 0x5264958653123e 0x2004261832108a5 0x230432285491e32 0x24ac496865316f6) (w 0x1abc496814903e3 0x17842d18b7b123e 0xd420a4c0670c3e 0x24544db89930bc2))) (q (q (w 0x1ca476081d285bb 0x13b478c87bf0556 0x99c18b82dd1b3e 0x23a44b08915136e) (w 0x3b0c09b42dd9326 0x333c03a8bd70a3a 0x1d743f98ac51512 0x194c48587550eae)) (q (w 0x1a6c3cf8810826f 0x13a40dc872d0406 0x194c09b8d1d1952 0x242c45e8917062e) (w 0x4de2f084e70b46 0xbea178c3d91765 0xbc406489e30456 0x25c44d874913e2))))) (q (q (q (q (w 0x29747448671031a 0xd643aa87391426 0xd864a782cd04ce 0x1cb40d980731b41) (w 0x18430f83130622 0x1ce4cb88ed059a 0x6cc0fb86c905ad 0x297474482f50026)) (q (w 0x3bfc3aa87391426 0x168c06b80d300e6 0x23b416682670bc2 0x10c1304073932e) (w 0x1b4c54c811305f6 0x6cc6d0873f0e76 0xc4405180a50e5a 0x1cc0c58a2b0626))) (q (q (w 0x1784476899706c2 0x1d0c12a80610c3e 0x3b22039c2cd04ce 0x29426185950d96) (w 0x2c1406b80d302c6 0x29bc55b8cfd181a 0x1cc18b865309ca 0x3bc09b8267059a)) (q (w 0x1abc16e85e109ce 0x19c01680610292 0xb62d180090c3e 0x2ca4261852106c5) (w 0x33f458280d7014a 0xc5c2728ab70fe6 0xa744b1875504ce 0x232c2a389051f1e)))) (q (q (q (w 0x1abc16e802d12aa 0xda016c0670292 0x33f46068b050196 0xc5c32984e5190a) (w 0x26044c189090e8a 0x524357802d12ee 0xb600484e700ce 0x37b401bc4790e85)) (q (w 0x246c48f84371256 0x1fc78740679252 0xa0c32082b105ae 0x18345ea86790286) (w 0x1d0459282450492 0x3c6426184bd0fca 0x13b45b788191046 0x2484457849b0c8a))) (q (q (w 0x247c21b892b1182 0x1a4c0338b7b11fe 0x2427385a30212 0xb4494891b0bc2) (w 0x3b2468e8cd680cf 0x20642618a4f0eaa 0x19c496894d0c8a 0x24ac494891f086e)) (q (w 0xb449088c11236 0x1d0c1e481a680cf 0x432039c033009a 0xc4c3cf81378fca) (w 0x50e4d788e90b46 0x18343d180cb1525 0x2c4c1d5848907e6 0x2bbc544862f1b6a))))))))) (q (q (q (q (q (q (q (q (w 0x1d543ad875d1426 0x139c0a189c91056 0x42405386930bc2 0x50e4d784371326) (w 0x26bc0a1823f006d 0x50e0168790806f 0x69c0d48f4f0a0d 0x1d0c28680c9046e)) (q (w 0x37b440c8569149e 0xdc0a18437129a 0xde033802d0012 0x8cc78983111e31) (w 0x91412486d5164a 0x2e842768b6f047e 0x23a448a89af04ce 0x1b8a0a1c1091326))) (q (q (w 0x30b43b88b91117a 0x1e7402180490722 0x2c6c18887a303e6 0x165433e86791e32) (w 0x914124860d17aa 0x14343aa87e50f0a 0x1a9c26184bd149e 0x25346f688190f3e)) (q (w 0xdc0a18791086e 0x242f084e70b46 0xde3498067005a 0x1c0403f8655193d) (w 0x1b3477386bb0eda 0x1041898b250d8a 0xb6421e8443008e 0x1ac4738b6f05aa)))) (q (q (q (w 0x50e08487eb1bda 0x37b201bc0371199 0x1ffc48b4149886e 0xb3433d890b117a) (w 0xdc01686b88317 0x1ac0d38742806f 0x141c32180730afe 0x222c814853b08d6)) (q (w 0xc5406482ed1306 0x24dc4e48569062e 0x1e7c3aa897711a6 0x9241d9407392fe) (w 0x2e8412ac3130622 0x1d1413388af1dfe 0x1d0459280731212 0x1e7c2768b6f0eaa))) (q (q (w 0x234c4bb898112a6 0xb4033803712fe 0xb600485a30212 0x243578e8d19e1) (w 0x315c08e4037805a 0x4240538bc3077a 0xb435c80090b12 0x1245d1402d806e)) (q (w 0x3cac12282490086 0x6bc09b40379742 0x162469f40678eaa 0xdb408f85f880e7) (w 0x241ed84051986 0xdb42a6411f805a 0xf6c08f8f871fa6 0x2da016c009005a))))) (q (q (q (q (w 0xb435b81090206 0xb1455a402d8012 0x40e1348f16816f 0x45e0698049022d) (w 0x14ca016c0190059 0x247c0e1811f988e 0x47a09bc58f1256 0x134605411f8b1e)) (q (w 0x1d0c6a5882112c6 0x1b4c36a82c51fe6 0x42435384ed1e32 0xb4004811f15ca) (w 0x4c4494411f8a1a 0x222a098c91b123e 0x15a40658db31b6a 0x353407b41af8212))) (q (q (w 0x232c4a988871b62 0x1e7c3d581af12aa 0x143408f81310212 0x47e0848009130e) (w 0x2d240b98821122d 0x3c6436a8f2d0196 0x14cc57281af89da 0x163c09b8c47053b)) (q (w 0x244c3850d005a 0x21fa09bc11f0212 0x40bc44c8887022e 0x3edc3808f2b1266) (w 0x12dc257809708d6 0x1a3c3fb86a70da6 0x45c1cb829c822f 0x1eac55c85230976)))) (q (q (q (w 0x4dc098879f0eaa 0x168c0848987023e 0x253a08fc50d0012 0x24644a589371966) (w 0x8260168208826f 0x316214eca710e85 0x1d0c6e6888f09b6 0x19143d5839714e2)) (q (w 0x31dc4c142d78b1e 0x34947b98db51302 0x1d543d588110a8e 0x27c410482d70c8a) (w 0x2408f853b026e 0x260a08fc50d005a 0x231c09c853b012a 0x143408f80b9052e))) (q (q (w 0x328a04ac0090212 0x8540d0411f895a 0x292c1ab81b30026 0x367c59380d701a6) (w 0x168c0778569009a 0x3be2768729054a 0x3b9c79480131e55 0x21f4690826b040e)) (q (w 0xc5c35e8d1d0f7e 0x232c4ad896303b6 0x19143aa80ef12aa 0xefc4da8a6a81df) (w 0xe1c08f89530a06 0x29c40d48c350192 0x23ac077874307d2 0x163c357861f09ce)))))) (q (q (q (q (q (w 0x1a9c3c28009012a 0x19c2077ca9d005a 0x24ac48a889904ce 0x6bc77f8d0c826f) (w 0x19143aa8ae50386 0x4e627686d5026e 0xb1c0eb827d0e59 0x13a441e87bf0372)) (q (w 0x26dc1338ba1062e 0x23a449589151302 0x3dcc2a3861f1326 0x3bc01686450eaa) (w 0x23fc0f88822835f 0x265c22741c3923e 0x1cb20f8c91711da 0xc6c48588bd05b2))) (q (q (w 0x194c64284e91a3a 0xdc4631420983e2 0xfac3c985990b26 0x4c06b80d3000a) (w 0x2c9c505835703e6 0x9f4104804d1b3e 0x20443d5875517ae 0x1a3c3fb86cf0c8a)) (q (w 0x119403184ed0e52 0x151c7b981af0386 0x2427385a30d5e 0x3bc32287550c3e) (w 0x1c7c1114005805a 0x2cbc026823f00ce 0x25844958981135e 0x24a2077c74311d2)))) (q (q (q (w 0x52648d891f0292 0x26344d283eb164d 0x7cc06b80d3047e 0x367c5eb8f6306ae) (w 0x1ca42d1804d0ad2 0x6be32287ab09da 0x2554465814312b9 0x325c03541af835e)) (q (w 0x234c4bb897f0413 0x1d0c0778149035e 0x163c2d18109034e 0x335a077c005005a) (w 0x1ee20a4c51f063e 0x22043d18a9f07ca 0x12241248f410292 0x4c45eb88231dfe))) (q (q (w 0x247c49488ff1d76 0x139c49088c11236 0x52632287ab0eaa 0x1c447738a0b1d8d) (w 0xc4405281b30d8a 0x3bfc7048da10626 0x244c63980bb1046 0x1d544ae88e3131a)) (q (w 0x2ee34786cf0c8a 0xe1c4df83bf01d5 0x1e142d18109022e 0x3ae4a684bb0d4e) (w 0x45e1f98cb10f39 0x6be2ca859717a9 0x1a4c07580f30f45 0x1eac6da848909ce))))) (q (q (q (q (w 0x19143f281af129a 0x3cc27487a281d7 0x6bc07581390316 0x36d44a68489022e) (w 0x163c00484e717ae 0x20443f287ab0eaa 0x2ec35387850c8a 0x952075c5a3005a)) (q (w 0x374c774835904ce 0x25544658f8f120a 0x1b3c322875501d6 0x3ae2d180bb0d1e) (w 0x99c08bc2551dfd 0x24243a288af1046 0x2ec07588d312ee 0x1d5436788eb0292))) (q (q (w 0x1407786450d1e 0x25401680090b46 0x12f468340058032 0x25603a8bd70eda) (w 0x3b2c75687150341 0x2ee7b18849008e 0xb5405d8f831e51 0x157a05dc1db05b2)) (q (w 0x142c780eb8ac6 0x3802077c02d0212 0x197449781ff0cae 0x2dec3da88231dfe) (w 0x230448f8d0311fe 0xb3415b41398b46 0x1d7c0778139117e 0x163c30f88eb09da)))) (q (q (q (w 0x163c7e98005005a 0x3aa002c005005a 0x6400240eb8212 0xc541488b1a800b) (w 0x3be32287550196 0x1c0428680c91f2d 0x12ec5db80970ae2 0xcf209cc8c308fa)) (q (w 0x22044968ae50a4a 0x52648f88eb0d5e 0x5242738a9f12f1 0x5260168009000a) (w 0x62e3a181a914d5 0x11f428080331f6a 0x27ea0d0c91b0212 0x8563a1804d047e))) (q (q (w 0x52449484370341 0x14016891b123e 0x32c57a41498012 0x6867f982c50f2a) (w 0x1abc1498ae70921 0x95623e8ff30352 0xa4e251816f1805 0x25c25d89f912e1)) (q (w 0x14d429c8b71023a 0x3a34149850d13e2 0x215a14bc47d0d5e 0x32c16d8b7f015a) (w 0x2b942b48f190192 0x23ac00280090d5e 0x356c3a142b78292 0x256c6d88d4d07d2))))))) (q (q (q (q (q (q (w 0x5240168109056e 0x1d0c14b88cc856f 0x2401682b704aa 0x11a40d04297800a) (w 0x325c24c83408343 0x222c06581a10e86 0x1bca0d0c3170212 0x2dc42dd8097031a)) (q (w 0x325c0ed85d7072e 0x954149874313e2 0x24dc35789830342 0x42423e829712fa) (w 0x5240028009005a 0x4240538cf08293 0x52400286b90012 0x25c0648b7e8293))) (q (q (w 0x52600c81488343 0x282a12ac0a50229 0x68648d8d9f0342 0x5240028d8b0011) (w 0x58461588e28293 0xade0538e8c852f 0x52408482d798da 0x1c02002c009000a)) (q (w 0x1b2a09dcf2b0276 0x52609d80a50146 0x1aa16ec6b70009 0x25844d782f5809a) (w 0x1aa1a0c99311d2 0x248446089291f6a 0x1ac400243618212 0x454103870086e3)))) (q (q (q (w 0x1a9c36986450eaa 0x13414d8962840f 0x2c9a1b9c109193a 0x269427480bb0026) (w 0x34c11f8bf9131a 0xdcc08982ef06ae 0xd041b08371040e 0x1ca416e81a70e86)) (q (w 0x1a9c27687550da6 0x163c15285a30c8a 0x1ea408e40bb805a 0xa4c08ec52b0a5a) (w 0xb41b882b708fa 0x42400480bb000a 0x163c07540bb8032 0x163c7e980bb005a))) (q (q (w 0x2ec16b80bb005a 0x246a05dc0090212 0x3cac38088c10206 0x3ae07989bd0bd6) (w 0x4dc77f87db122d 0x118c003410395ca 0x135c2be84b308ee 0x25c71d815915aa)) (q (w 0x30416680eb02b6 0x3dcc0818531117e 0x1d5436a83711a4a 0x139c16e864509da) (w 0x2ec002802d0012 0x38ec26b8b8e81d7 0x41384103812e 0x1c443978ec7033e))))) (q (q (q (q (w 0x347419182490d8a 0x24b44118eff161e 0x24ac47f8b7b0342 0x242d189211182) (w 0x349434786cf01d6 0x2ec16e86450eaa 0x40c704400186e2 0x445f80c1059a)) (q (w 0xdc432287551a4a 0xb400480eb05ba 0x3f4a000c0bb000a 0xb4000858f05ba) (w 0x3ae02b8b068177 0x302081cbc11449 0x40a0cfcc73059a 0x2ec15b88c3023a))) (q (q (w 0x400280090212 0x3e9c48f40018032 0x2592002c91d1236 0xc547b640099bfe) (w 0x222444681268177 0x2e740778d4d02c6 0x1455c81371692 0x19143aa82a51a92)) (q (w 0x13b436a86a70f42 0x17ac0fb8f38800b 0x208c77f903b19b2 0x2dec4928db707a6) (w 0x230448d892b124e 0x1d54152891d1242 0x1f4c34787c30c8a 0x3cc000810916de)))) (q (q (q (w 0x147c2584005800a 0xc7c0bb86cd0ed6 0x40e117874281e7 0x303c5fb8b9d0066) (w 0x13b436a826701b6 0x32c7408506823b 0x266444541378192 0x27820d0c0c90196)) (q (w 0x3bfc7d684bd0cae 0x23fc5bd849b1046 0x1d544008947034f 0x247c494891d0c8a) (w 0x449088c11256 0x2452103c6af0d26 0x30d445f4271a056 0x15d44b0429384e2))) (q (q (w 0x6bc36242d792e6 0x4246258b851dce 0x44c1158b9c85bb 0x58400981b305ba) (w 0x38241888313031a 0xb3477f8a5d046e 0x25243a182d71046 0x1abc14982a504ce)) (q (w 0x1b4c32287e50eaa 0x434786cf0d4e 0xa4e04b8ea28457 0x4115896512d2) (w 0xbcc51d81e28457 0xc4c36486bb0e36 0x2e7447980a30046 0x303c006902b122a)))))) (q (q (q (q (q (w 0x25cc4d789dd01b6 0x13b4084899311d2 0x1a9c36986450eaa 0x18e42d48d8083c7) (w 0x13dc37a850f0c76 0x2004012802317f6 0x1f0c35387a10c8a 0x1cdc1e842d78d1e)) (q (w 0x38cc02880ff0dba 0xc441898f1e85bb 0xb7419d87eb1bf6 0x21d40a7800d05ae) (w 0x244c2e08c0f12d2 0x242c45e89071ada 0x432287e5121e 0x3b9c4b386c485af))) (q (q (w 0x87408142dd81b6 0xb740898b9d0066 0x6340b080130366 0x8dc70483110626) (w 0x208c1668eff14ba 0x78c61a82d704ce 0x1a9c36986450eaa 0x4e202868f0d9e)) (q (w 0x63479980b70581 0x1f0c03c838715d2 0x3eea05bc0330d1e 0x22bc32b82450492) (w 0x24246328823173a 0x303c4b48097016e 0x25dc4c0897b12fe 0x8ac00989650462)))) (q (q (q (w 0x1a4c00086451002 0x4e10385e10d5e 0x3bdc77380430225 0x29478c83110d8a) (w 0xdc11982450492 0xd0481589151742 0x24ac474899312c2 0x1b5435386d3135e)) (q (w 0x2e74138410389da 0xf6c2fc813703a2 0x163449589810206 0x130c5dc41038bc2) (w 0x253409bc7e5097a 0x10dc49086450262 0x178434989291236 0x249435780130206))) (q (q (w 0x10b476c41e38002 0x1f940a786291076 0xf6c2f885fb0c8a 0x24942e081e31fba) (w 0x4c081858d1252 0x50a0f1c0010d5e 0x37b421b89551196 0x2941888ede8287)) (q (w 0x3bfc52e82450492 0x243c1338823006e 0x1d544ac898511b6 0x81e34786cf0f3e) (w 0x36d45eb84bd1771 0xb060d78437129a 0x130c1a78eb11771 0x3bfc4ab8311097a))))) (q (q (q (q (w 0x25544828f8f1046 0x81c2e089c30582 0x1a4c3c88143186a 0x1abc00981030bc2) (w 0x1e7c3f287ab0eaa 0x40f1868f0f86 0x15c0648c988287 0xb5e487884b173a)) (q (w 0x1dc02b853b1fd1 0x1704314842d1c2a 0x1e440a78c3505ae 0x17e42fd81d10176) (w 0x50c7ee83db0be2 0x16340f1879f0fca 0x4c0818109014e 0x822009c0010d5e))) (q (q (w 0x15e4bb88d30212 0x23fa009c0131545 0x8ac0098693000a 0x69c48e4005a056) (w 0x2484460892b1252 0x1de32288010eaa 0x77c7198f371745 0x28c5178b9d03ae)) (q (w 0x245406d8c0f014a 0x23a44b989a913ba 0x19143aa81091326 0x244a05dc6a70da6) (w 0x37a2081cc7305ee 0x36e47678bf1070e 0x1a3c3e18109121e 0x1a4c03b80bb0206)))) (q (q (q (w 0x4c00284052056 0x38ca0a1c6af0002 0xb745ce811303be 0x58405280a3027e) (w 0x91412489570622 0x22bc77f8a5d0562 0x50c1338823059a 0x1dc05d8103029e)) (q (w 0x1a4c00284052056 0x1a9c36986450eaa 0x1abc009868f0d9e 0x11b456440058002) (w 0xe2463780ff0d76 0x247498cf316d6 0x259435387a112a6 0x29944bb88d312fa))) (q (q (w 0x37841c380170066 0x25ec4bf8bf1181e 0x8c44be891f1302 0x1f0c0028ad112ca) (w 0x4245b787d30d1e 0x1600086af0026 0x12f412280f30f45 0x31bc4118eff19b2)) (q (w 0x4c447f8ebb17ae 0x24a44928db71236 0x2484460892b124e 0x1f0c32287ab0eaa) (w 0x5243d240098d1e 0x3bc6798c6f0a52 0x24542c08db50912 0x26a44d7896118f2)))))))) (q (q (q (q (w 0x19143d588e91342 0x92400b808a8177 0x2fc46798c6f048a 0x2f5c21b8db50542) (w 0x24144858db91bc2 0x1f4c32287ab1222 0x1a3c3e185c11386 0x4fc2c081848117)) (q (w 0x3ce4ab80970976 0x22c13382cd0562 0x2ec3c882070b82 0x1a4c81589490012) (w 0x1a3c3fb87c30d9e 0x4c0848b6f0fa6 0x1427380010d5e 0xa3c6fe838e8013))) (q (q (w 0x3eb42618017048a 0x378466c88231dfe 0x23fc5bd849b1d0a 0x249c49489251b6e) (w 0x1d5449088c11256 0x1a3c3e186451002 0xb3445781168117 0x236c48782671046)) (q (w 0x19143aa899d130a 0xd7a05dc68f0d9e 0x206424084c318de 0x101421684590f6a) (w 0xc4402083ce8207 0x1ac6fd819115ee 0x39243a18e970676 0x2fc41c380170206)))) (q (w 0x242c41c8db91bc2 0x2dbc3e987e51222 0x19140a784050212 0x1f0c05d85c11386) (w 0x81c0010d1e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1338198536491371080083545055883648822577143822),(2,626472621544341758110733697055),(3,1179664),(4,5132063715690804960585365779120159),(5,247603725516224686323537100806),(7,517972787932028935),(9,626472621950197149330108055583),(12,33),(14,34155844189827211689476125),(15,123155973906577),(22,1117021915707818015),(24,65289816399338940839149704),(27,2292159897098957734867316498489366),(28,12322888955985366491143),(43,67707446465937139724189727),(44,8486434619096563007647),(45,14161666199),(47,138555109687410),(49,9297978734806208741408),(50,37782510941178462122278938),(51,68457675951880885720917219554778955808),(52,171),(53,34155843964615892427595790),(56,121510666289266),(57,1058472920723505266),(58,12987070831176561827872),(59,2765619113909890048840982119802181016713904160),(60,113812742258830),(64,34456525915544701768908806),(67,710602367484690443780088840211),(68,8296213657101981575848109505986585),(69,2765619114574625756046342437660649235625230368),(70,1117024664487215299),(71,1794219),(72,557131656484337686070772768905),(73,75264487681045833085821043),(74,1010265462141227400649450840096),(76,15089589791725851959306),(80,343041848662144463806124594928179883851835),(83,1139531115335729310),(87,118761551609970),(90,10962522410937311888049353462788049042969142222873),(91,512562490154963022890076995599),(92,1008908581716049953),(93,594280738806770214743078035488),(94,70730646787499311108546702),(95,14020088512500852424763),(96,76171477274726773384159287),(99,1445724207648178236),(104,37782621648639761320222746),(110,752164366870962246),(112,222846737750257574251306500102),(117,69823546711526053099462801),(119,265742616732360733),(120,247613398103517349159771635746),(121,276899573884453431780918113149939895170928464349102103),(122,13086957591),(123,2028481148540296019733353320390682),(124,297137347494792792734781767714),(127,409868250168680467),(128,8276094665860160089348510792810521),(129,12455241213844904394953500190292390451983203074890452198227999),(130,9187518998980817264755),(131,132503030603822),(133,1053958324973297819),(134,560846487607681651636061299322229667151904),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(140,107214867447922),(141,7969407821038171185178),(142,3570115121096302067878350727413791),(143,7785422317698141175923),(144,7637668203529170501777),(147,20106601917395091343323788918999220255),(148,7018337715373481954060030612308060),(149,479138343840596640478122039811007288967193),(150,409870999954382877),(151,123155771564063),(153,111829918476949987696984103),(154,68010047283625268570488989),(155,560805946174092622514736678776885555699792),(156,69823546688956921161187359),(157,123615579906890551083130902),(158,1053962173465305238),(160,53332421509149),(162,127007485796494),(163,1085481321059459118),(165,409845160357314579),(166,58830448975883),(167,15200662114420499152913),(169,2028466281170160629202035841130502),(170,202317723639856),(173,62126165319697),(175,35),(180,1589415),(181,1589419),(182,32155846252773871507244113659570107418909190905883),(183,227),(184,1282428977981034861928598644399261375155879942),(185,777502516148259315945191202842),(186,874015892652067958760598134798),(187,14905419600110310195234),(188,1589417),(189,1589421),(190,1589429),(191,102815948431406),(192,562982392705581081),(193,138554237526210),(194,7505377983706775189520537713655858),(195,96217938993297),(196,11806789998964069744672),(197,8634116660276856209454),(202,2535566149850188328264132368547871),(206,10846928735012546469894),(207,623996742056138865518175526967),(208,4126130632636845968780883073984488857063907355),(210,50583642456090),(213,20605366676720917908702815054700265506),(214,5111781309110353287455068074131570),(215,1657386792058101839),(218,1612345298024603689),(219,7302553858654636807934968194465862),(221,68726725247035),(224,96218677321870),(225,343045836467895623486319381243539615072288),(226,1013417130757177495),(227,833264898855452814),(228,1058448727105191982),(229,8855495628299160141870),(230,86442144147048117584379915),(231,87421443252270),(233,7870322672225898957079418149060642),(240,10994520702001000833034),(242,10994736881380184383498),(243,1135039059170123808),(247,309514329630138465305336471566),(248,3568541223774255239158828100697257289764306960),(249,436892599731879950),(250,123708145270862),(253,1346594981489491974),(254,60149737269758787654810196241998233606),(256,11806974655894640771104),(261,156546506101198065766588267816342144671770),(262,127243907139973097386860582),(263,20771215915288153484413060086946332697),(264,9298240006267967332527),(265,76169189527141825707958298),(266,1072108666463707118485828272159),(272,1360113478899417126),(273,1360113478899417102),(274,1360113478899384334),(275,1360112928808026126),(279,792729752825872427),(280,8265123232001669980187),(281,6368961373795883984928796530057262),(296,8892366574258851537069),(297,12322888955435275247623),(298,10551785325735635435527),(299,3691661007475349764659511394893834),(303,1414163272303001611),(304,262457192598933338477446643718),(305,4594454426482128090202614201080814515964362784),(310,11289668611578937106450),(311,6774919089568719059797132448415758),(312,136347495702582),(313,6899906535768945041562),(314,1017928977057489010),(315,102816619585650),(316,74962256262121486197055520),(317,100067639189619),(318,436892596711972881),(322,30512035821975053840924863109280808301809214152731),(324,8855364983771751915550),(325,8295815047059457006195102043095072),(326,563016481593196636),(328,18136064266755552825303066),(329,1035947774888009751),(330,103916131229862),(331,1360219032015683619),(332,52178486666293329288777659023614132246),(333,563012079788089376),(334,1040455772025577518),(335,2268332864237751696078384669001728166583506698423408803872),(336,62129386946608),(337,1135043461982617789),(340,4868357695575536308212293714706464),(343,1396146674501828646),(344,1396146674501828630),(345,1396146674501730326),(346,1396146124410372118),(347,9150571456093198991474),(349,828762946816860199),(351,1445708812874612768),(352,61151627521332319459823603763085172768),(359,614090801750051959004069101598),(360,16321753051493542756696070),(366,4421711386238358975924283461820422),(370,72544035606949261717733408),(371,8855274856800871374880),(376,71032509456153477731557530),(377,71952335094390630085134960507564015639),(378,34155844108738227463258143),(380,940939013525403961419945697309),(381,94909974516707936260407322),(382,47521746744197034613650580761506676754),(384,7158187983745028841627),(385,1349331213576606419231832020547063060069867543),(389,74962256073004386170961950),(396,11585118260682304167978),(397,14020088509751536082989),(398,508960090112991264),(403,7018293146508572174869041974296602),(405,1139513522210095258),(407,9335106450275016491162),(409,76170370253894177145102426),(411,170161290386944800003544725980745203728416),(412,1302582),(413,9150666024530091565088),(414,37783396411922744837668895),(415,136355549864130),(417,7018327808829524591564149137809434),(418,463901001343385614),(419,113813212414094),(420,1022662088029581465168818470943),(421,69519064483545852848431127),(424,309519770349819125342000234528),(425,309519770608100586511955058720),(426,175925887434784),(427,166029410197518),(428,175925618933792),(429,15772426434),(430,856683827031219585549185794063),(432,72543150073137538500132895),(433,2028471242300489109506482273075206),(434,29922832695026112912244742),(443,41210733274188887150868609200074178592),(446,1121522765348323442),(447,2535598340524442599377111708090400),(449,1139531116543754394),(450,69823288434587174737920102),(455,1468216364308684806),(461,126457663258823),(467,11677868081),(468,15101091960),(470,1472695771055865862),(471,8855473083357954695207),(472,1441214007192444960),(473,421967084667289578646179748031015021772834),(475,517286689366230118061172669833153459150879),(476,91282754872004453815599118),(477,128657693171867),(480,129208119345175),(489,337597330142431757359596737468186002448407),(494,119860593524939),(495,1441214007192518703),(496,128657491853515),(497,4685689757391997989963503994396698),(499,1630361895557537869),(503,2515288693821595278891962281033762),(504,68723436617760),(506,2535585955985303143781221217329166),(508,792356587398910050507810537504),(512,594280738806936846278479700010),(513,1193225997186932651774779505996663598293901322),(516,53171574250564517535711672885842100230),(520,1396207697397170198),(522,1504246261309063182),(523,1504246261309030414),(524,1008913529519079457),(525,87421443252366),(526,118761148956823),(527,71334740857013389673750668),(536,435578046205519662110949182453532078579718),(538,563003285104230429),(544,1843312),(546,2535600812172690388554471153336337),(547,139101241565341),(552,69822218000946813294870559),(554,8634058098081557733406),(555,819718358127042586),(556,954878033860771985),(560,7822351843439410290830),(561,1013426478418247825),(563,2535548817784198423388617124937762),(567,96768433111086),(569,1522266157712302098),(570,34457485285838776661262342),(573,120410819158130),(574,14698569842),(577,34458075608697675058839579),(582,136351656902713),(583,2535598340524442599377111775199264),(584,1135043458559803506),(585,542281209981927381692559122446),(587,18943385429358365885196154180991008774),(589,614085966194455548264196816928),(590,1139547057650327610),(591,3689560502618242146321),(592,37783101309053561758670880),(594,73752592536779443454320793),(595,1058448728715903022),(597,119310703411353),(608,282280554095039643588122443799),(612,113259361722383),(618,571983612963016482071641325599),(620,1121523314701467842),(623,1058472921126265026),(625,36574286124867380446691360),(628,1441220604195176480),(629,571983612963129055019895357466),(630,432),(632,1558296054712647754),(633,1558296054712647706),(634,1558296054712582170),(635,1558295504352788506),(636,8486322008206566809616),(637,1585320401054597152),(644,986403780672307293),(653,1368214),(657,1585320401323098144),(663,139103322202307),(665,1139532216458084546),(667,1139539913039519898),(670,1585320401323032608),(673,6693457639999320171120349900070922),(674,1053944578527313966),(675,792357796619792001923417751584),(676,76171477058551791911370810),(679,1053948977983373466),(680,12987016787981636993041),(682,7626810007715084200239888490496030),(683,563013731606028348),(684,555396320233986056471815510634630555992074),(685,29319845686869884500394006),(686,623994626251410549532305358872),(693,14508844000472858901004302),(694,2066251526631850164238),(695,931005871429744089640752521246),(696,53332488683552),(697,2028377149487147582856308617043978),(699,11437526324480443850790),(700,563016481593032760),(705,194620672491619),(707,194621209395299),(708,129208120270962),(709,15705358563),(710,15436898419),(711,15705333875),(712,1135020366264647741),(717,9298240005718076661856),(718,138555177132226),(719,102815008792729),(720,13020659899),(724,113652235457531251960594505),(730,1116992773346951200),(744,13282196222757367775272),(745,13282196226605859799080),(746,136905372786883),(748,136904701657289),(750,1121499123901980838),(757,30790016974870),(771,563013732679770189),(773,277331515939561726010775109666),(774,37480722275694266527842348),(775,544999334170386520),(777,1085496717511073962),(778,1139539912234213546),(780,1135039063399415980),(781,5111763977948954719381432126767249),(782,8855419053355559501905),(792,139100435972153),(794,75264155662188647130833010),(795,20771621603098540048358049804645171234),(802,413),(803,134155586912370),(804,134155586650226),(807,124258908258418),(815,6714970653592272502815),(817,20771621605576233810990787261303758882),(818,931043344219167655751412285492),(819,921139219441970303187357696050),(821,136905641074802),(822,1121520564580032626),(823,139102516559986),(825,138554573152450),(831,6751778579393078878234),(836,12550856818),(837,7342856270845887814182767992504394),(838,1121524412870746278),(839,420),(840,16617317561419300461217300369379508230),(847,7870515857365382719099762496520224),(848,416),(851,428),(852,424),(853,827043686533867342118183862342),(861,1751918947952836614),(862,68723436552224),(864,36271464338120168576712728),(865,1787947744971800582),(866,14315123789751604543522),(867,2312442301262406305528384630046738),(868,1823976541990764550),(869,1841990940500246534),(870,15089887040847405711394),(871,3449143),(873,3514655),(874,3547451),(875,1012735900393213761052850970642),(877,3186959),(881,14499591230488700059682),(882,542281209981927381693565763615),(888,3186971),(890,32438948806682),(895,23879015370781403396653070),(896,17594266632214),(897,3547423),(898,14647165183078376472610),(899,14794739135668052885538),(900,1769969634775760968),(903,1058452577610752154),(907,3186987),(910,3350827),(911,3383599),(912,11806479189566281744401),(914,9187559539074044993651),(916,3547439),(918,2271877479334687806636249575604240),(919,3186995),(922,3350835),(923,3219787),(924,3383607),(928,3547447),(929,1425454),(930,1117015865104793657),(931,32989308665882),(935,2515266397298923014271456770277404),(937,101),(943,3547457),(944,109412398870107956041179215),(945,2332742054721878788405404268511246),(947,3285329),(949,1824012830304206920),(950,1837523629186318408),(955,1294366),(956,1135033560404377661),(957,1884262),(959,3383631),(961,3481935),(962,3514703),(964,264949393471234821048244518918),(965,91277921235013572783104045),(968,1966192),(970,1277980),(973,13356005721448725102666),(975,3383355),(976,3514715),(985,34156139337732942140399648),(986,53332220182560),(991,68723436568618),(992,8264961083726608728111),(993,3449191),(994,3481959),(1000,563012083009781840),(1001,3416427),(1003,3481963),(1004,517972787932479526),(1005,4612231017211802509372),(1007,63140865388219903370051416335550390344),(1009,63779392733266),(1012,76171182108771461058199608),(1013,62126165450784),(1014,1441184320109936669),(1018,1117021357562339383),(1019,3449203),(1020,33801217365467661710479232388333880489371964375074),(1023,4237642504136567911247601883830629527078772770),(1027,299613227610234533879222730786),(1031,97019654687312215718232095),(1033,53330005327897),(1034,563012083009585200),(1035,1053921485226065969),(1036,53332488618016),(1037,481935193277063238),(1039,68727262249052),(1040,563016481593065532),(1041,66524144861216),(1042,123314123386406114666217497),(1043,4612194984015730008106),(1044,788217356098625591),(1047,702640715096104976),(1050,936862535503691847),(1051,11437526317883373985814),(1054,481918149437308975),(1060,4026925088),(1064,26391433527334),(1070,1245208),(1078,463901001410535438),(1082,436899196801646618),(1086,32989308600346),(1089,252227419736555537),(1095,871584749913088801011032358944),(1099,1032479775902164654429017956383),(1103,124259109585010),(1111,544997681010171936),(1117,1499286),(1119,1490998),(1121,15503917263),(1123,123155906789409),(1124,37783138157505163081015310),(1126,1687630),(1128,1785946),(1130,113808983597131),(1131,15089999657227509891106),(1132,37783101295536165739692064),(1136,1917034),(1138,8855491084563197567006),(1139,62126433886240),(1141,2031736),(1143,2064508),(1144,8633787858466026315806),(1145,517946946456313882),(1146,2515318406800869481699318296150048),(1147,95662813470735),(1148,1080959577744670752),(1150,544997684231733304),(1152,450647957179610338971116322833),(1158,12322861933837510909966),(1169,7140032177226632345236223594078240),(1175,66527433523256),(1185,30789479956497),(1188,74962256289203565623631904),(1190,508960090113040416),(1195,4464621025927824343072),(1199,544997684231667760),(1204,409860003831472150),(1212,1053962723153625202),(1221,113813011087375),(1226,1040451924406165709),(1235,15052993577442018426905),(1238,12323397901226233946126),(1241,34155733468823775514845216),(1244,120411020378226),(1245,7383589410300383433029353218596896),(1249,196819561537571),(1250,1040451374582775923),(1251,11142342353119804121105),(1252,96722588838731328396951584),(1253,3383583),(1256,9150621011627119288416),(1257,9150621011629736509529),(1258,69518842983037269615321177),(1260,15200626076826045120544),(1263,1058459725644046478),(1264,168798831366707088053488701717602577555490),(1265,2066251526631850197006),(1266,12322785372643577421855),(1267,3449209),(1268,5030631862445306618670890688569376),(1269,12986944727088460570656),(1272,995415927595483293),(1273,96723215973965194959642656),(1274,1585320401054597151),(1277,1072086298937728802744458010638),(1279,321),(1283,819742001720664094),(1285,355810211233259546),(1286,563012083009683516),(1288,13960339651),(1289,3383611),(1290,8855148803293056737310),(1291,623989487689330235919275655198),(1292,594245071879327059109264850984),(1298,120960977551474),(1299,127007485771918),(1302,123313975794438577060413468),(1303,4243233054552609906714),(1304,1058448728514674830),(1305,18438295717155610491609113),(1306,11142297321521979711530),(1308,1035946675645563080),(1309,1441214006924009504),(1310,96768164479022),(1311,8855274910680699306016),(1314,517973337956999210),(1315,12322934001327489499150),(1316,34155733468823776454246414),(1320,11806479219253095694365),(1321,1589427),(1325,136903023099982),(1326,1396182408629731366),(1328,9298276030114432434290),(1330,1053962173465280654),(1333,1053944579131490446),(1336,1040455772025577647),(1337,9150638968851158327395),(1339,1044962122311065775),(1340,132506184548448),(1343,37783211994024354503131168),(1346,32989040082969),(1348,3514721),(1349,2892097),(1350,37782510941179011878223904),(1354,3383643),(1358,1523770),(1359,86322065391674),(1361,1835104),(1364,9335038906177552965786),(1365,3481903),(1366,1693419988130242616),(1367,579393721486876025016562384936),(1368,116561924391106),(1369,14765744323),(1370,3758489632),(1372,792356586808438597562869219360),(1373,30789479899153),(1374,4612194978516896579613),(1375,96722736412686121257336864),(1377,9335038905077571535002),(1378,3416445),(1379,932341891634380959),(1380,1747451636638908488),(1382,1657386792527863825),(1383,63779392602162),(1384,8634112177563386011744),(1385,102815008776282),(1386,1597590),(1387,70730646877534465519370282),(1388,15053047625036465766440),(1390,1058466323049865370),(1391,3416411),(1392,114363102470286),(1393,108203104070562660382826534),(1394,138550948626493),(1395,15503745190),(1396,13208413754460270542886),(1397,486447589735653418),(1399,3481969),(1400,1135030266030686301),(1401,12987070831177367224352),(1403,58830449360938),(1404,563013732679901244),(1405,10067058759),(1409,106390084321065885076414496),(1412,8486484158686758821927),(1413,12987016787981905428497),(1414,2312442300355490579888528234397719),(1415,2312474499490454489182211777249312),(1417,12987016787981637378080),(1418,6125911694626787390532569165717521),(1419,13577366650333239713809),(1420,52174227224088951577941800193437548550),(1422,1441220603993653277),(1425,9298275992726473170974),(1428,13651153631026661179442),(1429,25841274978329),(1430,136349642858551),(1432,1085484072456282306),(1433,13872514559911175979064),(1434,13208332681418425950255),(1436,1058466322848465038),(1437,96723216208173269390852128),(1440,3991996744684384869592982791661288652735299618),(1442,13651113095330943262770),(1443,9335070426976428245106),(1445,8486511180284925698087),(1447,14698438810),(1449,9298086821201158496334),(1450,262466865186225991416331452422),(1451,113810124955694),(1452,131951059410991),(1453,14020088508102268911676),(1454,8301976199303892484210),(1455,118761148981398),(1460,563003285842821152),(1461,104576031409769848825667615),(1462,2028374673607142817089751238328326),(1463,3408030),(1465,120410617782426),(1467,986388384623804530),(1469,1116994974383554617),(1470,12765709902292852490266),(1471,120406859235442),(1472,132506252238926),(1473,74962256073004392680521758),(1474,8855419042361449373723),(1475,842273746773524594),(1476,842273747041992818),(1478,277331515939638287204775952418),(1483,6715263390866586460175),(1485,1017928977057505394),(1486,517946396431958042),(1488,247611886318976968973818789919),(1489,136122750940485778154724214206602305159174),(1490,481935743771099215),(1491,563003285842837578),(1492,127008761307175),(1493,792375319070627035314632597536),(1494,563003285842886688),(1498,1360130521329647633),(1499,127007687565462),(1500,500916249596007452945182747866694723174472),(1501,1139513521471742109),(1506,1139539913509298381),(1507,12322780866295170981919),(1509,14508844000472858901004305),(1510,13577312604388663763017),(1512,113810125037713),(1515,12987052816778052313120),(1518,123155906756641),(1519,4612194984015663063088),(1520,7464550728467797728603775821422622),(1523,13577366650333239574575),(1524,3506223),(1525,810744151738220686),(1526,136352462463135),(1528,13208413754460270772294),(1529,936862535235256395),(1530,1012672735531866478068896120864),(1532,1135039055814598703),(1534,74961665912330613857763511),(1535,1080977165501472815),(1536,9298167939323516395550),(1537,9298276030116244635762),(1538,569514684466311547505743290383),(1539,1080987069696835665),(1540,9298212975317508284491),(1542,4464634540573118095392),(1543,409860003831472142),(1544,10551893412126692425745),(1545,11806425144171730042905),(1547,61146921975065661993044060364001869858),(1549,37783175028475312430604314),(1550,9298240006267967611082),(1552,9298240006267967471818),(1556,13577366650333239771216),(1557,1360149213027319846),(1558,262473513392659557448776220682),(1559,96723363809133159824875552),(1560,4169432579003828797472),(1561,1013423729169129617),(1562,12281913441),(1566,8043600154838469697559),(1567,96723215838844014482128951),(1568,14020088509751939129436),(1569,1116994972370288697),(1571,132506655146185),(1573,8043708259925788049435),(1575,623994323983093688972834766890),(1576,9298275989428407902297),(1577,129208119640178),(1579,139103389261938),(1580,118760544854169),(1581,1080990919330226329),(1583,4464621021529240764433),(1584,1378133375638200343),(1586,931005871798895180185370263648),(1587,1085496717980950733),(1588,1116992773749678110),(1589,63140865398124028221031242144504447048),(1590,15503843522),(1591,1630361895557636173),(1592,13318999609771288756258),(1593,1117024661197946937),(1594,136901680922682),(1596,74962256262181963698995232),(1597,14094483479),(1598,842273197286178931),(1599,111234457600773039487164461),(1600,74962256181087482048905248),(1601,127558852821063),(1602,11806479223651947700256),(1603,792356586586802898517040226336),(1606,34155733486838174024327200),(1609,120960977158219),(1610,62126433763345),(1611,8265069173412978876431),(1612,8670956116774357254286),(1613,9298140911124588765262),(1614,8855364983772758269967),(1618,1121523315976560841),(1621,6936818044912748806259),(1622,247605539200129040543652315146),(1623,10552181678238582693913),(1626,108861718208595),(1627,129758144053347),(1629,247724370401951767),(1630,111225787599529900205940815),(1631,932332544577454225),(1633,8892389116448727490754),(1635,17531121683048928624328710),(1636,1121523865060548665),(1637,792354166521639932313790054430),(1638,13651153627726985224245),(1641,10551947481160811274251),(1642,66498484090639526938230929),(1643,15089945614031377539106),(1644,13208413748962376736809),(1645,114363101986891),(1647,932332544376094766),(1649,14942272545964605792262),(1650,8855274878243026100282),(1651,1058460275534569670),(1652,129207784546474),(1653,143617366974359995321851920390),(1654,1630397080533745738),(1656,14698430578),(1657,13355924648407215857675),(1659,1040448075846967490),(1660,911198830801286066893874798640),(1661,34155991763780352531103776),(1663,106665245892762),(1664,986407079543119986),(1666,1080959577744703520),(1667,1010265462141132823407404638240),(1669,2150183024433192946639856491315210),(1671,57128644878783260614418486),(1672,52174349017582079009859655311515041832),(1673,14020088505352482938909),(1674,255045873156951779398740230154),(1675,139100435710006),(1676,139098825392161),(1677,15089702383366206349318),(1678,1441220608355901472),(1679,14020966716625668972576),(1680,14315123789751940145186),(1681,747805852612901954708832616486),(1682,792357796619945124310748626976),(1683,1441184319908610073),(1684,14905419600110645796898),(1685,986403780672577695),(1686,102816485294234),(1687,132503365746742),(1688,1085463728873414798),(1689,1058449279075868826),(1690,139100435644470),(1691,1035927981598785678),(1692,139098825359393),(1695,124259512369266),(1696,4612167953620597448730),(1697,8670987648019868377263),(1698,698121168188039223),(1699,12322906976431257542670),(1700,981886983817388059),(1703,1008925625757204537),(1704,139098825031710),(1706,1121523865061097589),(1708,1135011021960126620),(1709,481918149437284378),(1710,981868287690743863),(1712,1121496924475826326),(1714,13893132430),(1716,136904701649103),(1717,1134986279256989745),(1718,8043618185727237677083),(1719,1657386792527716369),(1720,37783101309056310470508561),(1721,1499295),(1723,13020553358),(1724,113812541137055),(1726,13892968607),(1728,7261360160768999016160686343028808),(1731,15772180650),(1732,1017933924792713330),(1733,120409006981234),(1735,127008761307302),(1736,1058470171944542378),(1737,1612398074918617126),(1739,129205704024239),(1740,13577312602188029493265),(1742,11031603344631304355874),(1743,355810211233259542),(1744,11437499272096421175334),(1745,3800385095994014294027),(1746,117108257243250),(1748,1008892086827352125),(1749,8671010159969080557682),(1751,4612167936026800947247),(1754,12987016787981905813536),(1755,8634112156672665083962),(1756,8634112154473641828406),(1758,106664440488106),(1759,91277847448039477437923375),(1761,14905446625006609326090),(1765,127008760971335),(1766,76171182081785596146475040),(1767,1135026963334570077),(1768,15101091964),(1769,74962256181103973447884832),(1770,9150593952648576835612),(1774,96217938911248),(1776,108203325485551235583762470),(1779,4612194978517769216032),(1781,14351922699557398528015),(1782,4464621025927287398432),(1785,1135039051452506144),(1787,1630431714076123171),(1788,13577348635934797389872),(1789,13577348635934797389871),(1793,12765628834750780792858),(1794,990912328639144093),(1796,2176968032515577339926),(1797,9298140884736309698590),(1798,896306371617738378730550288463),(1799,132501755133982),(1800,2515308503280075520234416035397666),(1801,1040455772025569327),(1802,1058466322915647630),(1804,14315123814493904920648),(1807,8892344068353730928655),(1808,123155906691105),(1809,8855364996965891448886),(1810,139100703948858),(1811,7600878300365559554063),(1812,113262718074895),(1813,113809185431598),(1814,113809185431582),(1816,8671005645374336917646),(1817,193132550029904561722414415878),(1819,120410617364573),(1820,517972787999858726),(1821,83566574952471),(1822,936862531476611143),(1824,1139534415481421978),(1825,309519165923789313519502458912),(1827,9298276032309361516649),(1829,1040455772629549103),(1831,1121522766153629891),(1832,13020627127),(1833,4694475664285441633123424192337446827991564322),(1834,9150418327108396056727),(1835,136354542354552),(1836,9150666053128802877545),(1838,13087727775),(1839,871585955296764236878052032544),(1840,101167352135833),(1841,76171477238698530483658866),(1845,1657386792527921199),(1846,277331515939561726011110653986),(1849,247606446115881703097323814922),(1850,9150404784419448447030),(1851,11585118278274758623263),(1852,13872496542763753201720),(1853,123157852454973),(1854,14020088508102268911645),(1860,11437499272096421175318),(1861,927848736225615887),(1862,138555109695602),(1863,8486430115490425069607),(1864,74962256072996693952176176),(1865,8265123242997524987979),(1866,1769667),(1867,8633913996085943459883),(1869,123159933321309),(1870,7505115550093174195750185911320626),(1871,69518842685763405895426071),(1872,1117025214511202418),(1874,896331460222980056011221336171),(1875,9150620988537844391975),(1876,9150593986731289845789),(1877,492770742851743850281249112283767907377248),(1878,411077715827796721407849408258558233034758),(1879,7261682063565781206096727329161263),(1880,279804675603033005058632851490),(1881,1441184869798633497),(1883,23878056036510077672480790),(1884,990463861641951598581708652594),(1885,72543814246066556087255072),(1886,139100435513398),(1887,6125901788082387373775800200724527),(1888,7890052946971171092316472484290583),(1889,14942425704640249831496),(1890,9150566931048664883227),(1892,15053106169082507141192),(1893,14942074387581001416719),(1896,932347937874485393),(1898,873801694353547421),(1899,91268994965550),(1902,788217356501598353),(1905,106390084321065885076029457),(1907,14351832620417824284678),(1908,53330340937759),(1909,1116992772810154000),(1910,1085496716705767594),(1911,13208337187768711716937),(1915,14351814606019314769930),(1917,9298276029017134923869),(1919,1441218405239021600),(1921,12550660142),(1922,4612203994514123972650),(1923,6288294709540321106910483858055195),(1924,13872496542763081728041),(1925,108211921663782136115421222),(1928,1013430326775996573),(1929,4125806661722910743014263376384913609589063714),(1930,549957784193497929607120731413282958934050),(1932,4026990624),(1933,127007485706263),(1936,1010267275345448851108805279782),(1937,487304290122605574901487157182466651111458),(1938,86441553765684210439553055),(1941,17594266599438),(1942,1116992773615460380),(1943,9298276025712023183453),(1944,11806461172968749006865),(1945,3288653839),(1946,1441218403963764753),(1950,871585958248666644077842006032),(1951,960673812940915499691307376719),(1952,309515236545922659105659748386),(1953,708177872841491411418101317646),(1954,842269349196734606),(1955,539769060099315557196938428422),(1956,360331405596942367),(1957,139104327958624),(1958,98967590625448),(1960,9298140877039728304144),(1961,1135039057962598461),(1962,4612203964823819771929),(1963,8855491060922825105507),(1966,123617277286604795088936994),(1967,1121515616441974935),(1968,287),(1969,2176931999320511864846),(1970,101167351930931),(1972,11878760480),(1976,9150404794864540024864),(1977,792357796619918102712984354848),(1978,76170591488721168286089246),(1981,127006680727726),(1984,11437499269896189689875),(1986,544759510679549847462653173900),(1987,129207382008010),(1988,1288112508703596558),(1990,8855491110951476633678),(1991,1117005969499996217),(1992,16643465271),(1994,1135043453861175351),(1995,120960977158258),(1997,9298212975316300472413),(1998,936862535504150543),(1999,932356186828316687),(2001,12765628834200420605963),(2004,108203104088588605979025455),(2006,931005871798895159290219675704),(2007,8855491099955487432747),(2008,9298140900131283918875),(2009,117270416733627991049125920),(2012,1135043461311635570),(2016,9150422813660022513722),(2018,9298086840441269624910),(2019,9298240005716868702286),(2020,940910601039015841510602686524),(2025,1117024664487215311),(2030,8670987648569691291822),(2041,127005942538415),(2042,16644833463),(2045,10067058771),(2053,138551485767836),(2061,1139517370903290013),(2062,1499159),(2063,102815008776220),(2064,13020618809),(2068,1139531116342124698),(2069,16644497505),(2071,203417369329699),(2072,132503634411578),(2074,126457663250569),(2077,109412029908202684592807978),(2080,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c16680f31c11 0x2ec3c885c10206 0x1014815808b11d6 0x1a3c3fb87c30012) (w 0x139c00086af0026 0x260848005014e 0x18bc2f68237045d 0x15c206840f0e86)) (q (w 0xcc32287e512a6 0x63404b803300f2 0x27443808113070e 0x25fc0d08bf11bc2) (w 0x25f448f898112f6 0x1f4c002800915a2 0x2dbc36987c30fee 0x1abc00986a70d1e))) (q (q (w 0x2fd2002c0010212 0x30d447f8b7b1e12 0x249448d8653012a 0x2484460892b125a) (w 0x1432288010f56 0x39b434d40098002 0x367c7608d208027 0x99c1a882c70f7e)) (q (w 0x26dc48a84e90d7a 0x19143aa899311d2 0x1b147738c1080af 0x66c0d981970e5a) (w 0x3bfc52e83110626 0x245c4cb88ed04ce 0xb64736408b9346 0x13a468e869b117a)))) (q (q (q (w 0x194c6428075062e 0x151c02b80630116 0x1d5430f80092056 0x1b4c32288110f56) (w 0x1434786cf0d4e 0x2e32004c0010bc2 0x347434e869b05b2 0x194c18b84e90d7a)) (q (w 0x247c46989811306 0x1d54408800900af 0x187c2f080050c8a 0x3cbc06d8c1a8013) (w 0x3e1a045c9b712e6 0x17c42fd81bb0a1a 0x26dc18b808b07b6 0x130c3ef408b9256))) (q (q (w 0x144c5b48bad097a 0x3d02079c6451022 0x3bfc340828d0b92 0x23fc5bd85fb0986) (w 0xf6c61a85f10a92 0x249432980f3123a 0x163449088c1125a 0x191440087550bc2)) (q (w 0x8c5d5857281e7 0x3bfc17d83110626 0x25a461a8063122e 0x3ec44cb88ed1e86) (w 0x19143aa810912ea 0x1a3c36786a70da6 0x182a081c4ed0daa 0xb642908203119e))))) (q (q (q (q (w 0x347419e869b0aae 0x194c18b86bd09d2 0x191440887550206 0x45e77386c48207) (w 0x3cd41218311014a 0x7c477f829905f6 0x2fc4cb88ed122e 0x17e403185fb03a2)) (q (w 0xf6c61a82170be2 0x22c07981031fba 0x20443aa85e10b1a 0x1b5434786cf0c8a) (w 0x204402b800109da 0x178400286450eaa 0x39da004c0090c3e 0x284c54a8ac5076e))) (q (q (w 0x15e18b87550eae 0x12f426187ff0d01 0x183c3f288011022 0x24942e086530c8a) (w 0x23044958929125a 0x253c339408b9242 0x26bc1a98270817f 0x2fc61a80f39326)) (q (w 0x178400480010116 0x130c3ff4103800a 0xb34307890b117a 0x1f94408851d18e6) (w 0x191419e8f190176 0x3cc0818653062e 0x14000808b017e 0x21a205fc0090bc2)))) (q (q (q (w 0xb5416d8d111eca 0x242436a8249058a 0x303427686bd1e32 0x373432985c1062e) (w 0x26044bd897f1306 0x2405f891f12ee 0x2600280010bc2 0x206430184450899)) (q (w 0x3b0c04a8fb3051a 0x1ccc39a872f0ece 0xf9c40c40bf8e62 0xc8c7a084bd100e) (w 0x3bfc66c85490d02 0x2fc13682a5059a 0x34742d4863f010a 0x20043e187f70fa6))) (q (q (w 0x2dbc30f875f1512 0x1a9c3f186450d1e 0x36dc04584ed0ca6 0x24ac493892d124a) (w 0x11ca045c9211182 0x121c366811d0f2e 0xc44189818d0146 0x8dc2f586430c7e)) (q (w 0xb3477f8da119b2 0x30d448b806304ce 0x1d7c3a087c30fee 0x26ac27685810d1e) (w 0x268c4db899711da 0x400280090116 0x18142f440bf8212 0xb6400940f383ae)))))) (q (q (q (q (q (w 0x3c64408852105aa 0xc5c32286bd067a 0x16a4078401391be 0x36e4487890b117a) (w 0xb3416a82d90636 0x20443e185210a3a 0xcf478c80131002 0x194c18b86450d1e)) (q (w 0x187c05f88eb186a 0x400280090116 0x30d44db40138212 0x255c04b8cb4817f) (w 0x99c16685eb0c86 0x2fc41c380bf122e 0x26dc4d589b10b02 0x1a3c3fb87c31346))) (q (q (w 0x17f45e68ec8817f 0x26bc5ad81038516 0x264c47489a11352 0x47632288110fca) (w 0x4c64d288df066d 0x267450c85810b51 0x147410181310fb6 0x347419e869b0a42)) (q (w 0x13a40dc811d0ca6 0x1f0c05f83170d7a 0x1a3c3aa88011022 0x42404580130c8a) (w 0x4e00480050002 0x6e4637848501e1 0x208468e85a90636 0x20443e187d31e32)))) (q (q (q (w 0x1af43f187551002 0x1e7c3478b6f062e 0x26044bd89830ca6 0x25f448f88d312ee) (w 0x14004801315a2 0x17a2002c0010212 0x12004c1d70406 0x1adc00240139cae)) (q (w 0x18bc10283ee8117 0xb5416c834d1bf2 0x1ac4002411d8b82 0x253c1ad80048263) (w 0x2c54225413f8262 0x17fc1cf819d1416 0x18bc3c687131dce 0x1b3437186c51bf2))) (q (q (w 0x1f9416682d9069a 0x265c27687290c8a 0x5c4d589b111da 0x50e49683130622) (w 0x5261f385ff0c51 0x335c24583a10ed9 0x50c55a87e91cf2 0x24b432288010622)) (q (w 0x2fc46f088ed132e 0x1f0c4d189ab0b02 0x2db20a1c9b10d1e 0x239c16a82d9048a) (w 0x50c78c88491dfe 0x37845f880170292 0x391c09f89ab0b02 0x268c4cb88ed1362))))) (q (q (q (q (w 0x1f943e187d30262 0x19143478b6f0eaa 0x142b280010212 0xd52002c08b0026) (w 0xaec5944013818e 0x12cc1c3846b15d2 0x2dec62180ad18b2 0x1f0c3fb8681058a)) (q (w 0x1a3c2e084bb1002 0x2494494860f0c8a 0x3d9468840178ca6 0x238c30540c78536) (w 0x13b436a88bf018e 0xb5416682c50372 0x20841f985971e32 0x1914408869b0406))) (q (q (w 0x1af44758653062e 0x16a42428a18818f 0x17f44ce85810fc6 0xfcc101885d018e) (w 0x6e416a82db0d36 0x208440088110f86 0x191434786bd1e32 0x23ac00b83170ca6)) (q (w 0x1600280010116 0x36d200bc51d100d 0x2782045c437050a 0x208c77f8fad051e) (w 0x12f461a88ff16f6 0x3ec43578b8511ea 0x249449588c11242 0x19144008755123a)))) (q (q (q (w 0x3ec47128001000a 0x4c60c98a5c818f 0xc4417680a505ba 0xb3477f8e0903fe) (w 0x1d5406d88cf1046 0x4fe34786cf0c8a 0x25ac09f8c351ad9 0x8c209fc0db12e6)) (q (w 0x3ec4063813f0d62 0x36d448d40c78002 0x26e41c1850d1552 0x2d3c47a84bb1f2e) (w 0x3894496892b1242 0x19143d586af1252 0x14000892d124a 0x3904814888a827f))) (q (q (w 0x3a842c5414388fa 0x11f47cb85351806 0x1abc44d80c9169e 0x31c064813f0196) (w 0x221a0a4c001000a 0x15c46da84bb1a02 0x40a4561850d112a 0x1eac5a7847d1f2e)) (q (w 0x32409f80cb0c8a 0x50c0a48005018e 0x31c064813f0196 0xd72063c8ef000a) (w 0x32e35387a10a2a 0x384209fc49d1259 0x3eb41248245051e 0x2dec4118f1911fa))))))) (q (q (q (q (q (q (w 0x40c4494813f11fe 0x248400286451002 0x4492892b1182 0x11645708ab0827f) (w 0x52610687588287 0x1ff433241919476 0x9145d141938d9a 0x6765d080430492)) (q (w 0x56c01a8ef705e5 0x25ea0d0c70109da 0xd420441a78d62 0x25c56a8e2883af) (w 0x4247b081110226 0x2dc4bd41df818e 0x7c616c84c083c7 0x3d2c358809703c5))) (q (q (w 0x1c0436981132056 0x23ac35780010d4e 0x50a0f1c1df018e 0x27c4ef886f1b4a) (w 0x25c56a890f1096 0x15fc5e28b468287 0x1e440a7814317e2 0x191403c83870726)) (q (w 0x44c019868f0f86 0x25c56a86a70da6 0x55c7c241438e02 0x21bc18783fb07ee) (w 0x27c77f84611122 0x424487884b01de 0x2342101c6450eaa 0x1b742c380511f46)))) (q (q (q (w 0x1dac384846b0f76 0x12ec25e84c30966 0x80c5f8859311ea 0x1e4558838707ca) (w 0x1e842028217027a 0xcc34787c30d4e 0x53c04b8ad5001a 0x7c437a42038c8a)) (q (w 0x1fac48583110626 0x1d0c457833b1d2e 0x162c62b87910406 0x23ac35780050286) (w 0x44c38081df027e 0x40f186a70da6 0x8c37a4143818e 0x28c0d082ad1c66))) (q (q (w 0x2ba45f885931d7a 0x101410b8079070e 0x270c0068033012e 0x1b4c08987910b82) (w 0x1a3c3e187010d4e 0x1d0c4578ebc8343 0x50c3c881a70342 0x435781df03c6)) (q (w 0x50e475813f018e 0x68635b8c351305 0x4a4604849716d5 0x30d44c18fb91356) (w 0x23b408489630086 0x1e844ba8c0f001a 0x303c05b87010d4e 0x268c380809712ea))))) (q (q (q (q (w 0x4fc47581a11362 0x50c0008005018e 0x260c35b89b08253 0x265c4b18127033a) (w 0x49e4ba8c0f11da 0x1bc017801b1561 0x55c093845900da 0x75c43c88551b4a)) (q (w 0x28c04f82371136 0x4a448b806301de 0xcc0068755012e 0x25d460786450e02) (w 0x50c4cb88ed129e 0x4fc063800511d6 0x42415b8cf08037 0x6e00d802f800a))) (q (q (w 0x8c2036c0970221 0x1a4c7468c350306 0x31e61a823080df 0x49e7dc8c35123d) (w 0x49c094c3170cfd 0x6c475806f0d26 0x3a84494406f800a 0x2eb45b484bd1d62)) (q (w 0x1d5468e8e8d0462 0x230449086930c8a 0x66c6714127923a 0x2e141248b0f02ee) (w 0x247419181270d6e 0x3bfc49088c1124a 0x35b44118c85059a 0x49e32287551a3a)))) (q (q (q (w 0x1b1435b82491251 0x208c77f8ef70646 0x230448e88ff07a6 0x19143aa8d1d1242) (w 0xb6412b413f8036 0x18c2748c8510fa 0x282c021813f062e 0x19143aa8d1d0bc2)) (q (w 0x23ac09381130e02 0x1bc35386d3000a 0x18e00d86930002 0x10b45ae8b69123d) (w 0x369455883d7084e 0x247447f809f10c2 0x4fe04b80790726 0x22f403e802305a1))) (q (q (w 0x32143a3887d05b6 0x151c09f831709d2 0x44c019800d00c6 0x1d5436981270e02) (w 0x3a3403786450d4e 0x1400d86930002 0x924656406391d6 0x17f46fc8aeb048a)) (q (w 0x5b435b8b8506c2 0x249c4928921080a 0x1d5468e87e50f56 0x36449586930c8a) (w 0x3a9441d406f923a 0x8dc1258743085a 0x17046fc8dfb0c52 0x8c435b8b850bfa)))))) (q (q (q (q (q (w 0x4240378c4b186a 0x1f9449389251256 0x145c23a406f8c8a 0xf1c70180ff09ee) (w 0x44c00687a10086 0x49e38086a70da6 0x247c35b80b71251 0x25c093891b186a)) (q (w 0x1f4c03787010226 0x249c3538b6f0da6 0x23044958925123a 0x18c00d80010212) (w 0x244199406f800a 0x56406180c5170a 0x352408484d70d6e 0x219c05680c7126a))) (q (q (w 0x25cc78c82c505b6 0x19fc18b869301b6 0x1be00d806f062e 0x24641b86c70561) (w 0x3bdc04081310d89 0x36406a8091014a 0x2eb425d811a8123 0x2d7409a40b78a26)) (q (w 0x2dc48f84d702b2 0x25c04f854710c2 0xc8c0488701024e 0x2dec68e8eff15ca) (w 0x24ac492891d11fe 0x1b3c48c89211182 0x19143aa8f730d1e 0x18c00d86930002)))) (q (q (q (w 0x321a002c00500de 0x241a061cd6d01b6 0x8c0068e3305fa 0x356c148816500fa) (w 0x1c043a3887d0226 0x123405980c31202 0x1b4c002831709d2 0x19143aa8f730d4e)) (q (w 0x1bc031801b0d26 0x1aec6948fb2800b 0x1d5468e80411d96 0x165c34d401b8c8a) (w 0xbc00240638b32 0x13cc7fd8af2800b 0x1bec4e58adf0f56 0x2d7c558402f8a26))) (q (q (w 0x225c3ab406f8956 0x253409b88188167 0xfb45dc40c38c8a 0x6400240c586de) (w 0x12063c6b3000b 0xd5c4fd411b8d5a 0x263410541318e52 0x18745c2895d11c6)) (q (w 0x303c006819c826b 0x25fc4848037026f 0x234c4bb895312ca 0x7cc294413f923e) (w 0x9ac04341438f4a 0x1aec0448cd708e2 0x144470c876d0d22 0x10c0248171016a))))) (q (q (q (q (w 0xe2628003097e 0x1f92043c1e91e99 0xfd2044c1af0f3e 0x24a418b84d511ee) (w 0x272205ac4371362 0x258c64d831700ae 0x15e4ae89311236 0x1d0a05ac61d016a)) (q (w 0xc5c26a89c9101e 0x254c4b2898312fe 0xd620acc91f126e 0xb7c043416d8492) (w 0x8dc4938ff3045a 0x16fc2ed862f1852 0x5bc53b40878352 0x1ec45778215010e))) (q (q (w 0x24a4289853d0f6e 0x2484460891d125a 0x7bc26a88f6810f 0x21e20b8c96f1362) (w 0xf8c25d8003020a 0x19dc26a899711da 0x19a001c0db0b46 0x3c9454689cb11da)) (q (w 0x19dc0018743047e 0x12408a40038b46 0x26606b8d1b0132 0x269c04c806d09d5) (w 0x259c467810510ce 0xe8c764406d8976 0x8fc1a489e511b2 0x14f403a806d0e86)))) (q (q (q (w 0x272c3bf8a8913ea 0xc5c4e487550eba 0x24d4467896712ea 0xe04381710006) (w 0x2d4001805712a1 0x99c73b400382b2 0x10dc36a891b12c6 0x388c30e813509da)) (q (w 0x244c18b88f280af 0x1b65c289b11252 0x2474043cb691259 0x3ec409b87008133) (w 0x2d64ba88ed122e 0xb72082c0db08ad 0x92412280a5058e 0x23cc5d080371e32))) (q (q (w 0xc5c08288cf120e 0x2d604c8089016a 0x25444b183170209 0x15c0368099016a) (w 0x1408d8003027e 0x339448d4003818e 0x1d0c64e88c880af 0x2d608489b109aa)) (q (w 0x258c18b80b31391 0x15c05a84371262 0xe9c54640b38c3a 0x11444b1410589aa) (w 0x21e04380b5020a 0xe841d58c290d55 0x272205ac7370e12 0x25bc082c31713fe)))))))) (q (q (q (q (q (q (q (w 0x21c48e893512ea 0xc35681590166 0x26c2043c005018e 0x2ce06d843700ca) (w 0x25744b18c9b1bcd 0x2ce30e80570166 0x1a7a09ac2c902d9 0x1aec3e6817718fe)) (q (w 0x4de06a8d1f19c6 0x156a09fc04904a9 0x4fc09b83270782 0x2bbc5628cd3026a) (w 0x1eb43af8703152a 0x14f43db87ab0f62 0x246c49488ff0a26 0x168c49088c1125a))) (q (q (w 0x11ac1c380a0826f 0x21e426e84b3096e 0x25c1e0809f1356 0x258c5b4810912d2) (w 0x19dc09b88bf16d2 0xda050c6ad0166 0x24744b78967119e 0xf041bf896c8167)) (q (w 0x233c00286770166 0x24744b7890712ce 0x1ab4050895112ea 0x21c00280c70006) (w 0xf041bf897c810f 0x25944c1897f12d2 0x21c48f88d312ee 0x19dc06380030d5a)))) (q (q (q (w 0xe345e34003800a 0x15c5b48c74810f 0x1b041ce839a8143 0x25c0068691096e) (w 0x21d466984bb0a1e 0x1ed440c8969181e 0x23b435384370da6 0x19dc35689b1132e)) (q (w 0x28406d806501b6 0x2cc05b8a5a8167 0x1400180a101b6 0x1b5c09d40a1818e) (w 0x4ac26585590742 0x9143cc80d701a6 0x1d405a867f0492 0x25d418b86bd09d2))) (q (q (w 0x259c46786770d5a 0x1e143da88190912 0x1eac3aa85e10d4e 0x25d2059c6450fca) (w 0x16fc66441378d5a 0xc5c3e88af909d2 0x56409b800482b3 0x1d5425d80b312da)) (q (w 0x25444b786450f6a 0x28448e896b0c3a 0xe06380050006 0x1435681291305) (w 0xe0018231123e 0x26602b86ad0131 0x672050c0b712c5 0x245c4d8899711da))))) (q (q (q (q (w 0x25a46078065001a 0x36c35680a101b6 0x6744d640658132 0x29425d8785012e) (w 0x25bc3da86a7006e 0x259c30e8951120e 0x31c04c8065119e 0x29e2032c003000a)) (q (w 0x3bdc4bf82f309d2 0x1d540528043033a 0x19142768969181e 0x254c4b282311212) (w 0x19448f88d312ee 0x4c43f840038006 0x8fc46c862f132e 0x31c3394065809a))) (q (q (w 0x307455940998236 0xc04c836d06d2 0x3e2204cc11b018e 0x12ec3c384b30e06) (w 0x28621b8a49082e 0x1e44050803314d5 0x6a45388387023e 0x31c3c840a18b1e)) (q (w 0x2cc21b80648167 0x2a742df80a10e86 0x28604c811b018e 0x4c43c38c8313c9) (w 0x10dc11f80650b2a 0x29dc3a1804d0f22 0x29c40f340658b1e 0x26405080648167)))) (q (q (q (w 0x1960638a9d0236 0x2574356810512c5 0x1406380651262 0xae45734065953a) (w 0x314c03985890c9e 0x1340c5407388fa 0x1acc3c884930066 0x1ce002807308fa)) (q (w 0x1ca04cc6ad0b39 0x2ca039c00300ca 0xdb41b385d5014e 0x1ab41bf89628143) (w 0x255446586b312ba 0x28404c807312b6 0x19dc0848a9d00ca 0x3caa032c003000a))) (q (q (w 0x3b9c33f4073a03a 0x26344d883170d3e 0x1eac3aa8db511c6 0x1caa050c6451022) (w 0x19fc0dc824d1dce 0xc5c35e84e901e6 0x238c4d289b10b02 0x3b22059c6450eaa)) (q (w 0x349c26286bd19ae 0x36e46f88711356 0x21e4348813b134d 0x16040ac8c6f11da) (w 0x6bc25d809301b6 0x9f40598437129a 0x28432287e50eaa 0x1cc02480430ce6)))))) (q (q (q (q (q (w 0x2dbc3e982170236 0x31c54e877b0212 0x10c2039c00500ca 0x8e44c68873013a) (w 0xd5c7b1823f0476 0x1c940268a0b1b3e 0x1d5439480730e86 0x2a74002864509da)) (q (w 0x1964668065018e 0x12ec04b813b1a0d 0x1abc4a78e951176 0x1e7c3d58939118a) (w 0x12ec4a640739232 0x24c403989451d2a 0x124c3c8406580ca 0x194001847d0d66))) (q (q (w 0x1960848e29000a 0x143418b8e431281 0x2514477808f0bf2 0xda448c8ab3014e) (w 0x424359806506da 0x2a8c4668003000a 0x1ce1bf898280cb 0x24e4c483511355)) (q (w 0x27656a8f5f1d29 0x2122050c7bf1345 0x29e32287e504c6 0x19145d080671319) (w 0x67468d81128167 0x36e35386d3027e 0x35c02383131745 0x4d4517806b11ce)))) (q (q (q (w 0x50a082c6450eaa 0x36d40ce80db0912 0x19143d58089129a 0x1a9c369813f01de) (w 0x4a603288be823f 0x249c3e883ab0ba1 0x147405a87cb0ce6 0x15c03a81351b6a)) (q (w 0x24844968ebb1252 0x2742d184e70cee 0x1f943d587550212 0x46c35387850c8a) (w 0x140018065018e 0xc5c6a240b58252 0x22544d889f105e2 0x4ee476811e826f))) (q (q (w 0x176409b808906a6 0x42404e84e70bc2 0x34c005413781de 0x97c16482c703ee) (w 0xc5c27487bf11e6 0x238c4c689b10166 0x13b436a86450eaa 0x99c35386d3027e)) (q (w 0x47c0ac80928167 0x10dc322875505ea 0x209c47640d38112 0x47e0b1816711be) (w 0x253408f84bb01a5 0x19dc05a81370166 0x4a40b785a309ce 0xc03280c70236))))) (q (q (q (q (w 0x3ac40ac40b3800a 0x147443282c709ba 0xd4c6f386bd09d2 0x232c4b1895d1eaa) (w 0x1d5405989551236 0x46c06381290c8a 0x2f3436040b3800a 0x17c438085fb013e)) (q (w 0x28e417884ff0192 0x2d625d86450fca 0x34e244820f0d81 0x170c3e880b5124d) (w 0x143424480d3073a 0x1d409a8db51102 0x3aec4948057157a 0x24844608925125a))) (q (q (w 0x19143d587550cee 0x45a05ac58d117e 0x23cc16482c703ee 0x2e8418b84e90f7e) (w 0x1d54471898d1362 0x1a9c369813f0c8a 0x5641a9411784ce 0x12ec09d86450eaa)) (q (w 0x45c21b8089129a 0x22645f84e7016a 0x379c35e81350205 0x258c4ae8353016b) (w 0x25644aa891b1196 0x1f943aa88bf0112 0x46c05980898c8a 0x1940018005018e)))) (q (q (q (w 0x1946c580028167 0x2bcc30e40c78166 0x14cc649410389f6 0x45e1c38397178e) (w 0x12cc25b847719ed 0x230c26783848237 0x46a094cd650b46 0xdb404641378956)) (q (w 0x16542c985aa811b 0x50e23585088277 0x5664b580b71345 0x3b246da8b0b00a1) (w 0x14636186cb0dbe 0x66c795801115d1 0x4634787c3014a 0x31621e80c51031))) (q (q (w 0x58c01181f904c1 0x344798b9d0146 0x5c6261831c82db 0xe3a0c1c69105a1) (w 0x62e05280a3075a 0x11c134825d0f11 0x1a3c3678f2b056a 0xacc1408080833b)) (q (w 0x840cb8047056a 0x7dc3648dc28043 0x43c1a2886d004e 0x312040c0a3014a) (w 0x291a062c6450fca 0x68602181130052 0xe4c255841d00dd 0x2f1462b806f9562))))))) (q (q (q (q (q (q (w 0x4440108114834f 0x2ce2010c7030e82 0x3b8c4d141b99c5a 0x75e0cb84f9075e) (w 0x20c445a8ee31171 0xff451241df9152 0x301a0f1c99507aa 0x61e6408819030e)) (q (w 0x20620f3cfc11d75 0x36020f4c2891802 0x1704288850f02e2 0x25444ae89610b02) (w 0x1a3c3e1895912aa 0x25845a98b4483df 0x33c475441f192b2 0x80e3538a891b6a))) (q (q (w 0x18744d882f91129 0x373c40c8db500ae 0x1b543538a890f42 0x81e322881109da) (w 0x344a104c0691b0d 0x4cc340420b8a4a 0x4ce13386531b42 0x99c74480970309)) (q (w 0x1f0c276874111e2 0x1d0a0c2c68f0fee 0x7b43a141a38346 0x83e11a874283db) (w 0x1d0a0d4c1a90e85 0x8a43a1405380a6 0x8a61278742842b 0x1d0a0e0c1c10e85)))) (q (q (q (w 0x35dc3a1422b9a6e 0x8be6bc8742845b 0x1d0a118cdbd0e85 0x28c43a142359a86) (w 0x9366ee87428487 0x1d0a127cd310e85 0x3d143a1425594ee 0x98610b8fdc84af)) (q (w 0x153a131c217065d 0x2fac3a1426b842e 0x9f6699874284e3 0x1d0a140cac70e85) (w 0xc043a1428b957e 0xa6610b8d04851b 0x1d0a15bc21711f1 0x1c3c3a1405980b2))) (q (q (w 0x84610887428573 0x6b215dcd970e85 0x20a43a141ad842e 0x946128874285af) (w 0x1d0a16dc61b0e85 0x85c6d542dd9afa 0xbbe718874285db 0x1d0a178cedd0e85)) (q (w 0x2f43a141c7838e 0x85e10b8f7a817b 0x1d0a0c3c1870e85 0xa3c0bb40eb81d6) (w 0x3bfc062876b048a 0x130c1ac81350d02 0x1d544008019097a 0x2274451879f11fa))))) (q (q (q (q (w 0x1a4c45a85c1115a 0x22dc45882a518d2 0x3162f080051156 0x312061c0190185) (w 0x6478c40c58d5e 0x31a406288b9062e 0x31600282a51146 0xf6c2f886a51f0d)) (q (w 0x1dc48f42f38b1a 0x65c5ab8a3c80ef 0x1d0411b8a5d031a 0xa9427688230176) (w 0x314152807704ce 0x1de17986930032 0x368455a818d1dad 0x2b32179c4ed0e82))) (q (q (w 0x1b6c2f9804f0bf6 0x74c006802303a2 0x65c4368a35056a 0x101416e823f1476) (w 0x1e7c3f2875504ce 0x6427687410e52 0x23a44c989af1342 0x1403b892b1302)) (q (w 0x246a03bc58d018a 0x249449480570186 0x11ba061c921123e 0x208c11b820902d6) (w 0x29740c682a51292 0x6413384ed0e82 0x1dc34985e10186 0x92c02988528187)))) (q (q (q (w 0x183217bcab505e6 0xa8431683130b86 0xbdc17cc2331092 0x252463c88190912) (w 0x26844c985e1054a 0x26bc4c08961086e 0x13b436a879f0fca 0x1dc061892b0032)) (q (w 0x1de3578693018a 0x22bc061c1cf1075 0x23f400c814f1f82 0x24a4492891f0c8a) (w 0xbde1528b7b1256 0x64217dc2dd0189 0x24ac2e082a516f6 0x24a417d8019032e))) (q (q (w 0x64a0c8c077124a 0x200412482450622 0xb3432288231e32 0x28fa124c9d10327) (w 0x22bc15b82fd803e 0xbec0628301859a 0x2b34027431b8032 0x1b6c3ee800d1376)) (q (w 0x7640e98705056a 0x1ca43a0831305d6 0xb1c3aa87e513b2 0xcec43688510592) (w 0xa943f5864509da 0x23a42028005047e 0x3a9c00c89af1326 0xc6c4c089a105f6)))))) (q (q (q (q (q (w 0x8b2027c2a50322 0x53e322814f049a 0x53a0c8c3150f29 0x9220a7c0c50412) (w 0x53c48f88d312ee 0x643c8869300ee 0x226400f8852829f 0x170c102860c83b3)) (q (w 0x92c6cc8d6f1ee2 0x80c24481d900c2 0x191463c88190fca 0x26044b084370bc2) (w 0xa9403b8693135e 0x13c4d08209018a 0x2522030c019029e 0x64030804f054a))) (q (q (w 0x18635c804f8d5e 0xa0203bcda500dd 0x8bc411823702d6 0x161c59a414f818a) (w 0x1b346d083870f7a 0x1d043e183110852 0x117c02a82390476 0x208c276868f1e32)) (q (w 0x268c4a1819710aa 0xb3449688ed132e 0x3c6400f8ae480ab 0x1541f889431076) (w 0x13c06285e1029e 0x20ea02ac2cd00c2 0x2545fa8247003e 0x191478c87ab15ca)))) (q (q (q (w 0x2484496891b1046 0x23ba030c2cd1182 0x7c425414f809e 0xb341f8814e83b3) (w 0x314027805500c2 0x18600f885480ab 0x15448f83f11305 0x23ac00c804f059a)) (q (w 0x1ac41f888b8809f 0x1463488a3009e 0x13a02ac019054a 0x14c17940c58d62) (w 0x265c72388550326 0x92c54e84e911da 0xa9469282cd1046 0x1543228755018a))) (q (q (w 0x156457804f0d6e 0x15469286b7009d 0x31415286450eaa 0x44a027c8eb0032) (w 0x1ab4027405582da 0x28d40118d0a818b 0x53e460892510da 0x5b62cc85930c7d)) (q (w 0x7e40f2807d03f5 0xacc011800d02c6 0x21b451a8da1055e 0x63c7894203832e) (w 0x99c1898da10622 0xf7c101892511b6 0xb1c0a7418f847e 0xb9c11f88e7026a))))) (q (q (q (q (w 0x19143aa89211252 0x35520a7c4ed0e52 0x11ac2d68acf0b7e 0x25c25b84b3070e) (w 0x1f0c2768741056a 0x3b9c02a42038d1e 0x7fc18880a50d8a 0x1c0c7748ab51c12)) (q (w 0x1a3c3fb816d09da 0x3b9c380405584ce 0x80c36282ab0336 0x21e442484dd0626) (w 0xb1416582c70466 0x268c4d8813500aa 0xd4445c88ed1306 0x1d5436a87f702da))) (q (q (w 0x178432284ed0d1e 0x2a7413380c5009e 0xf6c60e8f8680ab 0x8be16e8054840b) (w 0xbcc125805310a9 0x36d424482f9156a 0x26c44b18437129a 0x8bc1a889831346)) (q (w 0x1f9436a87f702da 0x1914276868f0f56 0x2a7413380c50bc2 0x11c5d1405580aa) (w 0x22e44768f430082 0xec414d81350626 0x13b438186450eaa 0x8bc03688b4845f)))) (q (q (q (w 0x163406282a504c2 0x99c34787f702da 0x22e2036c5e1029e 0x2cc117c8b50536) (w 0x53c0628dcd00da 0x80a036c5e100aa 0x21e40cb820389ba 0xa6c60982c51346)) (q (w 0x99c32287550fd6 0x25c0648120848f 0xad414c88f310e6 0x26c41d783170302) (w 0x99c06282a5048e 0x13b43a085e1029e 0x144c06f4121809e 0x182c03d81bb0416))) (q (q (w 0x8e411d82c70de2 0xad403a8da311e6 0xc5c35e84e903a6 0x238c4ce83af12ba) (w 0x42409082471362 0x1d043fb816d00da 0x1d543d588110e52 0x1914276868f04ce)) (q (w 0xa9402a8dcd029e 0x64062804f0bc2 0x22aa02ac04f0d6a 0x19ca001c00303d2) (w 0xa9402a8119018a 0x1b603b887880ab 0x13e02786b300a9 0x15635e881310f1))))))))) (q (q (q (q (q (q (q (q (w 0x21e41658a331d65 0x31632287551172 0x22aa06fcae51509 0x317c0614121859e) (w 0x24a4495849b03ce 0xcfa02bc91f00ae 0x5841d940c3811a 0x368418983110366)) (q (w 0x13b43a08f19156a 0x99c34787f702da 0x8cc474829e829f 0x53c16682c9058e) (w 0x1b543fb816d06a2 0x1e7c276868f0eaa 0x168c2f08a9d04ce 0x1faa0d9c019009e))) (q (q (w 0x281c45a81d38032 0x24a20f3c2a5116e 0x82e0d9892b115e 0xbf44bf8b591d21) (w 0x13c01681e7054a 0x79e0d988af059a 0xb2416383131ca5 0x1fac14d88e70d1e)) (q (w 0x8ce4748993135e 0x13c2d185e103ce 0x79e10582670366 0x22bc3cf875507f1) (w 0x79c10581b3054a 0x178410582670466 0x640d9804f0b46 0x1abc0e1892a83cf)))) (q (q (q (w 0x187c02785a3054a 0x2b9403088b88387 0x1abc77f8c851e62 0x70c3cf87550366) (w 0x4da030c04f005a 0x7c0558ec50c26 0x1efc4298c3f03a2 0x26dc0b98721062e)) (q (w 0x18445b89810d5e 0x1e7c27687550daa 0xb415281c304ce 0xb60f381b3009e) (w 0x6401686b703cd 0x13c15281b3042e 0x464750833e805b 0xb601682a5009e))) (q (q (w 0x824339404f8d5a 0xb402786b300c3 0x247c05988a2805b 0x1aaa059c0b9009f) (w 0x2e63be876d0742 0x6120b9c6ad0ce5 0x48445a84bb0b82 0x22dc45888a318d2)) (q (w 0x48601682a5000a 0x74441d8e2b0455 0x1ab44968f05162e 0x24944938929123e) (w 0xb432287e5054a 0x57c05a88e0830b 0x23bc551877b0f22 0x2d632287e50eaa))))) (q (q (q (q (w 0x614133816d0d5a 0x484016868f0fee 0x6ce5e68466830b 0x28b20e1c6ad0241) (w 0x36c32183c3090a 0x254c568868b0376 0x234c2cd898312fe 0x1f4c152808901de)) (q (w 0x99c0b684e70d42 0x226016868f0fee 0x4d403a85c301a5 0x22e45f08de7129a) (w 0x22ac45a889d114e 0x1eac3aa80891162 0x48433b86450fca 0x1fdc133816d0386))) (q (q (w 0x24c01680b30d1e 0xb40c280b30386 0x1e6c71588d48113 0x6140e1800281b7) (w 0xbda001c0190112 0x8aa044c0030d5a 0x3c1441d81d100a6 0x247c044892d162e)) (q (w 0xa9449289271252 0xc01686450fca 0x3940c888f280a7 0x2ac31840898192) (w 0x32466f80971d12 0xa9402c81d1173a 0x266a077c4ed0e82 0x26944d4895b0582)))) (q (q (q (w 0x19143f287ab12fa 0x11ac04485048243 0x99c34787f70c86 0x2ee05d89a08113) (w 0x143429d81871571 0x48405d85810112 0x1a4c3228755054a 0xb4001805301de)) (q (w 0xc4400540898d5a 0x5840cd807f048a 0x36847448ab51e32 0x99c0b684ed0e82) (w 0x1d5409a868f0fee 0xe2440d41858c8a 0x19ec16589730d82 0x2c4c21b8cf3030a))) (q (q (w 0x5b432287ab03de 0x1fdc31f8643090e 0x1f4c63782670d1e 0xa9405d85810d42) (w 0x2f5c0048a188323 0xaa44ae8cd90cae 0x61c6378191135e 0x1f4c3e186450f56)) (q (w 0x18fc32184870d42 0x1fdc15280bb0b02 0x6120c8c2670d1e 0x25fc4a9818599e6) (w 0x160432181910e8a 0x1fdc15281210176 0x99c35087d30d1e 0x70e00f8c068323)))))) (q (q (q (q (q (w 0x3bc04486ad0321 0x14c001802d0d26 0x32407282128113 0x151404b841081cb) (w 0x3be0168b5719be 0x50e32183bf0285 0x2fc05d81330181 0x20041528e9d033e)) (q (w 0x1fdc27687410c8a 0x2fe133802d0d1e 0x19143d58e371b69 0x1fdc2c0864308d6) (w 0x6ca099c2670d1e 0x3cc2fe8de70cb6 0x160431f813312c6 0x5b435087d30fca))) (q (q (w 0x4d434787f704ce 0x3e2079c6450eaa 0xb1c65e80f9848a 0xb944ac89a300ce) (w 0x1f9408f80f3029e 0x3ce33b80930c8a 0x1aec68383a50071 0x121c0418a190e5a)) (q (w 0xb1c16486c50d9a 0x190c31f8cf311e6 0xc5c274800900ea 0x26c4154895d0b02) (w 0x2fc07988e3133a 0x1e1432287ab0eaa 0x5b435087d30d4e 0x3bc049868f0fee)))) (q (q (q (w 0xc07284ed0e82 0x14c016808904ce 0x1a2c0a181ba8013 0x242cd898315a2) (w 0x1f4c34787f701ca 0x99c001802d0d42 0x162004c08900a6 0xb41528b57017a)) (q (w 0xbc202cc0030073 0x3d444798af10192 0x23bc58b83171bce 0x24c00186450fca) (w 0x14c01680890012 0x81c0e18b68817b 0x2f44d8895d12de 0x2402c80930006))) (q (q (w 0x3aac029802d0112 0x22400480590126 0xb435087d300a6 0x2635880038032) (w 0x32b2029c3211ce5 0x3c6442482c7048a 0x3c143cd802b00a6 0x24a409a8009125a)) (q (w 0x24844928db7124e 0x1a843e986450eaa 0x3d5c4ce4059805a 0x2f635a80048113) (w 0x2fe15286b50175 0x18fc35a80051645 0x99c34787f70b02 0x240498003017e))))) (q (q (q (q (w 0x332a05fc059005a 0x612072c8b9062e 0x1f4c15281f1033e 0x1fdc2c086430d42) (w 0x3be133802d0d1e 0x2fa079c6b51a49 0x3bfc47540bf85ba 0x2ea099c6450eaa)) (q (w 0xc35a82a501de 0xb400480bf0126 0xa9400480f300b2 0x6400186450eaa) (w 0x1c1c1348eb88007 0x7e400780098f12 0xec416383b91856 0xb9c0cb85c10b8a))) (q (q (w 0x36dc75789271252 0xa944608921124a 0x13b439486450eaa 0xb434787f70f86) (w 0xb1410140598006 0x266c0c78871032e 0x1d043228755134a 0x1643fb826702da)) (q (w 0x13b4394868f0006 0x304c4d48677005a 0x19143aa89a5115e 0x368205fc02d0006) (w 0x20f40cb8dbf069a 0x1ab405d40ef84ce 0xa9402c80bf01de 0xc27687410e52)))) (q (q (q (w 0x246a02cc0190d26 0x103c2168033084a 0x2f9c1dc8387077e 0x24b40cb8b350f36) (w 0x24946db89271252 0x13b439486450fca 0x1a843e9868f0f86 0x2ee02c8003005a)) (q (w 0xa944d282471ee5 0xc01686450eaa 0x28205fc0bb00b2 0x28613381db01de) (w 0x2ec0508019017d 0x1ca43a0800300b2 0x1ac402b400389da 0xa9400088a31fa6))) (q (q (w 0x15e001802d0b1e 0x316c0948caf10c1 0xc2c788a3009e 0x247c01684ed0e06) (w 0x15e3568056809f 0x1662d18f91029d 0x21cc71585511059 0x316c09484bb1a9e)) (q (w 0x162050c5d91186 0x6400180570d5a 0x2cc652804e80af 0x228c002802d0b1e) (w 0x228c05e804f8006 0x91412f85728167 0x254c31b8317006e 0x31c469897f1306))))))) (q (q (q (q (q (q (w 0x99c0b684ed0daa 0x2c4a01bc68f0fee 0x229c35e8be101f2 0x22e4455889d116a) (w 0x1eac00185a3006e 0xb3401686450fca 0xa9405082c9058e 0x24c32287ab0b1e)) (q (w 0x53c1658057005a 0xc05980590b46 0xc05980590d6a 0x19c0e78d6a806f) (w 0x24e4c1896310f2 0x8dc0e8851b08dd 0x47c04986bd0f7e 0xb2c16682670c8a))) (q (q (w 0x28416b8791029e 0xb2c32287ab054a 0x1642c785a3029e 0xdc01680570006) (w 0x1ad402c4037953a 0x640018a9d006e 0x6000830a806f 0xa9400180370d5a)) (q (w 0xa6c08289aa80af 0x1fdc133816d023e 0x6544d240598d1e 0x5b402c88e31362) (w 0x15c0278267045e 0xb401b868f0fee 0x15e0b18296809f 0xa9400186b50001)))) (q (q (q (w 0x2dea000c037009e 0x1d544948a3b0d5a 0xc8c60b404f8c8a 0x13c49680598bfa) (w 0x28ec47388af058e 0x23044938929047e 0x1d5400185a3054a 0xb401b86450fca)) (q (w 0x269411f8b3a809f 0x6346c78dd28143 0x22bc6158745021a 0x1d542d1823f1476) (w 0x1ca402b86450fca 0xa9419d831309da 0x7c5ac40b383b6 0x2cc44a89af1046))) (q (q (w 0xa9419d83150142 0x2ce32287550b1e 0xdc00186b10d5a 0x2ee0278001005a) (w 0x5b44d283531355 0x2f634787f704ce 0x43402a8c5b12c5 0x163c6e680b30cee)) (q (w 0x43f280030b46 0x20f418986451362 0x76c3df8bf900ae 0x13c05d80bd04ce) (w 0xdc01684ed0e52 0x435a819e8003 0x76c3df89b11476 0x13c13380bb017a))))) (q (q (q (q (w 0xdc3228755054a 0x3ab2000c019005a 0x1f9460b40038146 0x239c32282c70646) (w 0xde457823f0fd6 0x20447a08c6b0ae1 0x1914221843d0592 0x8fc40a87eb11ce)) (q (w 0x392a027c5fd115e 0x178c20a40b382de 0x2ed46b7803f0876 0x2ee2e08192807f) (w 0x22c445b889d115a 0x39640c989a8817b 0x2ea05fc98911be 0x92c42588471066))) (q (q (w 0x223447a40bb9046 0x7c448888b1baa 0xb343f680bb039e 0x204a05dc6450eaa) (w 0xe2442986c10496 0x143c44c881b003e 0x61c00e843713d6 0x260463c897312c2)) (q (w 0x2ec4c989a111d2 0x19143d58d890072 0xa942c580bd017e 0x454e8693000a) (w 0x3cd450c401d805a 0x1444287884f17ae 0x61c00f896f12ba 0x162c0008d890072)))) (q (q (q (w 0x28fc45a897f0f56 0x208c0ff82a518e6 0x1d544d78eff0622 0x2a74002802d0c8a) (w 0x8fc75f401d803a 0x2a7400088af017e 0xb427687290d26 0xc044d74039803a)) (q (w 0xa9400e830b0072 0x1dda00ec019000a 0x46419f4039800a 0x7600082a5003a) (w 0x7205dc4dd1185 0x391c0c9401d8d5a 0x67c06084e9132e 0x1d54692811f0002))) (q (q (w 0x2a7401682a50c8a 0x64061801d017b 0x138423d84a4817f 0x306075866b0a6a) (w 0x7454e89970169 0xe2c2d640b5805a 0x2abc311899b0336 0xdfc28e8c2d1632)) (q (w 0x47c6f382450cc6 0x1a3c3e184ed0daa 0x204418b80630d7a 0x1d5427482c9058e) (w 0x36245c240eb8c8a 0x13a414880d701d6 0x415280b5062e 0x162c05f8677153a)))))) (q (q (q (q (q (w 0xb400e86450eaa 0x35e16e88b8816b 0x3c2a077c01d11dd 0x188c3de899b054e) (w 0x198c66b837f04be 0x13b436a811f01d6 0x18c35e868f0f86 0x13a41638811062e)) (q (w 0x22d2075c6450eaa 0x19dc07780eb05ba 0x454e801d017e 0x2da2079c0b5005a) (w 0x36240e7896f180e 0x3ac45a887301e6 0x162c05a80ef0302 0x7454e8001054a))) (q (q (w 0x2d605f8677005a 0x42406380bb0189 0x7405a80bf153a 0x35e00e80d7018b) (w 0x23b4049801f01bd 0x19c12588550c8a 0x31445c80d712c6 0x2a7447689b10c8a)) (q (w 0x168c05f8677003a 0x2e47c64093816a 0x21c442687b50182 0x18944a08f9b1126) (w 0x149428e85130a42 0x32543318cd706fe 0x1af433b811f1bce 0x204403186a70f0a)))) (q (q (q (w 0x21ca031c3170c8a 0x3c6416380630176 0x405f80b5062e 0x7454e80930302) (w 0x2da44b740b9805a 0x73c0558c0716ee 0x21cc05c80c7116a 0x60478c82c700c6)) (q (w 0xb400e8001054a 0x24c18b80b5017e 0x1cc4be4063953a 0x18c469897712fe) (w 0xb400e8a9d0002 0x268a000c0bf0cee 0x8fc14d89ab1b7e 0x22d40a8812480c7))) (q (q (w 0xcc13280c91d96 0x21f414c88731a52 0x60418c83450f7e 0x26c47d783170d7a) (w 0x15c031898d133a 0x2a7427687290daa 0x18e0168001003a 0x15403380bb12c5)) (q (w 0x2a74322811f0536 0xb405f8677003a 0x411f80630b46 0x19e15280b280ab) (w 0x34846f580bb12b9 0x96c13282a7044e 0x1efc78c872910e6 0x263447184ed0302))))) (q (q (q (q (w 0x26947d78daf062e 0x2a7403180551362 0xb400080bf003a 0x6400e80011b9a) (w 0x2f200ec6b10003 0x435a801d0186 0x2514457894a8003 0x600c8000803b)) (q (w 0x31c42e9402d8d5e 0x75411c8a3480ab 0x4cc18b88ee80c7 0x732016c02d153a) (w 0xd62768703006a 0x600086b30059 0xd5455a83211681 0x1a3c3e186450eaa))) (q (q (w 0x1ce1648f22805b 0x2c32000c0190001 0xabc15983210476 0x19143aa8355156a) (w 0x2b62049c4ed0e82 0x3fd445f40b591ae 0x445f40b98002 0x2fe6b2822c817b)) (q (w 0x3064b68b171085 0x1a030c6ad00c1 0x2a744778aa31ae2 0x1ab43c8806111c2) (w 0x18605c80bf1c56 0x4a205cc2df1ca1 0x18205fc4d906f6 0x229411640618032)))) (q (q (q (w 0x1ac407240c3800a 0x13b43af80c31c56 0x30e03080051146 0xb7406186b500c1) (w 0x30e7158a3c80c3 0x2f2030c01900c1 0x383c00288b7186a 0x1843598061000a)) (q (w 0x60008338800b 0x1adc6004005800a 0x19143f2811c80c3 0x38f2062c33b0fd6) (w 0x401c40c7885a 0x2a7206bc6ad0003 0x1606b80051be6 0x2b1406bcc6b0a45))) (q (q (w 0x1f9c221843d1512 0x37e3158cfb0fde 0x1eac40889d901ad 0x166143805881af) (w 0x435980190009 0x403287768003 0x25c57d4001817a 0x2002c94d1e92)) (q (w 0x29a000c0bd1ae6 0x10dc11f8ded11d2 0x29e25d87b480cb 0xe2072c6b50001) (w 0x2f2000c0010d6a 0x472e800117da 0x600c80e5017a 0x2a8a01cc0750201)))))))) (q (q (q (q (q (w 0xba400040bd986a 0x3ae15c800081cb 0x3be4d08f05136d 0x26ac72c87f51665) (w 0x191440089111352 0x3be07789ae81e7 0x3e64bd859b1489 0x2b32080cc7d0001)) (q (w 0x21344248b0b0d2e 0x19143f287ab102e 0x3e607c897c820b 0x2084c3290001) (w 0x7b4000411983d6 0x39e0738000823f 0x2074c0e90001 0x38c000412585fe))) (q (q (w 0x4a6182800081c7 0x2099c3090001 0xcc40004143860e 0x6061868000829f) (w 0x9b20c2c0e503c9 0x3940f0418781ca 0x64613b8000831f 0x20bfc17f0001)) (q (w 0x39454f4193865a 0x67e5698000832b 0x20d9cb9b0001 0x343c00041bb970e) (w 0x73633680008387 0x20e7c0e5198d 0x39463041db846a 0x796121800083c3)))) (q (q (q (w 0x20f3ce050001 0x9cc00041eb9cc6 0x7be0728cac83db 0x20f8c0e51a45) (w 0x3943a742038656 0x82e0728f46840f 0x2070c0e501c1 0x33fc000421384ae)) (q (w 0x8ce1318000845f 0x211ad01f0001 0x3b5400042438b42 0x9262cf8000848f) (w 0x2126c26b0001 0x32ac00042579712 0x97e13e800084b7 0x2130c4a70001))) (q (q (w 0x39458742639776 0x99e145800084cb 0x2135cd2b0001 0xa34000426d8d12) (w 0x9de2ee800084e7 0x33aa100c2010001 0x844000427d81ca 0xa0634680008423)) (q (w 0x2145cd2d0001 0x406c000428d8576 0xa5e22380008523 0x20d6c1ad0001) (w 0x3c44000425184a2 0xa7e76880008537 0x2154cf030001 0xbbc00041cb8396))))) (q (q (q (w 0x7260e480008573 0x7f215dce7b0001 0x9d400041fd81ca 0x20607280808003) (w 0x1b1a048c0e50121 0x394010427581ca 0x14e07280528043 0x9c2049c0e50125)) (q (w 0x36e432140e58382 0x1f6051807d00fe 0x9da0e0c58b1a7d 0xcd20d1c2e10346) (w 0x1d1478c42c182f6 0x245c73a863c859f 0x29cc4d042d79b72 0xc3c7b4827285bb))) (w 0x23c52981290302 0x11f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124258908282994),(1,27586958524918756138235790225135642005888464773126),(2,279803768281456458889450217495),(3,1179664),(4,2268186199260011093222982293004695722995455806136694095878),(5,247603725516224686323537100806),(7,517972787932028935),(8,36574175471404191230189575),(9,4612208495361817772064),(11,20771641865699894035115444214281109538),(12,33),(13,20771641853303566356222539050877313030),(14,9150666031676581601312),(15,123155973906577),(16,1072090532207275337998464704534),(22,1393959929055567273604071760462698278040125472),(23,86745962143575041993080858),(24,65289816399338940839149704),(26,3948044602131592912907),(27,309519165960705299321945604128),(28,1010265462141132823406800273433),(31,911224825362320089969479507985),(39,20771499908640918138506642906641874976),(40,32154429971679019530210918059777461275238670090246),(41,37782621486516772542939146),(42,2434166482744992814041768730624034),(43,166042362306595),(44,61147023404446352143336129904047947810),(45,14161666199),(47,138555109687410),(48,9298244500517181693982),(49,11142315362309238022189),(50,74957570239688160798171168),(51,127007484993583),(52,171),(53,34155843964615892427595790),(54,623984349238142078481851105304),(55,954876934147817625),(56,121510666289266),(57,3991996744684384869592982976155753736374108194),(58,12987070831176561827872),(59,7637870887502634729586),(60,113812742258830),(62,916146359717950851494646571027),(64,262474420197709230964178378775),(67,100949106322925775902466055),(68,8855491124144945102947),(69,32156760635029823946020915162649754534525299580955),(70,136355549864131),(71,120409542737952),(72,231980593754575915399220515360751206622569535277096987),(73,20771499876439061652454516574141038624),(74,1010265462141227400649450840096),(76,16712032450),(78,136902285377694),(80,792356587398950580700332810272),(83,119303521828896),(87,118761551609970),(89,127007486033967),(90,2535578530763325079249585648762914),(91,4612122917621169643546),(92,136902218277045),(93,136904701501593),(94,15033884793),(95,1121523314701385870),(96,911194599117916341343242428506),(97,932341891030196270),(98,2765619105932493592988688393765520571315273760),(99,932323193627697223),(101,29319808788878137319702543),(104,37782621648639761320222746),(105,1393959927061603568135196145977346226395562016),(107,4594123672021501247663737600865965848240980000),(109,7342744827526341996917036516253742),(110,752164366870962246),(111,170161124192880507379784287869516688785440),(112,27202085446041802861789190),(113,10671595675),(114,810742502336348206),(115,14698127515),(116,14698143899),(117,129205636644910),(119,623996742056120814831286444074),(120,247613398103517349159771635746),(121,623996742056138889707431813226),(122,13086957591),(123,2028481148540296019733353320390682),(124,623994323983120713863026966570),(127,409868250168680467),(128,100066967896179),(129,871582331249792817666055667744),(130,70727473672761118013792288),(131,132503030603822),(132,12685058205),(133,1053958324973297819),(134,560846487607681651636061299322229667151904),(136,1288047087694594070),(137,1288047087694594062),(138,1288047087694561294),(139,55500400845644455747498715703799046175),(140,15772000427),(141,8523382169133154582678),(142,61147003124512628533347503399548428322),(143,15771983918),(144,5030631863655118206320157563633696),(146,12685041819),(147,2535583483127539207611893380538394),(148,12617924778),(149,479138343840596640478122039811007288967193),(150,409870999954382877),(151,123155771564063),(152,130869909538296972857040910),(153,12617859226),(154,1441214006856851488),(155,8523382162535413391510),(156,69823546688956921161187359),(157,196819494412326),(158,1053962173465305238),(159,10551893424771143294983),(160,53332421509149),(161,12617924762),(162,127007485796494),(163,1085481321059459118),(164,97020761649607368019206182),(165,409845160357314579),(166,58830448975883),(167,16980091037),(169,2028466281170160629202035841130502),(170,202317723639856),(172,623991301077699336354522193946),(173,62126165319697),(175,35),(180,1589415),(181,1589419),(182,203417369485362),(183,227),(184,544997683828957216),(185,136905305710786),(186,874015892652067958760598134798),(187,14905419600110310195234),(188,1589417),(189,1589421),(190,1589429),(191,11611234350),(192,11946770586),(193,136129065463146915423031930185143363387398),(194,1342130966025822218),(195,1378131176279400466),(196,11806789998964069744672),(197,193140409412957761349448032266),(199,1342097980676988938),(200,12282388594),(201,12684992669),(202,10537361498),(206,156547669236452464418905822690118446866454),(207,10671579226),(208,827030388608137522873677111307),(209,136901479964718),(210,50583642456090),(211,76473229078267267049005170),(212,127005875298350),(213,20605366676720917908702815054700265506),(214,623996741834759921135707373615),(215,1657386792058101839),(217,124258908299378),(218,1612345298024603689),(219,7302553858654636807934968194465862),(220,8670956116774625615902),(221,100616455241842),(224,1053968771340320882),(225,6973688968326947758134),(226,1013417130757177495),(227,833264898251276334),(228,129202952192046),(229,1080993118688264238),(230,136904365744242),(231,1697298636805591089158),(233,7583760431),(235,3925274199448751257291472777364877342654390304),(236,8486511167644636069904),(237,1058470171877425198),(239,7140032174808780489829781929721886),(240,168229104672791),(241,1040451924339040370),(242,129203757498414),(243,120960977617053),(244,5111761499046967536030421218492446),(245,9298276030114432475250),(246,824252201572737178),(247,30225064158939170161885194),(248,91284894117780385517895718),(249,436892599731879950),(250,123708145270862),(253,1346594981489491974),(254,7342497225312352008637223834566662),(256,1441281077133295648),(257,139100369076378),(258,9298240006267967594703),(259,307039355139001662269479469084),(260,1925315),(261,65889777709046191922167814),(262,127243907139973097386860582),(263,93469629595694),(264,1135039063265132590),(265,95117487751214),(266,94019452526638),(267,127006680727599),(272,1360113478899417126),(273,1360113478899417102),(274,1360113478899384334),(275,1360112928808026126),(276,97318390079534),(277,1035927981263011886),(278,13020282926),(279,13020659866),(280,106664440447022),(281,1139539361605566511),(282,10671579164),(289,1589436),(291,106665245663389),(292,10671595673),(294,128655880831023),(295,1085460978416599086),(296,1085493966248714286),(297,12322888955435275247623),(298,1044962122311065646),(299,100616723710066),(301,846776797584769139),(303,129205233991726),(304,129204562903086),(305,139099630723229),(306,282284484801071862511349022752),(307,11806974659742931468320),(309,120410617757855),(310,1499250),(311,6774919089568719059797132448415758),(312,810742502202130478),(314,282280554353289553171869614098),(315,136901547188390),(316,74962256262121486197055520),(317,100067639189619),(318,16322417255883433553510406),(320,136904835522726),(322,30512035821975053840924863109280808301809214152731),(324,8855364983771751915550),(325,12148097178),(326,15772180526),(328,139101241335965),(329,1035947774888009751),(330,103916131229862),(331,16980131997),(332,1080943079433035808),(333,123709756686493),(334,1040455772025577518),(335,113810125070481),(336,62129386946608),(337,1135043461982617789),(340,1302574),(343,1396146674501828646),(344,1396146674501828630),(345,1396146674501730326),(346,1396146124410372118),(347,1080943079164600352),(348,1058472368484237358),(349,15033172029),(351,1445708812874612768),(352,1135013771410309276),(359,9150593966938469662752),(360,16321753051493542756696070),(363,7505115550092952816780514607906870),(365,5111763977948954719381431925219374),(366,9150639029324633497699),(374,8671010159969080066095),(378,34155844108738227463258143),(385,1349331213576606419231832020547063060069867543),(389,74962256073004386170961950),(412,1302582),(413,9150666024530091565088),(414,37783396411922744837668895),(415,136355549864130),(417,7018327808829524591564149137809434),(418,463901001343385614),(419,113813212414094),(421,69519064483545852848431127),(426,175925887434784),(427,166029410197518),(428,175925618933792),(429,15772426434),(433,2028471242300489109506482273075206),(434,29922832695026112912244742),(443,41210733274188887150868609200074178592),(446,1121522765348323442),(468,15101091960),(471,8855473083357954695207),(472,1441214007192444960),(477,128657693171867),(494,119860593524939),(496,128657491853515),(512,594280738806936846278479700010),(513,1193225997186932651774779505996663598293901322),(524,1008913529519079457),(525,87421443252366),(527,71334740857013389673750668),(538,563003285104230429),(544,1843312),(554,8634058098081557733406),(560,7822351843439410290830),(561,1013426478418247825),(567,96768433111086),(574,14698569842),(577,34458075608697675058839579),(582,136351656902713),(583,2535598340524442599377111775199264),(584,1135043458559803506),(585,542281209981927381692559122446),(591,3689560502618242146321),(592,37783101309053561758670880),(597,119310703411353),(612,113259361722383),(620,1121523314701467842),(623,1058472921126265026),(625,36574286124867380446691360),(630,432),(632,1558296054712647754),(634,1558296054712582170),(635,1558295504352788506),(636,8486322008206566809616),(663,139103322202307),(667,1139539913039519898),(670,1585320401323032608),(673,6693457639999320171120349900070922),(682,7626810007715084200239888490496030),(683,563013731606028348),(686,623994626251410549532305358872),(693,14508844000472858901004302),(694,2066251526631850164238),(695,931005871429744089640752521246),(696,53332488683552),(697,2028377149487147582856308617043978),(699,11437526324480443850790),(700,563016481593032760),(705,194620672491619),(709,15705358563),(710,15436898419),(711,15705333875),(712,1135020366264647741),(717,9298240005718076661856),(724,113652235457531251960594505),(730,1116992773346951200),(746,136905372786883),(757,30790016974870),(771,563013732679770189),(774,37480722275694266527842348),(777,1085496717511073962),(778,1139539912234213546),(780,1135039063399415980),(794,75264155662188647130833010),(802,413),(803,134155586912370),(804,134155586650226),(807,124258908258418),(815,6714970653592272502815),(819,921139219441970303187357696050),(823,139102516559986),(825,138554573152450),(837,7342856270845887814182767992504394),(839,420),(848,416),(851,428),(852,424),(861,1751918947952836614),(864,36271464338120168576712728),(865,1787947744971800582),(866,14315123789751604543522),(868,1823976541990764550),(869,1841990940500246534),(870,15089887040847405711394),(871,3449143),(873,3514655),(882,542281209981927381693565763615),(895,23879015370781403396653070),(896,17594266632214),(897,3547423),(907,3186987),(910,3350827),(911,3383599),(916,3547439),(919,3186995),(924,3383607),(928,3547447),(930,1117015865104793657),(937,101),(943,3547457),(944,109412398870107956041179215),(945,2332742054721878788405404268511246),(950,1837523629186318408),(955,1294366),(956,1135033560404377661),(957,1884262),(959,3383631),(961,3481935),(962,3514703),(964,264949393471234821048244518918),(965,91277921235013572783104045),(968,1966192),(970,1277980),(973,13356005721448725102666),(976,3514715),(985,34156139337732942140399648),(986,53332220182560),(992,8264961083726608728111),(993,3449191),(994,3481959),(1000,563012083009781840),(1001,3416427),(1003,3481963),(1004,517972787932479526),(1009,63779392733266),(1013,62126165450784),(1018,1117021357562339383),(1019,3449203),(1020,33801217365467661710479232388333880489371964375074),(1027,299613227610234533879222730786),(1033,53330005327897),(1036,53332488618016),(1037,481935193277063238),(1039,68727262249052),(1040,563016481593065532),(1041,66524144861216),(1042,123314123386406114666217497),(1047,702640715096104976),(1050,936862535503691847),(1060,4026925088),(1064,26391433527334),(1070,1245208),(1078,463901001410535438),(1082,436899196801646618),(1089,252227419736555537),(1095,871584749913088801011032358944),(1103,124259109585010),(1111,544997681010171936),(1119,1490998),(1121,15503917263),(1123,123155906789409),(1126,1687630),(1128,1785946),(1131,15089999657227509891106),(1136,1917034),(1138,8855491084563197567006),(1139,62126433886240),(1141,2031736),(1143,2064508),(1144,8633787858466026315806),(1158,12322861933837510909966),(1169,7140032177226632345236223594078240),(1175,66527433523256),(1185,30789479956497),(1188,74962256289203565623631904),(1190,508960090113040416),(1199,544997684231667760),(1212,1053962723153625202),(1221,113813011087375),(1241,34155733468823775514845216),(1250,1040451374582775923),(1251,11142342353119804121105),(1253,3383583),(1256,9150621011627119288416),(1257,9150621011629736509529),(1258,69518842983037269615321177),(1263,1058459725644046478),(1265,2066251526631850197006),(1267,3449209),(1268,5030631862445306618670890688569376),(1269,12986944727088460570656),(1272,995415927595483293),(1273,96723215973965194959642656),(1283,819742001720664094),(1285,355810211233259546),(1286,563012083009683516),(1288,13960339651),(1290,8855148803293056737310),(1291,623989487689330235919275655198),(1299,127007485771918),(1306,11142297321521979711530),(1309,1441214006924009504),(1314,517973337956999210),(1320,11806479219253095694365),(1321,1589427),(1326,1396182408629731366),(1328,9298276030114432434290),(1330,1053962173465280654),(1343,37783211994024354503131168),(1346,32989040082969),(1348,3514721),(1349,2892097),(1354,3383643),(1361,1835104),(1365,3481903),(1366,1693419988130242616),(1368,116561924391106),(1369,14765744323),(1370,3758489632),(1373,30789479899153),(1378,3416445),(1380,1747451636638908488),(1382,1657386792527863825),(1383,63779392602162),(1384,8634112177563386011744),(1387,70730646877534465519370282),(1390,1058466323049865370),(1393,108203104070562660382826534),(1396,13208413754460270542886),(1397,486447589735653418),(1399,3481969),(1400,1135030266030686301),(1401,12987070831177367224352),(1403,58830449360938),(1409,106390084321065885076414496),(1412,8486484158686758821927),(1413,12987016787981905428497),(1422,1441220603993653277),(1425,9298275992726473170974),(1429,25841274978329),(1430,136349642858551),(1432,1085484072456282306),(1434,13208332681418425950255),(1437,96723216208173269390852128),(1445,8486511180284925698087),(1450,262466865186225991416331452422),(1452,131951059410991),(1453,14020088508102268911676),(1460,563003285842821152),(1463,3408030),(1465,120410617782426),(1467,986388384623804530),(1470,12765709902292852490266),(1471,120406859235442),(1472,132506252238926),(1473,74962256073004392680521758),(1483,6715263390866586460175),(1490,481935743771099215),(1491,563003285842837578),(1492,127008761307175),(1494,563003285842886688),(1499,127007687565462),(1507,12322780866295170981919),(1509,14508844000472858901004305),(1510,13577312604388663763017),(1512,113810125037713),(1515,12987052816778052313120),(1518,123155906756641),(1519,4612194984015663063088),(1523,13577366650333239574575),(1524,3506223),(1526,136352462463135),(1528,13208413754460270772294),(1529,936862535235256395),(1530,1012672735531866478068896120864),(1532,1135039055814598703),(1534,74961665912330613857763511),(1535,1080977165501472815),(1536,9298167939323516395550),(1538,569514684466311547505743290383),(1540,9298212975317508284491),(1545,11806425144171730042905),(1547,61146921975065661993044060364001869858),(1552,9298240006267967471818),(1557,1360149213027319846),(1559,96723363809133159824875552),(1560,4169432579003828797472),(1561,1013423729169129617),(1566,8043600154838469697559),(1568,14020088509751939129436),(1571,132506655146185),(1575,623994323983093688972834766890),(1576,9298275989428407902297),(1577,129208119640178),(1579,139103389261938),(1580,118760544854169),(1581,1080990919330226329),(1586,931005871798895180185370263648),(1587,1085496717980950733),(1588,1116992773749678110),(1589,63140865398124028221031242144504447048),(1590,15503843522),(1593,1117024661197946937),(1596,74962256262181963698995232),(1597,14094483479),(1599,111234457600773039487164461),(1606,34155733486838174024327200),(1611,8265069173412978876431),(1612,8670956116774357254286),(1614,8855364983772758269967),(1627,129758144053347),(1629,247724370401951767),(1630,111225787599529900205940815),(1631,932332544577454225),(1633,8892389116448727490754),(1638,13651153627726985224245),(1641,10551947481160811274251),(1642,66498484090639526938230929),(1644,13208413748962376736809),(1645,114363101986891),(1649,14942272545964605792262),(1651,1058460275534569670),(1652,129207784546474),(1654,1630397080533745738),(1656,14698430578),(1660,911198830801286066893874798640),(1674,255045873156951779398740230154),(1675,139100435710006),(1676,139098825392161),(1678,1441220608355901472),(1679,14020966716625668972576),(1680,14315123789751940145186),(1684,14905419600110645796898),(1687,132503365746742),(1690,139100435644470),(1692,139098825359393),(1695,124259512369266),(1696,4612167953620597448730),(1699,12322906976431257542670),(1703,1008925625757204537),(1704,139098825031710),(1708,1135011021960126620),(1710,981868287690743863),(1712,1121496924475826326),(1716,136904701649103),(1721,1499295),(1728,7261360160768999016160686343028808),(1736,1058470171944542378),(1737,1612398074918617126),(1742,11031603344631304355874),(1743,355810211233259542),(1746,117108257243250),(1748,1008892086827352125),(1754,12987016787981905813536),(1756,8634112154473641828406),(1765,127008760971335),(1767,1135026963334570077),(1768,15101091964),(1769,74962256181103973447884832),(1776,108203325485551235583762470),(1787,1630431714076123171),(1789,13577348635934797389871),(1793,12765628834750780792858),(1797,9298140884736309698590),(1798,896306371617738378730550288463),(1801,1040455772025569327),(1802,1058466322915647630),(1807,8892344068353730928655),(1808,123155906691105),(1809,8855364996965891448886),(1811,7600878300365559554063),(1812,113262718074895),(1813,113809185431598),(1817,193132550029904561722414415878),(1820,517972787999858726),(1821,83566574952471),(1829,1040455772629549103),(1831,1121522766153629891),(1834,9150418327108396056727),(1839,871585955296764236878052032544),(1840,101167352135833),(1845,1657386792527921199),(1850,9150404784419448447030),(1854,14020088508102268911645),(1861,927848736225615887),(1863,8486430115490425069607),(1865,8265123242997524987979),(1866,1769667),(1869,123159933321309),(1871,69518842685763405895426071),(1872,1117025214511202418),(1875,9150620988537844391975),(1878,411077715827796721407849408258558233034758),(1880,279804675603033005058632851490),(1883,23878056036510077672480790),(1892,15053106169082507141192),(1893,14942074387581001416719),(1905,106390084321065885076029457),(1909,1116992772810154000),(1910,1085496716705767594),(1911,13208337187768711716937),(1915,14351814606019314769930),(1917,9298276029017134923869),(1919,1441218405239021600),(1922,4612203994514123972650),(1923,6288294709540321106910483858055195),(1930,549957784193497929607120731413282958934050),(1932,4026990624),(1933,127007485706263),(1936,1010267275345448851108805279782),(1941,17594266599438),(1942,1116992773615460380),(1943,9298276025712023183453),(1944,11806461172968749006865),(1945,3288653839),(1946,1441218403963764753),(1950,871585958248666644077842006032),(1951,960673812940915499691307376719),(1957,139104327958624),(1958,98967590625448),(1961,1135039057962598461),(1966,123617277286604795088936994),(1978,76170591488721168286089246),(1984,11437499269896189689875),(1991,1117005969499996217),(1994,1135043453861175351),(1995,120960977158258),(1997,9298212975316300472413),(1998,936862535504150543),(1999,932356186828316687),(2004,108203104088588605979025455),(2018,9298086840441269624910),(2019,9298240005716868702286),(2020,940910601039015841510602686524),(2025,1117024664487215311),(2042,16644833463),(2053,138551485767836),(2064,13020618809),(2069,16644497505),(2071,203417369329699),(2074,126457663250569),(2077,109412029908202684592807978),(2080,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577927 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a139ca530251 0x23a16dc1070d5e 0x5ac080408f8032 0x243c78289168203) (w 0xb9612c814285c3 0x3da173c30f0265 0x21fc0e180cd819a 0x1ddc45e890b120e)) (q (w 0x1d7c187814f1dfe 0x70e11780f789da 0x53c44c85150199 0x8bc4748993061e) (w 0x3360e188b712e6 0x30a117c297118d 0x2ad4422818d046e 0x234c3a2815b04ca))) (q (q (w 0x24244bf88ab12ee 0x404117808f019a 0x33652981808187 0x1c020c0c08f0385) (w 0x6840458db50806 0x245463c896112e6 0x264c47489af116e 0x1c0c3d587850302)) (q (w 0x13b432286a70242 0x47c0618693011e 0xa3c1b241218032 0x4466980ff026a) (w 0x25ec4c08909059e 0x60627687030ebe 0x18044008c65045e 0x3a4c5758af70c8a)))) (q (q (q (w 0x22ac4a9897d12ca 0x74408f812112fe 0x23aa061c0c3011e 0x23c0a788c701ee) (w 0x231c16780c30266 0x30c099830f029e 0x38ac21340c38d72 0x6be0d789548243)) (q (w 0x388c4838b69122d 0x23ac07b82728387 0x6435c816b011e 0x241c81d890481ef) (w 0x40ec4ae422f921e 0x1c02132c99d12de 0x208c45042938526 0x2ad47998ae8852f))) (q (q (w 0xae45328745070e 0x1c0c3e281130066 0x32404784ed0d52 0x30c4bd89811156) (w 0xba600c80f712fe 0x3194122818103f9 0x20043eb835919a6 0x1d1407f875f0e06)) (q (w 0x13b432286a90022 0x25fc484897d1d26 0x254c4b2897b1302 0xcc0c681e48023) (w 0x1c0c3e281130b56 0x76c2bf84ed0d52 0x27444bd80c90022 0x22ac174801912fe))))) (q (q (q (q (w 0x4604780c301ee 0x25346da8df70509 0x1eac2768703086e 0x1f5c35387850c8a) (w 0x19143f281af0d52 0x3de35680108187 0x29422484350415 0x44c795884300f6)) (q (w 0xac11580331c56 0x1604782879b03a2 0x25bc4b5896d12ea 0x1f5c2768703120e) (w 0xae2c682110d52 0x3c1450681f9039d 0x11ac5d3902f16aa 0x144c21e84bb0966))) (q (q (w 0x2944778b69175a 0x1fdc2028f2b012e 0x60606c80d50d1e 0x2bdc71984ef1615) (w 0x23b44d58581001e 0xad20f2c6450f56 0xefc0cd8ba715c6 0x237c4c4842700a2)) (q (w 0x2da4782842d0886 0xe1c11581d103ca 0x604019810f14ca 0x1eac2768741080a) (w 0x84435487c50c8a 0xac06c80d50b1a 0x10b4090883880a3 0x1e6c5b48ee3077e)))) (q (q (q (w 0x1444888db9122e 0x1f5c32287ab0ef6 0xac2c682110d52 0x4863e481b680a3) (w 0x4820c0cef70316 0x3c53286bb070e 0xe940c08f2b0066 0x26c44d28b69175a)) (q (w 0x26344ce89130112 0x35406c805111c6 0x1aa43e284050cee 0x146015858d0422) (w 0xac02880b711dd 0x179c7158cda8057 0x23940ef88f1085a 0x22c445c8a171166))) (q (q (w 0x1aa43eb86450f56 0x23c015858d0422 0xae2015c0f70022 0x19ca028c1130066) (w 0x107c558412181ee 0x186407284b7027a 0x3ec0c9868700b6 0x1924327889f01fa)) (q (w 0x334139812501da 0x162c072c16b039a 0x44047802b0242 0x3fc0fe402b81ee) (w 0x16040d0813f01f7 0x268c4d589631812 0x163410889b112ea 0x1a9c3c284ed0e06)))))) (q (q (q (q (q (w 0x63a07ec6a90fae 0x2f340fb8ac90e2e 0x3c142fe8bdf0a3a 0x25b403a8db50342) (w 0x25444b3896f12d6 0x1f943d584ed0e06 0x48635387850c8a 0x269209ecfc715ad)) (q (w 0x60609e843704ca 0x19640f785c51b01 0x16040c9c1f9051e 0x3f1c4ad8fc9103e) (w 0x6bc061843d12b2 0x20443f2858d0422 0x2da435487c50c8a 0x7f20cdc0d90a26))) (q (q (w 0x2244ae89a5027e 0x2dc06a80d90336 0x13b4381858d0422 0xe940c086a90fae) (w 0x3f4081812116d2 0x1aa40e187ab0fae 0x16340f482110c8a 0xaac1d085ae81ab)) (q (w 0x22c28787010d82 0x258c4a68db513d6 0x1c0c47689751346 0x1a9c3c287ab09da) (w 0x1f940d786a90f8a 0xeac777408b8c8a 0x25ac03a8db501a6 0x1f143d58951119e)))) (q (q (q (w 0x13b43af81350d52 0x3f632287e5035e 0x3f405b80c901d5 0x99c165808b0206) (w 0x13b4322875f0f56 0x19dc3c882110afe 0x23c07b802b0386 0xcc0e4408b8022)) (q (w 0x3ae08881150192 0x34a07ec289142d 0x17f465e8bcd0b8a 0x25d44a68db500ea) (w 0x2544467896b12da 0x1f940d787ab0cee 0x1aec79f40758c8a 0x334c09f8db501fe))) (q (q (w 0x26ac4b18c09129a 0x1eac276870311da 0x34e32287e5035e 0x10dc21e8fc718d5) (w 0x2bcc5b48513074a 0x1e440d7807501a6 0x20443f287ab0cee 0x3f404581c30c8a)) (q (w 0x23c07b802b01aa 0x12da015c0190022 0x25c6a782ab1b26 0x1c0c3e280eb04ce) (w 0x15fc27686a90ebe 0x242400886ad0422 0x1d6015897b1156 0xcc5ad84ef0225))))) (q (q (q (q (w 0x7441e6822b00a6 0x25dc4bf80f90d16 0x1ab4072898312fa 0x162c4b288ab0022) (w 0x1f5c32288110e06 0x1d7c4bf81350d52 0x2424047807509da 0x14c247408b8056)) (q (w 0x2b443568983189e 0x334c09f80ff03fa 0x4d404589531d26 0x1aa43af87030fae) (w 0x19dc03a897d09da 0x22ac4bf89090022 0xac4b288d312ee 0x5a008c019011e))) (q (q (w 0x279c34c86810a42 0x1d641918321158a 0xb3410080130eae 0x233c4b589750ca6) (w 0x10840e44017920e 0x13d423580c9096a 0x3ac04b83bf09e2 0x20744088703152a)) (q (w 0x144c53f86990976 0x17ec00b88ef0ca6 0x1abc2c685f30bf2 0x30f200bc11f11d6) (w 0x272c075809700ee 0x241c16682010eaa 0x1b2015c11f1dda 0x272c0758097013e)))) (q (q (q (w 0x1b616682010eaa 0x1242017c02f00a1 0xbc02d816f0002 0x324475806d0003) (w 0x1abc776811f019a 0x47c47580170056 0x2017c08f0022 0x245c08f80cd0192)) (q (w 0x1abc00b802b005e 0x1ddc475808f0022 0x201a000c0110d66 0x1a6434085190a2e) (w 0xc8c1908ac513ce 0x80400987570eb2 0x17cc32985fb0e8a 0x260c469897b0b1a))) (q (q (w 0x47c47589650d5e 0x27c03b88688027 0x1d544e580eb012e 0x3bb400987450402) (w 0x22ac3598909023e 0x604780110002 0x4400081471c41 0x5bc0ed4001823e)) (q (w 0x42000c08f0002 0xb340c440138d5e 0x5e276875f02d6 0x3cd446b402b91d6) (w 0x12f419e876d0ebe 0x2da421f84ed0986 0x245c41c8bad0a26 0x242c4508915120e))))))) (q (q (q (q (q (q (w 0x94416d802b117a 0x23c00080130022 0xb3a015c0110d66 0x4401586b30576) (w 0x4412882db1c42 0x336446b402b8002 0x25d477f8581012a 0x233c4b3896b12da)) (q (w 0x1d7c483895112e6 0x1f1432287ab09da 0x11c40fe402f8d52 0xb745d2813f19a6) (w 0x5c79789611352 0x1aa43eb84ed0e06 0x1c740c74017805e 0x334c04a855703f2))) (q (q (w 0x241448b8e75045e 0x5c4858911122a 0x1eac2768703005e 0x5e35487d70c8a) (w 0x23c404a8cd917e9 0x22c445b88b9114e 0x5c450889d115a 0x1aa43e286450f56)) (q (w 0x4015808f0026 0x49a009c01300be 0x1abc4c183210122 0x334c0ff81cf2076) (w 0x1d043eb8823027e 0x1aa43a280ff0e06 0x26041678e9309da 0x234c4b2895312fa)))) (q (q (q (w 0x2424455897b12ee 0xac008808f0026 0x160407d40018002 0x1f5c4d189ab1812) (w 0x13b43818cd30d52 0x4435980008027 0x260405e80018032 0x372008c0012056)) (q (w 0x3e6c6da4017870e 0x1acc108402b92b6 0x5c107402f8d5a 0x38ac1df81d10856) (w 0x1604060879b1e0a 0x5e4b5896d12ea 0x3ac42e288d71091 0x63423685ad0eda))) (q (q (w 0xefc1c38277174e 0x9c4213842905be 0x84c216843d0886 0x41440c8d1f1c56) (w 0x266c4c48f9b1356 0x13b43af81a311be 0x1f5c00b87c51022 0x1e4432287e50d52)) (q (w 0x1462c6802f0d5a 0x38ac10980b904e1 0xa1c103405b8346 0x21240a08601036a) (w 0x92c2248acd02b6 0x19143f288ed10aa 0x64a036c6a90f8a 0x31041e683c50886))))) (q (q (q (q (w 0x1e6c5b48f05141a 0x1914408806d0a26 0x160435487d70f8a 0x165c566884680db) (w 0x1ab4202805b00da 0x1f5c00b86450fca 0x1e4432287e50d52 0x1442c6802f0d5a)) (q (w 0x3ac460b8ab480db 0x310468f83230cb2 0x144c5b485fd141a 0x1b446d89851346) (w 0x20443eb801700a2 0x1914354875f0fca 0x1e44356867709da 0x14f200bc58d005e))) (q (q (w 0x77c70588b901b6 0x1eac3eb88b111e2 0x19143548051002e 0x163401787910d5a) (w 0x3d3416f8276802f 0x1460d1817f042a 0x4400c86b3002d 0x14a00bc08f0002)) (q (w 0x92c0ad8849036a 0x1e4407c86a90f8a 0x2b4401a89771306 0x2114359897b12fa) (w 0x6400b88ab00b6 0x442c6802f0d5a 0x4844ba40178002 0x2dc5e6819a806b)))) (q (q (q (w 0x1f944b18fc7027a 0xe3400940538c8a 0x14c21b87611036 0xd435487d70b02) (w 0x4e32287ab0056 0x4c4ac80c302b1 0x1e4435681e9006a 0x16340178017011e)) (q (w 0x94c0fe40138022 0x4a015c3c70b02 0xaa009c0110d66 0x1b4c3c287d719a6) (w 0x254c35380ff0d52 0x25ec4b2897d1d26 0x5c00c80131156 0x44047858d005e))) (q (q (w 0x2332000c00104da 0x32411a819f1a82 0x615480008023 0x2009ca070aa9) (w 0xa5c45b40178d62 0xbe15186488057 0x244a01ac16b0199 0x96a029c91105c2)) (q (w 0x5c0b5900b02fa 0x22da02dc03501ce 0x44c5c140138026 0x1b4c11580331c56) (w 0x32400086b70d4e 0xa4a036c16b006a 0x16c03680350192 0x191440080170026)))))) (q (q (q (q (q (w 0x19ca009c0010d6e 0x5e00086b7002e 0x281c45c8b1d10f5 0x5c0e0405b916e) (w 0xbc09440758026 0xbc0928242805f 0x1ac445f8e3b1b4a 0x3240008701012e)) (q (w 0x5c2c5816b006a 0x19442b7402f8026 0x115427b846b0c8e 0x1e4401788a71152) (w 0x162c00980010d6e 0x191440086a70f42 0x5c01a80c900ea 0x4ca009c01900da))) (q (q (w 0xbe187801783a2 0xaa400086b50025 0xb0c14a8e548027 0x34380406d857a) (w 0x3635386d30226 0x4a40b4817900d9 0x1ad4529801300d2 0x1b2c04a40018002)) (q (w 0x1b619f80008027 0x8b203acc6d0001 0x8c4083805d80ba 0x1b603a816b00da) (w 0x22e4e28c5b0161 0x96a047c17300d9 0x24635680e70582 0x1b4047858f0116)))) (q (q (q (w 0x5f4080816b0002 0x2460be80908117 0x38a41e38dcb0dfd 0x23340b4877711c2) (w 0x2560648001032a 0x22c047858f01da 0x1b40b581010122 0x5bc04a408b8032)) (q (w 0x24619a8272811f 0x244118822900b9 0x72c03686ad011e 0x1d40b580350002) (w 0x73201ac0190116 0x22c036803502de 0x356201ac06d0d66 0x176130825f03da))) (q (q (w 0x1742c7828104a9 0x95c35681a308de 0x9dc16f81c700a2 0xd4000806d0352) (w 0xcc4f1877680bb 0x1d435a8bdc80eb 0x11bc11b82e3058a 0x71c02e80c900a2)) (q (w 0x6a4036827705be 0x61548001006a 0xd658481d71695 0x1b3c157834b0bd5) (w 0xcec00040518d1e 0x176187814f1a32 0x243a036c27b0285 0x55475382cd018a))))) (q (q (q (q (w 0x8fc61580570fd6 0x1aa455586450fca 0x17602e806c80eb 0x30ac1118a351809) (w 0x10044ae406d847e 0x1aa455588bf00da 0x22e000858d040a 0x1df476586070a85)) (q (w 0x1b340bb80410ca6 0x5541118ea71612 0x8fc61583230642 0x1f9419d805700ea) (w 0x1e443548aab0c8a 0x641858949080a 0x4647a681b10116 0x1d60e880010bc2))) (q (q (w 0x14c045c8af0f21 0x64047c0f301de 0x1740e8800100ea 0x3cac040811280bb) (w 0x4173833a80eb 0x1ab402ec01900ba 0x2566ce81f08123 0x5c51a40b183f2)) (q (w 0x25ac67181768173 0x268c10287010646 0x214451a806d1976 0xb1c3aa813511ce) (w 0x55403580470fd6 0x15c32287e5047e 0x5c036c6a91556 0x22fc2c688e7061e)))) (q (q (q (w 0x2f638b8184802f 0xc8c19086c50046 0x239c09a8c2b044a 0x228445c8197047e) (w 0x5c44e88ad1162 0x191435487551556 0x1644d140178bc2 0xc3c05c80239336)) (q (w 0x8fc47387eb00ae 0x1aa455586450fca 0xcc0638e268173 0x2f9c3cd821f0fb2) (w 0x36e4029891100d6 0x22f4485890f122e 0x1f945b787d30172 0x3e7445340b98c8a))) (q (q (w 0x101c11283bf0183 0x8fc3cd8387085a 0x65c47887d917ce 0x22c445088b31172) (w 0x1f4c3f28aab0172 0x5c5b786450d52 0xb1c15740178cee 0xc8c0f840b984ba)) (q (w 0x3b2c38c8d291092 0x30841df80ff0d86 0x10410289df12de 0x1d40198c9d008e) (w 0x127c42789b10bc2 0x2aac4c688b511c6 0x1cc01640c78d52 0xb604489a500c6)))))))) (q (q (q (q (q (q (q (w 0x1f1436780b9018e 0x1aa434786d31556 0x26744d883af17d2 0x5c471898d1226) (w 0x19dc000858d0122 0x3b2a00bc01900ba 0x26246948a5d04d2 0x232a02ec8df1352)) (q (w 0x16541df81ab0856 0x1f6471c8af7070e 0xcc026805d0b02 0x1aa45558345146a) (w 0x17634786cf0172 0x8ec71c85950f11 0x21b403a807d014a 0x1fdc35386d31e56))) (q (q (w 0x58c34786cf0172 0x264c16e87f880e7 0x2ad4424882303f2 0x1740b180730436) (w 0x1fdc35487c50c3e 0x864098405d8d1e 0x1abc00b4091843e 0x10477b8d20819b)) (q (w 0x208c03a80b90566 0x26dc4768997059a 0x1a3c36786a70da6 0xd5c03a40d3832e) (w 0x1aa455586a70da6 0x16540b3801a80eb 0x1e41c385ad0b5e 0x1aa43e280970146)))) (q (q (q (w 0xacc0238033032e 0x65c2f08075059a 0x1e6000868f0d9e 0x208c6908ef70565) (w 0x3e3c4aa88cb0172 0x104026868f0d9e 0x34c0cb807901ab 0x42f08075019a)) (q (w 0xeac05a407991d6 0x1e603c877a816b 0x3bfc34080b50d05 0x2d616687551002) (w 0xc3c36782e514b9 0x281c0cb8f190d1e 0x403c88b1116e 0x2f1c56e8f8e80f3))) (q (q (w 0x338c0148681120e 0x66468a85a50b4e 0xa648a890b117a 0xa411380270309) (w 0x61c567863f08d6 0x34a469087170e5e 0x44c098807b0472 0x242c45e85e11e56)) (q (w 0x1a9c3c286d309da 0x1aa455586451002 0x3fa014c68f0fee 0x117c4838427077e) (w 0x11c713801b1932 0x20e468e80290066 0x39d4322849f0eaa 0x243c4508917122a))))) (q (q (q (q (w 0x403c88bd1216 0x672014c0cd002e 0x6ac0ee81d50ae6 0x26ac2c087d919b2) (w 0x1aa43e288ed132e 0x1a3c36781970aee 0x33642ca817680f3 0x7542c08fa90d92)) (q (w 0x1d403e80a503ba 0x2aac7958357068a 0x15dc3fb86a90f8a 0x36e34786cf032e) (w 0x6f40ee86cb1e41 0x21b41a2807d014a 0x16ac34787f71e56 0x37635487c5032e))) (q (q (w 0x1f41668aad0035 0x1a3c3fb86451002 0x59406d80470ca6 0x1e416682b3055e) (w 0x1e60cb868f0d9e 0xcc026904112c1 0x2cd406e8853070e 0x23a416e89a9093e)) (q (w 0x1f1430f80791326 0x8ec05a40798d52 0x26844d186531046 0x187c03c88db130a) (w 0x2a06dc0010c8a 0x2bdc0078605004a 0xaca005c345148a 0x2c3c4801518d2)))) (q (q (q (w 0x2cd431f857704d2 0x22e4478819719b2 0x22c459188b71166 0x1f1406d889d115a) (w 0x1a3c3fb86cf0d52 0xfcc1b1400b8002 0x9f414188210d36 0x543ec4025810a)) (q (w 0x44c0a680250332 0x204435386d31e56 0x16a434787f70c7e 0x191440086a90f8a) (w 0xa0c7648820804b 0x1adc13e86cb1212 0x21401280470082 0x39d4488863f0b52))) (q (q (w 0xb5c48b8db9122a 0x22f4485890f1142 0x20043e287f70016 0xa432286a90d1e) (w 0xa606680170002 0x10b470f845f1e79 0xcc0008c990852 0x6f40ea8054810b)) (q (w 0xa202ac86d068a 0x5e00c80170d66 0xa600b8a530405 0x33602b89931d59) (w 0x31a036c58d00d9 0x267435386d3032e 0xa414581d100da 0x400b827f0b1a)))))) (q (q (q (q (q (w 0x1b605e86c48053 0x28ec16480b11855 0x65c058c23f11ce 0x227445688b1116a) (w 0x1d5400b827f0052 0x43548aab0c8a 0x47468b40298bc2 0x242c45e8693017b)) (q (w 0x30ac07f8d14818f 0x308419181d1077e 0x241c06389170516 0x389c5cb8c9913be) (w 0x1ac51d80330082 0x243c450891311ce 0x178401488bd1216 0x1d5400b827f0b1a))) (q (q (w 0x1aa455586450fca 0xe8c0c540298002 0x3ea43ec81dd018f 0xd342028155033a) (w 0x15c16480a11856 0xcec4a487911476 0x19143f287550d5a 0x65c35487c51556)) (q (w 0xbd40c5819c81b7 0x16540ee81630b8a 0x1aa43e28fa90746 0x1e4406ec1970fb2) (w 0x1b2047c0f3011e 0x5540fc80dd0082 0x15c1648c2b00e6 0x1d5411f88e71476)))) (q (q (q (w 0x1aa455586450fca 0xb44d8406d832e 0x19dc03688e3131a 0x9fc0cb80db011e) (w 0xb635487c51556 0xb3401186ad1341 0x267411f88e71476 0x1f943aa802d11b6)) (q (w 0x1fc321402d8c8a 0x3c3c48269056a 0x171411f8c2b10da 0x22cc47881971f52) (w 0xb445688b1116a 0x1aa43e28aab04fe 0xb634787f70d9e 0xe1c2168bf315ed))) (q (q (w 0x37845f8895f043e 0x1ce01986a90f8a 0x10b41df88350fb1 0x14c5f3879b0122) (w 0x1cc48a86ad122e 0x1ac11f80331c4e 0x22844898db91222 0xb445e890b121e)) (q (w 0x13b43f287d70052 0x5c00086450d52 0xb60cb88508053 0x1fe3548aab0445) (w 0x612047c6b30051 0x2682013c02703f6 0x2d206dc08f1046 0x194c06d823b0c8a))))) (q (q (q (q (w 0xa430f80011346 0x23c4d0898511b6 0x25206dc0290d5e 0x208c16483231326) (w 0xb40b18ab51092 0x34c3548aab032e 0x3e0204ac0010bc2 0x3544b040dd8146)) (q (w 0xd942d78387010a 0x25411d823901ba 0x134020803b011e 0x5c13f8075008e) (w 0x2a240cb85e10052 0x1b3c35487c50d4e 0x21600080db0d1e 0x16c52e810905c9))) (q (q (w 0x5c042808f116e 0x1b3c3228755032e 0x1abc00080db0d1e 0x2a042c8bf0052) (w 0x1abc04280290d66 0x1f468a400b8052 0x89479581dd03aa 0x1fdc3548aab00fe)) (q (w 0x33b4145408f8d1e 0x2e5c22f8427077e 0x1aa43eb80331c4e 0x9204ac9111142) (w 0x1acc48a82d71cea 0x1a3c3fb8917012a 0x2284487890b117a 0x1f62012c9111b72)))) (q (q (q (w 0xefc1c385ed0122 0x2e5c22f84270852 0x9fc04780331c4e 0x242c35487d709da) (w 0x24446dc88a1121e 0x345400a85ae811f 0x44c03e814d0d92 0x1f1435386d31e56)) (q (w 0x24634787f70d52 0x87410d81ab0b5d 0x23c11c8d290122 0x36e448880250d26) (w 0x22f4485890f1142 0x21435487c50016 0x5c13f80010052 0x194c05a400b8032))) (q (q (w 0x211c00d8852802f 0x2582012c03b1066 0x2554465801b0d66 0x1adc1a1402992c6) (w 0x6c6908973156a 0x2cd40b385931dee 0x10a42138387077e 0x2e4012845f1c2a)) (q (w 0x340cb86b301a6 0x178403a80410066 0x1aa43e28be90f42 0x1c04051868f0d9e) (w 0x3405180290002 0x282c3bd80750e02 0x178400580c90002 0x22a403084f4804b))))))) (q (q (q (q (q (q (w 0x17e46c88029877e 0xee2c6800b0192 0x117c70a8029084d 0xd1411e80331062) (w 0x401d81d1005a 0xa6458800b0192 0xf7407386b300b5 0xd140e88ce90bf2)) (q (w 0x19143aa858d0016 0x22c45f487a10052 0x1b22016c0250002 0x31a469482af04d2) (w 0x11402586b30056 0x2e401488a7005a 0x2fa434787a10d9e 0x227445688b1032e))) (q (q (w 0x34ba012c001004a 0x109c48383bf16fa 0x117c08980331c2a 0x241441c86d30f42) (w 0x245c505849f17d2 0x9445e890b1142 0x19cc00580c90002 0xb1c1558eac804b)) (q (w 0xec411f8029826a 0x236c4c2899d1476 0x8fc09a80cc805b 0x1e4419d80b9115e) (w 0x3401681970d5a 0x1aa455586450eaa 0x1c04051868f0d9e 0x32400080250d5e)))) (q (q (q (w 0x2c46a8402d8016 0x1d5455586cf0172 0x178432286a90d1e 0x22c40cb88ad113a) (w 0xb60128001005a 0x1f943f580bd11cd 0x22f434985e10c8a 0x244c000890f1216)) (q (w 0x9601680250d5e 0x3ea43ec85c30315 0x2cd406385aa805b 0x1aa43e288e30112) (w 0x1acc03c403b832e 0x16e00080250ef6 0x16c01d80b900d9 0x44c020877b032e))) (q (q (w 0x2c0648a0b0e02 0x1a3c36786a70da6 0x1e2202dc001004a 0x194c66c863f04d2) (w 0x1fdc666834500aa 0x65c3ec83a30d1e 0x18635487c51f52 0x42c1f081e71ee9)) (q (w 0x1b6216845b0776 0x18450380150565 0x22b444e86cf00aa 0xe8c34787f7199a) (w 0x1f147d481970fb2 0x1b421440618d52 0xaa036c42b068e 0x103c2f6821b0d66))))) (q (q (q (q (w 0x184019806d114e 0x22e447887d70c3e 0x22cc3ec83870d52 0x302030c8b1032e) (w 0x21b41df840f085a 0x22d411f879b17ce 0x65c3ec838700c2 0x22c445988f11172)) (q (w 0x19143f2800b00b6 0x401286a90fae 0x1860d587d880b7 0x65c34986ad00b9) (w 0xb60cb802c80bb 0xb44c480b90161 0x65c02e803b00ae 0x282c08980410ef6))) (q (q (w 0x19143aa80c90e02 0x13b43a087030e52 0xb6000868f0f86 0x208c55a81bf0011) (w 0x3ea43fb800f0436 0x1840ea868f0f86 0x13b43a081970172 0x9a400a86c88013)) (q (w 0x1541668a5d0566 0x24112823f1a52 0x13b43a087290172 0x3ea41d1806103ba) (w 0x65c3ec868f0f86 0x227445688b311e2 0x16c349802d1162 0x2601280010016)))) (q (q (q (w 0x78414380730ccd 0x1d5451d88e7047e 0x34d434787f70c8a 0x2414488890f1b72) (w 0x3b2c3fd87331416 0x1a3c3fb870100fa 0x1c0c00580c90226 0x22f4012800109da)) (q (w 0x3e34980091142 0x87c0da82871d59 0x14c51d88e7047e 0x1ca432287551226) (w 0x36e434787c309da 0x1acc487890b117a 0x242c45e801b122a 0x44c03e800f122e))) (q (q (w 0x244508701001a 0x13b434787030fee 0x400580250192 0x28ec01488e68013) (w 0x289c4aa895d17fe 0xcc38080970146 0x19143aa804d008e 0x2e276872900ae)) (q (w 0x5da006c0bf1fa5 0x374a007c7cd18fe 0x3a00ac04d0d5a 0x3400a400f99c6) (w 0x4019858f0012 0x1e246948220801b 0x2e416682c91326 0x11c7658ba90566)))))) (q (q (q (q (q (w 0x1acc27687410e52 0x56087858f0002 0x1d0400a8ba901b9 0x1c0200ac58f09da) (w 0x584783401b9e36 0x6c00a816302ca 0x1d0439480330002 0x874411401589da)) (q (w 0x96026896101aa 0x1fd4014c21d0565 0x6c00a810f1676 0x1d0400686b3004a) (w 0x432284ed0eaa 0x2006c0330012 0x263469440159c96 0x774364823f0172))) (q (q (w 0x28c3a08227044a 0x1ca41ab8f2b014a 0x9ba00dc00109da 0xb60008387022e) (w 0x12ec26e892f18f1 0xb42dd84b70b7e 0x2ffc7a588730aca 0xaac0b681311476)) (q (w 0x1d5400d818d055a 0x1fdc35387850c8a 0x32404f80970d1e 0x5427687030226) (w 0x6e2c780011e56 0x6c4d2898900d5 0x4276872906ae 0x32ec112401b8d5e)))) (q (q (q (w 0x24006801a805b 0x4356830a801b 0x22fc006801b8d5e 0x25bc29b8136801b) (w 0x3d2c0f98bd70606 0x3244c689af10e6 0xb45058357047e 0x1eac3948097013e)) (q (w 0x19142768f2b1ba6 0x3400d86af0002 0x400d80250012 0x1ca4016400d8d5a) (w 0x1e4411f8f2b09da 0x1e4459687ea8077 0x1abc01d8033028a 0x3400d80090002))) (q (q (w 0x1d04014400d8d5a 0x6e59684ed0b6a 0x2006c00d117d 0x160c666403b8076) (w 0x14e67187bb1a52 0x15c4c68017135d 0x1ca45fc823f0476 0x374c27686450cbe)) (q (w 0x74465b863e80ab 0x1a5403f8225054e 0x8fc3f588e70bf6 0x1fdc2768729006e) (w 0x227445c88b50d1e 0x342d180010076 0x7dc013403b8012 0x190a013c225044e))))) (q (q (q (q (w 0x7442358227055a 0x319c3098b730afe 0x1a3c3fb84ed0e52 0x2cb42bc887680b7) (w 0x46c09b84bb10f2 0x16e04b800100b6 0x3bfc103825d1e29 0x25d44db812d19c6)) (q (w 0x14c4b9405d932e 0x2ab400b40539326 0x14c030c2cd0ca6 0x258a029c23b1002) (w 0x8ec02d805300ba 0xb41ab80c90472 0x1d7c39487f70226 0x1a3c04f80a50da6))) (q (q (w 0x3cac35384ed0c8a 0x187c2f085a30002 0x8ec00b40538d66 0x340298008802f) (w 0x1acc01d40538076 0x227400b802a80b7 0x5e45b8645115a 0x187c02988b900b6)) (q (w 0x242d180010076 0x20c567402b801a 0x5dc0588ecb054e 0x182416482c70d2a) (w 0x1fac473875f0e52 0x3274276800b006e 0x13446589550b46 0x258c2f080090d66)))) (q (q (q (w 0x340158001009a 0xee0158001004a 0x1ad4191810d192d 0x168c33b83b1047e) (w 0x445388b9113a 0x1d7c64e830b0fca 0x34000864509da 0xec35980538012)) (q (w 0x14c30f80170056 0x4015803b1172 0xae00680090b46 0xee4cb806b1361) (w 0x38469082c71639 0x2f1c1e583c71dee 0x21cc26e84b7070e 0xb411f898d134a))) (q (q (w 0x27c051809706ae 0x44c3af8785014a 0x3cac35386d30076 0xac276872906ae) (w 0x257201dc001001a 0xd5c01d895500d6 0xee00084ed0e52 0x232c4b18fc7006d)) (q (w 0x168c01d804d193a 0xac000800d0012 0x42d180548077 0xee00680090076) (w 0x22640ab89f119a9 0x1d7c78c8b1d061e 0x1e24113405389da 0x4da02ac2c70556))))))))) (q (q (q (q (q (q (q (q (w 0x34a4671897300a6 0x214c02a8f190642 0xd5c4d4899310ee 0x29404f80a3012e) (w 0x1a9c36981130192 0x3cac016823b047a 0x18400084ed0e52 0x20042d1802d0476)) (q (w 0x41ab8f2b0c8a 0x187c47784ed0e52 0x942c78c470d66 0x34004803b0d66) (w 0xda012c02b0002 0x242d188b511ca 0x22e4015889d0002 0x5a015c025001a))) (q (q (w 0x168c015861f0d66 0x3445c80010012 0x163c00a4017804a 0x190c1568026804b) (w 0x545db857f08d6 0x28c052811300ae 0x1b4c39487f7012e 0x1a9c276868f1e56)) (q (w 0x5601285e10002 0x405f81450035 0x6e0198009002e 0x54000800b021e) (w 0x338a00ac009002e 0x21da012c177014a 0x339c3f184ab0ca6 0x12547258b310afe)))) (q (q (q (w 0x1acc5db855d08d6 0x25c04f83991186 0x5c00a80011e56 0x6a00ac009001a) (w 0xcc00b80091e36 0x163c7254015802a 0x5c00080150037 0x6e450a40158012)) (q (w 0x12ec5d687b51152 0x137c1cc88c31156 0x2400688b9002e 0x330c00b4027802a) (w 0x138a015c0270012 0x12ec59188b718d2 0x230c35988ab1802 0x5c006800909be))) (q (q (w 0x6c0158027002a 0x22fc0048001002e 0x10dc0028d9e8013 0x3668e8152800b) (w 0x364365882505a1 0x408451d401580f6 0x1e44276875f0002 0x235c1aa40178012)) (q (w 0xe411c823b0256 0x9e3aa87ab0037 0x16542cb8e6b1319 0x1acc35b8ff48057) (w 0x2600c8009002e 0x8d200bc2330001 0xb6551819f0282 0x23bc3c88a510f29))))) (q (q (q (q (w 0x1e445818aa28073 0xee46888ef119a 0x21e44398a5110ad 0x1b02029cc2f0596) (w 0x110c2b8846d1026 0x3a6c0d28875047e 0x67c3c8802d0ea6 0x38c0648aa3117e)) (q (w 0x2433b810101d2 0x35cc004402d8002 0xb600c802d00ab 0x374c3f580650e89) (w 0x1e4402dc9490b46 0x18602d800080bb 0x4475808b117d 0x6402a802d00cb))) (q (q (w 0x1b600f8da8805b 0xb400486b317d9 0x1abc47740738202 0x2a8c3a9815f01a2) (w 0xb403980c9046a 0x2152016c0190012 0x1ce4a18f19105e 0x31ca02ac0550201)) (q (w 0xcd40944075807e 0x294c0bd816b02fa 0x1ac4004805501c6 0x1d47754009805a) (w 0x2d640508dd3156a 0x1ca43af8be90f0a 0xb632287e509da 0x46470801111dd)))) (q (q (q (w 0x202ac00904d9 0x6c48b40758fd6 0x6e485890910be 0x24a03cc02109d9) (w 0x1fe55a807d8472 0x1ab4357805d0001 0x197c000408397ba 0x21944098904810b)) (q (w 0x21da042c08512a6 0x21a443588790026 0x30f404f80a501b2 0x25c1ab8b7f0036) (w 0x1d7c39480c900f6 0x13b45058d9f1512 0x1e44359804d0d4e 0x4e0048001047e))) (q (q (w 0x27c049821d1e55 0x232c432890512c6 0x1acc246801312aa 0x21411f82390f22) (w 0x20c5ee80010012 0x2a1419180928027 0x191401388128037 0x20c456889d1172)) (q (w 0x22ac4538bdd0002 0x4e00988591142 0x22fc16587eb0881 0x64009885d0002) (w 0x1e2c48a401380aa 0x12241d589d50c1a 0x26cc67c8c3113a6 0x1c7c11f888f086e)))))) (q (q (q (q (q (w 0x2a243ad8aef0eaa 0x832013ca3b0eba 0x2d2c4bd898113a2 0x1ee00480011212) (w 0xcfc03d802713d1 0x28ec3ac85e10d26 0x1ae400087910032 0x3cf2013c173091a)) (q (w 0x2bbc544801f007e 0x3e6c6e7871f0efe 0x32343aa875b0eba 0xfe21b80191476) (w 0x21e203dc0e912f1 0xfc1658d5d16d2 0x1faa01fc019086e 0x21643480838596))) (q (q (w 0x21401f881310c9 0x8fc35688bf00f6 0x400980190f22 0x2013c009004e) (w 0x1e44013848d03a6 0xfe0ec8778804f 0x26c0b2813b04e9 0xfc0cb82b3055e)) (q (w 0x2aec5958a850472 0x2400082cb1026 0x1f0c27687410032 0xb2c00d40858d1e) (w 0x21a44848b4b1306 0x2400088d312ee 0x22635980268037 0x3142045c0091d41)))) (q (q (q (w 0x373c3ca8571064a 0x1eac00c8923003e 0x1b44c1408f8c8a 0x3c6403d808f0f82) (w 0x22c00c80090d5e 0x4c0138089091a 0x1b635a80278002 0x400c87eb0f21)) (q (w 0x9c35b806d091a 0x1b63f58912804f 0x4e0138d730025 0x24136848d00e9) (w 0x9e35787910d5a 0xac09840759a72 0x1ee32284ed0fca 0x2044c17515e5))) (q (q (w 0x22448b406780ce 0x22f448589071212 0x35a4136800100ce 0xcc00484d903c6) (w 0x19e46184bb017e 0x300445582bf1825 0x8fc03388591142 0x230c3c881e30976)) (q (w 0x9b40008d6909b2 0x1acc03a80090026 0x22603a867280cf 0x162c047c0091a7d) (w 0x1acc03380890123 0x20c03c886e8113 0x3ab2049c0090002 0x10416983231a2a))))) (q (q (q (q (w 0x239c0a58729008e 0x13b47958b2b0fd6 0x217c4878907122e 0x8fc04988bd1216) (w 0x20405b40938002 0x216404188a08103 0x28c1648eac8107 0x15c45f82871d3e)) (q (w 0x1f9439480470056 0x13b43f588e700f6 0x2413680930c8a 0x1e440418001047e) (w 0x1d4004826d0002 0x19e359808900ce 0x19ca041cc6d0025 0x19c03a80091d42))) (q (q (w 0x245c2638bac8113 0x6c42f8907122a 0x3cac10e86b70566 0x43f58791156a) (w 0x2413684ed0e82 0x21ac42d82748127 0x404f80a300a2 0x8ec04988bf0012)) (q (w 0x34fc55a8f190472 0x1d400080890b16 0x9b40338083091a 0x1f414b40518012) (w 0x2400088ad113a 0x22dc45c81971142 0x20c02888a11162 0x9b40008067091a)))) (q (q (q (w 0x14600c80750012 0x19e00080e90499 0x214203ac0510132 0xd45ac8299005e) (w 0x14c0718cbf0d6a 0x1d5400486b304da 0x1ab403a86450f56 0x20c000801300a2)) (q (w 0xbe004826d117e 0xadc3f5829f1ea5 0x1fc4db40358676 0x44c988e91d4e) (w 0x1fc43c40538012 0x2140cb886b10b6 0x250c35b801b007e 0x123401380351e32))) (q (q (w 0x9b40288083005e 0x6e00980010012 0x20e4192829f10fd 0x6c48b89431e32) (w 0x4017848d004e 0x144004801304da 0x1e400040138032 0x24678401b8012)) (q (w 0xbe359808a804f 0x265c47682f512c5 0x4176805c806b 0x258201fc1730012) (w 0xaca028cea71d6e 0x1d5402687391d1e 0x1441668a3b0ada 0x2bc037404d847e))))))) (q (q (q (q (q (q (w 0x16bc4ef83870956 0x15ac3e388530066 0x268475380211796 0x8600480130002) (w 0x9644ef866f00dd 0x1ce415982b109f2 0x220c2b687550066 0x15fc01082cd1476)) (q (w 0x8fc009804d034e 0x44a010c0090002 0xd1c0c5803301b2 0x16bc2d583870b86) (w 0x1c8c39387c30da6 0x23a47538973146a 0x13e2026c4051342 0x88c4e3803308c2))) (q (q (w 0x28ec3aa871f1856 0xf5c0e8804d059a 0x69c03b857f0c2a 0x8404b8da500c2) (w 0x5cc01380130012 0x86000823f007e 0x242c48780c51229 0x42f08021117a)) (q (w 0x863498173007e 0x28ec0cb85c10291 0x228463488b1116e 0xfc0b980090042) (w 0x20400d40218002 0x23a44c08973136e 0x445780011342 0x10f47ae876c809b)))) (q (q (q (w 0x130c25e87eb11ce 0x245c48a8bad16d2 0x22f44858909120e 0x841858001009a) (w 0x40b9803f0f22 0x8602a80270bc2 0x22c010403f8d66 0x59413a4021807e)) (q (w 0x65c1068a5d0b2a 0x641ad8020807f 0x2431a8f968043 0x1b94000404d81ce) (w 0x3f14250896280a3 0x1e44028895b0b22 0x4c00480bb08fa 0x25fa028c6ad0002))) (q (q (w 0x234c2cd8983006e 0x43568051006f 0x24402686b30b46 0x162026c8bf0042) (w 0x239c3f2895b1196 0x8fc32287eb000a 0x4c05d8791006a 0x1ab400085a30cee)) (q (w 0x435680370042 0x1635985a30042 0x8c0cb80030035 0x2aac023802b00ae) (w 0x1ec16482c70fca 0x1fac47386450d52 0x1e44001c001047e 0x8400286770d5a))))) (q (q (q (q (w 0x2ec48240058d66 0x245c28985fd0f66 0x241c00989130d5a 0x1acc00080211222) (w 0x170c32280d68047 0x245c28985fd01be 0x2448986ad047e 0x4483890b0cee)) (q (w 0x244401186b3121e 0x8402680051212 0x1ab402788b8800b 0x4456889d116a) (w 0x8445988ab0012 0x1600288a10d66 0x43c8813900b5 0x8e00082790012))) (q (q (w 0xb1c023800f0015 0x1fac035813512e6 0x1d5419d85a3115e 0x15c32287e50056) (w 0x43c886a91556 0x1abc45f80050046 0x3e3c01488228017 0x1b3c6cf8f2b12c2)) (q (w 0x1402f400f8d1e 0x244005c00b0012 0x18c2b940238042 0x268416380410036) (w 0x22bc3f5806b026a 0x1e44050802b00ae 0x19143f287550d5e 0x8400086a91556)))) (q (q (q (w 0x52015c0050016 0x44c79583c7010e 0x242c45e8e27120a 0x3c200ac6a90f06) (w 0xddc6fd84bd0c02 0xf9416c82d502e2 0x1abc037806d0f22 0x4c0048c57002a)) (q (w 0x242c45e86930b16 0x243c48389151222 0x1b4c00086450fca 0x4015890917d2) (w 0x8c002800b0042 0x347c1648024802b 0x14c00d8063016e 0x26a44db89731df6))) (q (q (w 0x264c4d088e91302 0x1aa455586450eaa 0xa4795401b8002 0x56400689a2804b) (w 0x1d544c288db12d6 0xfc000400d8c8a 0x25ea014c6cf0012 0x28c0528029001a)) (q (w 0x3bfc11c823b004a 0x2b1400d82cd1046 0x1b3c322875516de 0x401180150d1e) (w 0x22fc002800b0042 0x1600c80550eee 0x1ad4002400b8d62 0x400788be801b)))))) (q (q (q (q (q (w 0x15f42318da5012e 0x230c038800d02ba 0x9c002801309ae 0x1adc016400f8012) (w 0x40078021001a 0x1400984d71186 0x1e444578002801b 0x3401086b70002)) (q (w 0x1ddc45f80050016 0x16cc0f540038032 0x39843588c590376 0x64400984d7015a) (w 0x1400186b50012 0x1ac453081ac8017 0x64435a800b0b16 0x401080050006))) (q (q (w 0x2ac62940038012 0x1600180130012 0x4c00480ab16ed 0x1eac72f89828017) (w 0x364738645064a 0xe2005c00b0005 0x4124803b1516 0x2c00180130d5a)) (q (w 0x16a005c0010166 0x2c00087910166 0x54400881228017 0x1cc1928f94801f) (w 0x19143aa800f13e6 0x1e5405980130002 0x4c00080ab0492 0x1abc3598005117e)))) (q (q (q (w 0x1600c80030016 0x2e0018bd10025 0xc2008c6ad00c9 0x13741be84b7206a) (w 0x54400480ab0492 0x4433940158026 0x400589488037 0x2f4400a400b800a)) (q (w 0x1400180130016 0x2bc400687948017 0x4c0008249011e 0x1400187910b16) (w 0x64005801b0022 0x380c3d08be8800b 0x67c47088cd1d36 0x414880170192))) (q (q (w 0x3a005c00300ce 0x14017800b0156 0x4c5e880030026 0x3bac039400b8006) (w 0x3e3578004801b 0xc9448b8f31136d 0x91c00680731e5a 0x13b43af89f3061e)) (q (w 0xc000800f0d66 0x600c800b000a 0x1ad400040058d62 0x14004805e8003) (w 0x35845f640018002 0xc00081910152 0xdd4000c0130012 0x161b580008007))))) (q (q (q (q (w 0x2004c3670001 0xda4000400b86f2 0x24dc0978492801b 0x4002850b01ce) (w 0x274046400f801a 0x240b78001053a 0x640538e948023 0x24c449b8001086e)) (q (w 0x12e2009c0010f22 0x240028001038a 0x640354015854a 0x1e44745815f0ea6) (w 0x4400bc001114a 0x5bc0048e128037 0x8e10480008043 0x6c19c82a50041))) (q (q (w 0x24d200dc01b0552 0x24dc21b800f1a8e 0x4bc40c400f8002 0x142c55980e70a1a) (w 0x140068001126e 0x3cfc77b81828043 0x27ac061811101fe 0xf1c00c894d1032)) (q (w 0x10c0248021126a 0x1b4c3c28a89001e 0x24c449b84370d4e 0xa344a088a50f22) (w 0x43a9815f002e 0x253c2868e7c801f 0xa6c2978ab3110a 0x14000828d1282)))) (q (q (q (w 0x6cc7068dd08043 0x8449a80151206 0x3c35087d3158a 0x24c400b828d1282) (w 0x400d893d0f22 0x72007c00502de 0x6c00980191c9e 0xaa400783390002)) (q (w 0x2ff410b400f801e 0xc00480010baa 0x1a001c0050016 0x31ec6cf400b849e) (w 0x2400289310032 0x4e00088a50002 0x644528c7b1e55 0x560008009000a))) (q (q (w 0x24c4019803d0015 0x540348001001e 0x2e00088a50026 0x2e9427a84830ae1) (w 0x7c49e8e9b0ec6 0x10cc3d080190006 0x24340038d47085e 0x24d41e386a70f0a)) (q (w 0x8c4a0800b04d6 0x1d4c49b8931001e 0x34002800102be 0x3a6c131894e8007) (w 0x32c06786ca8027 0x7c4318885104a 0x24d449880190836 0xcc49b800b04d6)))))))) (q (w 0x14000875302be 0x1324022804b001a 0x1adc00089310006 0xe00582a9001e) (w 0xb880a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,194),(1,206),(2,211),(3,1179664),(4,199),(5,79),(6,203),(8,131956898775086),(9,67707889557130767644983389),(10,1294350),(12,33),(17,235),(52,171),(122,13086957591),(183,227),(250,123708145270862),(309,120410617757855),(336,62129386946608),(340,1302574),(412,1302582),(468,15101091960),(524,1008913529519079457),(544,1843312),(955,1294366),(986,53332220182560),(1000,563012083009781840),(1036,53332488618016),(1078,463901001410535438),(1136,1917034),(1221,113813011087375),(1288,13960339651),(1460,563003285842821152),(1472,132506252238926),(1561,1013423729169129617),(1721,1499295),(1768,15101091964),(1813,113809185431598),(1829,1040455772629549103),(1941,17594266599438),(1999,932356186828316687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577927 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x24001898b0029 0x4c40c400f801a 0x24dc135893516d2 0x34002800100d2) (w 0x142168a10800b 0xa82002c0010006 0x1c120886d1f3e 0x7d41d48c330b82)) (q (w 0xce4725893d000a 0xc00780191ae6 0x2c000800d0012 0x1e154800582de) (w 0x34004842b0005 0xc0048422801f 0x1c3bb4009801a 0x4e01188e0801b))) (q (q (w 0x38aa00ac033001d 0xe0078003000a 0x3caa004c42d0011 0x106449b87b501ea) (w 0x2400a800d0002 0x2e02001c003000e 0x2e00180010016 0x3742006c4410005)) (q (w 0x4449e85c10fa2 0x400180070752 0x140098009001a 0x16) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h32 h55 h59 h61 h67 h69 h73 h95 h96 h107 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577927 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1088 18),(R u98 Z1948 98),Z2757⟩,⟨⟨(R u1 Z423 1),Z3945,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),Z2117,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z719,Z4036,Z719,Z719⟩,Z1481,(R (R Z2323 u111 111) u125 125),Z3465⟩,⟨⟨(R u82 Z907 82),Z4139,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u98 Z1740 98),Z2499,Z3682⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3881,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1151 u55 55),Z1997,Z2871⟩,⟨⟨Z520,Z3964,Z520,Z520⟩,(R u82 Z1331 82),(R u98 Z2160 98),(R u128 Z3215 128)⟩,⟨⟨(R Z772 u111 111),Z4057,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u32 Z1513 32),Z2343,Z3538⟩,⟨⟨Z941,Z4156,Z941,Z941⟩,(R u34 Z1801 34),(R u98 (R u82 Z2587 82) 98),Z3739⟩⟩,⟨⟨⟨Z314,Z3906,Z314,Z314⟩,Z1192,Z2027,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z613,Z3985,Z613,Z613⟩,(R (R Z1392 u95 95) u123 123),Z2239,Z3320⟩,⟨⟨(R u32 Z793 32),Z4094,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u63 Z1568 63),Z2369,Z3579⟩,⟨(R u82 Z997 82),Z1854,Z2652,Z3786⟩⟩,⟨⟨⟨Z353,Z3924,Z353,Z353⟩,Z1242,Z2052,Z2981⟩,⟨⟨Z643,Z4008,Z643,Z643⟩,Z1429,Z2265,Z3395⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4112,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2402 63),Z3620⟩,⟨Z1044,(R Z1903 u69 69),Z2700,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1107 82),Z1960,Z2768⟩,⟨⟨Z462,Z3951,Z462,Z462⟩,(R u18 Z1302 18),(R u34 Z2128 34),(R u128 Z3110 128)⟩,⟨⟨Z724,Z4041,Z724,Z724⟩,(R (R Z1497 u95 95) u125 125),(R Z2327 u125 125),Z3491⟩,⟨⟨(R u82 Z914 82),Z4143,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1752,Z2525,Z3691⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,(R (R Z2009 u111 111) u119 119),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z544,Z3971,Z544,Z544⟩,Z1344,(R u107 Z2200 107),(R u63 Z3246 63)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4061,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1532,Z2354,Z3543⟩,⟨⟨Z961,Z4160,Z961,Z961⟩,(R u34 Z1812 34),(R (R Z2615 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z318,Z3911,Z318,Z318⟩,(R u32 Z1200 32),Z2031,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,(R u32 Z1399 32),Z2243,Z3325⟩,⟨⟨(R u32 Z797 32),Z4099,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u63 Z1573 63),Z2375,Z3594⟩,⟨(R u82 Z1008 82),Z1867,Z2656,Z3793⟩⟩,⟨⟨⟨Z400,Z3931,Z400,Z400⟩,Z1251,Z2060,Z2992⟩,⟨⟨Z660,Z4013,Z660,Z660⟩,Z1447,Z2277,Z3424⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4126,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2448,Z3637⟩,⟨Z1053,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R Z1979 u55 55),Z2781⟩,⟨⟨Z498,Z3955,Z498,Z498⟩,Z1311,(R u34 Z2135 34),(R Z3121 u123 123)⟩,⟨⟨Z747,Z4045,Z747,Z747⟩,(R u32 Z1501 32),Z2331,Z3498⟩,⟨⟨Z924,Z4148,Z924,Z924⟩,(R Z1770 u43 43),Z2541,Z3699⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3897,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1179 u95 95) u119 119),Z2014,(R u128 Z2903 128)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3975,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R Z1364 u59 59),(R (R u107 Z2218 107) u111 111),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u32 Z783 32),Z4080,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1536,Z2359,Z3559⟩,⟨⟨Z970,Z4164,Z970,Z970⟩,(R u98 Z1827 98),Z2630,Z3761⟩⟩,⟨⟨⟨Z323,Z3915,Z323,Z323⟩,Z1212,Z2040,Z2965⟩,⟨⟨Z628,Z3998,Z628,Z628⟩,Z1404,(R u107 Z2253 107),Z3335⟩,⟨⟨Z808,Z4104,Z808,Z808⟩,(R u32 Z1623 32),Z2379,Z3604⟩,⟨Z1023,Z1875,Z2671,Z3801⟩⟩,⟨⟨⟨Z405,Z3935,Z405,Z405⟩,Z1260,Z2083,Z2998⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4021,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1464,(R Z2297 u61 61),Z3441⟩,⟨⟨(R u18 Z886 18),Z4130,(R u18 Z886 18),(R u18 Z886 18)⟩,(R u34 Z1726 34),(R Z2460 u64 64),Z3644⟩,⟨(R Z1072 u69 69),(R u34 Z1918 34),(R (R Z2747 u119 119) u125 125),Z3832⟩⟩⟩,⟨⟨⟨⟨Z184,Z3877,Z184,Z184⟩,Z1130,(R Z1984 u55 55),Z2801⟩,⟨⟨Z513,Z3959,Z513,Z513⟩,(R u82 Z1323 82),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z751,Z4052,Z751,Z751⟩,Z1507,Z2337,Z3521⟩,⟨⟨Z936,Z4152,Z936,Z936⟩,(R u107 Z1789 107),(R u34 (R u18 Z2561 18) 34),Z3726⟩⟩,⟨⟨⟨Z307,Z3901,Z307,Z307⟩,(R u32 Z1184 32),Z2020,Z2922⟩,⟨⟨Z588,Z3980,Z588,Z588⟩,Z1381,(R (R (R u107 Z2222 107) u111 111) u123 123),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u32 Z787 32),Z4089,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u63 (R u32 Z1560 32) 63),Z2364,Z3572⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),(R Z2644 u123 123),Z3765⟩⟩,⟨⟨⟨Z346,Z3919,Z346,Z346⟩,Z1235,Z2044,Z2971⟩,⟨⟨Z633,Z4004,Z633,Z633⟩,(R u32 Z1412 32),(R u107 Z2257 107),Z3372⟩,⟨⟨Z816,Z4108,Z816,Z816⟩,(R (R u32 Z1631 32) u64 64),(R u63 Z2390 63),Z3616⟩,⟨Z1037,Z1886,Z2681,Z3808⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3939,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1282 u73 73),(R u107 Z2093 107),Z3085⟩,⟨⟨Z704,Z4030,Z704,Z704⟩,(R Z1471 u61 61),Z2307,Z3460⟩,⟨⟨(R u82 Z901 82),Z4134,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1732 98),(R u128 Z2477 128),Z3665⟩,⟨(R u18 Z1081 18),(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1089 18),Z1955,Z2761⟩,⟨⟨(R u1 Z424 1),Z3947,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z720,Z4037,Z720,Z720⟩,Z1490,(R Z2324 u111 111),Z3467⟩,⟨⟨(R u82 Z909 82),Z4140,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 Z1742 98),Z2511,Z3684⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1153 u55 55),(R (R Z2005 u111 111) u119 119),Z2872⟩,⟨⟨Z524,Z3965,Z524,Z524⟩,(R u82 Z1332 82),(R u98 Z2161 98),(R u128 Z3216 128)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4058,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R u32 Z1515 32),Z2344,Z3539⟩,⟨⟨Z948,Z4157,Z948,Z948⟩,(R u34 Z1802 34),Z2594,Z3745⟩⟩,⟨⟨⟨Z315,Z3908,Z315,Z315⟩,(R u32 Z1196 32),Z2028,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z614,Z3986,Z614,Z614⟩,(R (R Z1393 u95 95) u123 123),Z2240,Z3321⟩,⟨⟨(R u32 Z794 32),Z4095,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u63 Z1569 63),Z2370,Z3582⟩,⟨(R u82 Z999 82),Z1855,Z2653,Z3787⟩⟩,⟨⟨⟨Z377,Z3927,Z377,Z377⟩,Z1245,Z2055,Z2989⟩,⟨⟨Z647,Z4009,Z647,Z647⟩,Z1430,Z2267,Z3405⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4113,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R Z2404 u43 43),Z3632⟩,⟨Z1046,(R Z1904 u69 69),Z2710,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1108 82),Z1962,Z2776⟩,⟨⟨Z469,Z3952,Z469,Z469⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R u128 Z3114 128)⟩,⟨⟨Z725,Z4042,Z725,Z725⟩,(R Z1498 u125 125),(R (R Z2328 u111 111) u125 125),Z3493⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4144,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1756,Z2537,Z3692⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),(R (R Z2010 u111 111) u119 119),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u107 Z545 107),Z3972,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1349,(R u107 Z2205 107),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z777,Z4063,Z777,Z777⟩,Z1533,Z2356,Z3545⟩,⟨⟨(R Z964 u67 67),Z4161,(R Z964 u67 67),(R Z964 u67 67)⟩,(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨Z319,Z3912,Z319,Z319⟩,(R u32 Z1202 32),Z2033,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z621,Z3993,Z621,Z621⟩,(R u32 Z1400 32),(R Z2247 u43 43),Z3327⟩,⟨⟨Z804,Z4100,Z804,Z804⟩,(R u32 Z1608 32),Z2376,Z3595⟩,⟨(R u82 Z1009 82),Z1868,Z2664,Z3794⟩⟩,⟨⟨⟨Z401,Z3932,Z401,Z401⟩,Z1254,Z2064,Z2994⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4014,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1452,Z2278,Z3432⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4127,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 (R u65 Z1694 65) 98),(R Z2456 u64 64),Z3639⟩,⟨Z1058,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z1980,Z2782⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3956,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1316 82),(R u34 Z2137 34),Z3177⟩,⟨⟨Z748,Z4046,Z748,Z748⟩,(R u32 Z1502 32),Z2332,Z3500⟩,⟨⟨Z926,Z4149,Z926,Z926⟩,(R u107 Z1777 107),(R u34 (R u18 Z2551 18) 34),Z3703⟩⟩,⟨⟨⟨Z300,Z3898,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2016,(R Z2908 u119 119)⟩,⟨⟨Z565,Z3976,Z565,Z565⟩,(R Z1366 u59 59),(R (R (R u107 Z2219 107) u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,(R Z1548 u96 96),Z2361,Z3560⟩,⟨⟨(R u18 Z971 18),Z4165,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u98 Z1828 98),Z2636,Z3762⟩⟩,⟨⟨⟨Z334,Z3916,Z334,Z334⟩,Z1214,Z2041,Z2966⟩,⟨⟨Z630,Z3999,Z630,Z630⟩,(R u32 Z1406 32),(R u107 Z2254 107),Z3337⟩,⟨⟨Z810,Z4105,Z810,Z810⟩,(R (R u32 Z1628 32) u64 64),Z2380,Z3613⟩,⟨Z1025,Z1877,Z2673,Z3803⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3936,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R Z2086 u43 43),Z3016⟩,⟨⟨Z671,Z4022,Z671,Z671⟩,Z1468,(R Z2299 u61 61),Z3445⟩,⟨⟨(R u18 Z887 18),Z4131,(R u18 Z887 18),(R u18 Z887 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2472,Z3651⟩,⟨(R Z1074 u69 69),(R u34 Z1922 34),(R (R Z2748 u119 119) u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨Z185,Z3878,Z185,Z185⟩,Z1132,Z1985,Z2804⟩,⟨⟨Z515,Z3960,Z515,Z515⟩,(R u82 Z1325 82),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z752,Z4053,Z752,Z752⟩,Z1509,Z2339,Z3524⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,(R Z1795 u67 67),(R u98 (R u82 Z2577 82) 98),Z3733⟩⟩,⟨⟨⟨Z308,Z3902,Z308,Z308⟩,(R u32 Z1187 32),Z2021,Z2932⟩,⟨⟨Z590,Z3982,Z590,Z590⟩,(R Z1388 u95 95),Z2223,Z3317⟩,⟨⟨(R u32 Z789 32),Z4090,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u63 (R u32 Z1562 32) 63),Z2365,Z3574⟩,⟨(R u18 Z982 18),(R u98 Z1838 98),(R (R Z2645 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3920,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1236,Z2045,Z2972⟩,⟨⟨Z634,Z4005,Z634,Z634⟩,(R u32 Z1413 32),(R u107 Z2258 107),Z3382⟩,⟨⟨Z818,Z4109,Z818,Z818⟩,(R (R u32 Z1632 32) u64 64),(R u63 Z2392 63),Z3617⟩,⟨Z1038,Z1892,Z2682,Z3810⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3940,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1285 u73 73),Z2096,Z3087⟩,⟨⟨Z705,Z4032,Z705,Z705⟩,(R Z1473 u61 61),Z2309,Z3462⟩,⟨⟨(R u82 Z902 82),Z4135,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 Z1735 98),(R u128 Z2478 128),Z3668⟩,⟨(R u18 Z1082 18),(R u98 Z1938 98),Z2753,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3860,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z1958,Z2762⟩,⟨⟨(R u1 Z426 1),Z3948,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z721,Z4038,Z721,Z721⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3488⟩,⟨⟨(R u82 Z910 82),Z4141,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 (R Z1745 u66 66) 98),Z2512,Z3686⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1154 u55 55),(R Z2006 u111 111),Z2875⟩,⟨⟨Z529,Z3968,Z529,Z529⟩,Z1341,Z2166,(R u128 Z3217 128)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4059,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u32 Z1516 32),Z2345,Z3540⟩,⟨⟨Z950,Z4158,Z950,Z950⟩,(R u34 Z1810 34),Z2598,Z3749⟩⟩,⟨⟨⟨Z316,Z3909,Z316,Z316⟩,(R u32 Z1197 32),Z2029,Z2958⟩,⟨⟨Z616,Z3990,Z616,Z616⟩,Z1394,Z2241,Z3323⟩,⟨⟨Z795,Z4096,Z795,Z795⟩,(R u63 Z1571 63),Z2371,Z3589⟩,⟨(R u82 Z1000 82),Z1860,Z2654,Z3789⟩⟩,⟨⟨⟨Z386,Z3928,Z386,Z386⟩,Z1247,Z2057,Z2990⟩,⟨⟨Z648,Z4010,Z648,Z648⟩,(R Z1442 u96 96),Z2275,Z3412⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4124,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2435,Z3633⟩,⟨Z1048,Z1905,Z2719,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z1965,Z2778⟩,⟨⟨(R Z484 u2 2),Z3953,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1305 18),(R u34 Z2132 34),(R u128 Z3115 128)⟩,⟨⟨Z726,Z4043,Z726,Z726⟩,(R (R Z1499 u95 95) u125 125),Z2329,Z3495⟩,⟨⟨Z917,Z4145,Z917,Z917⟩,Z1765,Z2538,Z3696⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3895,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1177 u95 95) u119 119),Z2011,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u107 Z548 107),Z3973,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1355,(R u107 Z2211 107),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u32 Z780 32),Z4064,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1534,Z2357,Z3546⟩,⟨⟨(R Z966 u67 67),Z4162,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u34 Z1815 34),(R (R Z2619 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨Z320,Z3913,Z320,Z320⟩,Z1205,Z2034,(R Z2963 u125 125)⟩,⟨⟨Z622,Z3994,Z622,Z622⟩,(R u32 Z1401 32),(R u107 Z2250 107),Z3328⟩,⟨⟨Z805,Z4101,Z805,Z805⟩,(R u32 Z1617 32),Z2377,Z3596⟩,⟨(R u82 Z1010 82),Z1872,Z2665,Z3799⟩⟩,⟨⟨⟨Z403,Z3933,Z403,Z403⟩,Z1256,Z2070,Z2995⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4015,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1453,Z2281,Z3437⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4128,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 (R u65 Z1695 65) 98),(R Z2458 u64 64),Z3641⟩,⟨Z1064,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R Z1982 u55 55),Z2787⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3957,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1319 82),(R u98 Z2145 98),Z3195⟩,⟨⟨Z749,Z4048,Z749,Z749⟩,(R u32 Z1503 32),Z2333,Z3505⟩,⟨⟨Z934,Z4150,Z934,Z934⟩,Z1778,(R u34 (R u18 Z2557 18) 34),Z3704⟩⟩,⟨⟨⟨Z302,Z3899,Z302,Z302⟩,(R (R Z1181 u95 95) u119 119),Z2017,Z2912⟩,⟨⟨Z575,Z3977,Z575,Z575⟩,(R Z1367 u59 59),(R (R u107 Z2220 107) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u32 Z785 32),Z4084,(R u32 Z785 32),(R u32 Z785 32)⟩,(R Z1552 u96 96),Z2362,Z3561⟩,⟨⟨(R u18 Z972 18),Z4166,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨Z335,Z3917,Z335,Z335⟩,Z1218,Z2042,Z2968⟩,⟨⟨Z631,Z4000,Z631,Z631⟩,(R u32 Z1407 32),(R u107 Z2255 107),Z3339⟩,⟨⟨Z812,Z4106,Z812,Z812⟩,(R (R u32 Z1629 32) u64 64),Z2381,Z3614⟩,⟨Z1027,Z1880,Z2678,Z3805⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3937,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,(R Z2088 u43 43),Z3017⟩,⟨⟨Z694,Z4024,Z694,Z694⟩,(R Z1469 u61 61),(R Z2300 u61 61),Z3452⟩,⟨⟨(R u18 Z890 18),Z4132,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u98 Z1730 98),(R u128 Z2473 128),Z3661⟩,⟨(R Z1075 u69 69),(R u98 Z1932 98),(R Z2749 u119 119),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3879,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1135,Z1988,Z2805⟩,⟨⟨Z517,Z3961,Z517,Z517⟩,(R u82 Z1328 82),(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z755,Z4055,Z755,Z755⟩,Z1510,Z2341,Z3525⟩,⟨⟨Z938,Z4154,Z938,Z938⟩,Z1799,(R u98 (R u82 Z2583 82) 98),Z3735⟩⟩,⟨⟨⟨Z309,Z3904,Z309,Z309⟩,(R u32 Z1190 32),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z595,Z3983,Z595,Z595⟩,(R (R Z1389 u95 95) u123 123),Z2235,Z3318⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,(R u63 (R u32 Z1563 32) 63),Z2367,Z3575⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R (R Z2646 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3921,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1239,Z2046,Z2977⟩,⟨⟨Z637,Z4006,Z637,Z637⟩,Z1418,(R u107 Z2259 107),Z3384⟩,⟨⟨Z821,Z4110,Z821,Z821⟩,Z1659,(R u63 Z2396 63),Z3618⟩,⟨Z1039,(R Z1900 u69 69),Z2696,Z3813⟩⟩,⟨⟨⟨(R u1 Z420 1),Z3942,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1286 u73 73),(R u107 Z2102 107),Z3091⟩,⟨⟨Z707,Z4033,Z707,Z707⟩,Z1478,Z2311,Z3463⟩,⟨⟨(R u82 Z903 82),Z4136,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u98 Z1736 98),(R Z2483 u111 111),Z3670⟩,⟨(R u18 Z1083 18),(R u98 Z1942 98),Z2755,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3861,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,(R u82 Z1103 82),Z1959,Z2767⟩,⟨⟨Z429,Z3949,Z429,Z429⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u128 Z3109 128)⟩,⟨⟨Z723,Z4040,Z723,Z723⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3489⟩,⟨⟨(R u82 Z912 82),Z4142,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1746,Z2513,Z3688⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1155 u55 55),(R (R Z2008 u111 111) u119 119),Z2878⟩,⟨⟨(R Z536 u43 43),Z3969,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1343,(R u107 Z2198 107),Z3222⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4060,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1525,Z2351,Z3542⟩,⟨⟨Z952,Z4159,Z952,Z952⟩,(R u34 Z1811 34),Z2610,Z3752⟩⟩,⟨⟨⟨Z317,Z3910,Z317,Z317⟩,(R u32 Z1199 32),Z2030,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z617,Z3991,Z617,Z617⟩,(R u32 Z1395 32),Z2242,Z3324⟩,⟨⟨(R u32 Z796 32),Z4098,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u63 Z1572 63),Z2374,Z3591⟩,⟨(R u82 Z1007 82),Z1866,Z2655,Z3792⟩⟩,⟨⟨⟨Z392,Z3930,Z392,Z392⟩,Z1248,Z2058,Z2991⟩,⟨⟨Z654,Z4012,Z654,Z654⟩,(R Z1446 u96 96),Z2276,Z3417⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4125,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 (R u65 Z1689 65) 98),Z2446,Z3635⟩,⟨Z1051,(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z1971,Z2779⟩,⟨⟨Z497,Z3954,Z497,Z497⟩,(R u18 Z1306 18),(R u34 Z2134 34),(R u128 Z3116 128)⟩,⟨⟨Z735,Z4044,Z735,Z735⟩,Z1500,Z2330,Z3496⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,(R Z1768 u43 43),Z2539,Z3697⟩⟩,⟨⟨⟨Z288,Z3896,Z288,Z288⟩,(R Z1178 u119 119),Z2013,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u107 Z557 107),Z3974,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1363 u59 59),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z781,Z4079,Z781,Z781⟩,Z1535,Z2358,Z3553⟩,⟨⟨(R Z967 u67 67),Z4163,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨Z322,Z3914,Z322,Z322⟩,Z1211,Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z625,Z3997,Z625,Z625⟩,Z1403,(R u107 Z2252 107),Z3333⟩,⟨⟨Z807,Z4102,Z807,Z807⟩,(R u32 Z1620 32),Z2378,Z3602⟩,⟨(R u82 Z1011 82),Z1874,Z2670,Z3800⟩⟩,⟨⟨⟨Z404,Z3934,Z404,Z404⟩,Z1259,Z2074,Z2997⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4016,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1455,Z2285,Z3439⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4129,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u34 Z1719 34),(R Z2459 u64 64),Z3642⟩,⟨(R Z1070 u69 69),(R u34 Z1917 34),Z2745,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R Z1983 u55 55),Z2788⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,(R u82 Z1322 82),(R u98 Z2148 98),Z3197⟩,⟨⟨Z750,Z4049,Z750,Z750⟩,(R u32 Z1504 32),Z2335,Z3517⟩,⟨⟨Z935,Z4151,Z935,Z935⟩,(R u107 Z1780 107),(R u34 (R u18 Z2560 18) 34),Z3706⟩⟩,⟨⟨⟨Z305,Z3900,Z305,Z305⟩,Z1182,Z2019,Z2921⟩,⟨⟨Z584,Z3979,Z584,Z584⟩,Z1370,(R (R (R u107 Z2221 107) u111 111) u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z786,Z4086,Z786,Z786⟩,(R u63 (R u32 Z1557 32) 63),Z2363,Z3564⟩,⟨⟨(R u18 Z974 18),Z4167,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨Z336,Z3918,Z336,Z336⟩,(R Z1230 u96 96),Z2043,Z2969⟩,⟨⟨Z632,Z4003,Z632,Z632⟩,(R u32 Z1411 32),(R u107 Z2256 107),Z3341⟩,⟨⟨Z814,Z4107,Z814,Z814⟩,(R (R u32 Z1630 32) u64 64),(R u63 Z2385 63),Z3615⟩,⟨Z1032,Z1881,Z2679,Z3806⟩⟩,⟨⟨⟨(R u1 Z414 1),Z3938,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1274,(R u107 Z2091 107),Z3071⟩,⟨⟨Z695,Z4027,Z695,Z695⟩,(R Z1470 u61 61),(R Z2302 u61 61),Z3456⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4133,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1731 98),(R u128 Z2475 128),Z3663⟩,⟨(R u18 Z1077 18),(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3880,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1141,Z1991,Z2859⟩,⟨⟨Z518,Z3962,Z518,Z518⟩,(R u82 Z1329 82),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z761,Z4056,Z761,Z761⟩,(R u32 Z1512 32),Z2342,Z3536⟩,⟨⟨Z940,Z4155,Z940,Z940⟩,(R u34 Z1800 34),(R u98 (R u82 Z2586 82) 98),Z3738⟩⟩,⟨⟨⟨Z310,Z3905,Z310,Z310⟩,(R u32 Z1191 32),Z2026,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z606,Z3984,Z606,Z606⟩,(R (R Z1390 u95 95) u123 123),Z2236,Z3319⟩,⟨⟨(R u32 Z791 32),Z4093,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u63 Z1566 63),Z2368,Z3578⟩,⟨(R u18 Z985 18),Z1852,Z2647,Z3784⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3923,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1241,Z2047,Z2978⟩,⟨⟨Z640,Z4007,Z640,Z640⟩,Z1424,Z2262,Z3385⟩,⟨⟨Z830,Z4111,Z830,Z830⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2398 63),Z3619⟩,⟨Z1043,(R Z1901 u69 69),Z2699,Z3816⟩⟩,⟨⟨⟨(R u1 Z421 1),Z3944,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R Z2115 u73 73),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z715,Z4034,Z715,Z715⟩,Z1479,Z2320,Z3464⟩,⟨⟨(R u82 Z906 82),Z4137,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 Z1739 98),Z2488,Z3680⟩,⟨(R u18 Z1087 18),(R u98 Z1943 98),Z2756,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
