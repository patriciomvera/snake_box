import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2400950 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1089971177462849698) (lf 119311441666201) (lf 3162419)) (node (lf 10403111059) (lf 68723570860077) (lf 106994141352965631956762658) (lf 15369207836)) (node (lf 1843353) (lf 8486466154191170060422) (lf 1974385) (lf 827450)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 4722911483303528562744) (lf 15436914790))) (node (node (lf 10134610055) (lf 4353710855362368126998) (lf 14765670602) (lf 3252619)) (node (lf 10268893319) (lf 4362592315) (lf 15638257891) (lf 15033720928)) (node (lf 417827) (lf 58829174300683) (lf 4501537042520552914994) (lf 133053792796736)) (node (lf 15906349229) (lf 16309199059) (lf 8255332459) (lf 16241279082))) (node (node (lf 11476770955) (lf 66524816023607) (lf 15101304989) (lf 126453501706256)) (node (lf 119309428007061) (lf 12953526449) (lf 136904835915945) (lf 113261375242286)) (node (lf 1026919682631073954) (lf 1695823) (lf 139104933028083) (lf 16241942642)) (node (lf 35737416622121) (lf 16443482325) (lf 139104597278908) (lf 35737416622121))) (node (node (lf 96216999387275) (lf 136902151184537) (lf 1576312652513853518) (lf 15369175064)) (node (lf 1286173) (lf 1745101) (lf 68726792478765) (lf 117659958689846)) (node (lf 8486322024707362447522) (lf 53331750412361) (lf 8121147447) (lf 15369683030)) (node (lf 132504104607913) (lf 118761685827734) (lf 8658067553) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 7852236853) (lf 136903762026649) (lf 3293509)) (node (lf 14161240211) (lf 68723839311901) (lf 860261) (lf 133051376877596)) (node (lf 10537345169) (lf 14027399367) (lf 576522881690370096) (lf 16107044922)) (node (lf 95669055742114) (lf 123709085524113) (lf 136905641238713) (lf 16108003440))) (node (node (lf 13355901063) (lf 101717107957911) (lf 14094516378) (lf 83572547584016)) (node (lf 118209782161559) (lf 4228341807) (lf 128108608413863) (lf 868387)) (node (lf 1466531) (lf 927853687049044106) (lf 133605898215603) (lf 13826023502)) (node (lf 279249568330498086) (lf 133605092909203) (lf 68727732084797) (lf 136355548954736))) (node (node (lf 11476885643) (lf 106115288719541) (lf 14832738461) (lf 136349106503696)) (node (lf 119309428007049) (lf 680003) (lf 136904835670185) (lf 15369355310)) (node (lf 56628540203047) (lf 423382350740111374) (lf 139104664576181) (lf 16913031292)) (node (lf 62125695688721) (lf 52232641470487) (lf 1056887) (lf 62125695688721))) (node (node (lf 13892722831) (lf 9150449853405299277976) (lf 436900847076180048) (lf 133051108442136)) (node (lf 14832607389) (lf 1630279) (lf 132507057627309) (lf 126456051843126)) (node (lf 3825541159) (lf 62128917192781) (lf 7986798679) (lf 133055269191766)) (node (lf 8855234388183685070992) (lf 53332287348761) (lf 8658034753) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 9150593986187843240136) (lf 3244381)) (node (lf 1237015) (lf 139101174472877) (lf 1908965) (lf 12215148598)) (node (lf 15100780689) (lf 14564335817) (lf 16175145169) (lf 13087801408)) (node (lf 1417261) (lf 8855378520966094717072) (lf 136905574121656) (lf 16912449637))) (node (node (lf 110511187370119) (lf 101167352135846) (lf 68725987057741) (lf 100065222246416)) (node (lf 12282159239) (lf 4722659250934311747632) (lf 15503777959) (lf 16241680498)) (node (lf 1417379) (lf 14027432139) (lf 1099011914909499570) (lf 1876163)) (node (lf 97318524477583) (lf 6241853525) (lf 4722929499901061201980) (lf 138555109113976))) (node (node (lf 95117487743115) (lf 106115288719513) (lf 139103322218701) (lf 95667712540696)) (node (lf 32437539397643) (lf 1728707) (lf 9150666052578913616040) (lf 133052584837166)) (node (lf 96218610196615) (lf 114912858300559) (lf 139104664330421) (lf 126457662455886)) (node (lf 106114751783085) (lf 4353854988144777674774) (lf 1007711) (lf 106114751783085))) (node (node (lf 13892706439) (lf 4501284810151336165402) (lf 576514084792107088) (lf 95667980976156)) (node (lf 1237135) (lf 113812943986823) (lf 1135037413527748780) (lf 136351656640566)) (node (lf 11342766217) (lf 123709085573325) (lf 2039929) (lf 15369764960)) (node (lf 32439284441139) (lf 66526963769369) (lf 3162371) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 16443220149) (lf 14832787659) (lf 3342691)) (node (lf 47832446984199) (lf 864795044384964764) (lf 531481937547378758) (lf 1597603)) (node (lf 15101075609) (lf 14564270217) (lf 1990771) (lf 15369502784)) (node (lf 12685025453) (lf 1728595) (lf 1121530463204868280) (lf 133056342933606))) (node (node (lf 900812294652559497) (lf 100617260679318) (lf 12839492372788570325020) (lf 113259361976336)) (node (lf 7896026202252887867526) (lf 576496490458316848) (lf 66528037642313) (lf 11677417518)) (node (lf 1876137) (lf 15906513101) (lf 68727597867093) (lf 1597546)) (node (lf 11745419407) (lf 16443416787) (lf 139104664395965) (lf 11745419407))) (node (node (lf 918828892453732493) (lf 136901614297241) (lf 9298167940976408625308) (lf 13087473688)) (node (lf 10537361555) (lf 1679555) (lf 549498535348355114) (lf 105565330604086)) (node (lf 127005875364007) (lf 13893197967) (lf 9298276040562678857908) (lf 136353267253326)) (node (lf 132504104607919) (lf 119311441649815) (lf 778303) (lf 132504104607919))) (node (node (lf 7674638247921714299016) (lf 35738222026781) (lf 15101272273) (lf 13087506460)) (node (lf 1581213) (lf 118211393151111) (lf 1892559) (lf 1597498)) (node (lf 15637815465) (lf 132505178595529) (lf 66528440295481) (lf 133055940280416)) (node (lf 100617462112403) (lf 123709622509769) (lf 3178789) (lf 100617462112403))))) (node (node (node (node (lf 1138823) (lf 1089970077883973778) (lf 136903762043033) (lf 3350935)) (node (lf 12013723795) (lf 68723570860061) (lf 1035953273856082082) (lf 126454307012636)) (node (lf 1581201) (lf 8486466157489704943750) (lf 576522881959002192) (lf 1876026)) (node (lf 1400875) (lf 123709085556881) (lf 4722911483303528431672) (lf 868453))) (node (node (lf 11208351879) (lf 4353710855362368028694) (lf 120960373571738) (lf 3277175)) (node (lf 12282175639) (lf 4362592311) (lf 128108608643271) (lf 1876131)) (node (lf 811043) (lf 13893214411) (lf 4501537041969656250418) (lf 136352327729216)) (node (lf 15906218125) (lf 14295916691) (lf 8255332411) (lf 16643981418))) (node (node (lf 13624254603) (lf 31339772715033) (lf 16980353237) (lf 9664544784)) (node (lf 12416393353) (lf 106115490054320) (lf 136905372803273) (lf 117659421818926)) (node (lf 1368103) (lf 52232104501263) (lf 136905641320661) (lf 16643981379)) (node (lf 26941189333009) (lf 16443416725) (lf 139104060407996) (lf 26941189333009))) (node (node (lf 9731956871) (lf 136901614182553) (lf 1843297) (lf 126454038577176)) (node (lf 10537361557) (lf 1876173) (lf 68727060930605) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 7986896999) (lf 126458199326806)) (node (lf 132503030800529) (lf 118211594469526) (lf 8658067521) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 136904298930377) (lf 3342661)) (node (lf 14161436819) (lf 68723570810909) (lf 893029) (lf 136349911810076)) (node (lf 12953297049) (lf 14564270279) (lf 16175177961) (lf 16241279034)) (node (lf 783720904639398026) (lf 132505178546321) (lf 136905641107641) (lf 16241279077))) (node (node (lf 13356032135) (lf 101717107859607) (lf 1810525) (lf 85771570872336)) (node (lf 12282159251) (lf 4228309039) (lf 15504007367) (lf 1335402)) (node (lf 1859747) (lf 1679437) (lf 134156727894226) (lf 14362894422)) (node (lf 279249568330498062) (lf 16309182611) (lf 68726792364093) (lf 138554572243056))) (node (node (lf 13624369291) (lf 101717107974297) (lf 16980353181) (lf 138548129792016)) (node (lf 7969822186296669536392) (lf 811075) (lf 9150666052579048063144) (lf 126455514972206)) (node (lf 56628540137479) (lf 423381800648753166) (lf 139104933028053) (lf 117661569302606)) (node (lf 35737416572945) (lf 4353854988144777773126) (lf 1056863) (lf 35737416572945))) (node (node (lf 11745222795) (lf 33539064422427) (lf 576514084926357592) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 139104127393965) (lf 12214681654)) (node (lf 3825606697) (lf 62127843418129) (lf 7986798647) (lf 136353804124246)) (node (lf 8855301943827497320592) (lf 66526426882073) (lf 8657969249) (lf 8855301943827497320592)))) (node (node (node (lf 1597587) (lf 12685090997) (lf 8265118743802991411352) (lf 3318163)) (node (lf 30238247673875) (lf 139101174472861) (lf 1941733) (lf 475171)) (node (lf 15101075613) (lf 15638077641) (lf 16175145137) (lf 113262583201856)) (node (lf 4094042157) (lf 8855446076609906966672) (lf 136905573990584) (lf 16913309820))) (node (node (lf 756688309946753158) (lf 101167352135830) (lf 53332555702301) (lf 9664151568)) (node (lf 14429642887) (lf 576496490592567352) (lf 1044962122311188646) (lf 16644333688)) (node (lf 1482915) (lf 14832738507) (lf 133605831098546) (lf 15435874371)) (node (lf 11879702695) (lf 7852466261) (lf 4722929499900524331068) (lf 11879702695))) (node (node (lf 112711552868493) (lf 136902151184567) (lf 139103322218653) (lf 100065759117336)) (node (lf 10537361555) (lf 1859779) (lf 59930565173291) (lf 136351119769646)) (node (lf 100616656707719) (lf 14027448519) (lf 9298276040563618513076) (lf 13825294414)) (node (lf 97318524526737) (lf 4353854987594686316566) (lf 1007679) (lf 97318524526737))) (node (node (lf 13892968591) (lf 4501275802401721630746) (lf 123709890961617) (lf 100066027552796)) (node (lf 10335993998) (lf 127008023060679) (lf 1974503) (lf 138550679928886)) (node (lf 15637749927) (lf 132505178595533) (lf 66528440393833) (lf 126458870415456)) (node (lf 32439284424723) (lf 123709622509781) (lf 3187075) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 1499191) (lf 14832787611) (lf 3285391)) (node (lf 10268893331) (lf 1135012671898681500) (lf 531481937547378726) (lf 13825761358)) (node (lf 15101075601) (lf 15638012041) (lf 64329148555315) (lf 126456722931776)) (node (lf 11879686285) (lf 12470386349580669698066) (lf 8389615731) (lf 136354877866086))) (node (node (lf 1138699) (lf 1515577) (lf 15101305045) (lf 117657408552976)) (node (lf 1253401) (lf 106115557171377) (lf 66528037642281) (lf 105564793733166)) (node (lf 1482925) (lf 15906611405) (lf 68727597867061) (lf 16107044931)) (node (lf 792729753094504590) (lf 14295916693) (lf 139104127525053) (lf 792729753094504590))) (node (node (lf 1171471) (lf 136902151184565) (lf 6510338135) (lf 113259898847256)) (node (lf 10537361547) (lf 1679561) (lf 549497984988561450) (lf 12214362166)) (node (lf 127005338427527) (lf 13893165199) (lf 8121147507) (lf 138552290541646)) (node (lf 106114751766673) (lf 118211661586583) (lf 576527830432333886) (lf 106114751766673))) (node (node (lf 3422773267) (lf 68723839311931) (lf 123709823844560) (lf 113260167282716)) (node (lf 1843357) (lf 127007486173319) (lf 1892527) (lf 13825065018)) (node (lf 12416524425) (lf 114912858284177) (lf 70926621122649) (lf 136354475212896)) (node (lf 133602945179827) (lf 136904298930391) (lf 3309861) (lf 133602945179827))))) (node (node (node (node (lf 1204359) (lf 3825639475) (lf 136904298930389) (lf 3227973)) (node (lf 14161207443) (lf 35738221977629) (lf 1089996469384528034) (lf 10469851164)) (node (lf 1843345) (lf 5973352521) (lf 576522881959002160) (lf 15435874362)) (node (lf 58827831894059) (lf 132505178579089) (lf 4722911483302723125304) (lf 1876074))) (node (node (lf 13355835527) (lf 4353710854812276670486) (lf 14765670554) (lf 3342711)) (node (lf 14429659287) (lf 4362592303) (lf 15638257863) (lf 15435874339)) (node (lf 1368227) (lf 13758980235) (lf 134706483716275) (lf 138551351017536)) (node (lf 8707709976289488486540) (lf 16309215443) (lf 8255266875) (lf 16912449642))) (node (node (lf 11476787339) (lf 66524279136281) (lf 14832803997) (lf 131951059927056)) (node (lf 14563877001) (lf 581699) (lf 136905372803241) (lf 123156980039726)) (node (lf 30239724216359) (lf 423382350740144198) (lf 136905641320629) (lf 16644595832)) (node (lf 35737416622097) (lf 1761367) (lf 1139544861982818492) (lf 35737416622097))) (node (node (lf 113809185431687) (lf 7084382990303170461848) (lf 53332555800657) (lf 10201415704)) (node (lf 12684861595) (lf 1876181) (lf 139104396091597) (lf 12214640694)) (node (lf 8486322021408760414342) (lf 53331750412305) (lf 7986896983) (lf 14362165334)) (node (lf 132504104607889) (lf 1777753) (lf 8658034801) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 12685058227) (lf 123709622395033) (lf 3260743)) (node (lf 7748434236364146507923) (lf 139101174472885) (lf 958565) (lf 138548935098396)) (node (lf 15100780697) (lf 15638012103) (lf 16175177937) (lf 16643981370)) (node (lf 94569476931722) (lf 8855446076609906966728) (lf 136904835801273) (lf 16242221170))) (node (node (lf 7305658333200028598407) (lf 100617327796375) (lf 68725987057749) (lf 10939924496)) (node (lf 14429642899) (lf 1581121) (lf 15504007335) (lf 16107044899)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 134156727894194) (lf 15033172035)) (node (lf 279249568330465294) (lf 8929188018558074372242) (lf 4722929499901061333084) (lf 136355683172466))) (node (node (lf 13624500363) (lf 136901614297269) (lf 139103322218709) (lf 85772107743256)) (node (lf 1269787) (lf 1630403) (lf 8855486620552901755048) (lf 11677810734)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 139104933028021) (lf 123159127523406)) (node (lf 62125695639569) (lf 4353854988144777773078) (lf 1056831) (lf 62125695639569))) (node (node (lf 13892706443) (lf 4501284810151336230954) (lf 576514084926357584) (lf 138548666662936)) (node (lf 1269911) (lf 98531217821732469624815622) (lf 1135039063399366860) (lf 131953610063926)) (node (lf 11879653543) (lf 62127843385361) (lf 7986667575) (lf 138552827412566)) (node (lf 8855301943827497287824) (lf 53332287332377) (lf 8657969217) (lf 8855301943827497287824)))) (node (node (node (lf 873787397950750854) (lf 12416622741) (lf 9150562459341049888920) (lf 3342687)) (node (lf 47832447000599) (lf 139100905971869) (lf 2007269) (lf 1335354)) (node (lf 12953264273) (lf 14027399305) (lf 132507057856721) (lf 117660629778496)) (node (lf 12684992683) (lf 8855446076609906933904) (lf 1121530463204868280) (lf 15435907174))) (node (node (lf 900812294115631238) (lf 828762948696850582) (lf 68725987057693) (lf 105562780467216)) (node (lf 14429905047) (lf 576496490592567344) (lf 1908841) (lf 16912769148)) (node (lf 1417385) (lf 15906480331) (lf 2007157) (lf 15436636262)) (node (lf 11879702671) (lf 14564368595) (lf 139104664527069) (lf 11879702671))) (node (node (lf 112711552966797) (lf 101717107875993) (lf 139103053717661) (lf 10201022488)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 549498535348551754) (lf 138550143057966)) (node (lf 127005875314855) (lf 13893198023) (lf 9150688575524852891828) (lf 131955220676686)) (node (lf 106114751783081) (lf 119311441748167) (lf 974943) (lf 106114751783081))) (node (node (lf 7600842263877932630150) (lf 4501284809600976371738) (lf 15101305049) (lf 10469457948)) (node (lf 1286297) (lf 118210990497927) (lf 1974479) (lf 12885426234)) (node (lf 12416589993) (lf 114912858316945) (lf 66528440393785) (lf 15033253984)) (node (lf 63225878470707) (lf 136903762043093) (lf 3326211) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 65424633258023) (lf 14832722075) (lf 3178869)) (node (lf 100615582834835) (lf 1135012671898615964) (lf 531481937547149350) (lf 14362632278)) (node (lf 1008911880117485712) (lf 8560262142083443769480) (lf 4501537042520553046098) (lf 12885770304)) (node (lf 15906250925) (lf 14430150867) (lf 8389615723) (lf 138553901154406))) (node (node (lf 5033385995) (lf 31339772813337) (lf 15101305037) (lf 123154966773776)) (node (lf 12416393367) (lf 12953559225) (lf 136905372803303) (lf 11677491246)) (node (lf 1876141) (lf 14832738445) (lf 112434528969722038816768052) (lf 16107724912)) (node (lf 1450033) (lf 14832836821) (lf 139104597410012) (lf 1450033))) (node (node (lf 43433863553039) (lf 136901614280857) (lf 6510338127) (lf 117657945423896)) (node (lf 1269907) (lf 1745097) (lf 1941613) (lf 13087719478)) (node (lf 127005875298439) (lf 936862535504150670) (lf 8121147495) (lf 123159664394326)) (node (lf 132504104607917) (lf 118761685926086) (lf 8658067577) (lf 132504104607917))) (node (node (lf 5570453523) (lf 33539064504349) (lf 1859683) (lf 117658213859356)) (node (lf 1253521) (lf 127008023044231) (lf 1695919) (lf 14362001466)) (node (lf 15637881001) (lf 132506252353743) (lf 66527500640313) (lf 138553498501216)) (node (lf 133602945163411) (lf 123709622509721) (lf 3326245) (lf 133602945163411))))) (node (node (node (node (lf 1335431) (lf 7852204085) (lf 123709622493337) (lf 3260741)) (node (lf 12013756563) (lf 35738221912093) (lf 827491) (lf 131951865233436)) (node (lf 1843393) (lf 7047159881) (lf 576522881958805552) (lf 868410)) (node (lf 96218878664843) (lf 132506252353737) (lf 136905641238745) (lf 16107044965))) (node (node (lf 11208417415) (lf 101717107957927) (lf 14765605018) (lf 3187075)) (node (lf 100615582834823) (lf 4228341815) (lf 15638257831) (lf 15436374118)) (node (lf 1400995) (lf 13893197963) (lf 134706483585203) (lf 13825065027)) (node (lf 1433647) (lf 14430134419) (lf 2072701) (lf 133057014022256))) (node (node (lf 13624270987) (lf 66524816023577) (lf 16980353229) (lf 133050571571216)) (node (lf 14564139161) (lf 614467) (lf 132506789159081) (lf 11677769774)) (node (lf 30239724199943) (lf 423382350740144142) (lf 139104664576213) (lf 16912449603)) (node (lf 62126769446959) (lf 65426915254343) (lf 1056891) (lf 62126769446959))) (node (node (lf 11745239183) (lf 9150449853405433594024) (lf 4722803383716721393744) (lf 131951596797976)) (node (lf 14832345237) (lf 1026937276964864194) (lf 139104396091565) (lf 15369420854)) (node (lf 8486322024707295297670) (lf 62127843434513) (lf 7986896951) (lf 131955757547606)) (node (lf 7084346957107568115856) (lf 66526963769431) (lf 8658034785) (lf 7084346957107568115856)))) (node (node (node (lf 1597579) (lf 12148170901) (lf 136903761928345) (lf 3277139)) (node (lf 954862087519248530) (lf 106115557073053) (lf 1876195) (lf 11678277678)) (node (lf 12953297041) (lf 13490512009) (lf 16175177905) (lf 16912449594)) (node (lf 95668988559498) (lf 8265082710607389065360) (lf 136905574121688) (lf 16644874360))) (node (node (lf 84122371432583) (lf 828762948696850582) (lf 53332555767837) (lf 95667175669776)) (node (lf 118209782145171) (lf 292768064666533936) (lf 127008828350631) (lf 16107462768)) (node (lf 1384611) (lf 7315628109) (lf 134156727763122) (lf 15033983072)) (node (lf 279249018239107086) (lf 7852433491) (lf 4722929499901061333052) (lf 138554706460786))) (node (node (lf 7453250302387237781643) (lf 106115288719529) (lf 123709890928797) (lf 10939990040)) (node (lf 32437539397651) (lf 1663171) (lf 9150634525732254580904) (lf 131953073193006)) (node (lf 100617059377319) (lf 14027448523) (lf 136905641074869) (lf 15369617486)) (node (lf 62126769446929) (lf 4353827965996922093590) (lf 1007735) (lf 62126769446929))) (node (node (lf 11745222791) (lf 4501284810151336230938) (lf 576514084926324816) (lf 10940022812)) (node (lf 1269903) (lf 118211393167559) (lf 1080994217999302828) (lf 133053121708086)) (node (lf 12416524455) (lf 62128917192721) (lf 113038991888536552793096246) (lf 15033213024)) (node (lf 1466419) (lf 53332287234073) (lf 8657838145) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 16443187381) (lf 9150593986187708924056) (lf 3162467)) (node (lf 47832446984211) (lf 139100905906333) (lf 1892455) (lf 12886237248)) (node (lf 15100747921) (lf 15638143177) (lf 1085497268139327664) (lf 123158187999296)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 136904768684216) (lf 131956831289446))) (node (node (lf 900812294652502150) (lf 101167352037526) (lf 68725718556701) (lf 13087408144)) (node (lf 118209782145159) (lf 576496490592534576) (lf 66528037642343) (lf 100067235512366)) (node (lf 1482921) (lf 14832771277) (lf 68727597867123) (lf 868419)) (node (lf 11745452199) (lf 14832804051) (lf 139104664527037) (lf 11745452199))) (node (node (lf 918820095555379338) (lf 136901614297257) (lf 139103053652125) (lf 105563317338136)) (node (lf 1286299) (lf 1646787) (lf 549498535348551722) (lf 12214288438)) (node (lf 100617059360903) (lf 113813078204559) (lf 9298262528114529304756) (lf 133054732320846)) (node (lf 106114751783057) (lf 119311441748119) (lf 974911) (lf 106114751783057))) (node (node (lf 14026940553) (lf 1548349) (lf 15101305041) (lf 105563585773596)) (node (lf 1286289) (lf 127008023109831) (lf 1974447) (lf 548922)) (node (lf 11879653513) (lf 123709085573321) (lf 66528440295513) (lf 131956428636256)) (node (lf 92487031301390908245950482) (lf 119311441764505) (lf 3350935) (lf 92487031301390908245950482)))) (node (node (node (lf 13355786375) (lf 4353710855362368127014) (lf 14161633435) (lf 3309941)) (node (lf 118207768879251) (lf 1135011022027194524) (lf 531481387455791142) (lf 15033172003)) (node (lf 319523) (lf 1663051) (lf 4501537042520553046066) (lf 131954281152576)) (node (lf 12684992653) (lf 133605092925651) (lf 8389615675) (lf 16107044970))) (node (node (lf 9597722763) (lf 35737953558553) (lf 16980386013) (lf 15369109520)) (node (lf 14563877015) (lf 12953559217) (lf 136904835915977) (lf 13087653934)) (node (lf 1876149) (lf 8707854109071898132620) (lf 112434676557187076642734132) (lf 16241279043)) (node (lf 35737416622125) (lf 16443449557) (lf 139104597409980) (lf 35737416622125))) (node (node (lf 9731956875) (lf 136902151184553) (lf 6376054863) (lf 123155503644696)) (node (lf 1269899) (lf 1876169) (lf 68727060930667) (lf 113261912113206)) (node (lf 6715398561535624495238) (lf 1712209) (lf 8121147479) (lf 14362124374)) (node (lf 132503030833297) (lf 118761685926038) (lf 8658067569) (lf 132503030833297))) (node (node (lf 12013707411) (lf 68723570860085) (lf 63229100089443) (lf 123155772080156)) (node (lf 1581209) (lf 8486430125394151096454) (lf 131956832059566) (lf 15033172026)) (node (lf 15637749897) (lf 123709085573265) (lf 4722911483303528562776) (lf 15435874405)) (node (lf 819754100241744018) (lf 136903762043081) (lf 3326247) (lf 819754100241744018))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b123d9c3a507b9 0x1aea3dac63d0392 0x18d23dbc1c9039e 0x1ee63db862f038e) (w 0x1eee1b1845d0689 0x12623dec31105cd 0x1ee428447bf8aba 0x1f0e0e282b68f83)) (q (w 0x1f163b984b70ef5 0x199a3e3c3f10cc5 0x1f263d4877707e2 0x1f1e3cd87c70ee5) (w 0xb9a3e5c1cf056d 0x15742bf44018802 0x91c15b47cd896e 0x1f460e785088f9f))) (q (q (w 0xdbc32047d3896e 0x15742ed47d58f2e 0xa8c120821e8faf 0x1f6e0a1849a8fb3) (w 0xb9a3eec23b0465 0x8ca3efc37506f6 0x5240d447e183fa 0x1f960e382b68fc7)) (q (w 0x11ba3f3c2790d0d 0xa8c36b47e986de 0x157c3b147eb8542 0x15a43b547ed8aba) (w 0x1ae23f7c7ed0f36 0x1fc615282a100e6 0x1fce369855f0d85 0x1fd62af856d0de1)))) (q (q (q (w 0x1fd43b585610dc1 0x15742b086e88feb 0x1bc42b5879a8fef 0x6140d547f78fee) (w 0xa9415086b88ff3 0x1ff61f3846e8ff7 0x7dc2fc86270c01 0x2d407941f7825a)) (q (w 0xac613d82b08c03 0x6a23ffc2170ab1 0x9fc2d74801838e 0xf8229dc5dd0a76) (w 0x1272401c3090622 0x1612402c55d096e 0x15742ee8807896e 0x202e25883e09013))) (q (q (w 0x16fa406c20b03fd 0xaca407c195032e 0x10fc392481184f6 0x100c2cb48138e2e) (w 0x205e2a0852e902b 0x2066395869d0029 0x206e35b80730dbd 0x1bfa40ec2a10569)) (q (w 0x1df240fc6f50bde 0x1d2400a48218bc6 0x1a5c00a48238d6a 0x1cbc00a48258e22) (w 0x1a5400a46a18d42 0x113417346958df2 0xc9c389482788a2 0x111c19184269053))))) (q (q (q (q (w 0xfde1fb84009057 0x124c24a82990b7d 0x1d32200c13d027e 0x1d72416c6a100da) (w 0x1b12417c45d08be 0x88a418c74d00e6 0x116c38a48338476 0x116c36248358e2e)) (q (w 0x13f435d48378d86 0xdc417348398e26 0x20f638c87131077 0x52351c6a30029) (w 0x108241fc0dd01be 0x16f2420c2cf05a2 0x52421c493092a 0xb9a348c6dd0d22))) (q (q (w 0xf9c3784845888e 0x502423c6e30dc2 0x9043bd484982e6 0x3ca425c6e30e2e) (w 0x157c3bd484d80e6 0x10ec173484f8eba 0x214e2cd85b090a3 0x1a763b0869d0281)) (q (w 0x215624984950b7d 0x1ad63c986b50281 0x215e37e855f0e19 0x17de09685f70bf9) (w 0x10922fec327084d 0x15042c94859810a 0x12542a2884890b7 0x212609285930b2e)))) (q (q (q (w 0x217624784950a59 0x217e37f845b0df9 0x2092430c3a707bd 0x1c4c1d3886380da) (w 0x1b403586c090cb 0x494094823890cf 0x21ae03580f290d3 0xf8a431c8630e25)) (q (w 0x1c82436c2cd05a2 0x1dea437c7230ab6 0xb0a438c6e30ac2 0x1504296487383b2) (w 0x178c2ee872290eb 0xb9c1c0847a90ef 0x165c2a584c3104e 0x17a43b548798b26))) (q (q (w 0x1d6c1be87aa90f7 0x1b540ec87aa90fb 0x22062a0858e90ff 0x220e2f285ed0e45) (w 0x22162f085dd0ef5 0x221e2f285eb0ef5 0x222638b85e70e45 0x22242f785e90ef5)) (q (w 0x1b8c2f386f09113 0xc0616683009117 0x1a32446c3270841 0x1a0a447c27b04f2) (w 0x1c2a448c70504f2 0x1b52449c68904f2 0x5244ac6710512 0x52347c68f0d7e)))))) (q (q (q (q (q (w 0x52434c86d10d2 0x23a34dc7290d36 0x179c3cd420f841e 0x125429548978ee6) (w 0xa5c0754899891e 0x4940b140eb88ae 0x15a42b187689137 0x1ddc2f387a8913b)) (q (w 0x12542c84887910e 0xf9c369489f8922 0x14dc2c148a18d86 0x229606b80f29147) (w 0x9c2453c2890565 0x22ae14188a9830a 0x22b62ec85cb0f85 0x9ba457c3eb0b05))) (q (q (w 0x12dc28148b183ea 0x223c15948b389be 0x22de17c802c916b 0x160a45cc3990a39) (w 0x137c2d648bb87e2 0x22fe1ce82e6917b 0x1162460c1f50a3d 0x174446048c3866e)) (q (w 0x231e0de81aa918b 0x232605980ad0029 0x9c2459c5cb1165 0x7d411248cb8506) (w 0x17642e582b6919b 0x23460c281ae919f 0x189c2f848d38bb2 0x235609680010bf2)))) (q (q (q (w 0x88246bc5d10a3d 0x17642e885210792 0x23660a1849e8793 0x212c07f82450cbd) (w 0x196a425c21b0ef6 0x6aa46dc71301fe 0x246ec5d9038a 0x522f8c5f30be2)) (q (w 0x22ea2f9c0b10156 0x137c2d948bb848a 0x238629a85ae91bf 0x216606e885901e5) (w 0x238e2ec85d104e1 0x1a82472c7e30ee5 0x91411148e781ba 0x23ae2e5881c91d3))) (q (q (w 0xaca476c23f119d 0x172c40848ef84ee 0xada478c23f0bb2 0x90433548f3837a) (w 0x4940b048f5847e 0x22dc18a803882c3 0xa7c16148f782c2 0x4dc47dc1e111f3)) (q (w 0x61436948fd826a 0x90435d48ff8e1a 0x11743ab49018d6e 0x117436f49038ef2) (w 0x11743ac49058dc6 0x11743be49078ef6 0x52411149098eb6 0x17440fa82749217))))) (q (q (q (q (w 0xa0c2d8490d8bb2 0x1d3422d874a921f 0x244e12082b69223 0xaca48ac149043d) (w 0x17642e5891784f2 0x5b40bb88b69233 0x87e0fa821e82ef 0x12dc48dc36f0a11)) (q (w 0x247e0fa8522923b 0x6aa490c4dd0a0d 0x7240d549238f6a 0x249e2218844924b) (w 0x20fc21449298842 0x1cbc22e87289257 0x20be4178910925b 0x6b2488c3bf0aa9))) (q (q (w 0x7d4110492f8292 0x24ce0a488d29263 0x249a48fc91f0dfd 0x614486493585de) (w 0x170c10c85bc921b 0x16f410c8554926f 0x117434d49398b86 0xe64291493b8d42)) (q (w 0x24fe1dc83ac927b 0x14724a0c24f0585 0xdbc23849438ba2 0x251e2ec81aa928b) (w 0x1bfa4a4c2770569 0x170a4a5c6fb08ba 0xb44214494d8782 0x11743a8494f859e)))) (q (q (q (w 0x117446d49518ee6 0x241c4258241048a 0x254e499895091b7 0x1a3a4aac37d08f5) (w 0x1a524abc07100e6 0x11dc213495981ba 0x17642e587ca92b7 0x257e0de850692bb)) (q (w 0x19124b0c0730d75 0x71c4b1c6cf038a 0x1ee44b14965834e 0x17542e5880692c7) (w 0x204c14188de92cf 0x25a62e885cb0856 0x20924b5c5350b01 0x109c044896d81be))) (q (q (w 0x6140d4496f8842 0x25ce3dc86f512e3 0x1c8a4bac7b912e1 0x170c3924977848a) (w 0x136413b828309ba 0x25d438f497984e2 0x1bd427a84fd1072 0x20d40a185d9020a)) (q (w 0x1c7438a845f0e26 0x13f427c816692f7 0xfe419182e692fb 0xfcc173497f87e6) (w 0x26061f183df05de 0xc9c1918015074e 0x260e34b87190e22 0x261605783271049))))))) (q (q (q (q (q (q (w 0xbfa4c1c97b1306 0x5641f183df0616 0x41400a8075074e 0x2d441f80f3008e) (w 0x261e4bd86970e22 0x261a4c4c35707c5 0xe9c4c449839306 0x261441f801501e6)) (q (w 0x1c4422e8713064e 0xbbc1f049858d2e 0x260c38b498787f2 0x3ca4c1c97b130a) (w 0xac1f18985883e 0x25ec4c18023004e 0xb9c1ba89729307 0x13d4401871f0e3a))) (q (q (w 0x1c6438885d906ba 0x1aec01189830286 0xf841f183b502ae 0x2626013897b0056) (w 0x1bd402e88d30e39 0x117438b81050c6a 0x55c35d89890e26 0xe9421449898286)) (q (w 0x263626f85069317 0x50c2ec88d10d75 0x2d438e80f300b6 0x1c4434b8989107e) (w 0x11d41ef498f92f6 0x263c37a49918846 0x26441d3882500d6 0x1c5c05a883f01e6)))) (q (q (q (w 0x25ec34b871108ba 0x10a24c7c9891306 0x219641f80f310ca 0x26244c186970e22) (w 0x260e4bd80b5131e 0x1c4c38883771079 0x262621e82e6907b 0x16024c7c2830ced)) (q (w 0xac1f14581896e 0xef41734991804e 0x1c444c8892a9327 0xd72495c97b0d2e) (w 0x218a4cac0230056 0x25ea431c71300e2 0x1624cbc92b073a 0x13ec0278165026a))) (q (q (w 0x20fc0358105036e 0x1c8a4ccc441087a 0x2442ca865711d2 0x5cc1f085570202) (w 0x57c179813702de 0xb9c1fc899902ce 0x25bc412843d087e 0x1c6438885d90baa)) (q (w 0x260c36c81430d2e 0x24ac1d283a7132e 0x87c37a499792f6 0xfec32b8723048a) (w 0x50c2ec85d507fa 0xe9439089830db2 0xac1f0897b1256 0x265e4bd8997004e))))) (q (q (q (q (w 0x1c7c38e837512e9 0x13d427e883905ce 0x176401389951006 0x1c4c0a187190e22) (w 0x265c38b845d073a 0x25f437a897b1256 0x265c38b845d0e26 0x3ca495c9830d2e)) (q (w 0x163c391497581ba 0x1c8a4bec5350a6e 0x5bc38f8597100a 0x594185830d09ee) (w 0xd5438d82ff02ce 0x50c34b87110962 0xac174892b1306 0xe9c05683e282cf))) (q (q (w 0x1a5c00a816712f6 0x234c37a44b18e22 0x1c740a186bb00ba 0x1c9429b88d6900b) (w 0x1bd414c85c503ea 0x13bc2cb87230aaa 0x11fc09a813702de 0x201427d871b02ca)) (q (w 0xe1c1c480fb0c6a 0xe94390847b0626 0xfe438e83dd0832 0x1c642ea845d0e2e) (w 0xb7416d81670db2 0x1a5c4bd89831256 0x2016258892b1052 0xf72414c45d1051)))) (q (q (q (w 0xc94173839d07e6 0x59c4bd87190e22 0x12c44148717100a 0x261449541679256) (w 0x59c4c880270046 0x174469416792f6 0x17642e889788963 0x17642e888ca900b)) (q (w 0x24ae26e84d89197 0x25e61df831905cd 0x1c7418f85d11255 0xcc41a783289257) (w 0x20fa4bdc04b0e22 0x1c643888979005a 0x11ec2de81670d2e 0xc8c20e883512f6))) (q (q (w 0xf8c38a845f0e26 0xd54194441d883e 0x20121aac04b0e22 0x24ac20e83550666) (w 0x1bd4066831f0e3a 0xfe417343558cee 0x13f4194441d87e6 0xa62402c04b0e22)) (q (w 0x170c10c81bb0332 0x201419983350b7a 0xd540c181850d76 0xd5637a871d02ce) (w 0x8ec12282370db1 0x25e61b388b29257 0x13dc454c8a90d75 0x1c6c31a89790e3e)))))) (q (q (q (q (q (w 0xfec17e81050e46 0x1c5441f847b07c6 0x117422f841f0e2e 0x1c442ec85d10e26) (w 0xa0c38e80cd0d2e 0x1bd419183310666 0x25e61aa87250cee 0xa0c4bc88051151)) (q (w 0x174433b83550e4a 0x1bd438e80cd0bb2 0x201617c83e286ab 0xb9a1aac0d706a9) (w 0x11ec1f083310612 0xd561aa80f29153 0x23a62ec85d511d1 0x102c1734979812a))) (q (q (w 0x260e1ac835492f7 0x10924bcc14912f1 0xe9c43149858116 0xd9c3e0499787c6) (w 0x13cc259871f096a 0x1f0631a81670b96 0x1c924ccc13504d1 0x250c29a85370b7a)) (q (w 0x12143e0871b08fe 0x1c8c031806f0e3a 0xfec3908825066a 0xe941d38419083a) (w 0x17541f183e10732 0x11c34b87190e22 0x1c5422e871706aa 0x1f064c1871308be)))) (q (q (q (w 0x10924a1c8a30e49 0xf7c20e899b8666 0x9441f8015074e 0x1a5c38c87110f82) (w 0x117438b8355008e 0x260c389845f0e2a 0x25bc077802c86ab 0xb9c23d8427062a)) (q (w 0x59c38c8711083a 0x17044a147c186aa 0x4d409b82991222 0x25bc016892b0072) (w 0x59c38c85d50b96 0x195c1f2872106aa 0xb6c07d81050e46 0xd5407784269257))) (q (q (w 0xf841fe83fb1256 0x10841d2839d0f82 0x25e436c47c186aa 0x5fc2ca82370e46) (w 0x195c01c83b902f6 0x11e40808377107a 0x1c4016835d00ee 0x13e441c896f0e36)) (q (w 0x1c5422f87130842 0x1de1aa81670f82 0x22dc1ba80c50239 0x109c4b782e701ae) (w 0x1c4c431835d1006 0xf8422e839d074e 0x1dc41a871707c6 0xd540b387190e22))))) (q (q (q (q (w 0x200c1db82e680ef 0x1c64388833707c6 0x265c1ae40c580ee 0x3161aa8713018a) (w 0xf820bfc47f0e39 0x117438b843d083a 0x1dc38c8711018a 0x8e449786d8818b)) (q (w 0x1c7c21487b90116 0x13e427a80dd0e36 0x16c4b0886300d2 0x10ec41e835d09fa) (w 0x1c5441a845f0e26 0x59c2ec8077018a 0x85c2ab407786aa 0x1bd2062c58f0b2e))) (q (q (w 0x117c43145958506 0xe941d580f30e2a 0x117c38947c18836 0xf7c41f871505e2) (w 0xd5434b87110852 0x16c241ec0770616 0x20f43e0872112fa 0xb9c185830d0b2a)) (q (w 0x110421d843d0cee 0x17442e5842b1026 0x118c03b87190e22 0x1f060c288ca8b2b) (w 0x13ac41ec20d0531 0x15042de85c10a5a 0x1c7424187c10e4a 0x105417d86f50cee)))) (q (q (q (w 0x25bc06b87131072 0x1c541d6845f0202 0xc2c1da83d505ce 0x11ec21080cd0112) (w 0x1c643888595084e 0xbee03b83550d2e 0x26222cac3550841 0x1f0435d48638876)) (q (w 0x7b409a81ea9197 0xbec1a9871283d7 0x257c0dd41ed80ee 0xa0c26f88e30306) (w 0x6ea1a9c1670b96 0xa640cc88e3832a 0x1c942de85c30432 0x59c38e84ff06a6))) (q (q (w 0xe0438f86770dea 0x16541ce82e70672 0x20fc06b802505fa 0x1a5c38c8711019a) (w 0x1dc17d830906be 0x7b422f87150682 0x21420f6c355084e 0xbec18481ed066e)) (q (w 0x7b603b87190e22 0x1c4434b82f910c9 0x1c5c22e871306aa 0x1de0f6883500ee) (w 0x1c8a0f6c0b312dd 0x1c94062897d1176 0xc4c1bd811d0896 0xedc1ae833705ce)))))))) (q (q (q (q (q (q (q (w 0x17542e583db07ae 0x1b405a86d90e32 0x262c39080a50cae 0x232441481ed01be) (w 0x117438986970e22 0x37c21480770e2e 0x1c4438b88c91052 0x126a0f6c0770d2e)) (q (w 0x231437a42fb8292 0x3c403b43538baa 0x1c6c279871e86ab 0x16b438e847f09be) (w 0x88224dc5d10b96 0x1c8c2cac5930476 0x126c29a85370a36 0x1dc04885d90baa))) (q (q (w 0x7d4141826c8937 0x16402786f50306 0x164c26482650276 0x14d429b897d0e46) (w 0x1b6433b85d90ba2 0x1744082849b0a3a 0xd5439086d90baa 0x10ac1cc8419074a)) (q (w 0xb9c22084631026 0x7b421e841d0876 0x232406f80b50e32 0x1dc05286970e22) (w 0x25f40bf835286ab 0x5fe23188130e42 0x14cc295821103fd 0xbcc38d817f0906)))) (q (q (q (w 0x1b641aa83dd061a 0xb9c20e80b5015a 0x1c64388843b087a 0x5fe0f680770d2e) (w 0x1084212804b1191 0x1dc34b8711074a 0xd341ee435382fe 0x1a5c38888c8869b)) (q (w 0x5fc212435580ee 0x146e465871c8937 0xd5424d804b0841 0x25f428e435582fe) (w 0x99224dc5d50ba2 0x16f42cb854d02ea 0x141c25b84dd0e46 0x1c940de85cb0a12))) (q (q (w 0x59c27f81bb0936 0x1c6c23f871f06be 0xc4c1c384b30e3a 0x2d4052847b02ce) (w 0x13402382e7090a 0x37c2138327064a 0x7b434b87190e22 0xe641a9872102fe)) (q (w 0xe7403b83d707b6 0x1a5c38888c906aa 0x12dc282416780ee 0x7b60a488e882ff) (w 0x13321a9c20b04c9 0xd562c7859302fa 0x25ca24dc5cb0a11 0x1c6c38f81050292))))) (q (q (q (q (w 0x20e427c84fd09ea 0x1b6438e88350bb2 0x117c38983270be6 0x1c54388869700ee) (w 0x172c2d945f382ce 0x3b421346978ba2 0x19da41fc8131053 0x35c27e86f50a36)) (q (w 0x20fc3898427019a 0x1c5422f845b0be6 0x25a203bc07702ce 0x20d4220867708b6) (w 0x1c7437a81670e2a 0x1c4c03b84f50e3e 0x1de0b3871508be 0x20ea0b3c4df0a05))) (q (q (w 0x1f0439c451b86ee 0x19e43a484fd0d7e 0x33406b843f0df2 0x1fe22f9c4290842) (w 0x5bc44d48358bb2 0x5241dc2390466 0x160a327c6590c9e 0x2196297883f8a6a)) (q (w 0x235245dc4fb0905 0xbea462c1f103e6 0x9c217dc5d5096e 0x4bc00a48c9819a) (w 0x232e1c382e6825f 0x23a63b0845f0e9d 0x24ae34d845f1031 0x4dc12481630461)))) (q (q (q (w 0x24be1f5896682c7 0x1b824a1c8350ec9 0xefc2de495f8472 0x1cac22f872892c3) (w 0x1d4c22f876492d3 0x18ec22f863892df 0x1b0422f86c292e7 0x1d9c22f875492f3)) (q (w 0x260e2a085bc92fb 0x25e24cbc1490449 0x258c27a8973038a 0x714360499d80ee) (w 0x267e4b184f50c72 0x17ce16782d10be5 0x5242ea85d90449 0x120e24784829343))) (q (q (w 0x268e3a9845d0ee9 0x2696360845d0d89 0x269e2f085ef0e49 0x14aa4d4c3a507bd) (w 0xe8421289ab8782 0x26be13c881c935b 0x1b324d8c6b90ce2 0xfa423549b38b42)) (q (w 0x17024dac5d10b8e 0x5f42c949b7887e 0xc2c1ef49b98b1e 0x266c21449bb87c6) (w 0x26f60fc82329337 0x176a4dfc55b0bb5 0x12c19449c18bc2 0x229a4e1c4250842)))))) (q (q (q (q (q (w 0x149c2aa48a78bc6 0x17a415949c58422 0x11ec0888390938f 0x13c24e4c2e105ba) (w 0x17b42ed44f18676 0x273629a857e9397 0x273e2ce84df09a9 0x5ec00f830f006d)) (q (w 0x103420382e6803f 0x1036202897a880f 0x1612465c3811195 0xf8a4bdc4b707e2) (w 0x1ee415b49d185ee 0x27563eb86ca93a7 0xf424ebc3630a05 0xfc423549d98122))) (q (q (w 0x27761b2846e93b7 0xf424efc42b08d5 0x10d423549e185d6 0x54c12a823693c7) (w 0x182e30582d493cb 0x1b3a4f3c59f0bb5 0x12dc3df47cd8f9a 0x27a605486508f7f)) (q (w 0x163a4f5c06d01e5 0x40405c49ed8a2a 0x27be141826e8173 0xf7a3e6c7cd0d95) (w 0x271a4f8c3dd0052 0x78416149f3912a 0x27c417f83dc93eb 0x27e629a85ac93ef)))) (q (q (q (w 0x119a4fdc3630a0d 0x15a42ed49fd87ca 0x280625a850293ff 0x11ea501c3fb06a9) (w 0x41c35d4a0587f6 0x226a504c7fb140f 0x282e1188233004e 0x283619d83350841)) (q (w 0xd52507c2590ca1 0x17ac4eb4a118772 0x284e17583ca93af 0xce423d4a158d82) (w 0x10345084a178676 0x45c3284a1185ce 0x28661b18466822f 0x14b250dc0850465))) (q (q (w 0x1ada50ec54503f6 0x283e2b683e9141e 0x163a302c60505a9 0xee42c74a1f897a) (w 0x27f61b189fc9443 0x1b5436288271305 0x1afc36485df0bd6 0x289649389829447)) (q (w 0x165c513c1730999 0x182630482d49453 0x14ac29982110ab1 0x28b612382b29457) (w 0x12dc2ae85e50afd 0x28be4ff86c28aff 0x176a518c3fb13ed 0xbac3dd4a338bc6))))) (q (q (q (q (w 0x28de1758498946b 0x27a251cc2a70d71 0x240635d8901048e 0x11b24f4c44d0b79) (w 0x209c2de4a3b8856 0x28fe19b8420947b 0x271a520c2f707b9 0x1f343694a43848e)) (q (w 0x291601582388f9b 0xada523c2e90691 0x17943694a49847e 0x94c2c94a239446) (w 0x83e03f820e9497 0x80a241c12b0905 0x4940af42038252 0x155624a855482bf))) (q (q (w 0x12122abc4950aad 0xb3418144858256 0x62609381888607 0x62a0c6c1270319) (w 0xb441d6418b824e 0x5960928164875b 0x154a17fc2cd05fd 0x4a41004553892a)) (q (w 0x7fe09481fe8403 0x15623ffc4950ffd 0x49c0c74559892a 0x13be24984ee831f) (w 0x132a194c2cf0651 0x124426644cb8922 0x134624884d0899b 0x133a276c49309d9)))) (q (q (q (w 0x4a440644cf8922 0x258e1568962901b 0x24fa4abc06d12ad 0x1254488493f85a2) (w 0x22ee09588ba9223 0x14ea4e2c4951389 0xb14176453b8b3e 0x14fe246853e85db)) (q (w 0xe6a246c48d0a79 0x47c0a642c98592 0x48e0918480829b 0x267a02ac05501d5) (w 0x29c4f240eb855a 0x12062f587e88737 0x7da158c2a10561 0x159c1e441f78242))) (q (q (w 0x14f62b388d68793 0x58a455c59f1155 0x113c4e441638266 0x235e4368980889f) (w 0x11aa4c0c45b07a1 0x1174237499f8bde 0x27962f585029393 0x25ea43cc89f10f1)) (q (w 0x15b42ed497b8bce 0x25162f58944949b 0x4b2000c5f50001 0x17ec09645f58bf2) (w 0xb5630382d4825b 0x15ba230c61508c1 0x18942b745f98c46 0x17ee31386168adf))))))) (q (q (q (q (q (q (w 0x1832302c6210c09 0x186c16a46078c36 0x1826309860885ab 0x22ffc6030bfd) (w 0x49400a40018c06 0x4ce0998014824b 0x52095c12b0029 0x4a400a4127824e)) (q (w 0x4c609880148253 0x52301c6a70029 0x1abc00a460d8d62 0x185633780148c27) (w 0x5230bc6b30029 0x18b400a461b8d56 0x1e0038140802b 0x502006c00d0281))) (q (q (w 0x1a640a040118022 0x121c16581228283 0x121e39886a28247 0x1212310c2d30905) (w 0x123c45d4485891e 0x18961dc89c48c47 0x502095c2d30255 0x1cd430141418e62)) (q (w 0x18363a0860c8c07 0x1852309c73d0c25 0x1d1430b46158cf2 0x186e39c861a8c2f) (w 0xac200ac6370029 0x15843ec42b18bc6 0x18b615488aa8c4f 0x1ada31bc55d12f5)))) (q (q (q (w 0x19be15386bb04a6 0x11ea33cc2291019 0x10844e183bf069e 0xb9c1d0843b0a56) (w 0x1a6635f84830d92 0x4a2351c0230471 0x2462353c00d000e 0xdc427f46ab848e)) (q (w 0x162416146af8702 0x14042883a8d63 0x1cc613d881c8d67 0x1942357c6af08f5) (w 0x41c08086bb1486 0x1b4c51585c304ee 0x16744ff47d98d92 0x281436a86c312f2))) (q (q (w 0xcd419887d90a82 0x14ac2108a090646 0x1b3436586bf0906 0x109a455c43d05c2) (w 0x40420a48bb864a 0x1aba4e2c47b12f7 0xdc450a46af887a 0x2541e649ff8ad2)) (q (w 0xc8c4ab835c942b 0xf2c17482eb0d82 0x27fe4ff8a4f8ad2 0x41435d899d1361) (w 0xf944ff810701f6 0xe941d586c30d5e 0x1a6436588ab0732 0x10541d287d88d5f))))) (q (q (q (q (w 0xe04272847b0232 0x179436a86bb0d9e 0x120c36985dd0bd2 0x1a6421e82e10d7e) (w 0x1b3a3ecc6af0b9a 0x22ae19c83811446 0x145c0ee81e1000d 0x288c2f186cf0d76)) (q (w 0xc9419a86d50252 0x21c2a285410b0e 0x266c29585330842 0x293a4d8c6c90d7e) (w 0x1b0c4d883990756 0x22ac23d8a0507ca 0x1b2c35785cb0fb2 0x1a6421e86bf0906))) (q (q (w 0x1abe1db89aa8d33 0x1f6629683b90a65 0x270a455c7f30bb5 0x1b24173843b0682) (w 0x273c36749ab8d7e 0x13e436049b18d9a 0x26ae34c89ab13ff 0x288e2e081a109dd)) (q (w 0xe844d549e993d2 0x26ae35f86c905ce 0x293e3dc88950569 0x1f3a528c4f30d9d) (w 0x1862529c6510f72 0xad2000c1230002 0x29563dc86198512 0x295e08381050d76)))) (q (q (q (w 0x1a3a52cc5610bb5 0x296e0068011000e 0x7f452ec0ab0465 0x29860f787dc94bf) (w 0x176a531c31f068d 0x299e35c8a658b4a 0x1fcc5048a698d9a 0x10f41988421074a)) (q (w 0x16742ed47f39356 0x11ec170897a94d7 0x25ee4d587f3087a 0x28ac23e84f31361) (w 0x271a4d8c6c90daa 0xcd44d885c304ee 0x19442108247063e 0x1aec4bd83fd074a))) (q (q (w 0xb8434c847b020e 0x1b4c4d58a09087a 0x5b411847f38fe6 0x26c652b867092f7) (w 0x13cc36a86cf01f6 0x29b6198842094af 0x29be21e8a05074a 0xa640ae824d046d)) (q (w 0x1adc06f80ed0d1e 0xeac0838a690ada 0x1704210842701ca 0x260c2a0833509d6) (w 0x1fcc53786c314ae 0x26ac34c843d1412 0x295e27c89788fe7 0x2cc534c2fd07c5)))))) (q (q (q (q (q (w 0x108419280dd0d1e 0x10f452b83a51336 0x1fce34c89ab0fe6 0x1fcc4d5c5ed140d) (w 0x147234cc69914a2 0x22f436647f388fe 0x96c12f8a5a94af 0x1fec3374a718d92)) (q (w 0x1b24428466f8d72 0x137428148518d7e 0x29d61dc85c094e7 0x44c0868a530d75) (w 0x294e53985bc821b 0x1b2a53bc5350a39 0xe641e54a7989f2 0x1b342d085da94f7))) (q (q (w 0x29fe368855b14fb 0x8ec15b4a818d32 0x204025868e9507 0xf7c4f88421084a) (w 0x1b4a543c39d150b 0x176a540ca091502 0x23bc4db4a898b46 0x1aec35586b89517)) (q (w 0x40408386710ca2 0x91c4ae46ab81f6 0x2a3e26f85ae951b 0x1aae36986ab1501) (w 0x1a3a540c5370da9 0x229a548c0df01ba 0xa2452149019202 0x2a4e2888a209487)))) (q (q (q (w 0x101423d83911386 0xd3c5088420952b 0x11ec54a895509f2 0x1aac2028851020a) (w 0x1aae35f86c905ce 0x1b2c428c5630bb5 0x2a5651185bc9423 0x152c2de4a978a96)) (q (w 0x274e4e986ba9533 0x1aca54dc2790569 0x8642aa46b38116 0x436088810c953b) (w 0x2a762de8a9d0b85 0x296a54fc5470a55 0xd942344a5b8d92 0x2a8e50c86ce9543))) (q (q (w 0xf7a00cc01905d9 0x115c17342ed814a 0xef44b0445588aa 0xf824b0ca9d08af) (w 0x641a24aa5814a 0xe7c2954019868e 0x2a41f043458a8e 0x2aa62a4852c954f)) (q (w 0x2aae2de83b91539 0x11ba556c0d70849 0x184421c4aaf9142 0x1f416444398c0a) (w 0x29a203ec51f0a3a 0x109454882c9816e 0x1b2c35b86d1074a 0x176c2ae85610ab6))))) (q (q (q (q (w 0x1816455842b0da6 0x1b2a308c3a51509 0x1814551855d09e6 0x17c2302c6d30bb6) (w 0x14dc45e403b8076 0x29a605489a8917b 0x15842ad86b70da2 0x22841f886510bb6)) (q (w 0x1816369860507ca 0x3cc213805b14c5 0x2a161b1846e94c7 0x2a8e36685a50d71) (w 0x167436646058c0a 0x2ace17e83e09563 0x1a3a55ac2f505cd 0x91431b4ab78166))) (q (q (w 0x109c04483ac9573 0x2af604382329577 0x28b2527ca4f0d75 0x1aec5278117112a) (w 0x2ac4455410d821a 0xe0435541178daa 0x26fa527c47b070e 0x1b4c36a86d10b36)) (q (w 0x293c08686ce937f 0x26fc34c83f90da6 0x43630286c5022e 0x11041ef89010ce1) (w 0x1aec36a86d3074a 0x45c4df869907f2 0x41c30286c5021a 0x1b4a086c6050d8a)))) (q (q (q (w 0xca4213411794fe 0x270c1d6800b0112 0x26fe1fc88aa9203 0x26fc08b86111155) (w 0x181436281170d32 0x258c15b41179546 0x43421f81169157 0x11b2086c6050d8a)) (q (w 0x11141734117886a 0x2cc55944458892 0x181618680c48893 0xb0a4dfc36308d9) (w 0x13942de4a7f84a6 0x1b3c2798a109547 0x82c1014abf86c6 0x574560c239046e))) (q (q (w 0x2a4406e8ac38162 0x1b0c35b80b514c6 0x1b442ed85650ace 0x1b143688abf1422) (w 0x28ec1b18a5094c7 0xffc1f04a3b9422 0x28ec5314abf85e6 0x291a51dc6c50da2)) (q (w 0x291e07983e100b6 0x28ee36889b31475 0x298e1ff83f505cd 0xb9a562c0b71565) (w 0x312204c40f0812 0xcdc3de4ac78782 0x130c06247bd877a 0x12fc0624ac985ba))))))))) (q (q (q (q (q (q (q (q (w 0x2aee55d84209597 0x165a566c21314b5 0x3642124acf84c2 0x5bc115815e95a3) (w 0x57e1f084b3004e 0x294e25a858714a5 0x2b4e2a6824d0b21 0x31256ac15f0b2d)) (q (w 0x31256bc2dd0626 0x2b5c35582e11402 0x43423d835f0d92 0x1b3c36a86cd09be) (w 0x1b42500ca3b149e 0x1aac56586cb10a2 0x28ec500843b087a 0x13fa500c6c9021a))) (q (q (w 0x2aec0768a911566 0xd041708331084e 0x280421f8a4f08f6 0x57c5084acb9476) (w 0xc4c18489010b2e 0x121456586ab05ba 0x1afc500843f08f6 0x28ec08686d10682)) (q (w 0x29f20afc6d11366 0x57c1fd86c30aca 0x57e368810d1476 0x155a4d9c24d0b25) (w 0x95c52d4a018432 0x28ee12b85969423 0x1aae16e82e10d55 0x2b2e19883331409)))) (q (q (q (w 0x2b6626681370aad 0x98c32880950d6d 0xd8c0b34adb84ae 0x296a56ec4bd0d9e) (w 0xf7256fc295052e 0x15144d94ae1861a 0x2b8e1d585329367 0x27961b184df13c9)) (q (w 0x13a627481df0a2d 0x16fa572c1a10b81 0x12f42414a7394e6 0x161c4f2852b0d9e) (w 0x279636686bf096a 0x2b9e29584f30905 0x18bc0f184e914b5 0x119c1af83650a2e))) (q (q (w 0x28643678ae70a8a 0x298c50683e513ca 0xe9435f86c9021a 0x111c4c149e582be) (w 0x28344f286d51433 0x1b2435f83a514c6 0x29424f2c15f021a 0x1b0c2b486cb13fa)) (q (w 0x2ab24f2c6c513ca 0xf9423749fd874a 0x1b2c52886c506c6 0x19c44fe86c30ad2) (w 0x1b140af86d5086a 0x298a556c9e50856 0x294a573c3a5141a 0x294e25e86cf06c6))))) (q (q (q (q (w 0x294c5698a110b21 0x15b42b486b70d96 0x17040d08ae70d86 0x10ac55685411306) (w 0x43436486bf13ca 0x27da4f2c15f0d8a 0x1afc25a830d15ba 0xf7436a86cd0682)) (q (w 0x10ac4fc858e9423 0x27e636a84df0c22 0x1ada556c33705cd 0x120c2b585330452) (w 0x1b3c2cb84f30d96 0xe941ef8a1113f2 0x27e636685cf0d7e 0x96432883e908dd))) (q (q (w 0x43425a8adc9423 0x28440864add8d96 0x1adc56e83630b2e 0x27e436185690ada) (w 0x1b3436a810d02be 0x1b0c2b486cb14a2 0x27e6086815f13f2 0x18441d28ae1124d)) (q (w 0x260a508c6c90d7e 0x12fc52d892715ca 0x15a435b86cb1366 0x26e450886c30ada) (w 0x27944fc85410b1e 0x4340af86c90d7e 0x29ac36649e58d8a 0x2794528c6d513f3)))) (q (q (q (w 0x298c5738a1894d7 0x2b7623586c49433 0xacc35d4ae187ca 0x294c2c8823b14e2) (w 0x260c2e082770342 0x15043628ae10856 0x294e086815f14d6 0x120c1758a7b0a55)) (q (w 0x28643618a530d96 0x1afc1f28a6b0a82 0x2794086815f0d92 0x29cc11d88ee93cb) (w 0xfa432882610d76 0xd8c50886c308ce 0x163c25a85930d8a 0x29ac0af89e50a82))) (q (q (w 0x139c2df4467821a 0xb9c272898291df 0x14ac508c3a1124e 0x1b3c25e84c30906) (w 0x163c36486bf08ce 0x57c4f28a6b0a82 0x6845664467821a 0x119c21589830b82)) (q (w 0x29ac2a089b90b26 0x119e086815f13ca 0xc3420587b3145d 0x119c34c84bf0d96) (w 0x1b54558810d02be 0x14d452b86d493cb 0x1a6420589e50b1e 0x2ac4233810d02be)))))) (q (q (q (q (q (w 0x44c4e949e58daa 0x294e2b585da93a7 0xf7c29982290d6e 0x57c34c840b074a) (w 0x120c517810d08ce 0x1b34279859d0d96 0x279436784c30b2e 0x57c34c840b0d7e)) (q (w 0x279636a810d08ce 0x274e23d838913a5 0x293e34c840b149d 0x165c11d89d31361) (w 0x293c367847b0626 0x102c36a89e50856 0x434233815f0d32 0x274e21f847a9363))) (q (q (w 0x102c2a0858f0626 0x119c086815f0d32 0x3e4338410d9362 0x5e60bc84cc82bf) (w 0x1262233c3231575 0x152c1aa449988fe 0x152c17349b185ba 0x1b042b18a7893cb)) (q (w 0xfa450a4a4f821a 0x27fe08689fe942b 0xb9a52bca9705cd 0x11b2535c9271532) (w 0x293c53e4a7386de 0xa3452d4a4f8da2 0x8140fb4a7b8522 0x182430f848c83ef)))) (q (q (q (w 0xcce1998992840b 0xc8c20c8a231305 0xecc102448d8a82 0x2bc1ef42058412) (w 0x150c29542098752 0x16cc10285ac8767 0x137c236830506d2 0x1af436385cf0d9a)) (q (w 0x1b544fc86cf0a32 0x81656e8a4f0d8a 0x14b435b822907c1 0xd54241856b061a) (w 0x283c36189ff0d96 0x164c36286c90d7e 0x293c10285410b1e 0x299c3698add07ca))) (q (q (w 0xbdc55342058d9a 0x15742b086cb0d6e 0x22841f8865114a2 0x43436083e50ae2) (w 0xc1610286c515ba 0x1afc3d989350c21 0x15c445083050d92 0x1b0456e83e5040a)) (q (w 0x81652786c5021a 0x1b02182c3a907bd 0x816102810d09ea 0x21421b4c20d03fd) (w 0xd5c21145b38b36 0x11fc03e461f87c6 0x1b042d98a7880fb 0x16ce36a86d1021a))))) (q (q (q (q (w 0x27f21d1c3a30849 0x16cc21a86710856 0x1af636282050daa 0x27e2363c3ab15a1) (w 0x1b0c4ff86cb0ad2 0x274235ec6d50d7a 0x1482428c0890102 0x139454e45218a6a)) (q (w 0x98c2cb493585c2 0xce417342638982 0x130412b859093f3 0x48e09184da93fb) (w 0x1f3629a85410f99 0x2ada507c2e109dd 0xf8a428c9d110a2 0x21c177868f0166))) (q (q (w 0x120c1a28533082e 0x109419183f710a2 0xe9450c8421111a 0x10ac36486bf0c22) (w 0x1b0435e8a4f040a 0x12043174611821a 0x9840d0829890a3 0x19442e08adf04ba)) (q (w 0x15044c189b90b26 0x1b0c1f288a107d2 0x1ae42d2826e9143 0x7bc277882b019a) (w 0x170429682770342 0x1b3408686c10b7a 0x1f3624184f50f9a 0x293c30889ff1142)))) (q (q (q (w 0x43436086bf0d7a 0x816102842b0d8a 0x176a308c3f71549 0xea41ee46bd8fde) (w 0x10f423348a185de 0xfec21e8aba93ff 0x27543694a23881a 0x1b342ce84f90816)) (q (w 0x1a6436a810d0d82 0xf724eac2050b66 0x28bc528c3a505de 0x16742d9869913aa) (w 0x1b5427c86cd0d96 0x16ce08686c1040a 0xf9452784f90f99 0x146c2d9843f08f6))) (q (q (w 0x43436082050d56 0x164a086c6c90d7e 0xcec2df42058a9a 0x13142c382e714f6) (w 0xef436486bf062e 0x170427289e48b67 0x130c2628a7b0b86 0xb9a355c6c90d7e)) (q (w 0x29ec19b85bf0782 0xc4c28a84c50d56 0xb0a3e6c6c90d7e 0x1ac42df49d58b6e) (w 0x1314285851314f6 0x296c2a685908d63 0x27960ee81e114e2 0x139c53889d50b21))))))) (q (q (q (q (q (q (w 0x97c53d49d593ca 0x28be3e685c10b32 0x27564f289d50a2d 0x16cc4ea46ab8d56) (w 0x1b4c2f786bb0d56 0x1b542f586cf0bce 0xed44e145b38bc2 0x1fca355c4e505ce)) (q (w 0x108436586cd0732 0xcc427986d10a6a 0x1aac53589830b7a 0x1b542d983110f7a) (w 0x17ac2f086d30d9e 0x171c36486bf0bce 0x281a2d9c10d0b92 0x3ec14c49e58bc6))) (q (q (w 0x1b3c28b8a4f8332 0x161c08386bb0bda 0xcd42e185bd0a9a 0xfec20286991576) (w 0x1b2435f840b081a 0x4344f286d5087e 0x2582533c5b30d8a 0x1b2435f86990d56)) (q (w 0x17a450346ab887e 0x16cc3628a670da6 0xcc455d4a67821a 0x29e620683fb080a) (w 0x1b4c35585e50d9d 0x299c188869914f2 0x1b144f286d5087e 0x43436486bf0b66)))) (q (q (q (w 0x1aae27a86ce8b67 0x17ac3554a678bbe 0x10fc34c84668d57 0x102c20683fb080a) (w 0x299c36a86ab0d8a 0x16cc08686c90d7e 0x16ce50386c488cf 0x1aae36985e70bd2)) (q (w 0x2752233c10d08ce 0x1b4c36786d50d62 0x179c2f585e10d76 0x279436a46b18bde) (w 0x1ac4362847b087e 0x16ca4eac467021a 0x43436a85e10bc6 0x29ec12f85968b67))) (q (q (w 0x29c42cb49e58b86 0x27963e689e509ce 0x1b4418488b907b9 0x1b0c1f484689173) (w 0x1b34368847f1172 0x13cc29a85410d96 0x171c567858f0ca2 0x10ac3e6835f0b92)) (q (w 0x17bc35d89e5124e 0x1afc36485b308ce 0x4342f586cf13aa 0x26ac36747cd8d8a) (w 0xf4a4d5c7cd021a 0xe641098a5b15b6 0x1b2c4e1859905d6 0x26dc36184e70a2a))))) (q (q (q (q (w 0x152c5438a6b143e 0x26ac4658381070e 0x1afc2d987cd087e 0x119c08685c90d92) (w 0x43435589d50d82 0xb9c2a58a2e8a2b 0x1b541b98379124e 0x178435886bb0d9e)) (q (w 0x1b2435f85ef0bd6 0x10fc53386d486e7 0xde61b986c508f6 0x1b3c2ef8a570da9) (w 0x146c1bb837d0876 0xdcc362837906e2 0x25521b9c6c90d7e 0x1b543678379887e))) (q (q (w 0x179c2ee85e50d8a 0x119c28a83730da6 0x6742df410d821a 0x119e1b7811686e7) (w 0x164428ac3bf0aad 0x17762e6846e8b67 0x8c411b80ab0405 0x1ac62e685068d57)) (q (w 0x1f362eb85cd1145 0x11aa4d5ca730c5d 0x40c4d549d58b9a 0x1b14367810d0b9a) (w 0x26ac21a815e9357 0x4920afc6c50daa 0xf824d5c027010a 0x277c21349e585f2)))) (q (q (q (w 0x28be21a899e940f 0xe9c1f183570851 0x29c612386f094cf 0x1b8a53cc0a50ca5) (w 0x35c3394a7b88de 0x211c1f88a7894fb 0xac253cc4630de2 0xfc42404a87848e)) (q (w 0x29f621a8a7c952f 0x2a661f4845b08dd 0x237a552c1cf0569 0x71c15a48df8b3a) (w 0x2ac62b18a88954f 0x1b9c008800d0d21 0xed42954ab7800e 0x7143984acd877e))) (q (q (w 0x37404d80f2959f 0x2b4613b82708137 0x262256dc20d0b81 0x2242104989877a) (w 0xca42144add884e 0xd944e44adf9336 0x2ade3738ab695c3 0x170a573c5ef0bb5)) (q (w 0x237a574c199033a 0xd4418e4aeb8506 0x111c214832906ae 0xe21abc425124e) (w 0x135a064c0c902f6 0x1941ae417b830a 0x249c212406585f2 0x2bbe0a181ac95db)))))) (q (q (q (q (q (w 0x163a578c47d09b5 0x2b641aa4ac7958e 0x10d446f4ad9818a 0x29dc2c74af38506) (w 0xf744d583e094ef 0x2bd61de84249357 0x88257bc18509b5 0x142257cc5d50bb2)) (q (w 0x29dc3bd4afb8f8a 0x17442ea852295fb 0x61446e4aff8732 0x2c06198838e91bb) (w 0x25d257acaf505cd 0xa0c4844b03815a 0x1dc422289270cfe 0x3e438b4b058e5e))) (q (q (w 0x2c142134b078cfe 0x2c2611f82b2960b 0x9e4585c5d90b96 0x2c3e11f8220961b) (w 0x2ab2588c0830251 0x2ab62148427076e 0x14cc295821103fd 0x2c5623f849e9627)) (q (w 0x2c5e12c82c10239 0x1da57dc59715f5 0x9e45844b199492 0x2c7618582fe9637) (w 0xe9c58fc3e307be 0x1bc078893b1643 0x13f441784fb00d6 0x165c3e2849c9647)))) (q (q (q (w 0x17540a1816502de 0xd9c1608afa8f8b 0x13ec2e581030c7a 0x13f427b87770e9a) (w 0x6ec0de8b19037a 0xc34214804d0f8a 0xba417f83db07b2 0x13ec4a885d90b96)) (q (w 0x29432f84f70eee 0x37c07980b5120a 0x20bc5918b031276 0x175448f47c589fa) (w 0x3cc05a89050ba2 0x268c23f882f1646 0xe6427e84fb12a2 0x37c3d983dd1206))) (q (q (w 0x20bc5918b031276 0x259a3e2c7c509fa 0x266c53189071096 0x24143e283e507ae) (w 0x24ec06f80f3016a 0x13ec4a8872f0ee2 0x2c8c58184f70eee 0x14ca3e2c4fd105e)) (q (w 0x7d43bc8907874a 0x844299491f83de 0x249a57dc3a50a56 0x14d41f185c105ea) (w 0x11fc291851f0732 0x2bec0ff85329633 0x17644f74b25874a 0x153414c49ef8ba2))))) (q (q (q (q (w 0x16f42e18199057e 0xca41708a0d1272 0x27bc4848929124e 0x26441f181bb05ea) (w 0x19fc06680030ee2 0x2c9437f891f01ae 0x1f1405980f30436 0x188c4178b231606)) (q (w 0x11fc49e84fd0e5e 0x86c48f8b251206 0x1cbc31185d10baa 0x2c0c4d184fb12a2) (w 0x13f4591882f0dfe 0xb0448c807693df 0x55c11b81bb0476 0x19fc37f89ef120a))) (q (q (w 0x1f1405980f301ae 0x27be27e8b23105e 0x162c17a80c7082d 0x14ac1f183df077e) (w 0x8e411b8203074a 0x247c13a4b278166 0x63409d8b27120a 0x1bfc4f78183036e)) (q (w 0xc05980f3019a 0x20bc5918b030f8a 0x176439784fd0c46 0x2c643ad47c58ba2) (w 0x17442ea82770506 0x19ec37d892d0e9e 0x1d2c05980f301ae 0x1f1422e806f08b6)))) (q (q (q (w 0x268c48181f504de 0x188c27d8b2512a2 0x2cc07980cd0df6 0x17442ec800500de) (w 0x1f1422d845d0e96 0x14f248fc21b125a 0x1d6c26e85bf0a6a 0x10a418f89cf09aa)) (q (w 0x37c27b87550ba2 0x247c5918b030d36 0x13ec4a889a308fe 0x1f1422e845b0e96) (w 0x9bc13b893d0a7b 0x11fc2e885d50bb2 0x27be27d89511346 0x14f458582bf00ed))) (q (q (w 0x13426d81bb04d6 0x27bc57f8429063e 0x3cc052865b0ba2 0x2c8c581869b01be) (w 0x25444d1847f123e 0x117422d874b09f6 0x117437d81f50f8a 0x2c3a135c9030f8a)) (q (w 0x242229ec5d50bb2 0xc2c57a49ef931a 0xf8c1ef899b15ff 0x2c92587c0ad074e) (w 0xf7a58cc00b0c46 0x24ec05683e315fe 0x86c3a7899b1632 0x24b448f826b074a)))))))) (q (q (q (q (q (q (q (w 0x1f1422d845d0e96 0x37c06e893a84d7 0x2bd64cd8af495ff 0x49258cc1cf0e61) (w 0x11743a5874f161e 0x9ac49687c508b6 0x240a587c91f15fe 0x236c11148cd919a)) (q (w 0x17641eb899b14c6 0x11743a5874f0baa 0x50c49687c508b6 0x1ac079809104d6) (w 0x2ca648f8aff161e 0x2c943d984af0905 0x17542ec8b29119a 0x9ac0a1821b125a))) (q (q (w 0x1ac07980910016 0x1d2c48f8aff161e 0x1f1422e86fb08b6 0x120e1f8894484d7) (w 0x8e411b820b164d 0x2c0c0798aff02ae 0x2d449686231646 0x11743a5826b120a)) (q (w 0x8da135c7c508b6 0x23d415947c582b2 0x9aa466c5d90b96 0x1764419426b89fa) (w 0x25c43ba48338baa 0x25160c28774923f 0xbe440283b507c1 0x17542ec8222961f)))) (q (q (q (w 0x136e18f84da8447 0x1bfa473c0df11cd 0x172c15a4b23928a 0x1fe44d14b298bb2) (w 0x13cc4a989a29657 0x2cae2ec8b2a92a7 0x8e411b82490405 0x265e4cb8950965b)) (q (w 0x88a597c36f0c75 0xbcc1734b318292 0x1a44486861a9667 0x21a4592860d10d2) (w 0x374548812b0d2a 0x2c52548c0cd01be 0x8ca58ac1490baa 0x4dc0b78b358406))) (q (q (w 0x1da59bcac11136 0x40c38b4b398206 0x9ac36287b5038e 0x2cf63f186e29677) (w 0x2a46076826b1521 0x1c2a59fc28911bd 0x17540c284d30a3a 0x1fcc38544d38ba2)) (q (w 0x172c28384d304e2 0x7242e885d50bb2 0x1c1c45887a089a7 0x2d062e885d90dd6) (w 0x191a5a1c7f30da1 0x2d045a184d30fe6 0x14d42c582030466 0x16f449c82770432))))) (q (q (q (q (w 0xb9c1ba83390b86 0xd7c2e885d51086 0x3fc081803889a7 0x4ec0b0829d116e) (w 0x4d447b4039826e 0xa6c14f80ff0206 0x22d403b40398072 0x8ec063841704a6)) (q (w 0x200c2ec85cb0466 0x22d60e3881c82c3 0x1f0434048b7911e 0xdd417387850f26) (w 0x22de2e588b69273 0x289c10182110b21 0x105c560816104a6 0xb0a0b0c80301fe))) (q (q (w 0xe447b817704be 0x1dc07f841702c2 0x24e41cb82e3116e 0x200c26984f909ea) (w 0xe9420d841f06ba 0xf84402839901ae 0x2a440028b0f05f2 0x9ac06680ed10da)) (q (w 0x5860e486328073 0x1c1c1738375131a 0x172c01c87030e1e 0xd7440184d306be) (w 0xe641d2841b083e 0x2c3c17c83e1100a 0x3b44368a91000a 0x1b3201cc26b019a)))) (q (q (q (w 0x19c436a86b915e6 0x9ac2e584d30072 0x2c3c002886d019a 0xe9406b83e10732) (w 0x107c1ae88030836 0x3b454882f9100a 0x5de56885c28073 0x61419c862d0f3a)) (q (w 0x1c143ca868305ce 0x176401c86cb0f02 0x21b4066826b0ba2 0x13e420d80d7161e) (w 0x201420f835d1006 0xe60768a9105f2 0x5de2e885d902ed 0xce40bb862d0f55))) (q (q (w 0x1a1c38482e7030a 0xe43c4879f0d9e 0x106c27a835d1006 0x33413580d7083e) (w 0xbe44028b0f10da 0x2c1a01cc0ed1522 0x2cec2e587c10e62 0x5da1bac26b0d8a)) (q (w 0x106c1ae880313f2 0x6141ba877d083e 0x201458780cd0dfe 0x1dd413586c505f2) (w 0x21b43b884f50eee 0xe601c8a9101da 0x12d4282437581e6 0x10a245bc59709a7)))))) (q (q (q (q (q (w 0x17dc27188b707ae 0x197c1938243047a 0x2b405280b30d42 0x172c11d884b06ea) (w 0x2cec34f876f0072 0xf141a084610efa 0x3cc0488222847b 0x1b1401c8149047a)) (q (w 0xe430086e304d6 0x8f644f878e8447 0xf942cb84b50935 0x2cc411d847106de) (w 0x1b32121c36f0b96 0xdbc2e58243131a 0x1ae42e58aea8487 0x9ac12181c90d9a))) (q (q (w 0x1edc52442438122 0x172c33880f900ee 0x263434243758bb2 0x724524807701f2) (w 0x172c1b7824306ea 0x18ca121c26b0bb2 0x191c23f84d7030a 0xc9c321898b09be)) (q (w 0x29221bac103002a 0xdd403b8461838e 0x126e2e885d90b96 0x3dc03b88951615) (w 0x90c24d862f0206 0x90e05980ad04d6 0x172c553827b0ca9 0x263433244e38bb2)))) (q (q (q (w 0x1dc1ba836f0392 0x172c121865109c6 0x294056826b0ba2 0x72452442438166) (w 0x1a3c2ec85cb0936 0x193c30a80f900ee 0x10ac21a8427064e 0x2b4111826b0486)) (q (w 0xe407980b3014a 0xe74461835c8487 0x3e41bac42907b6 0xc9c213846100ee) (w 0x208c36a866d0937 0x2b413585d90b96 0xe407980b3014a 0x19ac24d86d28d3f))) (q (q (w 0x9ac2ec85cb0c2e 0x3cc05980a5015a 0x126e34f82430072 0x193a1bac375084d) (w 0xdd4193868f03da 0x2b4048826b01f2 0xe407980b3014a 0x1f94347476f8936)) (q (w 0x172c23084e28f6f 0x22f436644e38bb2 0x109c21584e30da2 0x23d43db83271316) (w 0x90c24d876f00ee 0x2b405280b30d3e 0x17442ec85cb01e6 0x2022121c03904d6))))) (q (q (q (q (w 0x2b6224dc3f1048e 0xf6c1ce835d15ae 0x126c378842907ae 0x262c37384970a02) (w 0xdd224dc6f3064e 0xc9c24d807701f2 0x29405986910ca6 0x18041218223015a)) (q (w 0x88e01c80f30072 0x11c2121ca770ddd 0xd7c189824314f2 0xf5c1ed847f06ba) (w 0x1bbc21589270732 0x1bac4c584270852 0x2b40598691064e 0x1b7437386e301e6))) (q (q (w 0x18042e885d50b96 0x1c32121c2230072 0x7b43d689a103ea 0x126e23f8a7686eb) (w 0x5241ba88330b2d 0x1dc08183970626 0x14042ec85cb08c2 0x29dc17d866a86eb)) (q (w 0x19a4493847f0626 0x17541ba86610cca 0x22e217dc82b0ba2 0x120c369858f0a6a) (w 0x11fc189837b0c5e 0x194436886cd124e 0x17442ea82fb0d92 0x10ac052809104d6)))) (q (q (q (w 0x11fc1898afc85f7 0x1de43ba892703da 0xbec3b886c50cbe 0xe641eb83db06ba) (w 0xc9c4c584270852 0xe413585d10baa 0x29404882430446 0x7d44d041ed801e)) (q (w 0x4ac59286950c1a 0x2b405981ed0d1e 0xe4300826b0122 0x7b601c80f30486) (w 0x2be2111c4f90f01 0x165c3cd424383ea 0x1e6217dc23b048a 0x8442df42438486))) (q (q (w 0xbec121870486eb 0xf6c1ae8aad0626 0xc9c4c5842907ae 0x180c39a86e90cc6) (w 0x24405280b309f2 0xe430080f31606 0x6a20f6c1ed0446 0x1f242384223837a)) (q (w 0xd7c55683130936 0xe641eb83db06ba 0x109c21487a70856 0x184c3cf83271316) (w 0x13d43bb87890f2e 0x17442ea85cb129e 0x2b405984f9014a 0xe4079803903da))))))) (q (q (q (q (q (w 0x1d3c22e87708073 0xc5c18683e083db 0x17642e58a9a8487 0x35c33f86ff05f7) (w 0x18f402e8b2a872f 0x9ac01c89a50e9a 0x2cec1cb80770206 0x240a1cbc0f30dfe)) (q (w 0x254c4d24471964a 0x269402e86ff04d6 0x197a24dc74d04d6 0x40c07e80771636) (w 0x17642e5849b0c7a 0x1ddc06b867f0dfe 0xe5e01c80f3072e 0x234c23f8343093d))) (q (q (w 0x50c4c883a51206 0xd0e13589a50baa 0x7ec1648621164d 0x126e5608239074a) (w 0x5744a883431345 0x1d341cb89050936 0xe40798aff0dfe 0xe5e2e884d68687)) (q (w 0x13740bb862d1211 0x268c0c2847f072e 0x254420d83a51206 0x269424d815d1322) (w 0x1bec57f80cd04d6 0x35c1a1845d0cf6 0x26920bbc03901e6 0x240c4d1826b121a)))) (q (q (q (w 0x2c542384397874a 0xbf44a889a30c42 0x26941cb83e305d2 0x241422e86fb04d6) (w 0x3cc0668aff02ee 0x5de58180390686 0x2d42e88af11649 0x9ac4d28185063e)) (q (w 0x2b407684291346 0x197a1a1c03902ee 0x16521cbc65b08ba 0x176417982e70782) (w 0x240c0fa80910baa 0xf740bb80b5120a 0xe449681ed14c6 0x26942ea85d9132e))) (q (q (w 0x240c0fa809104d6 0xe40bb80b5120a 0x126e46d822088e3 0xd0c48181f508e2) (w 0x241404885d50bb2 0x3b44cd8425016a 0x18821a1c03902ee 0xd0c4a544718956)) (q (w 0xaf413243438072 0x127e2c989b90426 0x9b2271c5b91401 0x12fc56a4595830a) (w 0x12144d089510936 0x1764213832505ce 0x9ac4d2892d0baa 0x24ec076809103da))))) (q (q (q (q (w 0xf6c1eb80ad0166 0x240c4a581f5073a 0x2d44828343074a 0x13a34fc03902ee) (w 0x126a0d1c1970346 0x7d404885d50bb2 0x24141d289031296 0xe41a18177016a)) (q (w 0xa0c22e867a8937 0x13c0c1826d160a 0x3e422c82db067a 0x176448488f100ee) (w 0x12fc4a846cd8ba2 0x89411d81490b2e 0x26942ea85d90442 0x126c366892704d6))) (q (q (w 0x252c0fa869f0832 0xf5c1d2839d1206 0x2440f6892d0686 0x24ec05a890501da) (w 0x2941cb80ad0166 0x1d5201cc03902ee 0x2c720bbc77708ba 0xd0e1f183df004a)) (q (w 0xe5e59b80231581 0xe5c48289331345 0x9ac4d2805b1296 0xd0c1d283a712a2) (w 0x63a24dc03901e2 0x13cc24d469f808a 0x18f422e86388d9b 0xf7c1798af48edf)))) (q (q (w 0x20b23dbc86d07c6 0x12ca404c36f06ce 0x249c12182f315de 0x7240f6805b0bb2) (w 0x17c3b7826b134a 0x121421386cd02ee 0x3bc023898b0936 0x27bc01c80f110da)) (w 0x26940e485cb1346 0x17c3b7880904d6 0x1b340bb80030016 0x8098072)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,807167736690843351689300885576),(15,109413823348873),(28,123159731880031),(29,14352192925980401221638),(42,9334975834338937225364),(50,7933036814230610911367),(59,12885680192),(62,6855756539071442077310695523401812),(77,10268860558),(92,8301998703555248275590),(98,76171514204269013838266580),(100,977391082718494857),(117,783705505234690097),(134,95663820357678),(139,4722929486155689361437),(145,106994436554917855330123818),(146,873790146729820294),(147,873792345753075846),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,107214464712872),(166,10847144912192706764806),(175,76171182081789449672048686),(176,648580472641036335),(177,69520355895311878990446726),(178,1035927981128999046),(179,4722929494952654995536),(187,1080987069696573535),(188,1080992019110232241),(189,4501492001575335845935),(191,4722911480554212614192),(196,11678351531),(197,95669055742090),(198,11544125578),(199,11678343306),(209,8744666513181148037259),(245,1080969475564880016),(246,125909115453535),(251,282280554205729115229634494482),(255,100067639189650),(256,133053122248883),(257,133052988022930),(258,1139547609419415733),(260,1094493471136735379),(263,116560246309013),(271,35667554709024130099240998),(273,797171222059499558),(286,15369437304),(289,128107534688406),(305,1121523315305160857),(309,15033819231),(344,562985691509096496),(356,1040449725516931207),(362,14794739153262386675778),(374,118761685926041),(381,427877702687916061),(383,1035941177416278150),(384,1035945575462789254),(385,1035945575865442438),(386,1094493471136465043),(404,113263389532298),(409,8412710712439840768194),(417,8486470663288824971407),(418,1139544311555875029),(422,7969961829225159319755),(425,7084382990303103352984),(426,75264635363109006095352008),(427,42041541450291959325020143330813624456),(436,103916064104594),(441,1139544858761240749),(442,1139540460714762419),(444,1139543211977146575),(459,73148498413213370851410063),(461,100616656593031),(465,120960574505107),(470,1089988771796639890),(473,1121529913046376658),(484,35063091947850996377903154),(507,8412692696941886718105),(512,139103590416540),(515,8412728726838417309849),(516,9187505488733100589209),(518,9187505493132019597506),(526,8412728726839155589314),(540,307039356319737415769300418588),(546,1026942224498704541),(548,127008090284167),(551,8855450584058294812829),(554,9335079443521531822237),(555,139104060383445),(560,38689795484596856280178713),(563,38690238422646651493785617),(568,1859783),(576,508960090515767313),(577,4464621025928092524561),(578,16242204866),(579,125903880405126),(582,76473745663680667664900299),(588,4353949574183454040134),(589,1035951074027618399),(591,9187577545776375971992),(600,32342270911882144547913745),(613,1117024664621465768),(614,1080992019110232232),(615,1117020816129196200),(616,1117024664621220008),(617,1049409089505689648),(621,914297801746956330),(625,1103514964445528253),(628,8892375593004521857169),(630,138554573168844),(631,131957301805228),(632,1135037413527888044),(650,1135041812513890484),(653,8412728724089973891266),(656,9039454100151123722290),(669,563016481123033141),(670,3505174138220519301142),(671,13724936103172250435636),(681,1135043461982863540),(682,1117027414004367540),(683,1135041812513849524),(684,1135043461982617780),(695,123314861355260900778098742),(703,544999334170386520),(704,38690090871222506590363704),(714,36876185380734129878220847),(729,76171514204269013099806900),(750,436900846807679039),(760,14351864145614343323654),(761,123708951257183),(762,14315123789751604543522),(763,15089887040847405711394),(764,120897009716031642428686390),(765,3187043),(766,120960171851915),(767,3350823),(768,118209782169742),(769,1035908187906162790),(770,623997044361353740367232049351),(771,3285319),(772,14942313105852063088706),(773,15052993570294320398402),(774,1089951383434608754),(776,8412683683694915371161),(777,1080944184179867760),(778,702641815480746012),(779,1116972981198831736),(780,4722929468561355571229),(781,80273610948714),(783,66498853124626031253307535),(784,1884387),(785,15235301551),(786,136355885244595),(787,544971292731129894),(790,4612167936026263920666),(795,4464621029226963206169),(807,684627416971264024),(823,1121498023718281262),(828,101716839293074),(839,783706608773414958),(840,819735405792378934),(842,80273610948666),(843,563009333425307708),(844,1094498417932353582),(845,927821796849270862),(846,963869287847886934),(847,11678343311),(848,1008886590141939808),(849,824256598411174023),(851,68915929865480813025755282),(853,1089972277175812262),(855,133605831188693),(856,508966136889991216),(857,1035943925054292115),(858,1135006073687965820),(862,74961887282221612415041598),(867,133605428011155),(870,1085490669928693855),(920,576529476142719024),(951,1008919575893106704),(985,133605160050886),(986,8264925050529462878257),(987,8523422700980447428758),(988,864786795631353905),(989,508960089509019718),(990,1026942225639678146),(991,544997684231815238),(992,37782879894063338901184538),(993,4722659250934043238417),(994,1040432681274695830),(995,9150621011629736509529),(996,9150666047626010296409),(997,4722875425365827190801),(998,4612231017210124427320),(999,4722911454162846089241),(1000,4722875446807511965713),(1001,38690090848697359413026833),(1002,8855473062466563088465),(1003,4722915988551550877758),(1004,133605831123122),(1005,752166015937077346),(1006,100617260548153),(1007,8412670175645416308881),(1008,1094475876802936979),(1009,3800308532600855978026),(1010,4722875425365827190831),(1011,8855139778499468304443),(1012,4722875442960160981009),(1013,12214345791),(1014,126458199482487),(1015,136354878636151),(1016,113809050574911),(1017,36876591452328371157786706),(1018,136353804632183),(1019,136354878374007),(1020,3947882487389555646478),(1021,11677474879),(1022,4722911471757179936848),(1023,1135043461982617785),(1024,4169256928722152669222),(1025,118211527385238),(1026,968389382498336903),(1027,38690090871220856651710520),(1028,1008924527856541791),(1029,1040450275608158358),(1030,101717040849042),(1031,139104596893867),(1032,4722929468561355661368),(1033,995401079087431744),(1034,1121523864993988761),(1035,1139547611231568050),(1036,963850593868234838),(1037,819733752497750062),(1038,576496490458341424),(1039,123158188269626),(1040,1135030260057505857),(1041,1134987379708313724),(1042,864771402066083904),(1043,9335079445721964413122),(1044,14765605015),(1045,139102114128026),(1047,123159665295455),(1048,1008884938055467054),(1050,3948031106177258872846),(1051,1008923975952883758),(1052,105558351282222),(1053,8486326530506415587462),(1054,864795044317855900),(1055,9039481123398356762680),(1056,1802435),(1057,16980418780),(1058,9335079443522337177794),(1059,9150593984536427307062),(1060,9187573042176412975271),(1061,1117015859333111863),(1062,113811198787734),(1063,1117015867252465760),(1064,52593586324489687966351406),(1065,4722929496602459209788),(1066,16980418748),(1067,136353804116026),(1068,14765154446),(1069,1139547611231617208),(1070,16309330098),(1071,123159664386106),(1072,118761685434515),(1073,1026944424931295426),(1074,601702334265841999153923293240),(1075,78624410157102),(1076,7932924192900087103622),(1077,96217603424395),(1078,14430003350),(1079,1117025761380720704),(1080,1117015865104982112),(1081,1085473625686343855),(1082,1139547611231699122),(1083,136352327803005),(1084,76473745654665222408388792),(1085,1117010363989803073),(1086,9298172437973059895374),(1087,9298028305192797995054),(1088,1139547611231748312),(1089,136352327802993),(1090,136354475286653),(1091,136355549806721),(1092,136354475802753),(1093,1117015865105063990),(1094,120960373612683),(1095,1134992872366907451),(1096,1035913683047817277),(1097,1089956879381569597),(1098,9297942725251046023214),(1099,1117019166458519654),(1100,16309330130),(1101,1035923583082487942),(1102,133055269232743),(1103,16711983288),(1104,8966090515553747280019),(1105,38690238458686994794610744),(1106,10537320590),(1107,562985691710423069),(1108,4624946529149149318418606776139926),(1109,72541969292404120854446136),(1110,427877702486581265),(1111,38690090871222504845148185),(1112,36876480528639309231087642),(1113,37783396483988588099002448),(1114,4722875425365692997679),(1115,75263602093183216416292912),(1117,120960037634187),(1118,316950433490470860305430569052),(1119,8412683687543608770754),(1120,36876591452328370553446455),(1122,16616688732438838669006218255830958086),(1123,797171222059499534),(1124,5719040136093387677738),(1125,8892357587952331268290),(1126,9150269659934462804023),(1127,52231164854320),(1128,3947882487389488463886),(1130,2028404384168011861222355525255174),(1131,68917073721256414755258518),(1132,752166015869927494),(1134,32342270848831749764554766),(1135,4722929494952654897212),(1136,9039481125597648617532),(1137,6973661989615506342030),(1138,569520121459227461256302944298),(1139,123155705282656),(1140,125908444364895),(1141,427877702755115056),(1142,427877702419480601),(1143,1139544862318100653),(1144,4612113896130075877401),(1145,797207507151339576),(1146,1116976274834137143),(1148,76169447907695389188653212),(1149,623994624701735413707848360092),(1150,9298244486775031799964),(1151,1116988373153439787),(1152,73148129617964379588362434),(1155,133605831139506),(1156,1135030265225117791),(1157,35667111987164711735386134),(1159,38690238463189493366611997),(1160,1117027414004408500),(1161,4722911454162846146608),(1162,35667111987164711735410735),(1163,4722659250934244638749),(1164,427877702687981597),(1165,4722875446808652677137),(1166,38690090848697360553738257),(1167,67703387952537001729056806),(1168,1067423488014942256),(1169,4543690597877144389966810073874446),(1170,4169243409676597600270),(1171,1139536064882999490),(1172,9335079437474352136386),(1173,7896134285344537362527),(1175,36574175471426185153937433),(1176,35667554709024130099240982),(1177,32342566131844918475612174),(1178,9335169527061703000269),(1179,139104060407989),(1181,8265069166818728394847),(1182,7785075503138874343474),(1183,1103514963975757970),(1184,869298094457880745),(1185,64681036618098672430080014),(1186,1008859097048932395),(1187,427868356033724430),(1188,851250702679785520),(1190,1139545411738575036),(1191,1597594),(1194,1085491220020134095),(1195,113809252540462),(1196,85221413273658),(1197,123709085532314),(1198,508958989057720337),(1199,7896008195550892179510),(1200,9335169527061367455961),(1201,1080959577744744497),(1202,1080943079768596527),(1203,4464621029226829250616),(1204,117661570195551),(1205,9039481123398356893752),(1206,864776350405279808),(1207,117661569466463),(1208,3947882487389555646502),(1209,963883579619401744),(1210,10067533966),(1211,9150449786876590481433),(1212,963883581632667694),(1213,828762948696940713),(1214,1080981572138434655),(1215,68917073730266362789060802),(1216,4353868498943659786262),(1217,1139547611231781084),(1218,120958292803731),(1219,1013428127551529110),(1220,8412728729038313029826),(1221,133605092835482),(1222,4722929494952654798896),(1223,7084252354570109820987),(1224,118211594215559),(1225,8412710712439907877058),(1226,936862535503896711),(1228,9150449853405299318936),(1229,14094540954),(1230,7896071250343319298097),(1231,436900847076180033),(1233,123159127605343),(1234,1008919577906372654),(1235,138551351058529),(1236,133605160050838),(1237,7969961822627082592394),(1238,133605831123098),(1239,576496490391142429),(1240,76473745650164372365574357),(1241,1121529912375042229),(1242,553996086655246361),(1243,139104597319868),(1244,136905573990569),(1245,118211594494102),(1246,828762948898046099),(1247,4722875442960161013839),(1248,4612235522459623473214),(1249,990907380568522946),(1250,74961702841849758124474568),(1251,544971293200973880),(1252,576514084523606095),(1253,4501537040869876047934),(1254,9039481123398356893784),(1255,563012083009732682),(1256,1040449725517127830),(1257,139103322177744),(1258,436900847076180031),(1259,508966138500882511),(1260,5571448186699267104838),(1261,4722911471757179977753),(1262,4722803383716452884497),(1263,995365892903387224),(1264,35667112131297494145032214),(1265,4722929486155689426973),(1266,972895730904776839),(1267,4722929497700561305659),(1268,76473561182720885954093260),(1269,113809789468811),(1270,9187577559523492823249),(1272,118761685926023),(1273,623974373828914017208839372846),(1274,1085473625686343849),(1275,69521204589670402503540930),(1277,4722875449007676186672),(1278,1121530463137489065),(1279,8929237559253554290893),(1281,616567892894588977933727752392),(1282,1121520017039089872),(1283,7453178230496528416856),(1284,123706735583278),(1285,8486331036855090659496),(1286,15906521293),(1287,131957301878956),(1288,626472924476876542456607867074),(1289,35667112131297494145056847),(1290,35666890770368059538858009),(1291,130307229155533),(1292,76473745663674070997852354),(1293,950360688727310483),(1294,1121529913046130869),(1295,1121530463808970968),(1296,1121523865061335251),(1297,616567287988934788803787833538),(1298,76473745663678469782438082),(1299,8855486620552901755047),(1300,616566683599825468032359530663),(1301,76171477315282266889027794),(1302,4722911454162846187545),(1303,4612122919274195460125),(1304,616563661100750440629039333570),(1305,4612235522459421909054),(1306,4169428084752130891850),(1307,4353900032388126924879),(1308,95661739925550),(1309,1121523865061089449),(1310,76473561164708137047490754),(1311,115462748348618),(1312,1040450275608510671),(1313,4612230989720588623897),(1314,896316943107276935),(1315,65289927052778482837356623),(1316,4722659250933976137753),(1317,1121530462130938039),(1318,4722915973707069898807),(1319,1013415481959678129),(1320,1094493471136932041),(1321,4722915978655341985847),(1322,3894653490560844469355137267646493),(1323,626472924366137526820678467778),(1324,4722915988550946635831),(1325,810743601982406702),(1326,101167352135827),(1327,133603012305043),(1328,100615380738099),(1329,9187505488733838868674),(1330,4722897966455855759419),(1331,7933032281490435760271),(1332,1094493471136735385),(1333,76473745632148872733720770),(1334,120960373629133),(1335,1121529912979284173),(1336,9150404751430072582169),(1337,4722875442960161013777),(1338,1139531666299707580),(1341,67706561089774499316498486),(1342,6715312969498506272822),(1343,1121502422705299632),(1344,9297942706013082640430),(1345,833236304170303536),(1346,4722875442960160981071),(1347,4612230989720387452953),(1348,4722897970853902270523),(1349,76473561115113554826477624),(1350,4464621024826768957457),(1351,38690238463189494776291388),(1353,9187564034979104710865),(1354,1139544862251253964),(1355,4464621025928226742289),(1356,576514084456497177),(1357,4722659250934244573213),(1358,9335169527061367455956),(1359,1139544311555858642),(1360,3579091739248066945041),(1361,1139544862318362829),(1362,4722875425365827223569),(1363,4722875425365827223599),(1364,1139544311555596466),(1365,9335169527061367455955),(1366,8412656660997773738138),(1367,614082943436941450746662617134),(1368,4722884453457950392379),(1369,1040450275608019079),(1370,68916704772860842610278535),(1371,819754099772031030),(1372,4464621029226963197977),(1373,1089992070465749194),(1374,828762947153215635),(1375,1121523315238314134),(1376,1089971726278901906),(1377,1089998115698786439),(1378,1040450275608289415),(1379,76171514204269013838307544),(1380,76171514204273961640591561),(1381,1121520016703463627),(1382,133605831155925),(1383,4722929468561154236433),(1385,1139547610493149365),(1387,76171514204266814009647305),(1388,5111783787408652626005325860470984),(1389,1139544860908757171),(1390,14765605011),(1391,115462546604170),(1392,576514084523597841),(1393,133605830836371),(1394,1139544862049927341),(1395,4501537032073783025726),(1396,139102986313901),(1398,9335079437474217869466),(1402,8412692694192839213210),(1403,4501487493026295537711),(1405,133605831139509),(1408,8265082710607321956496),(1412,4722659250934311739417),(1414,3505174140419878133785),(1415,968391031765778567),(1416,873796744135131270),(1417,1094498968359321746),(1419,75263897245622236261613712),(1420,4722929494949836054545),(1423,8486470663288824971398),(1424,8486470661086043594886),(1425,123151745146923),(1426,1094498968694866066),(1428,52231164887088),(1430,8929093427019960729746),(1431,7895855044022946676817),(1433,69823878766432928203858114),(1434,8929052894624253919378),(1435,73148498413213370851410054),(1436,9731563584),(1437,1008868445381189681),(1438,554652147525104487618734055466),(1439,38690238422652148918001693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400950,get4 s2400950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121426f84d30965 0x21b42e589091346 0x7240128023074a 0xe9c49d80630ede) (w 0x3c40f6849b0f6e 0x5dc01c880901de 0x5de13589a50d9a 0x2a74269c5870b79)) (q (w 0xb9c4938427066a 0x21b424284b30486 0x5dc55980250046 0xe941ce83a71276) (w 0x7b424d88090f6e 0x5de01c80f101de 0x186c30189330d29 0x299c43489570d22))) (q (q (w 0x3c4077805b09f2 0xe40bb807100da 0xe413588368073 0x15041d6842882ef) (w 0x37c19385c30782 0x63c0ca880f0016 0x21407941ed8312 0x116c4a1449b81ba)) (q (w 0x112c21346cd8392 0x1b3442f476f81ae 0x2062366c1770072 0xbea404c0b10156) (w 0x19f437e8177038e 0x18ec08180f700ee 0xbee22d80390d9a 0x1db2366c4f90c41)))) (q (q (q (w 0x13e4417482d931a 0x2ce431d48338072 0x1daa41bc1c9038e 0xb0c12984838906) (w 0x116402c82910336 0x3fc32e80f9067a 0xe422d81030c76 0x7b424140598856)) (q (w 0x13c0c481a3105a 0x109c21583b700b2 0x172c40483270852 0x5dc41b882f04d6) (w 0x18ec1b780ff0cba 0x3cc01c845b0206 0x1d8a02cc2fb00b6 0x16437088330fc6))) (q (q (w 0x20dc42f85d9030a 0x1d940bb803908b6 0x257a02cc03908b6 0x7bc0d481430292) (w 0x116c2e885d904ea 0x116c27c8763030a 0x16406680ed0eca 0x116c41b885f105e)) (q (w 0x19f202cc03902ee 0x217c2e580d7135e 0xe40bb845b106e 0x3ca0c4c05900ee) (w 0x23ac03b419b9012 0x66c23086e083db 0x3d43b7865d064e 0x9e413d867d0eda))))) (q (q (q (q (w 0x16403b818903da 0xbec02d883710be 0x20bc2ec85cb08b6 0x126a02cc1770072) (w 0x12342e0893f06b2 0x172c15b82470ef6 0x1df459d85010bb2 0x109401c882f00b2)) (q (w 0x3d4225876f0cbe 0x9ec33f877d01ae 0x62613b805904f2 0x13ba0f6c1430351) (w 0x18940d1c5bf0346 0x20ac09483270852 0x3c407680b10156 0x1b8c0f682370462))) (q (q (w 0xfac4b3823b1096 0x14040bb85d90ae2 0x197c3ae8b3b0e5e 0x20bc27c877301fe) (w 0x68a13ac0590072 0x109c1db83ad0a82 0x20ac09483270852 0x3c407680b10156)) (q (w 0x80a0d1c2370462 0x2c42df82330a82 0x226c09d819d000a 0xb0c0d1816d03d2) (w 0x2cf427c810304a6 0x1dcc0c282750ef6 0xa0c3be84f90eea 0x62403b80f90cfe)))) (q (q (q (w 0x20bc13585d904ee 0x2cec397850102ee 0x23920c4c03900b2 0x2cec0bb85d909f2) (w 0x61402c8039105e 0x1b8c02c81770eea 0x2cec40e41a380b2 0xbee2e5818900b2)) (q (w 0xcf602c894502ed 0x16459d894702ed 0x9d43bd4359867a 0x16415e82530ffe) (w 0xb0c2dc829e84eb 0x8c444d813502da 0x7bc0b1852d04ea 0x1dc07c81a304d6))) (q (q (w 0x13e4310833d05f6 0xeb41368039105e 0x2ac2138429076e 0x17442ec80ed0162) (w 0xe419e81a30312 0x58c46480f282c7 0xcf40c485d10bb2 0x2c420b1c35900b6)) (q (w 0x62611b82310162 0x1cbc0bb85d903da 0xcf40d180591676 0xe44178163064e) (w 0x94c497877a82c7 0x13e43b981630476 0xbec03b80ff0cbe 0xe402c875d105e)))))) (q (q (q (q (q (w 0xedc1d640598346 0xe402c885e82c7 0x1d9c22d877680b3 0x271a02cc0590072) (w 0x13d441741778512 0x2bb201cc0590072 0x2bb202cc2e70742 0x253c16e844314ea)) (q (w 0x9ae04a853c8347 0x9d609a816d11f1 0x8c4058889b026e 0x7bc13642fb8466) (w 0x7c413f826c867b 0x71415a41f1854e 0xc34180427f84f2 0x120e0d2800c86b3))) (q (q (w 0x229a246c30b0601 0x271a29ec23f0bb2 0x172c3e7482d84f2 0xd9c3e8482f8bb2) (w 0x177c4f347d18bda 0x20de17583489067 0x1422425c3630c71 0x17ac542485f86ce)) (q (w 0x230e21e84269173 0x1eaa464c56d1429 0xe9429548d38bda 0x191c0eb872091b7) (w 0x34003860c91cb 0x74400348f78f1a 0x74435348f983aa 0x6540c6490383aa)))) (q (q (q (w 0x340038694920b 0xa9c34a49098e06 0xaac51c490d8d22 0x6ec27d8164925b) (w 0x24be1b3898c82cb 0x170c2df83c10aa9 0x24e600888249267 0x16062eb85cd0b01)) (q (w 0x1c64003800d1271 0x55c05382389273 0x24be2e6892e9277 0x250e29687d90ffd) (w 0x1bd24a2c06f1049 0x1bd24a3c6bb0552 0x25124a5c6d9054e 0x119c31a494580d6))) (q (q (w 0x1c7c07a80fd0cee 0x1bd415486bb09ee 0xbb24a8c5d90b9a 0x40438b4953818e) (w 0x1aea4a8c0ff12a2 0x1bd441282a902ae 0x28c04d80f301be 0x265e1f3871492bf)) (q (w 0x1c524d0c36508d9 0x1ff24d1c71b05d6 0x1cc19449a586ca 0x15524f7c4291336) (w 0x13dc277494d929a 0x17042df818b0676 0x2b942de418b901e 0x27e6312841b101f))))) (q (q (q (q (w 0x8e44fc896b0a55 0x3bc06e895f1582 0x1c9411d85d70b9a 0x1c4431180a312a2) (w 0x12dc12582551272 0x13ec38d84f70e3e 0x96439182a90d76 0x3fc37a82a70db2)) (q (w 0x25ae043823892bf 0x6e411c808b06ad 0x31c061806b128a 0x13dc265895f01e6) (w 0x96412a80a309f6 0xa9c15486d90d76 0x1c444a887250dea 0x1bf2061c0ff0e32))) (q (q (w 0xbb437d83650ffa 0x31c03986330dfe 0x173407980fd0202 0xa8412c870d0bb2) (w 0x8e404580c30ff6 0x1ff63fd80c286af 0x1c222c0c5370b01 0x17341b284f70fa6)) (q (w 0x1f4e15087050e1a 0x1bfa3f8c7f101e5 0x19c31981010fa6 0x5643f886fb01e6) (w 0x30c15083570ffa 0x1bc079435784b2 0x20644d286a08fa7 0x185c00a88690202)))) (q (q (q (w 0x1ac03389570d36 0x17642e680f300de 0xd5c12c80c3054a 0x17642e68aae8fe3) (w 0x1b141b285d9148e 0x18bc4ab86c10202 0xd5c12c80c701fa 0x3cc3f880c3054a)) (q (w 0x30c15082a30dae 0x5bc0dd40bd817a 0x1fac06140c782ea 0x154e4a6855286af) (w 0x1fc61b2836f0ea9 0x1c14319891d0dfd 0x74c080870d0e12 0x13dc0dd84fb037a))) (q (q (w 0x30c15085cd02ae 0x25620e9c35704b2 0x247431947fd81be 0x173438687090e0a) (w 0x74c3fe491d8542 0x74e05e80c30542 0x1ac34a80dd0179 0x30c15081d300de)) (q (w 0x253627585be83a7 0x74e06181d30ff5 0x254648487030021 0x92c06182a103a6) (w 0x11ba0e9c35704aa 0x1bec1f3863306ce 0x1c2427e86ff01fa 0x1fec37e84f70202))))))) (q (q (q (q (q (q (w 0xa842ec85cd0e1a 0x257e061835704b2 0x24ec10183a512a5 0x254a125c24b000a) (w 0x1fec12588690112 0x28c0e9804912be 0x2f606180bd06ae 0x11ba061c6370e3d)) (q (w 0x17642e684811096 0x1c242ec848083a7 0x37443443578c66 0x188c296484b816a) (w 0x1a2c1f8864c9277 0x251e3fd894692bf 0xd0a425c0df1095 0x21a403989a5874e))) (q (q (w 0x212c30080b500d6 0x28061b3834893f3 0x28562ec85cd13b9 0x28524fcc4fb13f1) (w 0x1c3437f8a3987e2 0x29d632a86fb0c66 0x29de04583a50405 0x18bc3628a3910cd)) (q (w 0x29d415486d30ca2 0x29dc41d82f700ea 0x219e05a83df07c2 0xaa44ab83a713a1) (w 0x18bc50a86c09473 0x1b3a53ac2a90d8a 0xd6c1f14a778c6e 0x28e441d808b06b7)))) (q (q (q (w 0x2d41548a7512ae 0x2c1d2839692af 0x1c2427a80750686 0x1c3405a87050c6e) (w 0x29d624087089473 0x18cc37f8a3909e6 0x219c1f289570caa 0x94c12481070206)) (q (w 0x212c30089f9128e 0x219e05e823b0bb2 0x5f412184f309a1 0xbf411c85290966) (w 0x2d4561815d0592 0x82c11c4243800a 0x2f44a3826902ae 0x13d44ee86fa92af))) (q (q (w 0x1bfc1f885d90b9a 0x18dc38486550e1a 0x41c08186ff0c66 0x195405a823b12ae) (w 0x90c382870d017a 0x6340dd49dd90ce 0x5d40b7894700de 0x27e60018135049e)) (q (w 0xf8c1df82f5082d 0x188c1d2852b07be 0x2b843604a3990da 0x18bc1f883a5100a) (w 0x28e436286d30ca2 0x277408381030552 0x255c59680bd0b9a 0x219c00280b513f2))))) (q (q (q (q (w 0x1b2c53b86c49473 0x1c22365c6d30ca2 0x1c1437f8a778c6e 0x45a53cc6550e1a) (w 0x170436086d506ca 0x1b2c20d891109ea 0xe94338862f0d8a 0x3e408182bd0552)) (q (w 0x26ac079810713ba 0x55c01580231322 0x90c4ab82491472 0x2f411d85d90b9a) (w 0x27e400180b510da 0xffc064424390ce 0x14aa064c3e1005a 0xe94338c3df0b16))) (q (q (w 0x251c0ab8ac10c46 0x219c002824304a6 0x14ba121c0b510da 0x20341d283df0b16) (w 0x1fac4a546cb8486 0xa0c53e88de8fd7 0x1bac37986e30ce6 0x219e2e682a70dda)) (q (w 0x252e3198a750dfd 0xaf40dd818b10ce 0x3cc06b82c10206 0x176458f83430006) (w 0x13dc27d82430fd6 0x1ac486418b89fa 0xf540c549dd80de 0x155a0c5c3e50b16)))) (q (q (q (w 0xd541ce841b0b86 0x65c09e818b07be 0x96c27d84f7031a 0xb040dd82bd020e) (w 0x37c48682f50fd6 0x32412189dd01e6 0x40c0dd8049024e 0x1fac36580f30582)) (q (w 0x2ada064c24313ba 0x322093c909054e 0x61c48680090166 0x277409381d10376) (w 0x90c3f5825b04be 0x13ec27e8b1e8193 0x1407980890317 0xa9c38146cb815a))) (q (q (w 0x2692484c011156e 0x2b4365807309f6 0xf9450a40c98192 0x1b8c365c3a707be) (w 0x206c05687eb020e 0x5940338631054e 0x206e15381a7000a 0x162c531894d10cd)) (q (w 0x3cc1f080f9057a 0x9c01584f7020e 0x32440d89dd02ca 0x2adc0e886dd0dce) (w 0x1fac12d825f054e 0x219e06481b70486 0x1c241f083e50901 0xac31985d909ee)))))) (q (q (q (q (q (w 0x41c37f81b702ca 0xb04064825f0206 0x9c43382430fd6 0x32412f81b702ca) (w 0x9e12187eb0582 0x277407886cb0df5 0x18cc37f802700e6 0x219c3f58103020e)) (q (w 0xaa436b40278486 0x90c013892d0cde 0x1ba431b86ec804f 0x41c37184fb09ee) (w 0xaa432986f10d6e 0x1fac05e823b054e 0x1faa064c0270486 0x84c4db46cb820e))) (q (q (w 0x1b2e12186ca90cf 0x1bfa486c3a9163d 0x1c1438486cb0c6e 0x195411d84fb09ee) (w 0x24b4013870d017a 0x9e12180c90dae 0x1f4a064c0c702c9 0xd9c0b346cb8166)) (q (w 0x1f4e2e687250e3e 0x8e2496c0b510d1 0x18c434494d82ae 0x3ca4d2c0b500be) (w 0x29f65888a3980ea 0x276a548c4b309fd 0x14dc32349db886a 0xfc43e64aaf8c96)))) (q (q (q (w 0x2b4627986208f9b 0xd2256ac5410b7d 0x17644ea4ae180ba 0x2b962e6850893ab) (w 0x17042df833b09dd 0x2bbe0ea814095d7 0x135a578c42b13a9 0x17342d74af388fa)) (q (w 0x276a57cc4df0ba6 0xb9a57ec5d90b9a 0x170a1c1c3830712 0xc5c5134389924e) (w 0x28a257fc5910b26 0x2bfc2ab83bf05ba 0xe4c16d83949453 0xe56170838e8727))) (q (q (w 0x2c0e28b84f3099d 0xaca582c8cb08f5 0x209c2e04b078bde 0x2c562a685bc9617) (w 0x59a58dc38b05cd 0xa542e041678bbe 0x5f418b84d0963b 0x10ac2d8417d8b1a)) (q (w 0xa6c09d829c89a3 0x1df42f387b08537 0x208438b429d910a 0xa5c2e2458d934e) (w 0x94c118482188aa 0x13d427c84cc910b 0x1c341f58654934f 0x2cae08386e2964f))))) (q (q (q (q (w 0x6f40ec891b0dd9 0x40c31881070dc6 0x1bac307807c83b3 0xb9c377832b05aa) (w 0x13244d885410dd2 0x2adc14f84c50982 0x1b7437385d70ba6 0x165c29a86e50db6)) (q (w 0x1b8401385930432 0xac4d5407d854e 0x27740b281bb0006 0x1f409a81951036) (w 0x165c25a81d90586 0xfbc1f686e1004e 0x3e408386e307d2 0xa8436c85cd07ca))) (q (q (w 0xa9c15486b70dba 0x1bc41f88b2a80fb 0xa8436c865300fa 0x94c2cb407d854e) (w 0x2c40ab802c82cb 0x4940c441d980de 0xf9c1f5865e8657 0x19ac1f4877a8c1f)) (q (w 0xfc432e460f8c1e 0x22c10146db8eba 0x206e10885270dcb 0x49448dc0df01e5) (w 0x26ae1508711128a 0x1cc38982eb0939 0x1c6c4d5808701e6 0x8dc0a1815902ae)))) (q (q (q (w 0x127615085d70466 0x1c92358c4df0d61 0x1c7441c81bd125e 0x13dc0dd85410e3e) (w 0x61c154822d0406 0xa8405880ab104a 0x2c141898a26925f 0xa0c26889ab88f6)) (q (w 0x17342a085430e4a 0x19dc38887190ba6 0x1346150853501f6 0x164c1e0843f0aad) (w 0xc4c27b84cc8aaf 0x2cac2ab847a9657 0x24bc118815909a2 0x3c408286351272))) (q (q (w 0x164c2cb84b5093a 0x214a24ec2a10e2a 0xa0c0ac89ab0856 0x153c39087250462) (w 0x12744d9854d0422 0x19dc38887190b9a 0x164c29a82a101f6 0x15043e9449d8b2e)) (q (w 0x2ac101871d1072 0x53c26282370462 0x165c25a849d026e 0x41431a82a90b26) (w 0x6f442f449d8542 0x61c38f81bb1072 0x2ac058882509ee 0x95c12689390c6a)))))))) (q (q (q (q (q (q (q (w 0x7644b644d1896a 0x13dc266830d0636 0x134411c80f3010e 0x126438e41d984ae) (w 0x7f4390871305d6 0x251403980f10472 0x175c2e6871b03b2 0xa8408287150552)) (q (w 0x76627d84b5093a 0x126616e82e10721 0x134656380c508f6 0x11dc55d83311201) (w 0x153c409847a8a9f 0x13dc26885a70a96 0x414388871909fa 0x134615087170b1e))) (q (q (w 0x13dc38e8a8f0e3d 0xa0c15085d30b9a 0x14d426885410e4a 0x3ec33b81d90b1e) (w 0x4920ecc2a10e2e 0x3cc268c0dd01be 0x76411581570372 0xfa43918717093a)) (q (w 0x1f41f2871507d6 0x76615086570e22 0x251443480df0c01 0x8cc11b808b02ae) (w 0x76405a824307be 0x76603e82a107ca 0x127630786db0ed5 0x153e32d83e90e95)))) (q (q (q (w 0x8ca2abc2110461 0x206236dc3df1036 0x94c3b547d390d2 0x1f4c0ab8237004e) (w 0xfa407680dd01be 0x183c32e485387e2 0x55c11b802704a6 0x3b406e80df0c9e)) (q (w 0x94c307875c925f 0x239c0ab8237004e 0x41c497885301da 0xb0a429c1d900fa) (w 0xc344fb492f8366 0xe9c092496d87ba 0x1b2c1ef823700d6 0x2d4121886d0c02))) (q (q (w 0x1dd41f486648487 0x19a41f487789357 0x1ddc1b38166951f 0x59e31e877d0e9a) (w 0x153c3318a350ccd 0x59e4d5816707d2 0x18ec3b687f1022d 0xc7c0b3875d0cfa)) (q (w 0x34148819f009e 0xb0c0558219024a 0x6cc0db894f01e6 0x55c27e84f70372) (w 0x17642e6814f02b2 0x12d4525810301f2 0x90c24e889f02ca 0x41c1f2807d10a6))))) (q (q (q (q (w 0x150c22c416783b2 0x80c212899b0a82 0x8c405582111036 0x292c07c8167046e) (w 0x41c4298243093a 0x94c1f2807d03b2 0xf940838243093a 0x59e42981d900fa)) (q (w 0x6de15f88e3053d 0x7540e881411205 0x80c2a081b70586 0x14ca0ecc22d0422) (w 0xa4416142438c42 0x2d436d485383a2 0x1b4c361866f1496 0x41c36283f107d2))) (q (q (w 0x1f40b389470ca2 0x251a03ec2a907ca 0x184438a416781fe 0xc3c2cb872307ce) (w 0x55c01a82db0636 0x1c641f28237029e 0x1c8a01ac0a30e22 0xf0c1768593132e)) (q (w 0xd4065820f0776 0x8cc1f280fd01ea 0x2f43f587170146 0x1f4150816701fe) (w 0x1e7a01ac07d0202 0x260203ec6430902 0x165c24e416785d6 0x104c2c7420f87ca)))) (q (q (q (w 0xb7c24a82e50922 0xeee21584248637 0x26221e1c5eb0a11 0x117c370865187f2) (w 0x19be01c86e70dba 0x104a36dc2990b85 0x1212471c2db05c2 0xb4c311448585a6)) (q (w 0x260608380388c47 0xe2271c3c109c5 0x124c27845f38be6 0x265e2488a2689e3) (w 0xcca404c0b51011 0x178c3984333859e 0x13a61c284e8944f 0x1a9a4c6c5df1319))) (q (q (w 0x167c0f846a78022 0x237e2ef88de83e3 0x49a4a6c0b71299 0xb7c56441279212) (w 0x57e01c815e9213 0x26fa0cdc6010335 0x16940bd49bf8bd6 0x28d642089c282f7)) (q (w 0x26c2515c8991455 0x1456149b185ca 0x28461688a109587 0x2ab2564c5ed1631) (w 0xa8c2304aad929e 0x68e17281a288c3 0x208257fc89f15fd 0x178c2d84821827a)))))) (q (q (q (q (q (w 0x28b62f38a2c9633 0xf2a595c2a50355 0x179c2374b2d88be 0x240642089009663) (w 0x2bd2511c4051445 0xa943f24af5929e 0x22a643688a89673 0x1a9a45bc5df116d)) (q (w 0x116c46446a78282 0x26fe22e89be9193 0x2b3a22ec45d1171 0x17b423048b98bc6) (w 0x2b3e2f0811688c3 0x2ce2398c5ef0e61 0xd945704b398bda 0x2b0222dc45b05d6))) (q (q (w 0xa2458c4ae182ae 0x17340838a7a9677 0x29ee15380350bb2 0x1faa482c9050375) (w 0x40c3184a7b94f6 0x1b7c27b86ed06ce 0xaa435b87eb09fa 0xb0a153ca7b054e)) (q (w 0xb0a3f5c249051a 0x4c4124a7b8492 0x2ac4de4b3d801e 0x2d0627b8946937b) (w 0xf424f7c9ef01e5 0x1b125a1c5d90bae 0x40c083862f142a 0x1d74567876c8c5f)))) (q (q (q (w 0x22c58f4b458cfa 0x2d1e013823310d2 0x2d26127824914b5 0x17725a5c0870405) (w 0x226a2eec0350bb2 0x2cb25a6c203000a 0xbac3ce4b4f85d6 0xd43174b518eb6)) (q (w 0x18be5a084f50d82 0x2bfa360c2a909ee 0xbac5004b5382b2 0x8cc1088b4a9403) (w 0x3c411b4b4b81e6 0x2d5615382530372 0x40c428c8510d89 0x1b3c504ca0916af))) (q (q (w 0xd415485d916aa 0x2ac49f842496ab 0x2d2c27180b501da 0x1912271c2a704a6) (w 0x173423781d30fe2 0x2d3c3ae41d38bb2 0xe640e9874d0ee6 0x175c05a822d0a66)) (q (w 0x239a49fc2a7006a 0x55c49f80f303a6 0x6dc27d84fd0c46 0x864271854102be) (w 0x2d5415380350552 0x6de07c81070206 0x2d43558acd0825 0x2d4c2668237026e))))) (q (q (q (q (w 0x164418b84fb0c46 0x138c42886ce89c7 0x40c08381b71496 0xd415485d901fe) (w 0x1b0453f82a704a6 0x2cf426841b7854e 0x21460dc815701e6 0x1ac49fc08713dd)) (q (w 0x24e40ca81bb128a 0x8dc11c82571036 0x251c153821910a2 0x8da4f7c2a1036e) (w 0x21441534b5596a6 0x24fa5acc2a1128e 0x24fe4a2806b0116 0x6545ac82390376))) (q (q (w 0x2d5412682571272 0x251c15386c113de 0x9ca4f7c2a1036e 0xd8c4e442738ba6) (w 0xa0c33b80fb0e2e 0x80c56a872504e6 0x3340438183032e 0x24e449f80f30376)) (q (w 0x8e4126825703de 0xa9c01a85cd046e 0xaa441c86c10e3e 0x27bc15081b7128e) (w 0x6dc4a382a710a2 0x278438a41838542 0x1c6c0c18091016a 0x6dc4a3883909f6)))) (q (q (q (w 0xd415485d90bae 0x255a0c1c2a70542 0x55c058818913f2 0x37c06e88250012) (w 0x65e4a382a70542 0xd42ec85d713b1 0x251c27d871b05d6 0x6de15082a91072)) (q (w 0x3cc0dc893f0471 0x251c1538197036e 0x65c07942738542 0x9c05a82370372) (w 0x251c15382730e2a 0x9ce0c181978542 0x201e2eb85cd100d 0x18f44188a010eb9))) (q (q (w 0x20c602d82a90bb2 0x1914428c0351429 0x9cc08381030eee 0x24fe36084fd0eaa) (w 0x255e2ec85d713c1 0xd440381d30ef5 0x1dca0c1c1830d82 0x1b0401a818303a6)) (q (w 0x41c49f84fd09f6 0x60e139823b0206 0x8dc16180f11209 0x60e13982a70306) (w 0x74a403c5d702cd 0x1d720e9c6c1006a 0x175c0e9874d13c2 0x109a0e9c0350bb2))))))) (q (q (q (q (q (q (w 0x74c01a877315e2 0x13407986010122 0x60c03581bb0092 0x9cc15381070206) (w 0x42024c4fd09f6 0x13f43a64183937a 0x41c31e836703a7 0x18e24e4c2730206)) (q (w 0xd8c1b789d989fa 0x272613981031392 0x1ddc32284fd0fe1 0x40c08386c11392) (w 0x2ac4ba49c984e6 0x1ac268860092eb 0x55c05a886d168e 0x1242ee875d02b2))) (q (q (w 0x27241398107054e 0x239c07949e189fa 0x20c41758b430122 0xf142ee87730e9a) (w 0x55c0ac803513c2 0x24fc4e482a70092 0x9cc083810309fa 0x16449388ba8093)) (q (w 0xe4423d45dd801e 0xede16e82e1076e 0x9cc01a85d91411 0xaa402486c10d9e) (w 0x9ce256852c8093 0x2b92317c2a90c5d 0x2d5a360c049037a 0xa8435d80350bb2)))) (q (q (q (w 0x41c154862f0d9e 0x18be15482a10d76 0x1b3e0c481570249 0x20c615082a91071) (w 0xd8c41881d713b1 0x20c6317804906de 0x24fe31e81070c69 0xd9c41c810703a5)) (q (w 0x18bc15082a9127e 0x41438b41d39062 0x12415081d303ae 0x1d320e9c8310c5e) (w 0x8ca154c63d06ce 0x1e8a418c5910422 0x170241cc795096e 0x74c360493f8532))) (q (q (w 0x272624087728d83 0x1c00680110c2d 0x92412989d98f1e 0x1c924f0c17503a2) (w 0x2b0456a871d131a 0xa9c41281570162 0x6740cc81d3037a 0x27be150862f0092)) (q (w 0x6de38a81b701e5 0x27bc06f82a1004e 0x93449c862f128a 0xa840248175054e) (w 0x25ae4b580f293df 0x27bc05581b50366 0x1c8c31782a70092 0x12415382a113c2))))) (q (q (q (q (w 0x2ac55e41b58c5e 0x134405580f293c3 0x2cf40c481250362 0x1400486ce8363) (w 0x18040db41b18362 0x18bc03582a701be 0xa9c15081b10542 0x6c60da862f0092)) (q (w 0xd42ec89c90c81 0x7642718a4a836f 0x2c28081b30462 0x41c15380f30146) (w 0x1ac06f823d01f2 0x6d402481b10c5e 0x764237877a83b3 0xd42ec85cd020e))) (q (q (w 0x185a01ac1b103a6 0x1e3c0c186cf0012 0x2b7c076823683a7 0x1b3c16884fd0366) (w 0xd40e9889f0306 0x7540e881b5054e 0xd6024862f0362 0x2440c880910d9)) (q (w 0xd42b881968363 0x13ec08381b6832f 0x124317819703ae 0xd601a86c1096e) (w 0x1dda0cbc0270465 0x1d5442881b3820e 0x1c7c0eb864509fa 0x13dc01a80490542)))) (q (q (q (w 0x112c2e040358c5e 0x6d61dc83de8093 0x25020dbc9270b81 0x2a411941d383c2) (w 0xa8623c851683b3 0xa9e273855311dd 0x217a271cad11285 0xd9c4c64553896e)) (q (w 0x1e3429b87928c5f 0x15c0d246c18f1e 0x4aa276c4ed00af 0x123c003800d0022) (w 0x214600881249013 0x217e32383670ead 0x2506191840d08f5 0x250e12f81d50585))) (q (q (w 0x27c24e4c3c115b1 0x10d44df49ef874a 0x280629a88da93f3 0x28262ec85cd14e5) (w 0x264a539c28911bd 0xf7c1f1886d0616 0x24cc50785549327 0x15345754abd95d6)) (q (w 0x8c010823695cb 0xc4c18885968047 0x2be629b8af895e3 0x24ce55e819d1265) (w 0x59255ec0af0465 0xf9c23545b38b66 0x2d0e12f8590967b 0x20225a3c59b0a3d)))))) (q (q (q (q (q (w 0x2d0e2c88b4304b6 0x29525abc2891549 0x26043338657020a 0x17642e584f509fa) (w 0x10fc33684410c9a 0x3c41ae4a558072 0x17642e58b5696b3 0x2d6e23b803896af)) (q (w 0x2d760838b3b0cad 0xe42e8866b0a6e 0x41c5ab865696bf 0x18a45af89090cce) (w 0x19341d28669020a 0x19b421d82e70882 0x198421e841d087e 0x117c32e86590072))) (q (q (w 0x2d7e2158a550cb6 0x2d762c7853516b9 0x41c32b82891199 0x2d43298b5d0072) (w 0x2d7c1ee83df061a 0x1934173841d0cda 0x10ec21e843f0cba 0x295432d845f0882)) (q (w 0x196433085d10072 0x2c432746598856 0x1c30d48cd8156 0x29563c28011001a) (w 0x4400680070d35 0xd4138469b8e9e 0x2d7e01a86b896bb 0xd43fc4b61821a)))) (q (q (q (w 0x2d9623f817a96c7 0x1a6c00a8aa10d41 0xe4008800d000e 0x10ac23a854d07ca) (w 0x170c11e85910b2e 0x77428984f50a1e 0x15c44fa82c303ca 0x296c2ca8a54802b)) (q (w 0x7d42d1803509ee 0x21d447b895104ee 0x8f400888090d4e 0x5414682910ae2) (w 0x27d41188ab693eb 0x1a9c0088007024a 0x5042b8823d001a 0x27d600a828d0522))) (q (q (w 0x2ab2550c5410b21 0x16941384b678272 0x158c2d087f296d3 0x2db65b4870b16d7) (w 0x2dbe01a82ab0dad 0x2da45b78b6d0e09 0x2da65b784210732 0x6143858b6b0e09)) (q (w 0x2da6210839916d2 0x1bac458c5a31161 0x2dbc5b487a10e0e 0x33407680ef1696) (w 0x2bc45808b6116ce 0x16dc279851709ee 0x13d42c885350b72 0x2a840f0801504ee))))) (q (q (q (q (w 0x2d9e01c89f5098a 0x2d9a5b4c3b51469 0x16dc1504b678206 0x13145b385910b2e) (w 0x5600a89f503c2 0xa862c784730b79 0xa8424a854b1195 0x130c51e42a18a2e)) (q (w 0x50415084910b12 0x97c12d82910576 0x16242df42bb802a 0xb0423b851688e7) (w 0x5415d84730b86 0x152c2da8b048577 0x124c272840d0b1e 0x97c15d84e70282))) (q (q (w 0x2c2a160c01504b6 0xb042c484c3057a 0xaec24984e70282 0xaee00a825f04b6) (w 0x139c160c4f714b5 0x11ce00a825f04b6 0x13cc3018b6512a1 0x295443a860d08e6)) (q (w 0x343538011000e 0x124c26e84e71012 0x11ce00a825f04b6 0xaac2b58149043d) (w 0x21d447b8951043f 0x2adc11d81290c06 0x97c0a0880904a6 0x23da4fac01504b6)))) (q (q (q (w 0x28f64068875043e 0x20241298ab70476 0x1c0c00a825b04be 0x96c4fa80070f02) (w 0x25424fac01504be 0x27d40068781147a 0x20241298ab70476 0x27d600a825b04be)) (q (w 0x8ec10f88db0f19 0x1e044048253156e 0x12442c782e50826 0x254413082bb05be) (w 0x97c4fa8011092a 0xb04279801504b6 0xb0600a825f04b6 0xe4172c4f716c1))) (q (q (w 0x63c02b42bb8576 0x27d60fa870680af 0x1c1a51ec05d0ead 0x1e622d0c5a30b42) (w 0x242e48587051262 0x159c498c56b0f31 0x158c28e490b9216 0x1bbc37485a308fe)) (q (w 0xe6448586d70dd6 0x242e07984290122 0x296e5b7803f0086 0x69434f804d1215) (w 0x13cc5b781a714b6 0x40c07c805701be 0x77428b8337034e 0x8ec2df85350b12))))))))) (q (q (q (q (q (q (q (q (w 0xa4456a801504a6 0xaee15d84730582 0xcde0fa85670441 0x162636b81850dd5) (w 0xb0414882bb0b85 0x179c2ed42bb88e6 0x4400386a08583 0x180a239c771001a)) (q (w 0x1e040068011000e 0x23de00888f68d3f 0x1092485c0390bb5 0x296e1d2899b1326) (w 0x2ade18683170f65 0x2c2e18483110f65 0x20c094832712d9 0x27bc3d9852f0946))) (q (q (w 0xb9c19983c10d5e 0x253c52d898b156e 0xcce1d284251336 0x9ba357c0351065) (w 0x1534444426f806a 0x12433e48338b1a 0x15b43b440498eda 0x12442c7498b8ace)) (q (w 0xfc2414b67892a 0x1ee438f403f808a 0x17a43d4404592ca 0x40401c44838bda) (w 0x259609d89988f73 0x15e62e485790a09 0x10b6218842d0c11 0x532218c5190d55)))) (q (q (q (w 0x5e0d481ab002e 0x1bf20a6c14f0d39 0x8ec59c4999944e 0x7f450d853296d7) (w 0x15d62ba82b296db 0x15d62ba85cf0b61 0x176a5b8c4bd0b21 0x2dd62cf8b73806a)) (q (w 0x178c2cf80351215 0x1d8c2b58b7496ef 0x2dee46f876696f3 0x164a4ffc2e113fd) (w 0x160a5bec54504b6 0x177c4854b7f893a 0x13ec3b387630ad6 0x167c01a810709ee))) (q (q (w 0x1d9a5c0c6fd0dc2 0x19725c1c4f71592 0x118c5bb4b859612 0x15ac27d876296ef) (w 0x2dde38a86e116ee 0x2ddc3ae81011709 0x9ec2f186e1006a 0x28ca5bbc6fd0e2a)) (q (w 0x2e045bb4a338b3e 0xa5414b869c96ef 0x252601a89489703 0x2dcc5c3c5a50ec9) (w 0x2e2e28d847a9713 0x2a6a5c6c4e50819 0xebc29f4a9b8bde 0x14fe2d18b72875f))))) (q (q (q (q (w 0x20f25c7c4c10c41 0x10fc01c483d8342 0x2e4e2a0893a9723 0x1bf401a80f51709) (w 0x1d725cac7150dc2 0x2e545cbc5ef01f6 0x3ec5bf4b958e2a 0x14d42a0876b0fea)) (q (w 0x2dfe5bb876d0b82 0x168c01a80fb1215 0x8fc5bf87691316 0x2e5c37080f50cba) (w 0x1bf438a8b9504ee 0x22c601a88b09217 0x2dfe13c81cf1039 0x2dfc5cac4f70ecd))) (q (q (w 0x1c5437e890b0cfa 0x260a5bfc0fd0c76 0x2e1241ecb93107a 0x9e4370803516fe) (w 0x1c5437e890b0cfa 0x2dfe2a085c09217 0x1c545c2c5ed1729 0x7d4137490b9216)) (q (w 0x1d942b58a649727 0xd401c84fb0ec6 0x1db421f86fd0dc2 0x1c545c2890b16ee) (w 0x2e162da858e9217 0x2dca5cac49d0901 0x2cbc2364b978b4a 0x3fc5ca863a965f)))) (q (q (q (w 0x1d9c3ae80390206 0x242c083890b09ee 0x1d8c2608aa0972b 0x97c5c4856b1316) (w 0x17ac14682910d3a 0x2dca5c4c2bb0ece 0xaec3b3898b0bd6 0x2e245bf87690b46)) (q (w 0x2e5437080390eba 0x1bf45bb876d1216 0x2e66148869c9713 0x2e2648581071711) (w 0x1d742f58103165d 0x41c15d87670072 0x242c5ca8b890856 0x289a485cb770eda))) (q (q (w 0x8741364b2f838e 0x13cc3b3421d8352 0x294a5c4c76316ef 0xd410e4a53806a) (w 0x2de62f18b78843b 0x28ce01a8a330ed9 0x2e5613d859f0439 0x6145ca81c71711)) (q (w 0x2de424b8a330eca 0x1b0c37086fd0072 0x28ce38a876d1216 0x7145bcc1050c75) (w 0x8fc080865c9713 0x28cc5c482b1172b 0x242c36186e10e2a 0x9b2158c6fd0eda)))))) (q (q (q (q (q (w 0x2e6e0fa8a33806a 0x1bf25cec98b0bb5 0x1d742f0803916ea 0x2dec3b24b758eda) (w 0x19f4141843509e6 0x1b842b5876301f2 0x1db43ae82b10dfa 0xd7c4c64b7596ea)) (q (w 0xac40838b7496f7 0x2dd62f78b728563 0x1d7401c8b870ad6 0x2e7e37e86e10e2a) (w 0xe45d0cb730df9 0x2e1c3ae85ef1747 0x2e9637e87150fea 0x61410e81c716ed))) (q (q (w 0x1d8c3708b730eca 0x1b0c01c875d0bde 0x148a10ec6fd1216 0x8721d7c51f075e) (w 0x1c5437e8b9f170e 0x2dde2258b7e843b 0x17bc01c8035173a 0x9e433e82770eba)) (q (w 0x1242a08768973f 0x9e45d28b9f0b46 0x1bf438a821d04ee 0x12615885a70dc2) (w 0x2e8a10ec28d1731 0x1d743b585e70fea 0x2e665c386fc8feb 0x294c3704b9f8fea)))) (q (q (q (w 0x294e15d87670bd6 0x8745a1c4c11685 0x13740bd421d8522 0x87623e821d15aa) (w 0x1d942a0876310ea 0x8762a0821c974b 0x1d940c280350679 0x2e9448586c30dfa)) (q (w 0xe43ae804914a6 0x1bf448586c30562 0x1bf401a8b9d173e 0x1d9c2f580390dc2) (w 0x1241588b9f0576 0x294e37e8b870eba 0xe401a82c10ed5 0x7fa160c56b0eba))) (q (q (w 0x14ac09d8b9d8116 0x176a5cfc4ef10ea 0xb0415d87670bd6 0xe415886fd006a) (w 0x1b842b580490eba 0xcec10e8b9e8583 0x150456a8b7f0eca 0x9dc48586c30dfa)) (q (w 0x12415882bb14a6 0x87616087630fea 0xaec3b385eb1745 0x1d7402482b10fea) (w 0x12410e898a8093 0x12637e8b870dc2 0x19f210ec5e916e5 0x9dc13c8b7f08a6))))) (q (q (q (q (w 0x9e407d867c8563 0x2e2401a82ae8583 0x1c545ca82c10d86 0x12448586e10dfa) (w 0x14ac1d581fe855f 0x114e13b88b08677 0x1260248107055d 0xabe12682570d39)) (q (w 0x22d216ac2d50bf1 0x2c6a34ec5ef04f6 0x22d43b347f5870a 0x9b403d81f69217) (w 0x6fc159803504e2 0x1d940c28a270382 0xd43af84f70d86 0x167c3ae85ef0436))) (q (q (w 0x146437e876d04f6 0x2cbc361407b8092 0xd8c07b8b44837f 0x13f45c1874b0c76) (w 0x1bf43b6875d0072 0x1db40df807b0ece 0x1ee03d87670dfa 0x2ac20dfcab10ec5)) (q (w 0x9b62f781f7806a 0x6fa138c89d16e5 0x17bc01c803509f6 0x1d8a0dfc7690eba) (w 0xe43b384f304da 0x1b0c59787690eba 0x1ec3b686fd037e 0x844514407b8e2a)))) (q (q (q (w 0x207437e41bf95fe 0x85c10985be84db 0x5360a686aa8ebf 0x1af2529c55b0ed1) (w 0x16942f78b1b806a 0xc5c0bc4b458dfa 0x11520bcc85b1542 0x216c5508b7f062e)) (q (w 0x2e0e25f81b688ab 0x164a558cab10ed1 0x2b4c2a684cd062e 0x15341068aea970f) (w 0x7ec5544b958276 0x17bc01c8b1a973f 0x277c2e14ba38eba 0x2ac601a8ab0974b))) (q (q (w 0x207413c867d16ee 0x2dde3b381c70ec6 0x165a0f6c1ed0d55 0x2e9e12c84bf081e) (w 0x2ea636184fb1689 0x2d14485c4f31215 0x2d162f786fd1752 0x17432e81090c75)) (q (w 0xd415b87f9048e 0x16945d141098dfa 0x71c0844ba38dfa 0x13cc27c87670e96) (w 0x9e433e8ba91746 0x17bc37e876b168a 0x42601c875d0eca 0xc5c4eb84dd1449))))))) (q (q (q (q (q (q (w 0x1aac42d8aa1096a 0x2e0414a8257029e 0x1d9c024872b0ec2 0x1d942d28b74968b) (w 0x1d7438a80390dfa 0x26fe21589be96eb 0x2d145ba889d107a 0x13f43a587630e56)) (q (w 0x1d7403d810909f6 0x2d1627b87670e2a 0x1d8c37e85ef1561 0x2ac44df8b7e9563) (w 0x13f43b3874b168a 0xe43ae84f709f6 0x2ac638a807b0212 0x9dc01a833d10e9))) (q (q (w 0x17bc3b1862104e2 0x1b0c0c281090b4a 0x1ec3b286fd1562 0x242c38a80390eba) (w 0x2ac436185ef04ee 0xcf638a875d0dfa 0x23bc28582af1541 0x2ddc138854115aa)) (q (w 0x1bf42d280490ec6 0x15340f642718eca 0x11544df81c70b82 0x1f9413c823b0cfa) (w 0x1d9c3a581c7056a 0xcf413884f309f2 0x42455886c3030a 0xd439587610eca)))) (q (q (q (w 0x17bc01c80490dfa 0x1ee03d87150eba 0x42610682130461 0x7b63b689990e29) (w 0x21e2138c1fd15c5 0x1394273840d055e 0x1aaa19ec72b0ec2 0xabc0a648ef829e)) (q (w 0x50c355414d8092 0x73c5bc42af835a 0x2666082899c9217 0x13dc3618b89144d) (w 0x1bf438a876d00f6 0x1d9c48581ec937f 0x7b603d8715137e 0x1d9c2f6894916ed))) (q (q (w 0x1d942d286bc9293 0x17a401a84fb137f 0x13cc4df4ab18ed6 0x17a437e8035137f) (w 0x169410e4ae38ed6 0x15e415b421d8dfa 0x9dc2e184dd043a 0x2b8c3b38765116a)) (q (w 0x1bf401a8ab10d86 0x17a40f6807b087e 0x1d9a10ec7150ed6 0x2ac436181c7137e) (w 0xd43b585e9043a 0x2aea10ec7150dfa 0x1da42a5847f09b6 0x260c2de85a5030a))))) (q (q (q (q (w 0xcf436187630eca 0x12437e84f709e6 0x17b413644db887e 0x2404275814c84db) (w 0x26dc2e1854b0a9a 0x13f413682770562 0x1d9c21f87150dfa 0x1ec0f6821d09b6)) (q (w 0x1fe402e8b78829b 0x1d944a484f90e96 0xd426d814d0d86 0x7b403d87150dfa) (w 0x161c23d414d843a 0xcf415085bd0a22 0x20f45bf426d8e56 0x1d942d28ba1113a))) (q (q (w 0x1b0c27d81110ec6 0x17b40e781c70c76 0x5340de826d0ece 0x1bf4395843f043a) (w 0x7b403d87150092 0x53602e8b2a8223 0x4442e582c11039 0x7b603d86fd0e2a)) (q (w 0x1d9a10ec4f71331 0x4440f6821d1216 0x1eb203dc07b0e2a 0x244a088c55f0aca) (w 0x14d458c41ed838a 0xb9c2648596843b 0x18e41b1864484db 0x10d450442a18fe2)))) (q (q (q (w 0xb062ce87748563 0x1ba219ec5df0eed 0x104a26dc56d0ad2 0x164c2c883bd062e) (w 0x23d453886528af3 0x23d44bb86568d87 0x1fe624985be8fe3 0x9762a6825d0b25)) (q (w 0x78e0ef81e30d4d 0x1e323f2c2410fc9 0x1e3447b483d9132 0x23d60e389fa916b) (w 0x53247bc2a108dd 0x17431a414d838a 0xa243d5490b8e26 0x10bc30549498d0e))) (q (q (w 0x17bc38a442f8866 0x7bc13744338eba 0x25de0aa86aa8c17 0x134a4ccc9e30ce9) (w 0x10d434444d389ca 0x27ee13b81a4937f 0x28263d5859f0e11 0x1c22538c54b0b25)) (q (w 0x23fc3d149e793ce 0x2ac62ad875691ff 0x1f92571c2790c55 0x52431347e58bd2) (w 0x444529876a8c4f 0x18840ae812a8223 0x9041f3858494a7 0x137c3aa4b458bde)))))) (q (q (q (q (q (w 0x15ac3704b758ea6 0x185226dc4db0ec6 0x2dde00680070022 0x22743b185650f31) (w 0xad615282b4913b 0x3400380110c25 0x9b64d8826c8023 0x16425bcc5450b21)) (q (w 0x158c37445258a4a 0x24c437746e98ace 0x169452a49318dd2 0x1e825c0c95114ab) (w 0x2e262d0870b0b4a 0x2e863d6821f0e19 0x1e8a5d1c291054d 0x2ea63d2879f0576))) (q (q (w 0x2eae3ca845b0c85 0x2eb6382845b0c65 0x1d4a5d5cbab0b4a 0x20225d7c6fb0b4a) (w 0x1e8a5d8c291051a 0x1e8a5d9c70d030a 0x2baa5dac70d0b4a 0x1c1a5dbc13b051a)) (q (w 0x16743874bb98b3e 0x17843d54bbb8b4a 0x16943754bbd8bd6 0x6143cf4bbf8dae) (w 0xaa44c64bc18e12 0x2f1605182369787 0x2f1e09b813b03d1 0x18e20b0c1610e11)))) (q (q (q (w 0x1eba5e4c7550392 0x1c2a5e5c5a30b3e 0x166e5e5870f0b36 0x2f2e36b85610e19) (w 0x2baa5e6c55f0eb1 0x8da5e7c13b0a92 0x7741614bd1817e 0x463c4801097a7)) (q (w 0x1d625eac2eb0f2d 0x1c325ebc65b07e2 0xfc43144bd987e2 0x11b45eb83650c92) (w 0xfc43d84bdb88d6 0x2f6432a4bdd8cda 0x2f7e21a868a97b3 0x2f863d584350d0d))) (q (q (w 0x2f8e33683e90ed9 0x1f225efcbdf0f61 0x11ac2368bd706c6 0x2f343a547c988c6) (w 0x1db42b4879c979b 0x2f961f4866297af 0x1ea25f3cb750eb5 0x1aaa5f4c7670abe)) (q (w 0x8f43534beb8212 0x2ee65dd8bb897db 0x2ec45f7c6a710e9 0x15045bf880f051a) (w 0x216c18b89a697e3 0x132420949a79542 0x2fce550885b159a 0x2ec45664bf58c42))))) (q (q (q (q (w 0x15e418b8b7f0826 0x2ec62a08aa110b6 0x2fde3cf85a50e11 0x176a5d1c13b1745) (w 0x2ee43d24bf98b36 0x2eee2ed8bb99776 0x2fee38285a50f29 0x8dc1f1802b163d)) (q (w 0x2214256853297fb 0x1496250852497ff 0x30060b284a50f65 0x161c11683d90965) (w 0x2ffc29288db1802 0xefc4fb4525874a 0x28d25ffc7ff05ba 0x300e3ff82e10782))) (q (q (w 0x1642298c3bf0a61 0x15743864c059036 0xc641f04c078e0a 0x105a00fc037003e) (w 0x12b4310403785c2 0x156c2ae87988633 0x26fe4df87ae9813 0x1aba605c5630f59)) (q (w 0x156c3244c0d8ac6 0x94c41885b2981f 0x1c3c0c287a49063 0x1e6c60687a89823) (w 0x303638687b10f5a 0x2cda609ca850eb1 0x30563598ac10056 0x1e6a4bbc13712ed)))) (q (q (q (w 0x176c605cc091816 0x30662ad87a8982f 0x1e5a558cab10eb1 0x158c3ab4c1b8ac6) (w 0xbdc1f04c1d8ea2 0x2f4e1488bd2983f 0x308635380071075 0x2142611c3a517f9)) (q (w 0x21460068141000e 0x129c5d88525046d 0x2baa292caa10982 0x69c27f437386e6) (w 0xf8c185841695d7 0x150457f441787be 0x1c3453b8704984b 0xd141d2841694ef))) (q (q (w 0x309e4058236868b 0x155427583b91469 0x80a614c5c10b86 0x5cc44d8a0b000a) (w 0x5942c9854d0d56 0x24440da855482cb 0x30ae1298524836b 0x29fa616c19d03d1)) (q (w 0x1aaa617cbc70432 0x226a618c89f1452 0x166c60b4c338056 0x282c5a686aa986b) (w 0x19542d28664969b 0x216c6128bd0986f 0x249c5f84bd184a2 0x12fc250852b05a2)))))))) (q (q (q (q (q (q (q (w 0x2a842a08bd10982 0x56128801504a2 0x1d925bbc68116ed 0x30125e8c7950ad2) (w 0x11641738a350986 0x253c098804f064a 0x2c407880ed135a 0x2342027c89f14be)) (q (w 0x19043a889ad80ba 0x26b43a54bf18e0a 0x2fc42b486fd0c76 0x50c02782368c77) (w 0x18842318bd10c76 0x6540cf81a705f6 0x13e27a81dd14fe 0x176a0cfc0b51845))) (q (q (w 0x2fb427a819f009e 0x3e417d81fb0ae2 0x13e27981a71772 0x13c27a819f0d79) (w 0x23ea027cbb909e6 0xfa450a463b826a 0x13d40cf86fb0dfa 0x195401a8633006a)) (q (w 0x7ec31d804f006a 0x69c27980f905f6 0x2c4f08a7c809f 0xc9c195419f8406) (w 0x156c4df463b859e 0x23ee5ed85db17be 0x1c3c33a8afd0e19 0x16424dfc0350caa)))) (q (q (q (w 0x83416182110a26 0x3e417d88fd169a 0x26fc61a48fd834e 0x13cc02780f911fa) (w 0x23f627c88f6809f 0x26fe33383e90ecd 0x206c07683bb08d9 0x83c2538231046e)) (q (w 0xf942c98c0108c6 0x13c27c82a111ee 0x18ac1b78686841f 0x26ae4d587648777) (w 0xf9424e80b5184d 0x118c10784f911ee 0x119c384420f809e 0xd438786330cea))) (q (q (w 0x1e5c2b4876688cf 0x1a0c2b4867c93c3 0x1bf45d686fa942b 0x45e08b8a1495fb) (w 0x2eb632a83e90df9 0x2bf208bc1170bb5 0x278c1dd4bdf806a 0x1fa43d54bf188de)) (q (w 0x29d431947e98c96 0x1fa65f887e894eb 0x45c232890f0775 0x2f8c5d685930a6a) (w 0x45e5dc87e907ca 0x206c40282751135 0x45c05a823715fe 0xbec0fd804f15d6))))) (q (q (q (q (w 0x45e10781a701f2 0x9d6231849d0fd1 0x2ee43d887d70f39 0x11961f289a88777) (w 0x9d405a83bb17e2 0x83c07c804f022e 0x45e02780f908ce 0xbec5e3820d0585)) (q (w 0x1642107cc171862 0x1c2217dc5b3185e 0x1c3c31986750562 0x129c35542b1806a) (w 0x1fa41f28593185e 0x13c07c81a705f6 0xdbc59842fb822e 0x2fc432587b10f56))) (q (q (w 0xf8417b8bda8777 0x257c24e8435016a 0xbec1dd83e517ba 0x83c02780f908c6) (w 0x45c2cd80f90562 0x622027c1a7009e 0x13a08bc32b02ba 0x1952027c0ff0206)) (q (w 0x94c271420f94ee 0x3e43f442b1809e 0x94c1288463093a 0xac43f442fb809e) (w 0x118c05a8229093a 0x13c12880f904a6 0x105c25785308563 0x276c30a43bb87c6)))) (q (q (q (w 0x7f432786171046 0x69c279889b0472 0x94407c824f04a6 0x20ea21ac2b1009e) (w 0xea410482390776 0x10d417d886903fa 0x94c1288463034e 0x1c3a1ddc2b1009e)) (q (w 0x1fbc5dd80351332 0x94c231849d09e6 0x10d6027825101f2 0x236c1d284f517fd) (w 0x10d427984678c42 0x13c12983bb001e 0x37c44c8a5a886b 0xac417d84af874a))) (q (q (w 0x12ca158c4350776 0xbf4164817d0a52 0x8e427982fb158a 0xac4058804f02ba) (w 0x1fbc5ef85da85f7 0x245dc84f508ce 0x236c4028c028777 0xeec13a8621074a)) (q (w 0x94415880b105f6 0x40c07c804f04a6 0x1c2c3e6870c84eb 0xac601a86550e1e) (w 0x23ea17dc04700e9 0x8ec158859b09f2 0x944129827501f2 0xac45fc43bb809e)))))) (q (q (q (q (q (w 0xeec605823b04a2 0x40c027825304ea 0x192402e8758809f 0xac651e864684eb) (w 0x1120cbc0b5032d 0x28c4664045834e 0xcce24883328777 0x20da0d8c00f0361)) (q (w 0xaec5d1443588be 0x12462af88ae88cf 0x1f0a0bfc5e502fd 0x15845a244e3854a) (w 0x16562d285948a63 0x2b5a226c44d13d1 0x4ec153459b85be 0xede1da83b6854f))) (q (q (w 0x1f920f6c2a503d9 0x15a451b45b38556 0x160e2f385828f87 0x23123e6c2a31225) (w 0x15742c241218242 0x1fa644f8a288fcb 0x6fa2bac5c90ae9 0x4c0d841bf913e)) (q (w 0xcde01a83368363 0x11322cac0350b29 0xc442cd444d8a8e 0x20de2f688f48b37) (w 0x2a6a0f6c5e903d9 0x17a43e648af806a 0x15d62eb85748f9b 0x18321cac2dd0729)))) (q (q (q (w 0x186c3098823117a 0x3408b48bd8c2e 0x23165e38932801b 0x10ac466c4f51201) (w 0x68c5d284e508d6 0x127408181a7118a 0x13c161846301fe 0x10ac2aa85c0918b)) (q (w 0x2aaa0d1c46b0346 0x11bc150882b09de 0x1556235842b084a 0x2dcc27984f515f9) (w 0xa442aa8b890222 0x118c07f849d118a 0xd5a2aac04f0206 0xa9c4a84357806a))) (q (q (w 0x92415e81a2854f 0x3fc24e804f0aaa 0x11fc3d641a388c6 0xd5c2ed417b82f6) (w 0x40c0888b8906af 0x155623180ff093a 0x3b409b80dd1669 0x210c00348c58346)) (q (w 0x8bc235889b0856 0x1544466422f8406 0x11ac21585c1126a 0x374279822f051a) (w 0x3b423180ff093a 0x15545e981a70346 0xa9a0d1c8c5009e 0x93c12482bd16e6))))) (q (q (q (q (w 0x13c2aa8b890346 0x1acc31d41a38222 0x13fc2688427084a 0x29fc20985b905ae) (w 0x5940b681530a96 0x4dc4bb86ab15fe 0xaec07f825308c6 0x5040c1800c82cb)) (q (w 0xaec08188fc801b 0x94c0d38165169a 0x26aa0a0c04f0346 0x5045d6803512e2) (w 0x3414882c3037a 0x118c3558b4d0286 0x59407f8253113e 0x360d3804f0346))) (q (q (w 0x5061468bc714f5 0xaec0d38103001a 0x29d2006c04f0346 0x118c07f849d1636) (w 0x169403e41658206 0x12740818a7502ca 0x40c47e846301fe 0x1f623180ff093a)) (q (w 0x1d4a0b2c1c916c5 0x2c6c2d28b991756 0x40c27984f515fa 0x2fd45d8407d80fa) (w 0x1f412981838a4a 0x13c006846301fe 0x40c6058356801b 0x274453e407d9712)))) (q (q (q (w 0x80c00580870116 0x40c47e807c8347 0x68c405823880fb 0xf841ef8c151586) (w 0x6c405a807d07ca 0x340818141078a 0xd1203ec1a7009e 0x118c07f80b50c42)) (q (w 0x23f4027800d00fa 0x2d403e84650206 0x1b945fe407d801a 0x1fe461041a38466) (w 0x6d40d1824f057a 0x8cc2878374836b 0x6d4124828d14f6 0x18841a284f508ce))) (q (q (w 0x2d403e80ff08c6 0x13cc0d3804f001a 0xd6c53e407d80fa 0x2c043808b0c02) (w 0xf140d88203000a 0x50405a82530466 0x30920dac1030576 0xaec11b81b50a4a)) (q (w 0x69c07f807d04a6 0x3405a804f08c6 0x13e5b986fe801b 0x14fc37f407d9772) (w 0x29943ba41b58ef2 0x213c37f8035045f 0x1df2153c00d020e 0x167433242c18582))))))) (q (q (q (q (w 0x72431743458cda 0x6d600681b486af 0x60a03ec00d00f9 0x227c0da807d002a) (w 0x2f0a03ec2a704a6 0x1ddc3da818389f2 0x69c3ba810309e6 0x5461541b58efa)) (q (w 0x15a43bc8773036a 0x343ae807d0aca 0x561538253113e 0x190a03ec2d10a55) (w 0x6d60c28bc10392 0x5fa00ac1070029 0x2dcc38442a789be 0xdd65b9870e86b7))) (q (q (w 0x1992232cb270df9 0x6ea1f5c76507d6 0x7dc386452581e2 0x252a29fc7ad0f36) (w 0xf9c37f4551806a 0xd42a885558dfa 0x1b965b9870c8c5f 0x1c3c38482a70e09)) (q (w 0x1fe65b986fd8e0e 0x1bea2bfc3e70afd 0x137c37f89d709fa 0xd438387090e1e) (w 0x1c2438284b7020e 0x545b080350e1a 0xdb61b68608909f 0x1fbc5dc884f0bb5)))) (q (q (w 0x1df41f3876c8c13 0x2d8427d8608909f 0x541724609802a 0x1ed43bb40158c12) (w 0x2d1a172c103020e 0x2d3229bc53708fe 0x1fe2304c6ab02da 0x14fc0de8c0b1772)) (q (w 0x1c2457c87068ff3 0x2ee42ed80350e16 0xdd244dc2771816 0x14fa462cc0b1772) (w 0x1fe416188c51136 0xa7f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,1026919682631073927),(6,7121267441558950232111),(8,1080962878159519856),(10,76171477184658633355427934),(11,727939572995843260595935985704),(12,807167736690843351689300885576),(15,64986588856281901023961222),(17,101167351849095),(19,14429921343),(26,516155),(27,9150593986187239162008),(28,1835103),(29,14352192925980401221638),(31,584376614251204040031361687691),(34,1080969473349263407),(36,14362787926),(39,8264717872852311474270),(42,9334975834338937225364),(43,4787153802823830214726680507973770),(44,76473524235177996792119450),(50,7933036814230610911367),(59,12885680192),(61,14362869846),(62,134156727894211),(77,10268860558),(92,8301998703555248275590),(94,12416393279),(97,594269251760900024081905549337),(98,76171514204269013838266580),(99,833262149740863630),(100,55919534564749182701256838),(117,783705505234690097),(132,103916131229862),(134,95663820357678),(136,136355683942519),(139,8523269561548874596490),(144,2028404386284037923462673126735878),(145,106994436554917855330123818),(146,873790146729820294),(147,819754099772031039),(148,873796743799586950),(149,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873793445264703622),(153,873797843311214726),(160,76473413397076021429518480),(166,355820107844632593),(175,9298240000218438680622),(176,1080943079298834479),(177,1089992620221554834),(178,4169446078257234583566),(179,35667112144808293027143702),(187,4612230989720588845085),(188,76473745663680668939780273),(189,614091403925340326695868522543),(190,131957033476281),(191,544997684567400496),(193,571996003308969411548539519024),(196,873799495061913738),(197,968389380350853254),(198,11544125578),(199,11678343306),(203,118209782366271),(205,824243403734728790),(207,40213325529248409982196393638733414534),(209,599232500181779688614419398806),(216,13087727702),(217,131954348261472),(218,8855085706165807865899),(219,9335151504963860447420),(223,623997044361407791257462661287),(233,1085473625686335657),(236,968375087236792473),(241,8892357563211104788625),(245,1080969475564880016),(246,544971292731105297),(248,562982392705753130),(251,576523981135003707),(255,100067639189650),(256,133053122248883),(257,133052988022930),(258,1139547609419415733),(260,1094493471136735379),(263,74962256289173873105518648),(270,9039467613147485446204),(271,4243215040154167599151),(273,797171222059499558),(279,67704568796379642325352507),(286,15369437304),(289,133606099534002),(293,7932933218243229982855),(302,1139547609419391129),(305,1121523315305160857),(309,3505273222910215340057),(310,42041886280970014250817021570335572137),(311,549472143847866394),(312,133605830877331),(313,1099011915244781735),(314,9150512881256066572303),(319,38688024583653331476652049),(333,138551351550108),(334,138555109933185),(336,1080977169931051089),(339,4612231016111888195632),(340,8265069165717538734161),(343,599218596354145338991917260814),(344,8929151952371149299727),(346,576496490458251311),(349,139104932995265),(352,138553498493024),(356,1040449725516931207),(362,163355310700935027896652610293898863460406),(370,1080970025118728241),(374,118761685926041),(381,7600972884759867940998),(383,1035941177416278150),(384,1035945575462789254),(385,1035945575865442438),(386,1094493471136465043),(396,1859751),(397,1121522216330772632),(404,113263389532298),(405,7158165463545855164550),(409,133606300901530),(411,517946396499173398),(413,9003105606936741445811),(414,1080987064529297504),(417,8486470663288824971407),(418,138548666654744),(422,7969961829225159319755),(425,7084382990303103352984),(426,75264635363109006095352008),(427,4612194984014454841361),(428,1049465171377447046),(429,8855013683211017257054),(436,103916064104594),(438,1002765587665289297588407255057),(441,1139544862250991793),(442,9297735542079826608222),(444,1139543211977146575),(449,8412728724089973784721),(452,9335115476166841483452),(457,1080987069898670224),(458,1008923428546789520),(459,73148498413213370851410063),(461,100616656593031),(465,120960574505107),(470,1089988771796639890),(471,7545363418564829420328417107542066),(473,1121529913046376658),(475,8855450582408893153424),(477,100615448510488),(481,508963939007725616),(484,35063091947850996377903154),(501,963853891262038105),(507,8412692696941886718105),(512,139103590416540),(515,8412728726838417309849),(516,9187505488733100589209),(518,9187505493132019597506),(523,74961665925842512922214550),(526,8412728726839155589314),(534,122408351372412926619615298),(535,123314123386407213708361757),(536,828762948831068275),(537,1008923977161121878),(538,463918595744325646),(540,307039356319737415769300418588),(546,1026942224498704541),(548,127008090284167),(550,9335147007962980720844),(551,8855450584058294812829),(553,851243555451494426),(554,626472924476817976968210743453),(555,139104060383445),(557,3800466176182080364561),(558,62128917250127),(560,508942495712141337),(562,1117010365533331514),(563,1139543762806513837),(568,1859783),(569,1008905284121591904),(576,508960090515767313),(577,136355549028417),(578,1982691),(579,125903880405126),(582,1035947225669755014),(584,4722911482202070384665),(588,1080981022584717456),(589,14161174670),(590,1117015867252736089),(591,9187577545776375971992),(599,133605092409483),(600,32342270911882144547913745),(613,1117024664621465768),(614,1080992019110232232),(615,1117020816129196200),(616,106663836344454),(617,76473745654669620723523789),(621,126458199982199),(625,576496490189807633),(628,1085495067303846033),(630,41875550150666088433361839619449159818),(631,131957301805228),(632,138554371711148),(650,1135041812513890484),(653,8412728724089973891266),(656,9039454100151123722290),(658,792729753094504599),(664,4464580493531110973495),(667,37783396506510984550866994),(669,563016481123033141),(670,4612113896129807228953),(671,5111781311528574055225532460564574),(679,7896134288640320413774),(680,8855446040868261920831),(681,38690090848697359345778705),(682,1008923972396064826),(683,1103483076057931942),(684,1135043461982617780),(695,123314861355260900778098742),(698,4612231019409416134716),(700,75264635291046463315312792),(703,4464634545523806445655),(704,37783396492999085888364600),(705,4464643554371925901368),(708,100059182391339),(710,138553499058305),(714,481918149437308975),(717,1135044011537080521),(720,1007731),(729,544997681681326127),(750,9335147001364232749195),(760,14351864145614343323654),(761,13893132383),(762,14315123789751604543522),(763,15089887040847405711394),(764,120897009716031642428686390),(765,3187043),(766,120960171851915),(767,3350823),(768,118209782169742),(769,1035908187906162790),(770,623997044361353740367232049351),(771,3285319),(772,73148498417721920294625454),(773,806211407535628314),(774,1089951383434608754),(775,1117015863091470423),(776,8412683683694915371161),(777,1080944184179867760),(778,702641815480746012),(779,1116972981198831736),(780,4722929468561355571229),(781,80273610948714),(783,66498853124626031253307535),(784,1884387),(785,1859759),(786,136355885244595),(787,4464575972337149952047),(790,4612167936026263920666),(791,72543814282072265576923199),(795,4464621029226963206169),(797,7637866378407462453382),(807,684627416971264024),(808,8412728729038313152706),(812,121506236194840),(823,8154438261760695328822),(824,75264598406562216347639958),(828,101716839293074),(839,783706608773414958),(840,819735405792378934),(842,80273610948666),(843,563009333425307708),(844,1094498417932353582),(845,927840490828922958),(846,4612194978515957276719),(847,1035926881885814886),(848,1008886590141939808),(849,824256598411174023),(851,1026919683100868776),(853,1089972277175812262),(855,563014832191422523),(856,4612194984014522081328),(857,1035943925054292115),(858,1135006073687965820),(862,74961887282221612415041598),(864,1135043461781430389),(865,1116992773347090489),(867,133605428011155),(869,118209245298823),(870,1859791),(871,7158165463547801387146),(877,76473265944725569427308700),(882,9150161588390504349790),(884,126456051982451),(894,9298240003512140775472),(920,563003284097818672),(943,139104060121269),(951,16980197533),(985,133605160050886),(986,8264925050529462878257),(987,8523422700980447428758),(988,1253471),(989,508960089509019718),(990,1026942225639678146),(991,544997684231815238),(992,37782879894063338901184538),(993,468430992672743503),(994,1040432681274695830),(995,9150621011629736509529),(996,614090802635468669987398074460),(997,4722875425365827190801),(998,66524816007216),(999,4722911454162846089241),(1000,508963937799643153),(1001,6752183951195412414550),(1002,8855473062466563088465),(1003,4722915988551550877758),(1004,133605831123122),(1005,752166015937077346),(1006,100617260548153),(1007,8412670175645416308881),(1008,1094475876802936979),(1009,3800308532600855978026),(1010,4722911475606074622008),(1011,8855139778499468304443),(1012,623997044361407791257462669479),(1013,1139516820879220912),(1014,126458199482487),(1015,136354878636151),(1016,1116998270905163831),(1017,36876591452328371157786706),(1018,8892357580805304238225),(1019,136354878374007),(1021,11677474879),(1022,10402971706),(1023,1135043461982617785),(1024,4169256928722152669222),(1025,118211527385238),(1026,968389382498336903),(1027,31133418919791602168225814),(1028,124806650757288),(1029,1040450275608158358),(1030,101717040849042),(1031,139104597278893),(1032,4722929468561355661368),(1033,995401079087431744),(1034,1121523864993988761),(1035,1139547611231568050),(1036,963850593868234838),(1037,16443400371),(1038,576496490458341424),(1039,123158188269626),(1040,76473561164692741804105885),(1041,1134987379708313724),(1042,864771402066083904),(1043,9335079445721964413122),(1044,14765605015),(1045,139102114128026),(1046,4464404833902310916125),(1047,544987786076618777),(1048,76171514204269011489185942),(1049,1103505066894467201),(1050,3948031106177258872846),(1051,4169450602749730758703),(1052,1117019159009247337),(1053,8486326530506415587462),(1054,15369650290),(1055,9039481123398356762680),(1056,1802435),(1057,16980418780),(1058,9335079443522337177794),(1059,9150593984536427307062),(1060,9187573042176412975271),(1061,118209782177926),(1062,113811198787734),(1063,9298167937122211668057),(1064,1026919682631073959),(1065,1139516820946280621),(1066,16980418748),(1067,136353804116026),(1068,14765154446),(1069,1139547611231617208),(1070,16309330098),(1071,8929151952371149840465),(1072,118761685434515),(1073,1026944424931295426),(1074,601702334265841999153923293240),(1075,1139544861244334261),(1076,7932924192900087103622),(1077,96217603424395),(1078,14430003350),(1079,1117025761380720704),(1080,1117015865104982112),(1081,1085473625686343855),(1082,1139547611231699122),(1083,136352327803005),(1084,76473745654665222408388792),(1085,1117010363989803073),(1086,9298172437973059895374),(1087,9298028305192797995054),(1088,1139547611231748312),(1089,136352327802993),(1090,1121502422369714342),(1091,136355549806721),(1092,136354475802753),(1093,1117015865105063990),(1094,120960373612683),(1095,1134992872366907451),(1096,1035913683047817277),(1097,1089956879381569597),(1098,9297942725251046023214),(1099,1117019166458519654),(1100,16309330130),(1102,133056343752823),(1103,16711983288),(1104,8966090515553747280019),(1105,38690238458686994794610744),(1106,10537320590),(1107,562985691710423069),(1108,564568668109027016408521334934),(1109,72541969292404120854446136),(1110,427877702486581265),(1111,436884901942657053),(1112,517946946456313882),(1113,37783396483988588099002448),(1114,1089970077414260850),(1115,75263602093181567148851248),(1116,562985691509022737),(1117,120960037634187),(1118,41875712504042075561106832066444476508),(1119,8412683687543608770754),(1120,36876591452328370553446455),(1121,123708817096858),(1123,797171222059499534),(1124,436896998114123801),(1125,8892357587952331268290),(1127,52231164854320),(1128,3947882487389488463886),(1129,1135039056150757441),(1130,2028404384168011861222355525255174),(1131,68917073721256414755258518),(1132,752166015869927494),(1133,134156727894231),(1134,32342270848831749764554766),(1135,563012083009683516),(1136,9039481125597648617532),(1137,1008925627905581208),(1138,8929021365024385925136),(1139,123155705282656),(1140,125908444364895),(1141,427877702755115056),(1142,427877702419480601),(1143,8929052894624254124201),(1144,4612113896130075877401),(1145,797207507151339576),(1147,72543149884024840413495384),(1148,8412584591307564245127),(1151,136351119769643),(1152,8929215041255417430220),(1153,564559297937638673671957897362),(1154,6973661989615036383370),(1155,133605831139506),(1156,9298280542513911234761),(1157,7600923328665922953231),(1158,73450730012249808406995078),(1160,1117027414004408500),(1162,35667111987164711735410735),(1163,4722659250934244638749),(1164,427877702687981597),(1165,10067493003),(1166,614090803520876339683859619888),(1167,67703387952537001729056806),(1168,1067423488014942256),(1169,4543690597877144389966810073874446),(1170,4169243409676597600270),(1171,1139536064882999490),(1172,9335079437474352136386),(1173,7896134285344537362527),(1174,968374534997622918),(1175,869298094524981415),(1176,133056343490679),(1178,9335169527061703000269),(1179,139104060407989),(1180,864790096045736000),(1181,1099011912761753775),(1182,7785075503138874343474),(1183,76473561092630748780134556),(1184,616563056637863150213144338626),(1185,1121502422705234089),(1186,864787345521631296),(1187,12886327359),(1188,9298239962829606625341),(1190,968374537145409671),(1191,1597594),(1192,98967590600762),(1193,118211594363033),(1194,1085491220020134095),(1195,3800425643785434161174),(1196,85221413273658),(1197,123709085532314),(1198,508958989057720337),(1200,9335169527061367455961),(1201,1080959577744744497),(1202,1116998273120706712),(1203,4464621029226829250616),(1204,117661570195551),(1205,824250001341440142),(1206,70428415467721786926940354),(1207,117661569466463),(1209,963883579619401744),(1210,12282126478),(1211,1089998115766198441),(1212,963883581632667694),(1213,828762948696940713),(1214,1080981572138434655),(1215,68917073730266362789060802),(1216,1581151),(1217,1139547611231781084),(1218,120958292803731),(1219,1013428127551529110),(1220,8412728729038313029826),(1221,133055269232695),(1222,563012083009585200),(1223,7084252354570109820987),(1224,118211594215559),(1225,8412710711340798935190),(1226,936862535503896711),(1227,1080992019110232231),(1229,14094540954),(1230,7896071250343319298097),(1231,436900847076180033),(1232,4722803383716721319953),(1233,8486466149785069477952),(1234,968374534997680271),(1235,9335174031208804188328),(1236,133605160050838),(1237,1008923974476578905),(1238,32341680539510592176963601),(1239,576496490391142429),(1240,9335174029561080512725),(1241,1121529912375042229),(1242,553996086655246361),(1243,139104597319868),(1244,136905573990569),(1245,118211594494102),(1246,101167352160403),(1247,8855401009271242760281),(1248,4612235522459623473214),(1249,990907380568522946),(1250,74961702841849758124474568),(1251,544971293200973880),(1252,41875732793879927379801613684080050376),(1253,4501537040869876047934),(1254,9039481123398356893784),(1255,563012083009732682),(1257,139103322177744),(1258,53332488683583),(1260,1116991675178483832),(1262,819751349247926335),(1263,995365892903387224),(1264,1080990368768385136),(1265,4722929486155689426973),(1266,972895730904776839),(1267,72540272106375452251897918),(1269,113809789468811),(1270,9187577559523492823249),(1271,133605160050823),(1272,118761685926023),(1273,623974373828914017208839372846),(1274,63229032587315),(1275,69521204589670402503540930),(1276,563012082338488349),(1277,8707655931444491026493),(1278,1121530463137489065),(1279,1089994819244777677),(1280,133605831139445),(1281,616567892894588977933727752392),(1282,1121520017039089872),(1283,7453178230496528416856),(1284,138554572234864),(1285,8486331036855090659496),(1286,15906521293),(1287,131957301878956),(1288,76473745663681218561597640),(1289,35667112131297494145056847),(1290,1035945572509343772),(1291,130307229155533),(1292,76473745663674070997852354),(1293,950360688727310483),(1294,1121529913046130869),(1295,1121530463808970968),(1296,1121523865061335251),(1297,75264561522086766211317954),(1298,76473745663678469782438082),(1299,68723839295536),(1301,9298276039463033012434),(1302,4464548950739855573017),(1303,4612122919274195460125),(1304,616563661100750440629039333570),(1305,549472143847866410),(1306,120960373604556),(1307,4353900032388126924879),(1308,62266099870727869073277062),(1309,1121523865061089449),(1311,115462748348618),(1312,1040450275608510671),(1313,4612230989720588623897),(1314,896316943107276935),(1315,65289927052778482837356623),(1316,4722659250933976137753),(1317,1121530462130938039),(1318,4722915973707069898807),(1319,1013415481959678129),(1320,1094493471136932041),(1321,1022417731935420554),(1322,810742502201974843),(1323,626472924366137526820678467778),(1324,4722915988550946635831),(1325,1094500068206264470),(1326,101167352135827),(1327,133603012305043),(1328,100615380738099),(1329,9187505488733838868674),(1331,7933032281490435760271),(1332,1094493471136735385),(1333,76473745632148872733720770),(1334,120960373629133),(1335,1121529912979284173),(1336,1139547609419653304),(1337,4612194984015327404061),(1340,74962256289213459215106104),(1341,869298094457921712),(1343,1121502422705299632),(1344,9297942706013082640430),(1345,833236304170303536),(1346,4722875442960160981071),(1347,4612230989720387452953),(1348,4722897970853902270523),(1349,76473561115113554826477624),(1350,4464621024826768957457),(1351,8929233021562488823895),(1352,72544109484054730486694054),(1353,9187564034979104710865),(1354,1139544862251253964),(1355,4464621025928226742289),(1356,576514084456497177),(1358,9335169527061367455956),(1359,1139544311555858642),(1360,1139547611231748280),(1361,1139544862318362829),(1362,4722875425365827223569),(1363,4722875425365827223599),(1364,1139544311555596466),(1366,1026935627563204762),(1367,9298248963432396005392),(1368,1117025762320244814),(1369,1040450275608019079),(1370,68916704772860842610278535),(1371,133606300901577),(1372,4464621029226963197977),(1373,1089992070465749194),(1374,968375087236792467),(1375,1121523315238314134),(1376,1089971726278901906),(1377,133056410607751),(1378,1040450275608289415),(1379,76171514204269013838307544),(1380,563012080190840849),(1381,1121520016703463627),(1382,133605831155925),(1383,563003286044147741),(1384,1974499),(1385,1139547610493149365),(1386,1139547611231781052),(1388,5111783787408652626005325860470984),(1389,1139544860908757171),(1390,14765605011),(1391,115462546604170),(1392,8929048386624566739079),(1393,5756032705081943482384),(1394,9335174029558261653676),(1395,4501537032073783025726),(1396,139102986313901),(1397,131956832059439),(1398,9335079437474217869466),(1399,7195099482442733838508),(1400,136903225057464),(1401,1022384192871030826),(1402,1026940026146586778),(1403,4501487493026295537711),(1405,133605831139509),(1407,9187577558973266985127),(1408,8265082710607321956496),(1409,74962293209714411527602344),(1410,72846193360509896266252482),(1411,436884902144081976),(1412,4722659250934311739417),(1413,133605092892873),(1414,3505174140419878133785),(1415,968391031765778567),(1416,873796744135131270),(1417,1094498968359321746),(1418,1139547610761887925),(1419,75263897245622236261613712),(1420,4612235521359776063548),(1421,74961887282221612415041595),(1422,1139544860908757149),(1423,8486470663288824971398),(1424,8486470661086043594886),(1425,123151745146923),(1426,1094498968694866066),(1428,52231164887088),(1429,292760367212609550),(1430,4353827965996922167366),(1431,563012080190840879),(1432,544988887534731344),(1433,69823878766432928203858114),(1435,73148498413213370851410054),(1436,62126769504303),(1437,4612235521359776063517),(1438,4722911471757179977815),(1439,38690238422652148918001693),(1440,16174809151),(1441,75264635322574957832405161),(1444,7121276478999942758446),(1445,9039994568394855858318),(1446,73148498417721920294600872),(1447,4353895520541424107599),(1448,9298194954321929101383),(1449,75264635363083714307678375),(1450,75264635363083714307678358),(1451,4612194977416445403153),(1452,936862535504150679),(1453,14832771167),(1454,549472143847800858),(1455,11677458478),(1456,11677712430),(1457,481917598943272974),(1458,4243237584543737667631),(1459,16711983320),(1460,990911229328998604),(1461,101712409403439),(1462,1094498966614499475),(1463,12214329391),(1464,1121530463808970936),(1465,576527830432333883),(1466,1080977168656080974),(1467,810742502202245148),(1468,1121529913448792245),(1469,941321049181347888),(1470,1121529912375124149),(1471,1139547611231649980),(1472,98967590600827),(1473,626472924513734003457416249532),(1474,9335174027911947329752),(1475,626472924366146514227314466984),(1476,1982587),(1477,68917073743777711762563266),(1478,626472924403071551764199841986),(1479,136904835883177),(1480,16980353119),(1481,4501523500931586908186),(1482,1139547611030003891),(1483,576525630670880827),(1484,14362304598),(1485,4501523500931586908202),(1486,116010692018355),(1487,1139544311555612853),(1488,74962329580727268146602031),(1491,1121523314298642585),(1492,869262905857409130),(1494,963853889651286074),(1495,13825433678),(1497,136347495292971),(1498,16644006008),(1499,1139544862251032757),(1500,2064507),(1502,138554572284001),(1503,12214820918),(1504,131948911910955),(1505,554659402592785821868665602096),(1506,101167352037529),(1508,8855364976073895190575),(1509,136351656632378),(1510,1117010369157455950),(1511,1139544312495177909),(1512,126458199466090),(1513,1139543209829400749),(1514,8855473044873370263623),(1515,1135033564296872055),(1516,1116976276981882938),(1520,9298239962829606887517),(1521,9298122867041077305433),(1522,8486186877131357364311),(1523,1135039061318017102),(1524,1117024663345487984),(1525,1089975026022015142),(1526,6789212565475876470904),(1527,626472924476817994559859818664),(1529,5132066197314019215469570044534936),(1531,16107135088),(1533,15436046438),(1534,69521167673662056447795350),(1539,136354877857850),(1540,133056342990967),(1541,136355684073591),(1542,76171477310785264599105630),(1543,1116971880411979792),(1544,138546786983979),(1545,614080523888165746706309955672),(1546,73148498539327906527953046),(1547,74962330076136975482208318),(1548,1117024656970113136),(1549,1080990362393010288),(1550,1089997567486255182),(1551,1040450275608486038),(1554,76473745663680668939780263),(1556,626472622208433562963548733613),(1558,8855504605810728960144),(1560,623997044361407791257462694068),(1561,1035937327380496551),(1562,76171477310779760195649598),(1563,10201554968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c38485810e09 0x2ee42ed80350e1e 0x303429f823b1816 0x160608386fe8a7f) (w 0x9dc3fcca010b5d 0x6f40bf489b8586 0x2ee4310889b09be 0x1c3c38384df0a7e)) (q (w 0x2ee42ed8015006a 0x1e74357870482ff 0x44c3b9417f82fe 0xa0c0968683085a) (w 0x12e42d785ad0502 0x1ccc35285730976 0xa0629d855d0efe 0x1dca141c2830ff1))) (q (q (w 0x44c3318641152e 0x1412085c10b021e 0x137c2ae87050502 0x43e2ae8795037a) (w 0xb0c13b84df0ff1 0x15743ce8795021e 0x2ee4310801502fe 0x15741ad410f8a7e)) (q (w 0x2ee4087817f8f2e 0x14e421b85ac821f 0x140c1b5836c8503 0x1c0426f828b025a) (w 0xa9c0e686930dee 0x18cc33a82810ff2 0x8ec53c811b0226 0x64412884df096e)))) (q (q (q (w 0x54127824912a2 0x43c29f8bb90c42 0x2dcc383410f8d5e 0x2ee41ba8bb9021e) (w 0x43c5b98704821f 0x42c341410f9772 0x1574382855d0506 0x15743ce879509be)) (q (w 0x2ee43108015021e 0x42e5dc817f0a7e 0x2ee400a82830d15 0x1ea43d184df0e1a) (w 0xe9421240158f62 0x42c07c8014821f 0x23ba00ac6210a7e 0x744161410b826e))) (q (q (w 0x15743574113851e 0x5fe083877c825b 0x1dd20e6c24f12ed 0xb943be87770306) (w 0x10820c1c1070206 0x340c14281874a 0x5427d801516c2 0x60e5e18774802b)) (q (w 0x2e5a141c1070ef5 0x1bfc3b987750aba 0xa0c0838b61001a 0x2d8a141cb61001a) (w 0x13cc141428b837a 0x5600a84f7002a 0x282a147c24f0215 0x18bc38642a792f6))))) (q (q (q (q (w 0x40c47b435b806a 0xdac11786fe86d7 0x40c07f849d06b6 0xa0c27e87ef020e) (w 0xd6e06f86ce845f 0xdb637f85a30ef1 0x1dda1bac5a30e11 0x10b63d4876707ce)) (q (w 0x1bea21bc5a30e19 0x1dd225cc6ff02ce 0x12e42d2875302ce 0x12ee2aa870c8973) (w 0x11945da85a507d5 0x75e0eb855087d7 0x2544429823b0c6d 0x195438687050dfe))) (q (q (w 0x14e412888528a73 0xd40eb87eb12a2 0x176c141828f002a 0x7dc38441d79816) (w 0x2e240eb87970f4e 0x1bfc54286fa83af 0xa0c27e85db006a 0x14ee2d287748a73)) (q (w 0x12dc4e6453f8dfe 0x14e45da8bfb11b6 0x75e0eb822f0c42 0x13f429cca850ea1) (w 0x157460945558506 0x75c14184fd0aaa 0x1dcc2ae877a8aab 0x1dda0ebc1d70aaa)))) (q (q (q (w 0xa0c27e81d706d6 0xf7c0f7893c83af 0x11fc054825103b2 0x1c2c38287070caa) (w 0xf941f88b731712 0x8bc5c48c0b03ae 0x1b945c48c0b009e 0x1a9a027cc0b1712)) (q (w 0x2adc18789030302 0x8b417f82cd10a6 0x1ecc44c83df0452 0x2e7c1d2890713de) (w 0x188402784fd0412 0xf9400a8283045e 0xa0a00ac10703ae 0x6aa00ac01509ee))) (q (q (w 0xb9431e804f80ba 0xd427c874d0206 0x343ba86ff030a 0x10820ebc01516c2) (w 0x41c0eb41d9887e 0x54279801509f6 0x75e23e87da802b 0x1f92117c1fd1579)) (q (w 0xefc20b4283896e 0x8240fe80af0a5e 0x2bc43042e58752 0x11f61238b3886d7) (w 0x155641286130c9e 0x15ce19380df084d 0x19542d7c2470c6d 0xd437a87090e0a)))))) (q (q (q (q (q (w 0x9ec516462f802a 0x15743ce871b0cc6 0x545dc85db180e 0x73c48e462f8c5e) (w 0x1c2431bc0fd0c66 0x18bc61a80350dea 0x22c560464f802a 0x3f42a846a58472)) (q (w 0x1bd23bfc4630aa3 0x4b638d8725025a 0x301c2ae869d0f39 0x2d8400a812d0bb6) (w 0x1a76215899e825b 0x18bc3bf8bb90259 0x1f6e3eb871a825b 0x1fb405483a50315))) (q (q (w 0x1dfc0968bb90bb6 0x279a096c62f0c9e 0x4b43d587970aba 0x1ea096c62f0efe) (w 0x4b41f283e714d2 0x4b600a862f0c9e 0x83a033c0670239 0x154401a8655048e)) (q (w 0x5401a86f508c6 0xd431b8bd8841f 0xd400a86f5041e 0x3ca107c0350e12) (w 0x20ac173455180be 0x10ac2fe462f85de 0x17f6542846b0e26 0x1f5c31bc5a50e39)))) (q (q (q (w 0x1dfe38d864f8dea 0x2ce41238c370fad 0x1f945fd89ca8fcb 0x5405a87ef0efe) (w 0x272a3f2c20f021a 0x14e41f384630972 0xf9c3bf8a07064e 0x1f9405487ef00f6)) (q (w 0x12e610780150122 0x71c2ed85770a11 0x296c54487208a73 0x15742fe83e700f6) (w 0x15de38c871b0dea 0xd8c5d78327140d 0x71c4e585090bfb 0x30523f2c4b70aba))) (q (q (w 0x1ec1ef83e1074a 0x4343f283e507ce 0xc9c22e87508fcb 0x14e23fcc69d084e) (w 0x1e643a885a306c6 0xf841ce83a50c5e 0xf941f3807b07be 0x1f943c087050ff2)) (q (w 0x4b400a84b90aee 0x12e6007820f021a 0x5438d80150c9d 0x4cc52a4577841e) (w 0x27434a812f0262 0x49411a462f929e 0x1f845c442358252 0x253c61b862f046a))))) (q (q (q (q (w 0x1f5c59c823b048e 0xeac60b462f821a 0x2182327c69d084a 0xf9c3e3807b013a) (w 0x118c00a864f07ca 0xf9c104807a813b 0xeac212869d07ca 0x180c04e85a30f32)) (q (w 0x12e400a862f0e0a 0x190a04ec20f0aee 0x37c04e44b98b4a 0xf9c1ef807a8aef) (w 0x20441d462f87ca 0x2743eb8603010e 0x1ce2327c577041e 0x37434a8235172e))) (q (q (w 0x8ec12383bb0b9e 0x15dc327810d1672 0x54107809d0efe 0x1f5c2d2879e813b) (w 0x2743cb8709041e 0x8d63ee89c6813b 0x112c33188911459 0xe9452d84250152)) (q (w 0x30242ae85778f02 0x543ed85db0fda 0x18de31b86f48c9f 0x2e222fec5fd08dd) (w 0x30dc054862f074a 0x17f41f383f100f6 0x83c09680150c9e 0x4b61cf852e8153)))) (q (q (q (w 0x232054c0df0151 0x82411782e50182 0x176c60481fd0752 0x180c23186bd015e) (w 0xb96054820f0fae 0x17f634a85a50c35 0x18be31082711711 0x17f2327c5a30df5)) (q (w 0xb9605482e50c5e 0x2b9a34ec7d70c05 0x83c3eb871b0fde 0x204044818b002a) (w 0x2a404e820f0d3a 0x75c299409d85ca 0x173c25b8b890472 0x364448823483af))) (q (q (w 0x20404481d70e36 0xb9404e85fd010e 0x27610780150152 0x1e5a054c44b0849) (w 0x2fdc107809d0fae 0x8ec416409d813a 0x1b4c15285da81b3 0x296a0ebc0150e46)) (q (w 0x75c3f78c0b016a 0x1b920ebc09d0f1e 0x1ac300420f813a 0x75c10787ef046b) (w 0xb96055884c841f 0x27434ecb1b0e19 0x85406082688dcb 0x82411c808d029e))))))) (q (q (q (q (q (q (w 0x2bc0fe83a9045e 0x83c30b86e5182e 0x540eb870d006a 0x2745da408d813a) (w 0x182c483408d811a 0x9e43108b731816 0x54391870d0d16 0x33404e869d01b6)) (q (w 0x90c60540c1811a 0x185c044808716e6 0x274386808d0182 0x2d8a046c09d176a) (w 0x9ec2ba409d838a 0x8d425d89d48183 0x24440341d788c6 0x544a38c16841f))) (q (q (w 0x15d64a385da842b 0x2b6a305c08b1435 0xc3c065469d8422 0x9e45ae430b8616) (w 0x23427b8214861f 0x21ac10786fa842b 0xd43828695064e 0x1b964d18712841f)) (q (w 0x5403d820f0d79 0x1fbc03d83e70aea 0x109421383ab074a 0x1e72107c215002a) (w 0x301c2ae871b0182 0x54107842b0bb6 0x1af600a89470183 0x297c29783c10ffd)))) (q (q (q (w 0x75c34a473983fa 0x75e01a842b0e72 0x75c1d284bb13bd 0x1af40608463006a) (w 0x1c6a060c215041e 0x176c3f6855d0aee 0x5410a80c1128e 0x2e24060c08d09ee)) (q (w 0x2cf4300807a83af 0x14cc2158129008e 0x18844a784250852 0x284c5d7420f8c5e) (w 0x1ec50385cf064e 0x545fd8399074a 0x4c40978b80842b 0x1ec1f382150aef))) (q (q (w 0x54317820f074a 0x3045dc8b9f129e 0x2562060c62103ae 0x13dc41d41d7806a) (w 0x37c0eb85da841f 0x75e5c48c0b0182 0x1c6c37a8b650e41 0x84c14c42158e3a)) (q (w 0x1af606f85fc8c5f 0x1af400a87ef0ae9 0x22429945758182 0x212c2ba46bd810e) (w 0x3040eb86210d7a 0x1d6a060c08d09ee 0x2bc52d41d78b3e 0xacc530826e8aeb))))) (q (q (q (q (w 0xe41fd8ac484df 0x19ec48c86fa8e73 0x94c03b807b08be 0x13e408b80d70476) (w 0x2400280030e72 0x1dfe5a585928e73 0x11ea14dc29b09d9 0xa6c21f8a5706ee)) (q (w 0x10343bf824d000e 0x54c001818f0012 0x4140f580051582 0x13f40588071020e) (w 0x1f0438141eb8072 0x1e1414c85bf0f26 0x4f424986c90d02 0x27fc0f5813f092a))) (q (q (w 0x35c27e80cd09ea 0x2dfa0f5c039020e 0x23ac13b888f087e 0x172c30c429b8072) (w 0x203c49f44ed8bb2 0x1b262a0843f0c33 0xa6c33a84ed0e1d 0x7ac50e80eb0d92)) (q (w 0x41c082862100ee 0x13f41a0873901ae 0x9fc31c41eb8072 0x117c082867b0df6) (w 0x172c083807700f6 0x25e406b80390bb2 0x41401c427f83d6 0x117c14d86fa8c73)))) (q (q (q (w 0x25f403b807b039e 0x55c56084f71302 0x35c31c827f12e6 0x7ae00281eb0162) (w 0x2b0213fc1c709d9 0xf84015829b800a 0x7ac05b83fb13de 0x138c4b941eb8072)) (q (w 0x1c403b823b12f2 0x3cc083802300de 0xe42e580b10c72 0xc8c20644ed83d6) (w 0xe44a084268e73 0xb9c56588c28eff 0xf845b3839d05ea 0x13b405b83fb07be))) (q (q (w 0x7ae0f580390012 0x73c41781010cb5 0xbd622f803912fa 0xbd427b899d1651) (w 0x1d6433d86fb04f2 0x260403b807b08be 0x35c31c897303d6 0x8c06c867a85eb)) (q (w 0x1bec17a80f301f6 0x1dc03d845f0eb2 0x7ac01c85d91302 0xedc1d640d98162) (w 0xede271897885eb 0x1992276c88f11d5 0x19323e0c7a3105e 0x2ca413c868b105e)))))) (q (q (q (q (q (w 0x1c3441786548f8f 0x1dc3e3c99d0f8e 0x7ac01c81070202 0x13f401c80fb0c72) (w 0x26bc34540d981b2 0x259414c47db8b96 0x170c07289810312 0x26242ac8adf141a)) (q (w 0xff41f983f9083a 0x236c40288991322 0xe41d289ef15f6 0x2dc0f580090006) (w 0xe7455a47dd81b2 0xe420e89f107c2 0x107c1ae47e18012 0x1c41f0860108f2))) (q (q (w 0x2dc01c82f9100a 0x1457042f981b2 0x13fc3f6c0b70fcb 0x18843ee80d905f2) (w 0x1fe613481a285f3 0x19a433285370cd9 0x246434445378baa 0x246434646898e16)) (q (w 0x172c34488a30e1e 0x14dc33146898baa 0x1f6a29bc689048e 0x192438686d3038a) (w 0x1d6c258864a8cc7 0x19d2258c70f0f4a 0x12c44e3827b0512 0x8ec4f984b18bb2)))) (q (q (q (w 0x198c29b81ef0466 0x1fe409f87e1126a 0xf8420d80d707ca 0x264401586010202) (w 0xe5c03b814302a6 0x142ec81071582 0x18843ee80b703d6 0xe427b863909ea)) (q (w 0x8da0f5c0d905f2 0x121425984f302fa 0xb2456282fd074a 0x36405b81eb02ba) (w 0x5f625b87d081b3 0x22aa0f5c9631505 0x17642e5823b020a 0xbe601c898100ee))) (q (q (w 0x10fc23a88490ab1 0x134409b8135084e 0xbe4118863b1416 0x2ac2f980d90072) (w 0xbe6310852d0fb2 0x19243d888b90e19 0x11d42c9882f0da6 0x258c293843f0cb2)) (q (w 0xc9c0828429084e 0xbe4094822901be 0x2ac2f980d90072 0xbe64c080770146) (w 0xc9c036895b06b9 0xb7c243830101be 0x13f417c43018072 0x35c21f84ec85f3))))) (q (q (q (q (w 0x4a40e3894f1082 0xe434786950c26 0x12ce06f89ea890f 0x1dc06c84871075) (w 0xbe427e84b31302 0x1bea17cc62104e2 0x1ec22f867b135e 0x25cc0e780fb0b96)) (q (w 0x260403b8039020a 0xbe617c848792fa 0x235c094843d1119 0x36401c80b510da) (w 0xe9429982711132 0x13b405a8b1e89db 0xbe431083a501b2 0x4b62a3812c85f3))) (q (q (w 0x13b601c882708f5 0xacc4ae8ae30c65 0x18e627e8b368a6f 0x10a4213843b0759) (w 0xf5c5c5463b8072 0xe44208421073a 0xd361a684208d13 0x18e23ecc4fd0d65)) (q (w 0x2c06c83270d12 0x18e601c843f1086 0x13bc09d81a11851 0x10fc4e1839d153a) (w 0xcc18e46898072 0x1f7619284208fb7 0xb3616882cd07b9 0x4ec0d08911136d)))) (q (q (q (w 0x1f1a3f0c43f12c2 0x41407d810109fa 0x1f1e01c810700ee 0x21a21d1c0dd0745) (w 0x212c31c819b14ce 0xbe406c83c5016a 0x2aea31cc7c70337 0x10344d8847b069e)) (q (w 0xbe40cd89ff0c72 0xe421f88431082 0xb8419a8aba8337 0x18ec06f892a8c73) (w 0x20bc32d47c795ba 0x1f8431c84ee8ff3 0xbe401c843f12c2 0x73c4908a9c8fc3))) (q (q (w 0x41403b89730932 0x1f8423d835f020e 0x10fc0cd897d0b96 0x21a23f0c2f90072) (w 0x3cc21383a7008e 0x1ffe05a884b163e 0x162c06e860b15bd 0xcd419285bd1256)) (q (w 0x1f1c4218841081a 0x201e06c8039087e 0x20ae495807512e9 0x26c4416c3311201) (w 0x1f1c3f0880708f6 0xe421f819b0ffe 0x9a20cdc2f901b2 0x4cc097832b080e)))))))) (q (q (q (q (q (q (q (w 0x260406c80390602 0x3743ec84248603 0xc062b988410602 0xc023ecc1851655) (w 0xc0601c82f913fe 0xcac11c80a304d1 0x4cc09781250252 0x186c45986028fc3)) (q (w 0x1ffe41186130c2e 0x1ffc56e835110b1 0x15cc180847b06be 0xc060cd80d90072) (w 0xd462e885cb1179 0x91c37e87d913e5 0x20d438646fd8bb2 0x258c3e086fd0da6))) (q (q (w 0x41402d80770cb2 0xb9407981070202 0x11040cd80ab01ba 0x18ea37ec0390602) (w 0xd4431dc0df064e 0xbe40cd80d90dfa 0x187a180c3010856 0x1f4c359836b08ea)) (q (w 0x212c259884d01e6 0xe418083c5016a 0xbd401c430181b2 0x117c3fc875885eb) (w 0x1dac2a9874a86a3 0x25cc0e783510ec6 0x41c080810500ee 0xc044be80390b96)))) (q (q (q (w 0x1f8411a8b368aa7 0x6c458f8107074e 0x154c1e280b51096 0xbe406c80390602) (w 0x3ec13f8b76846b 0x4cc09780770d1e 0x21044c084fd0262 0x36441186130072)) (q (w 0x1da099c5730336 0x185430d898114e6 0x110421588230c26 0x364099863b0072) (w 0x30c2099c19b05f2 0x4140fc807703d6 0x374172883b020e 0x17642e581330156))) (q (q (w 0x8d40cd82f901b2 0xdac3e941338072 0xf1405a83fb0966 0x8d406c80390266) (w 0x2dd414486968267 0x1db20f5c75b0cf6 0x7ac22f867d16ae 0x109403b842b0882)) (q (w 0x37c4be80391302 0xb962cd839083d7 0x4144b982f503d5 0x2b7a0f5c0391256) (w 0x41403a81b90d4a 0x2c05580dd01e6 0x66c17c80d903d6 0xbfa0f5c1330072))))) (q (q (q (q (w 0x2d9c1f0839d0c0a 0x7ac05a83fb163e 0xe40cd82350266 0x1802099c2f901b2) (w 0x22444e3419b810e 0x17642e5853683d7 0xbd627a8132846b 0x267403b835100f5)) (q (w 0x4cc27b8039020a 0x260401c810105ea 0xc0623a803885f3 0x20ac1a8c0df1175) (w 0x41442082f9081a 0x36401c84f70602 0xbe617a88e90266 0x1d6432d8a430cf5))) (q (q (w 0x1dc03d845f0eb6 0x176408080fb020e 0x2a1c37d43018072 0x1ec22f875b0eb2) (w 0x11ec0808659087e 0x41c082899d00ee 0x4cc27b803905f2 0x28ec019453785ea)) (q (w 0x24aa019c4c3063a 0x14da2a9c00f0026 0x40408282e70066 0xbe423d843d0876) (w 0x23a418180390266 0xce06c82f50aa6 0xc0217cc4790071 0x270c1dc858f0b7a)))) (q (q (q (w 0xbe41c085110a1a 0x23a401988cb0876 0xbd409980d90aa6 0x2bc59040338072) (w 0x1f4c03583968267 0x212c09983a50c02 0x36405a8b1f078a 0x13e4019c2f50066)) (q (w 0xbe6167873885eb 0xcc27982f5090d 0x14de3ee8a348603 0xbee27d82fb084d) (w 0x212c3008039020a 0x36401982f50602 0x4fc09c826885eb 0xbcc40582e7046e))) (q (q (w 0x10f421d847507c2 0x6c4083810105ea 0xf140198039016a 0x1ecc56342f58602) (w 0x10ec17382f3097e 0x2814166843f087a 0xe417a83fb16ce 0xca17ac3010066)) (q (w 0xce44b0430189e6 0x109a2a9c3fb083a 0x11dc1b587d3008e 0xe4425860108f2) (w 0xf1405a82f501b2 0x41424c89008c0b 0xe418087c70662 0x11dc30282f501b2)))))) (q (q (q (q (q (w 0xcc27c82f50072 0x121c425810e8c0b 0x11dc302830101b2 0xcc27c82f50072) (w 0x36653689c28067 0xe454e8a170d11 0xb3c4bf410f9196 0xdc4226851a85eb)) (q (w 0x28141a680d88603 0x210401c83a507f6 0x1e3c3a282e6890f 0x1ada302c3fb07f2) (w 0x1bb4379867304fe 0x2c34387427f8066 0x2944173461f8d1a 0x18ee1d28899083a))) (q (q (w 0xd52344c2771465 0x237436b468f9392 0x7ae0f5879a8d2f 0x3ec5d081490961) (w 0xe40838077020a 0x18c434b86b68963 0x1dc08280330dd6 0x1adc02e8039020e)) (q (w 0x41401986df0c62 0x12c44f946978072 0x198c34b87f103d6 0x1dc08280fb0bb2) (w 0x13dc2798039020e 0xe41fe841d126a 0x21b407684228963 0x79a34bc2d1059e)))) (q (q (q (w 0x4f42498b0309ee 0x41c08284b10272 0x1b5a0f3c0390d2e 0x1bcc249c6311592) (w 0x271a35bc6ed0963 0x1dc07d85d91292 0x1bf64b38039020e 0x1ce61eb80ed15e9)) (q (w 0x194a3e0c05d16c5 0x1bb43788631151a 0x41c03b81050066 0x246438446538072) (w 0x41c03b80fb0d0e 0x194c3f882350072 0x1dc08280fb07fa 0x79e0f38039020e))) (q (q (w 0x3741f184711625 0xe9444c8af50e72 0x1e220f3c03303ce 0x19bc36f46539672) (w 0x5dc340466f8066 0x185239cc5d90f26 0x3c009874902ee 0x176439c89890012)) (q (w 0x5de01c8441087e 0x5dc39cc98100ed 0x18141fe8659048a 0x19bc01c83f3087a) (w 0x2574315417783ce 0x3b421241e78d0e 0x5dc23d80388cdf 0xa243608b188f8f))))) (q (q (q (q (w 0x1e4c34088db0d83 0x1104173848f092a 0x1f1c215843d0876 0x260403b80390ba2) (w 0x13b23e3c177059a 0xb343e3843f1086 0xf7a0bbc1770072 0x1b0434044ed8cde)) (q (w 0x274c01c466f8f26 0x25a443189c48d83 0x1f1e01c817711d2 0x1d6a3e9cb0d0df5) (w 0xb845b447d988be 0x25a4431847b0f8e 0x5de01c817711d2 0xe4082895d0c95))) (q (q (w 0x1f1e01986f30482 0x176408086c3114d 0x1a2c3eec0330072 0x2a3403b47f18f62) (w 0x41408386610c7e 0xc1231fc0390202 0x2cec3154305815a 0x19862e88aaf0c96)) (q (w 0x1104431863b0cdd 0x1dc215843d0876 0x17444c086c108f6 0x18ee0bb85f30072) (w 0x109c1ea80ef06b9 0xe417a89890842 0xbd631d81770be6 0x1e3c31f84f50f11)))) (q (q (q (w 0x155217ac17705ea 0x13f43a286bf09ea 0x5dc004800f0026 0x1e4c29e868087ab) (w 0x1b041ea88630dce 0x1dc07d81010cb2 0xcc01c898108f6 0x7ac37e866287ab)) (q (w 0x3ec08081050d86 0xf9401980390bb2 0x13e427e898100ee 0x7ae1ea817709ea) (w 0xb841df84f51529 0x7ac21f8101082a 0xf5417a81770072 0xcc1d08b1282ef))) (q (q (w 0xbd6586870883d7 0xf564568a810da1 0x25f22aac7d90ed9 0x117c33d463b92ba) (w 0xbcc31046638cfa 0xb741d287b31456 0x2252337c03907f2 0x17441ea8b19115a)) (q (w 0xe408280fb0cc2 0xf564c0807709ee 0xf5433ec7dd03cd 0x41407d80330d86) (w 0xf564c080770072 0x1dc27b88ad0da9 0x1f2c3d546bf9302 0x17642e583d50d7e))))))) (q (q (q (q (q (q (w 0x10ac01986c30cc2 0x260403b810501f6 0xfe4360847b0cde 0x1fc40bb80390202) (w 0x1dc0bb83f90d82 0x5de01c80fb1302 0x1dc2e584f7076d 0x1b0c31d43b79302)) (q (w 0xedc019898100ee 0x1b0c082817712e6 0x260403b80390202 0x106423d41778066) (w 0xcc36182b6876f 0x41407585d90b96 0x1dc0bb84fd0682 0x5de01c8101020e))) (q (q (w 0x2cca1eac2891611 0x25ba1fcc7b3059a 0x198c2aa897d167e 0x3ec2e584f307f2) (w 0x18ee01c810700ee 0x198618286211625 0x18ec019866f874a 0x11d421e843b16ce)) (q (w 0x163a31dc42b0072 0x41c03b85d1043a 0x2a944be421d8072 0xb9c144821d0986) (w 0x25a433189730aaa 0x10f421d8b670c76 0x17642e5842b08ea 0x41c03b810501f6)))) (q (q (q (w 0x117c36f421d8072 0x197221dc0330dc2 0x229a2e8c65b08be 0x4042e8863b847e) (w 0x41c03b85d90876 0x155401c80fb0cc6 0x5dc01c821d140a 0x41c4678076843b)) (q (w 0xd4c296465d8072 0x22da1a9c5931372 0x8fc37586ed09be 0x1dc019865d0476) (w 0x1bca32ec039020e 0x13d4075865d11da 0x40401984750cb2 0xd040838077020a))) (q (q (w 0x8740bb803909fa 0x4e4132889e8cbb 0x18b436b46bf827e 0x1952360c6eb0ce6) (w 0x254332864d0c5a 0xcc2ea83cf0d82 0xf3e01c810101f6 0xf3c37988ed0cd9)) (q (w 0xd741cc80eb05d2 0x33407784210092 0x102c34c877f05f2 0x281423d884107ca) (w 0x8741a084fd0cba 0x41c35f8077020a 0xcc0bb80390202 0x174413b8b08843b))))) (q (q (q (q (w 0x2e445028b7f0876 0x41c03b85d90b96 0x8740bb80390202 0x11d43668352879f) (w 0xcc01c8101020e 0xf3c10e81770a82 0x1b24106887486a7 0xf3c1a98b7f0d9a)) (q (w 0x41c07d8177043a 0x8d417a421d8072 0x4140f380330d6e 0xe4083807701f6) (w 0x218c48486b7047e 0x196403b8105059a 0x11d421f81070d7e 0x79e01980390202))) (q (q (w 0x198c2aa83d50875 0x3ec2ec85cb03ce 0x41c21f865900ee 0x8740bb80390202) (w 0x12422f87d283cf 0x174417ac43b0066 0x79c50283538cc6 0x1dc08080fb02ee)) (q (w 0x9fa0f3c039020e 0x13d427e80eb1492 0x41407d85d90b96 0x79c1a0810700ee) (w 0xe421f81010cb2 0x41c135807681d7 0xbe455d426b8072 0x41c08080330d7e)))) (q (q (q (w 0x11ec2028a0503ce 0x87401c817701d6 0x150424f8b7e81d7 0x127c4f685c482ef) (w 0x3ac01988cb0a96 0x210c28d41e78072 0x3ac1be8371089a 0x2dec075421d8072)) (q (w 0xe7406c427f839e 0x3ac23b86971196 0x1f7434343cf8072 0xf3e01c80fb079e) (w 0x3ec1e787dd0d01 0xe7427643cf8072 0xe044658863083a 0x1d243c987ab070e))) (q (q (w 0xf3e0758039079e 0xf3c1eac10700ed 0x2b2438543cf8072 0x1b0c33e44758c8e) (w 0x41408080fb0066 0x1ce41e785010072 0x127c3e387b0893f 0x43a1e7c739079e)) (q (w 0x3641d2839d0aa6 0xf3c21f88411086 0x218a087c0eb0072 0x3ac01c83770be6) (w 0x10741ce834c879f 0xddc1b885f305ce 0xd361e780eb0072 0x18fc3c443cf821e)))))) (q (q (q (q (q (w 0x43c1be83cf0f1e 0x166a087c0eb0072 0x3ac21f88631616 0xe41fd82cd16ce) (w 0x2b2c2798390879f 0x28c41ef80ed0846 0x2d9c1a682cd01d6 0xe41fd83cf020a)) (q (w 0x1a1c31d86668847 0xcc2ec87ab0dda 0x18a44788632893f 0xb9c198882889db) (w 0x166c211839d059a 0xe41fd8b6701d6 0x154e08783cf090e 0x3142a984a507c1))) (q (q (w 0x2d9c16688cb15b2 0x3ac2cd8423073a 0x43c1fd83cf090e 0x31c54840c58072) (w 0x2bc42a6826502de 0x1341c88a950626 0xf6c2138acb0652 0x260401980ed01e2)) (q (w 0x79c0828487090a 0x3ac06280d90f72 0xfec5b3834d059a 0x108e08783cf0072) (w 0x99422484cd0b2d 0x86414c81350262 0xce41a883890b7a 0xe9c211880314ae)))) (q (q (q (w 0x3ec06281e701b2 0xd341e787b91302 0x43c1fd8b67059a 0x31607580330072) (w 0x3663c4873d05cd 0xd4a087cb5b01d5 0x260403b80fb0202 0x1da0f3c0c50072)) (q (w 0x41c34386670a7a 0xcc37680fb0202 0x3ac01c887d06fa 0x199a1a6c1e70682) (w 0x90412280770232 0x3ac01c837d0dda 0x7d438441198066 0x4643d385350792))) (q (q (w 0x1bb41a6821d152a 0xcc3b387a90e7a 0xdf41b8810f018a 0x43e075803903ce) (w 0xcda08cc6c30469 0x9fc314421d812a 0x3ec0808118846b 0xdfc087898100ee)) (q (w 0x3ac019803903ce 0xe407d849e821f 0x79e11a86648233 0x13b413f89f504d5) (w 0xcc062804903ce 0x79e01984750926 0x79c379861f0cd9 0x46601980fb0232))))) (q (q (q (q (w 0x17442aa88f10df5 0x314024845f0876 0x12841aa41e78066 0xe8c2a181eb0b1e) (w 0x11dc23c88410a36 0x3ac01c837706fa 0x4c58941eb821e 0x7aa11ac2d305a2)) (q (w 0xce08780330d7e 0xe41bf837d0231 0xab40f3803301d6 0x1da019c03907aa) (w 0x3ec083866305ea 0x1de06285d10072 0xdc41be837714ad 0x2104087884301d6))) (q (q (w 0xcc03b8039087e 0x1baa019c0390202 0xcc52c40398ac2 0x31601985da80ef) (w 0xf82075c7cd0e19 0xf8417f80250042 0x2042087c0b50c02 0xcc3574119806a)) (q (w 0x7ae019846a83cf 0x53201cc0390f45 0xcc4d0426b830a 0xbd60198b7284ff) (w 0x28ea1a6c0331381 0x157438d4353898a 0x15ac37543718e46 0x20c33c437f8f2a)))) (q (q (q (w 0xd565b383548713 0xe8e2ef85e30e3d 0xf262c784a30a55 0xf3e3cb856b0dd9) (w 0x1bca1eac55d0f2d 0x157434544238ad6 0x1d6221dc89104f2 0x1c7a22fc7130bd2)) (q (w 0x1f22235c8830906 0xf543d444758066 0x17ac2f7871e87ab 0x1d342f387588907) (w 0x23fc2f38774890f 0x124e0198b61030a 0x188224fc7e70e3d 0x17a439244a39686))) (q (q (w 0x2a9a252c8770f62 0x177c2d644ed854a 0x17843ad453d89be 0xcc23645538e9a) (w 0xe8c469872488db 0x1e5c0a486ec8747 0x2ef419e877c8aab 0x19e03380f2867b)) (q (w 0x2fba2cdc17502f1 0x159c3d645ad9012 0x156c37845cb8ac2 0xf2a2e8c5cb0dde) (w 0xcc23743cb8066 0x1206019848088df 0xf42234c03308d1 0xcc1e943d18066))))))))) (q (q (q (q (q (q (q (q (w 0xf3601983cc87a7 0xd221a3c033068d 0xcc1a543498066 0x17560198a4c8697) (w 0x291a00cc0330031 0xcc56745d98066 0x7de01981f68bb7 0x28ba086c0330219)) (q (w 0xcc59845f38066 0x18a60198b968c3f 0x272a31dc03316c1 0xcc3eb463f8066) (w 0x36019800c8c9b 0x5232cc03313c5 0xcc06040158066 0x236019808c8183))) (q (q (w 0x281a29cc0330a71 0xaec3d740338066 0x19762f585e10f4e 0x178c331c1070e41) (w 0x22d233cc43f0f5e 0x26e42c985c10426 0x139427382e70a96 0x218a33ec7410f1a)) (q (w 0x1da41fd8a051212 0x16f2340c7410f1a 0x1c2a33ec54b0cfa 0x293c2e1469796c6) (w 0x1ebc2878b150d5f 0x19e408387210bc6 0x2c145c685168a1f 0x101433e46b79196)))) (q (q (q (w 0x134c206467d85ba 0x143c33e8b050d6e 0x1c842f187af0cf2 0x134e3c68741020e) (w 0xb9c03ec2d300f9 0x210c4c1854109ca 0x19e6568852a8a1f 0x19f63b685e30e29)) (q (w 0x1c6a35fc0950799 0xf2a360c79d0bc6 0x178c37246c38b92 0x41c33e86c316a2) (w 0x19e41cc84f309ea 0x102c28783fb07ca 0x1b560fd8bec8cf3 0x1b863c985e30e31))) (q (q (w 0x1bf63a485e30e21 0x1bf239ccb630de9 0xe64506477f820e 0x1ce23c9c5c90796) (w 0x1b943c98517037a 0x1ce633e85e30e3a 0x7142e68c110355 0x1ce4392864b0f27)) (q (w 0x174325473987ca 0x1ee648585e30eb6 0x41424a88cb0e72 0x1a643bf840d020e) (w 0xfec27984f509ee 0x161c24a840b0a1e 0x210458246798cf2 0x1c4a33cc67916ce))))) (q (q (q (q (w 0x11ea34cc75b0bc6 0x163a39cc679080a 0x10142a187390a22 0x26e233cc4d30cf2) (w 0x178c3d247398a86 0x5d427885168eff 0xc0c3ed47c7826a 0x1f2605a80b10607)) (q (w 0x1c3c3d2809d0c95 0x6c18e409d9026 0x18b437a401b804a 0x2742f186770e3a) (w 0x6e00d80f3019a 0x83c09484af0605 0x9c43e487b90036 0x1f1c082810104ca))) (q (q (w 0x2b4427984f7021a 0x163c2cb854509ea 0x218c20583870986 0x173437e86e10882) (w 0x6e33c84d308c6 0x9633c843f020e 0xb842888a211469 0x13d45b38b0508f6)) (q (w 0x17241e8409d9082 0xc0e18f8346841f 0x1332220c5cd0355 0x13e449844d389f6) (w 0xba41a445118436 0x3f41f0885f0562 0x100c2888757014a 0x13cc3d385cb1316)))) (q (q (q (w 0x86c49884fb0da2 0x100e1b2834885d3 0x1c8208cc1190e15 0xba4334810308c2) (w 0x86c49884fb0da2 0x18b627d810c8b97 0x24c42eb85cb0562 0x1a5a288c5110436)) (q (w 0x1e8427d86d10392 0x86c49881030c8e 0x118431641c98a22 0x1c8410d89310bae) (w 0x72617486690392 0x1e9c10d84f31261 0x10fc50241c98392 0x29aa174c4f3113a))) (q (q (w 0xba41c3c3870702 0x21e412688b509ce 0xfec1a987410f1a 0x72437784f3113a) (w 0x232c1ce8a3085d3 0x24243a0878d06fa 0x13cc44e83fb05d2 0x1e642b482e90d02)) (q (w 0x209c34742e989e6 0x164a230c7410f1a 0x2b02288c24d0aae 0x43c17f80890056) (w 0x200c50183b90a36 0xf8417487410f1a 0x72437780b507be 0x1d5a044c89d07f6)))))) (q (q (q (q (q (w 0x4144c3885f0bb2 0x22450284610836 0x22741fd80b507be 0x72437782e90f4e) (w 0x43e08286468113 0x73c2eb85c91505 0x1b4415881ac85ff 0xbfc11b87c50286)) (q (w 0x72437785d7039e 0x3ec44942b18c8e 0xba43d385c909da 0x198c04485d70c5a) (w 0xba627987a68113 0x543908c0b039e 0x2240e486ef0b92 0x1f3c334410f821e))) (q (q (w 0x1eb42eb810f0202 0x172404480150e42 0xe42044c1c90dde 0x1c82087c5c3142e) (w 0x1bbc2e4800d038e 0xbfe04487790392 0x6ec03c822b003d 0x96445a818700a2)) (q (w 0x72437787ed049a 0x1e605b89e4803f 0x118611b89970b2d 0x8442abc8531169) (w 0x8dc3e28233037e 0x1de42e4800d021a 0x1bbc12985d70112 0x13ec44e41bf8392)))) (q (q (q (w 0x1724006862c8b97 0x1c842eb80890ef2 0x23922ecc1c90dde 0x43410c8a7f0902) (w 0x1bbc2e48721001a 0x2243bc85d70392 0x155c28a462d87ca 0xffc26685910c5a)) (q (w 0x3408685d9113a 0x175c04487790b92 0x1bbc39082530a02 0x53c0df45158392) (w 0x1724006810d046e 0x94c2eb80890ef2 0x140405a81c90dde 0x72437787211496))) (q (q (w 0x1724006810d0b96 0x1c842eb80890ef2 0x8da0dfc1c90dde 0x53c44e8557816a) (w 0x94c0df85150bb2 0x1724390800d021a 0x2243bc81c90dde 0x5439041bf8bae)) (q (w 0x6fc0e486ef0b92 0x6fc27b87a6837f 0x1724390800d021a 0x1de40e486ef0bae) (w 0x2bc30641bf8112 0x13ec05a889c8a2b 0x2bfa2ecc1c90dde 0x8dc27b82030422))))) (q (q (q (q (w 0x1bbc27d85d90466 0x62a306c00b0392 0x55c30681250c16 0x8dc3a084fb113a) (w 0x62e0e486ef0bb2 0xf7a28ac0b70a29 0x1a943a0878d14c6 0x1bbc0c58229044e)) (q (w 0x2c1a113c5cb0392 0x1fc11380551126 0x1de42eb8203010e 0x22d411d81bf0112) (w 0x1bbc0c58257049a 0x14542e540558392 0x1fe0e486ef0472 0x49444e84fd0265))) (q (q (w 0x15403f815902ae 0x1560e486ef0e82 0xe3203fc277160d 0x69419c822b1006) (w 0x184028801f0376 0xadc0de81cf0c8e 0x175c2e484f70f4e 0x61c0df80890476)) (q (w 0x95c12688b500aa 0x22740e486ef0316 0x175c03f84fd09f6 0x2243bc818b0476) (w 0x172408c401f837e 0x1ebc0df818b0476 0x13ec605401f803e 0x13e43ab401f803e)))) (q (q (q (w 0x1de42e4846f06c6 0x2a3c44e80518112 0x28c04480b50ed2 0x227417481c90dde) (w 0x1560e486ef016a 0x1861f883ed05a9 0x1fe1f08c1507bd 0x1bbc02a801f113a)) (q (w 0x2c7a08cc4f30392 0x9ba0c5c0050d66 0x9ec1cb80f3019a 0x173c2eb85c90e16) (w 0x227427a818b037e 0x724377801f00aa 0x15400f8b36844f 0x2d2a115c1c90dde))) (q (q (w 0x264420d8aa30b16 0x8ac1cb8ac101e6 0x7243778055003e 0x4643c68c0b14c6) (w 0x89c3d7889d0e82 0x46427a818a8233 0x1bbc02a801f113a 0x1da208cc4f30392)) (q (w 0x224c15a4227983e 0xbfc0df85c901ea 0x7c36881190f4e 0xf941138089151e) (w 0x15404487790902 0x89e08c86470f4e 0x175c2e4853908dd 0x154158422b8b9e))))))) (q (q (q (q (q (q (w 0x6fc08c87a7044e 0x46402887a6844f 0xd8c60f875680a3 0x17242b885390222) (w 0x2243bc85cf0bae 0x15400f86d1037e 0x1441f281190f4e 0x20dc19680188223)) (q (w 0x3f433483ef00c2 0x1e2c1e285f90c0e 0x89c24b81bf0e7e 0x14400f86d10222) (w 0x1e9c044877906c6 0x2a3a00cc1c90232 0x64030c76901fa 0x6602882270112))) (q (q (w 0x643ab8c1f00c1 0x224113805107ca 0xf9403f401980aa 0x7c02a81c90dde) (w 0x1182028c019113a 0x1bbc1f082ef16d6 0x7c36881bf0392 0x302c08c87a700aa)) (q (w 0x192030c019113a 0xd7c323884b0646 0x1bbc2e4846f0902 0x1e9c04487790392) (w 0x14400c889d0232 0x18453180690c02 0x302c3a0889d0f1a 0x1bbc24086470032)))) (q (q (q (w 0x4643d380510392 0x8da028c0890ef2 0xf842cb830d132e 0x1e9c36881bf16d6) (w 0x46400c889d1816 0x724377801f00aa 0x641f2846e8033 0x1e9c028875706c6)) (q (w 0x2243bc85c90232 0x7e152863e8033 0x1461b185ed08dd 0x1562f3865d0f59) (w 0xf4a030c6a31075 0x14d424840698122 0x22618f834a80ff 0x1bd2088ca1910b5))) (q (q (w 0x171c28e4119806a 0x13d41d141bf8b92 0x89e28c8a228393 0x41432587b90f25) (w 0x1c942e684f7021a 0xac60e4858d0746 0x1aea16ac49b0759 0x178c08287b909ee)) (q (w 0xba62c683a30562 0x1a6400d8089044d 0xba437086fd0746 0x163425283fb0dca) (w 0xe8c27982b10bc6 0x1bf41fd840d13fe 0xe8c00d85190dc2 0x1c72044c58d094a))))) (q (q (q (q (w 0x2b1c04e42278efe 0x6c04485190dc2 0xac62c684a50746 0x11fc15884b50f85) (w 0x1a6427986c1044e 0xe8c00d867d0392 0x11ea0e4c58d094a 0x27dc4318b051526)) (q (w 0x146448484f509e6 0x129404481c90036 0x16341d186e10dfa 0x24e42f784728037) (w 0x1ddc2f687168113 0x146c4e941c98906 0x724166846b16ce 0x26c2113c4f50036))) (q (q (w 0xac6235801b09f2 0x1c6c390821f0db1 0x1de410f86e285d3 0x17bc17442ff8ee6) (w 0x13d415842e985fe 0x13d40e44227844e 0x222113c22707f6 0xac609f8139027a)) (q (w 0xbfe39785ef0e21 0x89e11384f508d5 0xcb638685e90de9 0x6c444837908d5) (w 0x1dcc2f7871a8697 0x1e9c2f6872086f3 0x1dd42f7871c871b 0x11fc2f787788747)))) (q (q (q (w 0xde42e384d7042a 0x85640f83a3030a 0xf4e37185ef0db1 0xfb600885ed1271) (w 0x203c109808912aa 0x110c2e089b90b26 0x2e121f7c01b0a96 0x210428d43f18986)) (q (w 0x13d40e4843f08f6 0xfbe00d8b6707de 0x11863bc85ef0e41 0x7221a5c3ef0695) (w 0x1c721f7c46b0816 0x24e2241c7a30bd2 0xfba24dc9d90bd2 0x1032252c34b09ea))) (q (q (w 0x11ac0e4843f1086 0xd2c167832309ea 0x1a7429645158036 0x39427586cd0532) (w 0xb9c512854116fe 0x109c42088431576 0x11ac0e4843f080a 0x6c252834b044e)) (q (w 0x2092113c4f50a2a 0x2221a5c6170bd2 0x12961748257049a 0x17b438c871105cd) (w 0x11fc0df451581b2 0x1c242f686f4837f 0x1c542f687668a3b 0x163643d87148a73)))))) (q (q (q (q (q (w 0x89c38985ef0e99 0x15042da89008b97 0x22412b880c8b6b 0x21d4295820b0116) (w 0x8ec25288890036 0x2b4427988890b22 0x17340e484f7021a 0x139c2da84a5903e)) (q (w 0x72444482270036 0x17660cc84a48b6b 0x145c10a854115aa 0xb7418b83ff0b6a) (w 0x13cc444801b05b6 0x17340e484f7021a 0x203c28584a4842b 0x72400d89270b7a))) (q (q (w 0x1182252c2ff0562 0x207c252854116ca 0x13cc1bc88890036 0x72427b810d0746) (w 0x2da210ac2150b9a 0x21142de44a5877a 0x222428b8587062e 0x115c0e482ff0562)) (q (w 0x115e00d821509ba 0x144c00d85d90b7d 0x171c460450b8392 0x18241e945138b92) (w 0x118423f881f0a26 0x14d42a0858b06f2 0x72427984f70746 0x137422b850b0a9a)))) (q (q (q (w 0x85600d8889042a 0x89c3fa838516d1 0xbfc10a87bd0392 0x14d43f943858562) (w 0x16f41d1839908af 0x2c042e485c70842 0x143c230838f0672 0x6c0e48227072a)) (q (w 0x6141d143399112 0x207c2e3827716ba 0x13cc19c8378871f 0xbfc3de81c9070a) (w 0x85610a83110562 0xd2a188c05b068d 0xd2e004800f0026 0x8521c2c90b068d))) (q (q (w 0x25436c439588f2 0x25437844798cae 0x11e623c85e90cd6 0x129611382e10949) (w 0x1074285c43f1201 0xd2c11382150036 0x4e409e849a8a1f 0x114449a449b827e)) (q (w 0x129400d849b0a1e 0x142c00d450f842a 0x143c1fd84a5044e 0x293c35b450b842a) (w 0x2a8c17182d90b0e 0x139422889370b86 0x854287850b0036 0x13419f42e3894a))))) (q (q (q (q (w 0x39414c40418082 0x129420a8333067f 0x4d400d85c3126e 0x14640128497099e) (w 0x40418b821505c6 0x17a438d4333842a 0x9419984f30f36 0xcce17182150a32)) (q (w 0x6c49b86af0429 0xcce1ca83330a2e 0x9d21cacb630659 0x192220ac227020a) (w 0x9439181c5020a 0xe5410a82e30a32 0x14640128483082a 0x1734086821505c6))) (q (q (w 0xe56082890a838b 0x17a411386e5041d 0x170431289c2841f 0x89c00d82390532) (w 0x234419644158696 0x6c5cf84150286 0x11e42e6810d0906 0x2b4407d820f0122)) (q (w 0x7142f4839509e6 0x89c1f285cd021a 0x10742c6840709ce 0x126c00d833309ca) (w 0xb8c28c80250696 0x6c21f84f7042a 0x17b43cb4025842a 0x93408b41c58e36)))) (q (q (q (w 0x1145b1851c822f 0x1740128215020a 0x9410a81050c8a 0x1b3c5c986ec841f) (w 0xe644cd80cd01ba 0x13ec0e282eb0d86 0x170c1c6858b04ee 0x171c19a89830b7a)) (q (w 0xd4416c853907ca 0x17b4107810d0a3a 0xfbc28a84510b9a 0x11ac10a83fb080a) (w 0x24ea171c0250036 0x1dbc2a086c90d3a 0x83c08682e31576 0x114416c83fb0b9a))) (q (q (w 0xfbc23584050a2a 0x17b400d8025042a 0x147445886d8841f 0xe3407680ef1696) (w 0x33413b85bd0b16 0xfec31c85c31336 0x11ac202851508a2 0x6c10a802507de)) (q (w 0xbec16a40ef841e 0x140828b2d0dca 0x3bc1cc841f075a 0xf9411385c91576) (w 0x145422883fb0a72 0x8541f7846b080a 0x3be012820f0036 0x1644107c4a10c41)))))))) (q (q (q (q (q (q (w 0x1b2434e821310ea 0xcd421380e50a82 0x14542288b7f1306 0x941f7846b080a) (w 0x3be077801b042a 0x89c38985ed0ea9 0x3bc2f6879e842b 0x3bc38e8025042a)) (q (w 0xca2012c025042a 0x11ec113833101be 0x6c01281c9087e 0x99402680c681df) (w 0x25142a680b50652 0xe9c578858f07c2 0xcc400d8025044e 0xb52171c3090626))) (q (q (w 0x4041af82e30622 0xc4c440831f0932 0x89c08283310722 0x1094235802508f6) (w 0x6c0e4843f01de 0x3bc1c2810c81df 0xd7c11385cd063e 0x6c21f810508f6)) (q (w 0x1b22077c1c9004a 0x10fc23581771366 0x5de0e480250036 0x7141aa84570e39) (w 0xe3455d8ab31006 0x37c076882502ee 0x10842138add0732 0x404082849901de)))) (q (q (q (w 0x171c21f847b01f6 0x94113801b0b92 0x219a077c1c908d6 0x291442541778a9a) (w 0xf8445484270406 0x943c4836b016a 0x203c2a080ef0bda 0x6c0e4817707da)) (q (w 0x40413241c588d6 0x11ac0e48177038a 0x20b455d41c58036 0x203c2a081c50407) (w 0x11ac113817707da 0x724012847b0036 0xd44224861282ef 0x13341988add1576))) (q (q (w 0x216c2cb8af10722 0x6c235822702ee 0x9423d87890706 0x3bc2f6873d0392) (w 0xa64401810e82ef 0x11ec113842701da 0x43e00d81c9004a 0x121402680c91521)) (q (w 0x2bc4309817502de 0x3c405983090626 0x22a406c80b5015a 0x4dc113810f0662) (w 0x6c4dc8541026a 0x11ec3c4838308d6 0x3ec39e81c9004a 0x5dc07785ed0392))))) (q (q (q (q (w 0x5dc4dc85410406 0x9423d846b044e 0x164a064c01b0392 0x152c4db880f0c5e) (w 0x89c00d80c9089e 0x10fc0e4846b004a 0x1caa064c01b0392 0xcc451a40d9859a)) (q (w 0x222421f842108f6 0x3be01282270036 0x89c1c084771385 0x944e980c90732) (w 0xb3c0ec410f8036 0x43e1cc801b021e 0x28d4272838f0b85 0x6c21280cd044e))) (q (q (w 0x5de2728a3482eb 0x173427b81750219 0x6940ef8b1682eb 0x10e194804d0086) (w 0x7418e838b0239 0x4c4058829b0056 0x10c21480dd01be 0xba41a982590112)) (q (w 0x4342a685b90476 0x13cc27b858f0b2e 0x112c22382270b9a 0x5d449384c31102) (w 0x6c01282ff0562 0x1d7c2cc401d903e 0x10e012801b1066 0xe64077810f0039)))) (q (q (q (w 0x249c2618b850192 0x43c15882ff02ea 0x9400d839901de 0x941f8404d8192) (w 0x249c00e801b1112 0x32417f82b102ea 0x6fa00ec01b1112 0x13cc2c783790a6a)) (q (w 0x9444084610746 0x10ca087c01b1112 0xe74230847f146e 0x12f41738a1106f2) (w 0xe8c08784b50986 0x13406485c909ca 0x6c17f82b11112 0x1fcc1d1410f803a))) (q (q (w 0xde455184610a6a 0x12f453589271422 0x22242e485c70986 0x4c600d82ff0562) (w 0x6641bc83390a2d 0x111c27485c309e6 0x9920bac01b05b6 0xf842cb8611016a)) (q (w 0x66428b83091202 0x9444082270b86 0x29ac16e81350086 0xbfc444801b02ea) (w 0x16e42c741998562 0x180405a8060834b 0x8ec17486b3075a 0x13cc27b8597021a)))))) (q (q (q (w 0x222401288810b9a 0x16fc40d80618036 0xb740cc841b034a 0xbfc158817514d6) (w 0x207c00d8889004a 0x110c20d806082eb 0x2241a98201103e 0x10c012888102ea)) (q (w 0x16f2030c8890036 0xf4c0fa80610a42 0x207c0ba808906a6 0x118402185c90b8e) (w 0x7408781311102 0x222401280c9009a 0x10fc04e401d8036 0x32400e801b004a))) (w 0xee428685bc8087 0x10fc077847b160a 0x324021849b0696 0x7600e801b004a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281160218219458583758716934),(3,1026919682631073927),(6,869295341987176495),(8,1080962878159519856),(10,136352395354240),(11,727939572995843260595935985704),(12,16241320050),(13,16913006721),(14,12885958735),(15,549504033309073455),(17,101167351849095),(18,14564196481),(19,14429921343),(25,909811795714908248),(26,516155),(27,9150593986187239162008),(28,136351656632426),(29,14352192925980401221638),(31,584376614251204040031361687691),(32,8707854109071897878667),(34,1080969473349263407),(36,14362787926),(39,2914864813214439653393),(40,508960090113040449),(42,1089977221353717857),(43,4787153802823830214726680507973770),(44,76473524235177996792119450),(50,7933036814230610911367),(51,67706930236359245284180118),(52,680108420758126662),(59,576527830633398327),(60,972895730905047175),(61,14362869846),(62,16376553667),(63,9039481123396276125721),(70,74962256289190918019350625),(77,10268860558),(84,139102315061402),(92,8301998703555248275590),(94,12416393279),(96,74961887142613322904313953),(97,594269251760900024081905549337),(98,70376932425790),(99,833262149740863630),(108,14497112150),(117,1116928445608550448),(132,103916131229862),(133,1089972277175771305),(134,11677450286),(136,76473745663674070863462584),(137,869295894897729693),(139,75264155540571665110024330),(140,12885426239),(144,2028404386284037923462673126735878),(145,106994436554917855330123818),(146,873790146729820294),(147,819754099772031039),(148,873796743799586950),(149,124804368777350),(150,1139544310817661106),(151,873791246241448070),(153,8486470661088258187398),(160,76473413397076021429518480),(166,355820107844632593),(175,9298240000218438680622),(176,1080943079298834479),(177,1089992620221554834),(178,4169446078257234583566),(179,35667112144808293027143702),(187,9335137999114122969294),(188,76473745663680668939780273),(189,614091403925340326695868522543),(190,4464621029225755320337),(191,138551418126432),(193,67707446605564675520987184),(196,873799495061913738),(197,69521167655635012883234963),(198,11544125578),(199,11678343306),(203,118209782366271),(205,968374537212289166),(207,40213325529248409982196393638733414534),(209,599232500181779688614419398806),(216,13087727702),(217,131954348261472),(218,8855085706165807865899),(219,9335151504963860447420),(223,4759782451802939383890),(230,1089998116370178217),(233,1085473625686335657),(235,1135020364050055227),(241,8892357563211104788625),(243,68727396507707),(245,70375254491224),(246,544971292731105297),(248,562982392705753130),(251,70376462540859),(255,100067639189650),(256,133053122248883),(258,1139547609419415733),(260,1094493471136735379),(263,1908963),(266,131954281291854),(270,4243142982560129671193),(271,4243215040154167599151),(273,797171222059499558),(275,13893107841),(277,36574396877392164984201263),(279,1094492919300546707),(282,16309051574),(286,15369437304),(289,133606099534002),(293,7932933218243229982855),(302,1139547609419391129),(305,1121523315305160857),(309,3947959051882494025745),(310,42041886280970014250817021570335572137),(311,3712052378170168827655000110358554),(312,133605830877331),(313,1099011915244781735),(314,9150512881256066572303),(319,576514084792033297),(320,133605428486346),(321,4722911480553876947000),(325,797195961876471822),(327,1089977224978096297),(334,138555109933185),(336,1080977169931051089),(339,8486331036855090684078),(340,8265069165717538734161),(343,599218596354145338991917260814),(346,576496490458251311),(349,139104932995265),(352,138553498493024),(356,1040449725516931207),(358,14497276099),(370,623997044361407779714067169424),(374,118761685926041),(378,70376932425787),(380,9187505493132019622091),(384,626471110977408107626031079618),(385,111605799575566),(386,133605160050835),(389,7416487435122425118868),(391,4501298320399321505818),(396,1859751),(397,1121522216330772632),(405,7158165463545855164550),(411,517946396499173398),(413,9003105606936741445811),(414,138554573062273),(415,864795044384964763),(417,8486470663288824971407),(418,138548666654744),(419,43985767317518),(420,43985767284750),(422,563017031550246974),(424,14765629579),(426,9187577558973267247304),(427,4612194984014454841361),(428,1049465171377447046),(429,7158165463547801460882),(436,103916064104594),(438,133055940354144),(440,1117019164310954048),(441,1139544862250991793),(442,131949650665584),(447,126456051982442),(451,626472924403067048164572405954),(452,12416606359),(457,1080987069898670224),(459,73148498413213370851410063),(461,100616656593031),(470,1089988771796639890),(471,7545363418564829420328417107542066),(473,1121529913046376658),(475,1013428677575835851),(477,100615448510488),(481,508963939007725616),(484,75264635376620353927921863),(485,531473140380483654),(486,531473140380483606),(487,1080990366620901488),(488,531473140380385302),(490,1117024664419229808),(501,1117010365533610073),(507,8412692696941886718105),(508,73450766964290252902662348),(512,139103590416540),(513,436892599261995022),(515,8412728726838417309849),(516,9187505488733100589209),(518,9187505493132019597506),(523,74961665925842512922214550),(526,8412728726839155589314),(529,1135007169977966695),(534,9150666047630171045977),(535,123314123386407213708361757),(536,828762948831068275),(538,463918595744325646),(539,136347697217651),(540,307039356319737415769300418588),(541,74961887021007882399752251),(544,580990743364321294),(546,1026942224498704541),(548,127008090284167),(550,9335147007962980720844),(553,851243555451494426),(554,626472924476817976968210743453),(557,3800466176182080364561),(558,62128917250127),(559,1117005970171502670),(562,1117010365533331514),(563,1139543762806513837),(564,53332488683600),(566,70375254491216),(567,70375254458448),(568,1859783),(569,1008905284121591904),(570,74962256181087484129321052),(574,544997681681260569),(576,62128917250065),(579,1117015866715676750),(582,1035947225669755014),(584,4722911482202070384665),(585,9150593962542637735979),(590,1117015867252736089),(591,8855301932278463569979),(593,9187577551823958278313),(599,133605092409483),(600,9297978747454216478774),(601,13892763787),(604,79173092073488),(605,1117015867252219962),(613,1117024664621465768),(614,1080992019110232232),(616,106663836344454),(617,1080992017096761512),(621,126458199982199),(625,576496490189807633),(630,576522879072960559),(631,131957301805228),(632,138554371711148),(648,1121515066753458342),(653,8412728724089973891266),(658,792729753094504599),(664,4464580493531110973495),(667,120960373604491),(669,123153557487675),(670,4612235521361185693788),(671,15033393248),(679,7896134288640320413774),(680,84672462856331),(681,1135030265225158734),(682,8855473083357954695207),(683,118209849516198),(684,1135043461982617780),(695,123314861355260900778098742),(697,14765645963),(698,8966144558747664728211),(699,7158147428805843665019),(700,75264635291046463315312792),(703,4464634545523806445655),(704,12952797242),(705,4464643554371925901368),(708,100059182391339),(714,481918149437308975),(717,76473745663680668939722921),(720,1007731),(726,76473745663674068514472104),(727,4464621029226963279897),(729,544997681681326127),(741,123158188269646),(744,136355683680375),(746,576527828351696951),(749,68725986951197),(750,9335147001364232749195),(760,14351864145614343323654),(761,563003285641371677),(762,14315123789751604543522),(763,15089887040847405711394),(765,3187043),(766,80273610948731),(767,3350823),(768,118209782169742),(769,1035908187906162790),(770,8302012232500166361208),(773,116010826260627),(775,1117015863091470423),(777,1080944184179867760),(778,702641815480746012),(779,1116972981198831736),(780,9335151500565276950684),(781,80273610948714),(783,66526963761232),(784,1884387),(785,1859759),(786,136355885244595),(787,4464575972337149952047),(788,70376663900219),(795,12885909568),(797,1425454),(806,576527830633734206),(807,113257952993358),(808,8412728729038313152706),(809,1080989809012834351),(812,576529478290440221),(816,8966153566498823225526),(823,1094501167785500854),(824,75264598406562216347639958),(836,851247403742150698),(840,819735405792378934),(842,80273610948666),(845,927840490828922958),(846,139102986346675),(847,1035926881885814886),(848,1008886590141939808),(850,1089987120582672534),(851,1026919683100868776),(853,1089972277175812262),(856,4612194984014522081328),(858,1135006073687965820),(862,133605830647955),(863,4353827965996921970713),(867,133605428011155),(869,118209245298823),(870,1859791),(871,7158165463547801387146),(874,73449032767664997121982584),(877,76473265944725569427308700),(884,126456051982451),(920,563003284097818672),(924,1121529912375287977),(943,139104060121269),(951,16980197533),(985,133605160050886),(986,8264925050529462878257),(987,8523422700980447428758),(989,508960089509019718),(991,544997684231815238),(992,3947959048583220944913),(994,1040432681274695830),(1000,508963937799643153),(1002,8855473062466563088465),(1007,8412670175645416308881),(1008,74960559017599351705911430),(1009,3800308532600855978026),(1010,1089971726882881671),(1012,623997044361407791257462669479),(1013,1139516820879220912),(1015,136354878636151),(1018,8892357580805304238225),(1019,136354878374007),(1021,11677474879),(1022,10402971706),(1024,4169256928722152669222),(1026,968389382498336903),(1028,124806650757288),(1030,101717040849042),(1031,139104597278893),(1034,1121523864993988761),(1035,1139547611231568050),(1036,963850593868234838),(1037,16443400371),(1038,576496490458341424),(1040,76473561164692741804105885),(1041,1134987379708313724),(1042,864771402066083904),(1043,9335079445721964413122),(1048,76171514204269011489185942),(1051,4169450602749730758703),(1052,1117019159009247337),(1053,8486326530506415587462),(1054,15369650290),(1055,9039481123398356762680),(1056,1802435),(1057,16980418780),(1059,9150593984536427307062),(1061,118209782177926),(1063,9298167937122211668057),(1064,1026919682631073959),(1065,1139516820946280621),(1066,16980418748),(1067,136353804116026),(1069,1139547611231617208),(1070,16309330098),(1073,1026944424931295426),(1074,601702334265841999153923293240),(1076,7932924192900087103622),(1077,96217603424395),(1078,14430003350),(1079,1117025761380720704),(1080,1117015865104982112),(1081,1085473625686343855),(1082,1139547611231699122),(1087,9298028305192797995054),(1088,1139547611231748312),(1090,1121502422369714342),(1091,136355549806721),(1093,1117015865105063990),(1094,120960373612683),(1095,1134992872366907451),(1096,1035913683047817277),(1099,1117019166458519654),(1100,16309330130),(1102,133056343752823),(1103,16711983288),(1104,8966090515553747280019),(1106,10537320590),(1111,436884901942657053),(1119,8412683687543608770754),(1123,797171222059499534),(1124,436896998114123801),(1128,3947882487389488463886),(1130,2028404384168011861222355525255174),(1132,752166015869927494),(1133,134156727894231),(1135,563012083009683516),(1136,9039481125597648617532),(1137,1008925627905581208),(1139,123155705282656),(1145,797207507151339576),(1148,8412584591307564245127),(1151,136351119769643),(1152,8929215041255417430220),(1153,564559297937638673671957897362),(1154,6973661989615036383370),(1155,133605831139506),(1158,73450730012249808406995078),(1162,35667111987164711735410735),(1163,4722659250934244638749),(1165,10067493003),(1167,67703387952537001729056806),(1169,4543690597877144389966810073874446),(1170,4169243409676597600270),(1171,1139536064882999490),(1172,9335079437474352136386),(1174,968374534997622918),(1175,869298094524981415),(1176,133056343490679),(1178,9335169527061703000269),(1180,864790096045736000),(1181,1099011912761753775),(1185,1121502422705234089),(1186,864787345521631296),(1190,968374537145409671),(1192,98967590600762),(1193,118211594363033),(1195,3800425643785434161174),(1201,1080959577744744497),(1202,1116998273120706712),(1205,824250001341440142),(1206,70428415467721786926940354),(1217,1139547611231781084),(1218,120958292803731),(1222,563012083009585200),(1223,7084252354570109820987),(1225,8412710711340798935190),(1226,936862535503896711),(1227,1080992019110232231),(1229,14094540954),(1234,968374534997680271),(1235,9335174031208804188328),(1236,133605160050838),(1237,1008923974476578905),(1238,32341680539510592176963601),(1239,576496490391142429),(1242,553996086655246361),(1243,139104597319868),(1244,136905573990569),(1245,118211594494102),(1246,101167352160403),(1247,8855401009271242760281),(1250,74961702841849758124474568),(1255,563012083009732682),(1260,1116991675178483832),(1262,819751349247926335),(1264,1080990368768385136),(1269,113809789468811),(1271,133605160050823),(1272,118761685926023),(1275,69521204589670402503540930),(1276,563012082338488349),(1277,8707655931444491026493),(1278,1121530463137489065),(1284,138554572234864),(1285,8486331036855090659496),(1287,131957301878956),(1288,76473745663681218561597640),(1290,1035945572509343772),(1292,76473745663674070997852354),(1294,1121529913046130869),(1295,1121530463808970968),(1299,68723839295536),(1302,4464548950739855573017),(1305,549472143847866410),(1306,120960373604556),(1308,62266099870727869073277062),(1311,115462748348618),(1312,1040450275608510671),(1321,1022417731935420554),(1323,626472924366137526820678467778),(1325,1094500068206264470),(1326,101167352135827),(1327,133603012305043),(1329,9187505488733838868674),(1335,1121529912979284173),(1336,1139547609419653304),(1341,869298094457921712),(1343,1121502422705299632),(1349,76473561115113554826477624),(1354,1139544862251253964),(1356,576514084456497177),(1358,9335169527061367455956),(1359,1139544311555858642),(1360,1139547611231748280),(1361,1139544862318362829),(1364,1139544311555596466),(1366,1026935627563204762),(1368,1117025762320244814),(1371,133606300901577),(1372,4464621029226963197977),(1375,1121523315238314134),(1376,1089971726278901906),(1377,133056410607751),(1379,76171514204269013838307544),(1380,563012080190840849),(1382,133605831155925),(1384,1974499),(1385,1139547610493149365),(1386,1139547611231781052),(1391,115462546604170),(1394,9335174029558261653676),(1396,139102986313901),(1397,131956832059439),(1398,9335079437474217869466),(1399,7195099482442733838508),(1400,136903225057464),(1401,1022384192871030826),(1403,4501487493026295537711),(1405,133605831139509),(1407,9187577558973266985127),(1415,968391031765778567),(1416,873796744135131270),(1417,1094498968359321746),(1422,1139544860908757149),(1423,8486470663288824971398),(1425,123151745146923),(1426,1094498968694866066),(1431,563012080190840879),(1435,73148498413213370851410054),(1436,62126769504303),(1440,16174809151),(1441,75264635322574957832405161),(1444,7121276478999942758446),(1445,9039994568394855858318),(1446,73148498417721920294600872),(1447,4353895520541424107599),(1449,75264635363083714307678375),(1450,75264635363083714307678358),(1452,936862535504150679),(1454,549472143847800858),(1455,11677458478),(1457,481917598943272974),(1459,16711983320),(1461,101712409403439),(1462,1094498966614499475),(1463,12214329391),(1464,1121530463808970936),(1466,1080977168656080974),(1468,1121529913448792245),(1470,1121529912375124149),(1471,1139547611231649980),(1472,98967590600827),(1473,626472924513734003457416249532),(1475,626472924366146514227314466984),(1476,1982587),(1479,136904835883177),(1482,1139547611030003891),(1484,14362304598),(1485,4501523500931586908202),(1486,116010692018355),(1487,1139544311555612853),(1491,1121523314298642585),(1492,869262905857409130),(1494,963853889651286074),(1495,13825433678),(1497,136347495292971),(1498,16644006008),(1499,1139544862251032757),(1500,2064507),(1503,12214820918),(1504,131948911910955),(1506,101167352037529),(1508,8855364976073895190575),(1509,136351656632378),(1510,1117010369157455950),(1511,1139544312495177909),(1512,126458199466090),(1513,1139543209829400749),(1514,8855473044873370263623),(1515,1135033564296872055),(1516,1116976276981882938),(1520,9298239962829606887517),(1521,9298122867041077305433),(1522,8486186877131357364311),(1523,1135039061318017102),(1524,1117024663345487984),(1525,1089975026022015142),(1526,6789212565475876470904),(1529,5132066197314019215469570044534936),(1531,16107135088),(1533,15436046438),(1534,69521167673662056447795350),(1539,136354877857850),(1541,136355684073591),(1543,1116971880411979792),(1544,138546786983979),(1548,1117024656970113136),(1549,1080990362393010288),(1550,1089997567486255182),(1551,1040450275608486038),(1554,76473745663680668939780263),(1558,8855504605810728960144),(1560,623997044361407791257462694068),(1561,1035937327380496551),(1563,10201554968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d441d808701e5 0x10e055800b000a 0x1d3c394838708f5 0x117c2e580250036) (w 0x143400e8215044e 0x7410a85cb08f6 0x10fc2e54025804a 0x6e00d801d004a)) (q (w 0x15a4062401d818a 0x1bfc48b867e804b 0x312026c01b0e2e 0x168c0624061854a) (w 0x177c3ad4075806a 0x2762ef80c48113 0x1ce2064c25b16f1 0x167404e40ef959a))) (q (q (w 0x4c629a8582821f 0x6a0bac40910b5 0x4ec5724199820e 0x7161228582834b) (w 0x6b40d781b502c1 0x6d62f0865882c3 0x184a0e4c0dd0d21 0x24c20ecc0af016e)) (q (w 0x16ec27841df874a 0x119c44342038342 0x195210ac01b053a 0x1cda113c6ff1532) (w 0x99616382cb09aa 0x133214dc5630031 0xf9c0f542b1862e 0xb5601880ca859f)))) (q (q (q (w 0x312171c3e508b9 0x71c4c642e98536 0xbfe2b2801885f7 0xa9408c4309818a) (w 0x1df2189c0c50623 0x6c189432997c6 0xcb64df87768627 0x1dda199c40514e1)) (q (w 0x3219cc2a10552 0x11cc4ec8b490bce 0x3121a5c24f0492 0xf1c1a443539772) (w 0x1c142cf879c86d7 0xe064fc867486f3 0xe0e0b6859b0d55 0x1bfc31e89ad0ee9))) (q (q (w 0x124c2f386fe870b 0xaec2a9438791fe 0x2eb4237438b890e 0x13f401a86fa871b) (w 0xe3e01a82ab0d72 0x173400680350b01 0xd45af86d70622 0x10342cb4311871e)) (q (w 0x1bec27e8310871f 0xf642464311806a 0x1d2c2b4809c8723 0x1d543a88b1f0eb6) (w 0x2fb44298bb909fa 0x53c0ab82111036 0x8dc1198b550f8a 0x5412985710622))))) (q (q (q (q (w 0xe561168524813b 0xe5444288e116a5 0x1d6c13b819516ea 0x74442982c31772) (w 0x65604e801504a6 0xa6c1cac3110189 0x1a6c2a685451772 0x5640a78b530ea2)) (q (w 0xe8e0ca801504a6 0x8442c8831709a5 0x227c0ea89030a22 0x2214041872904a6) (w 0x943a543d3802a 0x3a421283a507b3 0xc445dc829f01ca 0x4445d783d881cb))) (q (q (w 0x1d440848beb01ca 0xe8c1e984fb0586 0x227c1888729032a 0x13f404e801504a6) (w 0x3142b4875c813b 0x1bfc3ba85a5016a 0x3427c81070ee6 0x15041b940e5821a)) (q (w 0x1ed4006891e81d3 0x94c07282370286 0x41c3bb86ff002a 0x396081810d001a) (w 0x34084c1070e99 0xc4404e810d01ca 0xa440ed8a7e813b 0x1dd402d88d081cb)))) (q (q (q (w 0x50c0838b4b0dfe 0x2bfc6128237021a 0xc4411b814f02aa 0x65604e85eb049e) (w 0x2d407683ad0849 0x30942dc854b0156 0x5b40aa82c315fe 0x104a076c195049e)) (q (w 0x188408880ef020e 0x13042a0807d0272 0x2a8442d80bf062e 0x65407680ef8d56) (w 0x8da076c24f026e 0x3be127813701de 0x2ac39e85730655 0x76e0f78594832b))) (q (q (w 0x9dc2dc81950466 0x55408682c315fe 0x3bc0a7815302da 0x3b43aa87090f3e) (w 0xcf2076c24f0622 0x3b404e80ef820e 0x226044875481db 0x3b40aac107110d)) (q (w 0x55404e40ed813a 0xa440bc8a7e82ab 0x3bc0a08011169a 0x2743aa84fd09f2) (w 0x55412980ed0206 0x13e44d38b4c832b 0x4241298141053f 0x17ac0aa80ed0206)))))) (q (q (q (q (q (w 0x2eda084c09d032a 0x214c34d81958a9a 0x3b408484fd04a6 0xc5c4cb40ed82aa) (w 0x7ec5be80c9110a 0x27407680ee8193 0x52076c4f5013b 0x179c3244109853a)) (q (w 0xe2c00641558c7a 0x43407681070e9a 0x27427b809d0622 0x3b62548996813b) (w 0xf8a1b9c01b0729 0xbde17b83a9015e 0x1d621d1c3e708dd 0xcd42e143ad88fa))) (q (q (w 0x96420482d487a7 0x24d445f8a3485ab 0xf9c2c143d9924e 0x5cc25382b087db) (w 0x221442d8aa10576 0x21d21f7c01504a6 0xfc65dc8b890632 0x2d403d807f04e5)) (q (w 0x2ee41f78637048e 0x8cc0518c370b8e 0x2e2411883f1176a 0x188403f852c84e7) (w 0xfc45da824704e6 0x2d4051807b186e 0xfbc31b82310466 0x1fe2e38b891772)))) (q (q (q (w 0x5bc13483191551 0x171c5c48bb907de 0x9ce05d857100fe 0x173c1e6839910c9) (w 0x2d403d807f0476 0x2ee41f782730472 0x472139c5c71712 0x3cc023805f0ede)) (q (w 0xeac0ae8a5309a2 0x1f42978621136e 0x9a42a48aa90426 0x2ee41f7823902de) (w 0x17e03f85c71712 0x24405a83eb04e5 0x17e2b880bb00be 0x1ec1f3853b0975))) (q (q (w 0x27c443440bb8ae2 0x2ec25783a50412 0x28c5c483e50202 0x82641f852c82df) (w 0x28c11c823b095a 0x9cc310820884e7 0x173c02f8c3702de 0x171c5c48bb907de)) (q (w 0x13202fc07f0476 0xf32026c5d3136a 0x220403d807f87ca 0x12841cc83a50122) (w 0xfc4310852f0472 0x17c5da88750a82 0x2e242e785c707de 0x173c1e6405f9772))))) (q (q (q (q (w 0x203c25f892682df 0x9ce1468bce8413 0xc662a383a10a5d 0x2e221f7c4b90c65) (w 0x1a1218ccbb90632 0x6a1f8c6750b4a 0xfcc302405580aa 0x10162a0852a87e7)) (q (w 0x11321c5c38b0035 0x111c49a42e185c2 0xd4621e8350882b 0x13b2099c0050265) (w 0xaac3f144338bda 0xd2e129834a8557 0x30221ec03511a1 0x223429b40c18bce))) (q (q (w 0xa961528800889b 0x2b1a227c2cd13ed 0xb344b6445196ce 0x117e4ab831088af) (w 0x16121e8c56507a1 0xb5c16a44618bca 0x9be01a826e85ab 0x3021c8c0290721)) (q (w 0x179432640c18ae2 0x11ae1268b8688cf 0xb520c5c0af0315 0xbf431042d5814e) (w 0x14d4297447787c6 0x1ec223cc3990922 0x23ca241c7a30b3a 0xfba242c5d30b8e)))) (q (q (q (w 0x5440dd448783da 0x7b4086415180de 0x121407e83ef02a2 0xc2e98135031a) (w 0x17c5df8bb50482 0x2ed407e848682a3 0x13dc1418bf6890b 0xc2c016815b17f6)) (q (w 0x23c05d80cb0822 0x171c03780f50202 0x2ed40508005078a 0xb4242810c805b) (w 0xab42e9815104ce 0x2efc5da82410632 0x40405d402d80be 0x73c27b8bf68177))) (q (q (w 0xfbc0f682b7021a 0x174c2e3802d005e 0x2ed402f8bbf0482 0x2ce449d810c805b) (w 0x249c1738aa317ee 0x2efc12080090ba6 0x2e242a4813f00be 0x13cc5fd402f9772)) (q (w 0x2ec2e783cb05d6 0x13d45d783c5055a 0x32e16d813b09de 0x10ac21f81eb0a7d) (w 0x2e242a485c70b7a 0x14bc1cc802f0196 0xc6405d802d0a92 0xf145dc8b89176a))))))) (q (q (q (q (q (q (w 0x103c50f402d855a 0x2eba017c5411422 0xbc5fb80510d9a 0x150429788750c42) (w 0xbe5c48bb910ba 0x220413182091011 0x14fc01783e504ba 0x150442e86210202)) (q (w 0x2ee45c4802d10ea 0x232461b402d8012 0x1461cc8bbf005f 0x14bc0288a8b0a7d) (w 0x2e242e985c70a82 0xb461b823f1772 0xf32028c05f177e 0x2e242e785c708f2))) (q (q (w 0x2efc61b823f012a 0x1441f58bb500be 0x17d2016c3c5005a 0x1a4c34a803b8076) (w 0x1aa401d861a80a3 0xfba01dc0510b4a 0x2ee0e5805181fa 0x32e14280f507e1)) (q (w 0x5463c185a50e01 0x1bda0adc3e702dd 0xea0b7c7370b4a 0xacc15b81930176) (w 0x5bc0a885d30b8e 0xec06582b28077 0x25404b8099186e 0x171c1cc83ab02b6)))) (q (q (q (w 0xee1208b890ba6 0xf9c01d81310a5d 0x9040168b890b9e 0xee02f8bbf176a) (w 0x11342a480dd0aed 0x21045c4852f084a 0x1afa04bcbb9087e 0xe640808c3707d6)) (q (w 0x173c01d853f012e 0xb402f8bbf078a 0x1024017853e8077 0xb6c25f88810816) (w 0xeac09580df0bba 0x217429786210732 0xec43a8541046a 0x2efc5dc8b89005a))) (q (q (w 0x23245df402d80be 0x914098402f80be 0x2e242e78bb50a5e 0xe641f4805f177e) (w 0x2e240178399102e 0x3fc61b402f9772 0xbe0168637005e 0x18dc01781070a7d)) (q (w 0x38c047402d805a 0xee27c8a34805f 0x4aa047c2fd0255 0x2bb449483250102) (w 0xf7c31082f307f2 0x241c4f787b3059a 0x21745dc812d074a 0x2e2402f802d0092))))) (q (q (q (q (w 0xf8c06e808e812f 0x23e1d284af14b6 0x109404080b30255 0xea040c5b9089a) (w 0xee1d2828107a6 0xfdc29f81c5186d 0x20401d8447087e 0x14d45df84ab07c6)) (q (w 0x14bc169862107ca 0x173c1d28907012e 0xb4024885d1772 0x2ed201dcb8900be) (w 0x1245dc83a5102e 0xec5c4805f005a 0xee02e81ae805b 0x1dd40df857b0795))) (q (q (w 0x1d743b982eb0b92 0x11ca02fc5e70ef2 0x20627385b703a6 0x170c15e80690465) (w 0xe642e485270102 0x274279877305d6 0x17040f7868880d3 0x13dc1c380690a5a)) (q (w 0x1bfc2e3805f173e 0x2742f3875d0732 0x13cc00a829d0c42 0x29ec43982a680bf) (w 0x5dc04086250492 0x2741a085c30b82 0x5c418e406989e6 0x2a741eb83db0a1a)))) (q (q (q (w 0xe740d18beb098e 0x105451a805f07b2 0x13cc421809d0682 0xa4423982bd1082) (w 0x221c2f38069051a 0x17e1d2805e8103 0x113447381530311 0x2104040805f084a)) (q (w 0xa341488473057a 0x5444385e700d2 0x5ec386405f8212 0xe9422d876a80d3) (w 0xb0c1018a3500d2 0x137427284e70696 0x1dec3d184f30f36 0x2741a084f70da6))) (q (q (w 0x236a034c1090c92 0xc7c3b582810b72 0xd2c161834708b6 0x9d427986210f36) (w 0xd941a084f70da6 0x4243bd809d0c92 0x180424e84688103 0x112c02b803f01be)) (q (w 0x170c128842b088e 0x13dc09a829117a6 0x27432483650f1e 0x1a408487eb0ef6) (w 0x1aac0a1843c80d3 0x1fac034834b0102 0x9d408487a30e1a 0x2741a084f70da6)))))) (q (q (q (q (q (w 0x2741a08275118e 0x1c3424986d30b9a 0x1a608184f7002a 0x1a4040c8870029) (w 0x6f41c381aa80d3 0x1fac0f2863d00ba 0x13dc086809d0212 0x542e680690bce)) (q (w 0x12745a740978102 0x14cc48383990eba 0x15c01f891a8133 0x112c04c82290206) (w 0x1dcc2e4809d088e 0x85414884e703ba 0x13dc02f84f30c42 0x11cc5e982510ee2))) (q (q (w 0x25c03480150bce 0xe1201fc0810212 0xc543fa81810286 0x110c49384c70a2e) (w 0x93c0e981e10406 0x1cbc27b810d007e 0x4242e685e70ee2 0x1a402f8081002a)) (q (w 0x2d8c43f4015813a 0x41c00a403f837a 0x177c2f5817e802b 0x54129838280af) (w 0x11ac239405f826e 0xd04154843480d3 0x41c08185eb013a 0x130455081cc8103)))) (q (q (q (w 0x41c2398773012f 0x25a04cc01504a6 0x26204bc01504a6 0x214411840998bd6) (w 0x94c2b8823d17da 0x283c2e240bb802a 0x46c08a85790826 0x502065c01504a6)) (q (w 0x11ac25f80cb09f6 0x15345698205051a 0x541298099026e 0x25c02f4099878a) (w 0x20404c805680bf 0x20656a82ae80af 0xb0c0868c2d037a 0x1734072829110a6))) (q (q (w 0x94c02b81350276 0x177c2f5817f002a 0x26618680ec80af 0x2b540d18ac3033d) (w 0xd0409d8853033a 0x94c05a8233013a 0x56403440cb802a 0xafc0b680cb03d2)) (q (w 0x2d411b81030e5e 0x2cda034c01504a6 0x54c0a78c250086 0x1fac1488bed012e) (w 0x8cc11b806914fe 0x2741a08103016a 0x1d7400a82530ae2 0x15c2f5833d0087))))) (q (q (q (q (w 0x674040810c80af 0x54129813b10a6 0x15a034c1bd0b9a 0x41c31e4057820e) (w 0x214c072810d00ba 0x20600a8253013a 0x17ac0bf81070085 0x2fcc14740438bbe)) (q (w 0x5412980970c42 0x32c0ca80ba8197 0x40c31e805d0d8a 0x5fc040810701fe) (w 0xf142e68015013a 0x15c2ef85eb0086 0x15e02e86448087 0x94c0a785570195))) (q (q (w 0x65400840cb802a 0x43407f88530196 0x54129809d00ba 0x1912065c1b308c6) (w 0x32e2e680cb0206 0x2fc18b81110825 0x216c5508acd046e 0x25c147814f0c42)) (q (w 0x15c411e88530176 0x13fa05fc01504a6 0x38e04b809d0682 0x10c05d873d017e) (w 0xa4403482c281db 0x32c00a825301da 0xc5c0db40698086 0x15345698205051a)))) (q (q (q (w 0x94c2b8823d00d2 0x41c021873d002a 0x30b456a404381de 0x214c07286ab0586) (w 0x94c09d81350522 0x38c05d4069802a 0x13ec235406980d2 0x1f2065c015026e)) (q (w 0x2d3205fc0bf0a82 0x17c23580bb10a6 0x38e00a825302f2 0x32e42980cb0175) (w 0x1dcc1b6803505d1 0x1a40068c250dfe 0x25c08380430c76 0x1fac53f82910176))) (q (q (w 0x42a04bc01504a6 0xa4405d8097017e 0x541298a7f0fd6 0x94c0654097820e) (w 0x2fe04b805f002a 0x1534569828d1705 0x541298571047a 0x34397809701c6)) (q (w 0x41c02180bf0c76 0x50c04081ac8197 0xd406580bb00d2 0x2fc31d800d0dfe) (w 0x6f4083804300be 0x15a40f3405f812e 0x1a61f186ff0eba 0x1fa4350862104e1)))))))) (q (q (q (q (q (q (q (w 0x94c02f813702a6 0x1a2040c107002a 0x282c619822d1036 0x541298aff0102) (w 0x343b9877d0eee 0x10c083805f02be 0x1cbc00a82530312 0x41c021815f001a)) (q (w 0x94c0c4406980be 0x57c006872f002a 0x20602f81070086 0xf8c3ae82ff03cd) (w 0x7f441886ff0132 0x343be8777045a 0x17c083804302be 0x297400a82530c16))) (q (q (w 0x1a4040815d0d42 0x54129815f001a 0x1a602f81070086 0x84428882b10b21) (w 0x17c1298c31051e 0x54442806909f6 0x25e4828a7e8103 0x15c411e802311f2)) (q (w 0x13ec04080c904a6 0x52011c01500d2 0x7445774097812e 0x26407880968133) (w 0x20406480230656 0x94c44282370106 0x8e03484fb002a 0x20600a825316d9)))) (q (q (q (w 0x208c30989f90c29 0x2ec08980810d42 0x54129809d0192 0x8c0ab814f00be) (w 0x1a408384fb0c42 0x2bfc10c892e8103 0x1a427d80810fd2 0x54129805f0046)) (q (w 0x1a640d8afe8047 0x2d41198237163e 0x54129809d0682 0x2f8a011c0230006) (w 0x2f5a040c46f069a 0xd40408a150bb6 0xa845dc80ff071a 0x2741a0805f0086))) (q (q (w 0x167c01240818046 0x1bfc3b9875d006a 0x41c02180810efa 0x40c07c802300be) (w 0x40c3da81828047 0x57c00687770efa 0x41c021809d0682 0x8e01184fb00be)) (q (w 0x10e02e81030c95 0x1c3c021843d0f49 0x5404e80230576 0x362f0800c80bf) (w 0xd404e81030709 0x50c02f800d0dfe 0xb0c021803e80bf 0x94c04e850117d6))))) (q (q (q (q (w 0xaec00687a50e1e 0x1b5201fc0150046 0x94c2b881dd03c2 0x1652040c023002a) (w 0x2060408a7f04ee 0x3438787a5007e 0x22140f780230576 0x202006c01500be)) (q (w 0x5437f888503de 0xb0a01fc00d00be 0x94c01f8beb0516 0x40c31e805d0dfe) (w 0x274006805f002a 0x18ea006c00d0eea 0x8c006801589ee 0x9ac3a8400d820e))) (q (q (w 0xe2429740238c82 0x17e2a183c8807f 0x20632a82470e19 0x18cc31a87310c95) (w 0x266211879c812f 0x2dfc4c181a10d4d 0x30c32b409d90ea 0x2ee38b871b0e46)) (q (w 0x1c1205fc3bf0ab1 0x260a061c6d70ad6 0x18f2064cb7f0342 0x289c3be4097812e) (w 0x1d541d6865a8197 0x19d4144870e81c7 0x152458e40e5911e 0x42626e883681db)))) (q (q (q (w 0x1424282836317cd 0x109c0b184288223 0x37c06e88248227 0x7608c801c822b) (w 0x2e62096cbd50ea9 0xffc29f8c37136a 0x2e2421f8881081e 0x1c92098c4c30856)) (q (w 0x4c45dc413b8b3e 0x1ec00680488263 0x249c24788da80f7 0x112c20089268283) (w 0x2ee42a082bb00fa 0xa62098cb890262 0xc6c42a823d04c2 0x249c0a0813f027a))) (q (q (w 0x1f42b8843f0896 0x264a0a0cb890a82 0xe244da807b074a 0xb6c01682df0856) (w 0x2e2421f853f0282 0x2a8455b857882b7 0x30dc0ad843f0a82 0x10120adcb890282)) (q (w 0x7fc25f83ab0c42 0x103c0ba82591102 0x4c401681a502b6 0xb7c16d854100fa) (w 0xa62098cb890282 0x16b412f815b8896 0x57e2dd875f1712 0x1ec205823b0099)))))) (q (q (q (q (q (w 0xacc32b404d87fe 0x57c14b8291009a 0x10ac2e985c7081e 0x8ec13b814105be) (w 0x188419d404d8262 0x18da0afcb89005a 0x9dc2e985c70566 0x26e42d682910476)) (q (w 0x16ec3af8541009a 0x4c45c4814105be 0x2a8418b885a809b 0x1365c48141009a) (w 0x4c638f83630e25 0x2ee20a0c1d70df5 0x167c37c404d809a 0xd8c38441638e92))) (q (q (w 0xbe01782d482db 0xcd4006833f084d 0x13142608a5702be 0x2dfc4c18aa1062e) (w 0xb434e86a71372 0x1f402688430192 0x57e5c48bb90a82 0x95c40686c70531)) (q (w 0x1a74353815f04be 0x2e245bf80c9005a 0x1365dc804d1086 0x1ea0afc4b708c1) (w 0x5c61f283e713de 0x90a0bbcb890189 0x5e60fe83a905ee 0x209a0bdc43f15d1)))) (q (q (q (w 0x15044dc417f897e 0x19ec13c87128303 0x626002890c8307 0x64e34580f70c91) (w 0x16b20cec3070a11 0x216c0c08b670426 0xa645bf418196fe 0x1c120cfcb9f0192)) (q (w 0x20920d0c70708fe 0x9438d41ad808e 0x1bd20d9c1190036 0xdc4062413b8276) (w 0x6fe2b48b4e836f 0x6de08c801b036d 0x15e20c0c0c90301 0x15040ba885b081a))) (q (q (w 0x13d446f87968397 0x1c8a0e6c79d0f2a 0x1c6a0e8c01b0746 0x1c54006856909f2) (w 0xd041b941d3801a 0x187a0f2c00d03af 0x18dc0eb41e787ce 0x8da0e9c1d3001a)) (q (w 0xd7401481d7932a 0x7a401081d683d3 0x1e6c1d187728043 0x11f432f41d78ec6) (w 0x116407382d483d3 0x8da073c00905ce 0xb9a0f6c259014e 0x241a78af1147e))))) (q (q (q (q (w 0xc8c0104203913e 0xa7c3f485430406 0x13d457f881b0422 0x54c053823302ba) (w 0x80e12c84fd03da 0xb9c01780e70849 0xa7c3f485430406 0x227c57f881b0422)) (q (w 0x5740a984f50466 0x24053825903da 0x1e72017c4fd000a 0x15a4053c705165e) (w 0x792073c07b13c2 0xfec03c4153809a 0x79627e896282bb 0x15a450a89af0e09))) (q (q (w 0x3ec27a81e502a6 0x13e4006801b020a 0x5760ae807b03a6 0x1e403d802f17c9) (w 0x11bc0ae84f907ca 0x13d43ea800d0036 0xe9440241e589f2 0x15a414d807b016e)) (q (w 0x13406241e583ca 0x6c1a0831103ca 0x2ce44f041e5801a 0x8ec27c84f502a6) (w 0xacc0de89fa83db 0x14c0328335056e 0x194c0038a630fbe 0x1e405b8b0f031e)))) (q (q (q (w 0x8ec126825703da 0x2400183410622 0x69c27a800d0036 0x1a4119400783ca) (w 0x13e405b8805046e 0x1c44f405389ea 0x2e7c2bc809c80d3 0x2274073854117e6)) (q (w 0x1a4029802f02a6 0x57427c80070c42 0x2e24174400789ea 0x3400d83410622) (w 0x1dcc05b8805074a 0x4340ae800709f2 0xbe1a0831109fa 0xbc3ae856902a5))) (q (q (w 0x4340ae80070ee6 0x13e427e83410622 0xdbc0328634800f 0x6c237832306be) (w 0x57438b84f50e3e 0x1c6403c8a6307ca 0x1c0e98009001a 0xbe59c8bf6800f)) (q (w 0x14e09c813d1701 0x164173841f153d 0xf9403c83ea80b3 0x30dc1238461000e) (w 0x12dc00686370b9e 0x13d45fb8007176a 0x13e45fd839b00cb 0x2e2401681fb1702))))))) (q (q (q (q (q (q (w 0x19427c8bfa80d3 0xbc4018831c80cb 0x3401786368063 0xd0418884fd021a) (w 0x14fa017c23b09ea 0x1e61af83010786 0x18dc0e38bb91712 0xc8c02c415397ee)) (q (w 0x340a980310042 0xc4427e810d0012 0x4d426586210682 0x2ed427c8bfb096e) (w 0xbc27a8bf7000e 0x2ee4034813d00ca 0x106440740319712 0x14d42bf40598a56))) (q (q (w 0xfdc29f807b00b2 0x240108323080e 0x2fdc0038bb517f6 0x4f4032802f09ea) (w 0x2e240188bb900d2 0x12dc03c84f90c42 0x4340e384f917f6 0x2fdc034813d09fa)) (q (w 0x2e2431b8bb9176a 0x2400683410622 0xf0a010c4f5000e 0x2dc402402f838e) (w 0x17f40fe802c8063 0x186202ccb890042 0xb45dc81fb0c4a 0x34210842701b6)))) (q (q (q (w 0x302032c327009a 0x2ed421f853f09f2 0x19402680211772 0x2ea2010c0591712) (w 0x16600d85e70bc2 0x185a030c22b00c1 0x2c92032c0b3015a 0x1a652d808f01ba)) (q (w 0x11d43d983f310e1 0x2942e484f30956 0xc9c212842b1336 0x37c59283a50852) (w 0x1e3c03480ad00ca 0x159c00c87f70ac2 0x19610d856d0092 0x150c1ef803f0b25))) (q (q (w 0x20c0c4403f873e 0xe943108b130a66 0x159c00c856d0092 0x13d427980798436) (w 0x11140da8682811f 0x2864191879d0502 0x19bc1f283ff14c6 0x1cd43c087f700f2)) (q (w 0x6410d856d0092 0x1e62b587730ace 0xe9403c83fb0cc1 0x159c00c856d0092) (w 0x4aa03cc21b0fee 0x266c05980ad01be 0x1a624783a500d2 0x194169848f14c6))))) (q (q (q (q (w 0x1242b3801900f2 0x209206dc21b0ada 0x4d64118613165e 0x37444c80ad0f6d) (w 0x36c03c83a5164a 0x15b402485670032 0x13ec03c40db8436 0xb9c02f83dc82a7)) (q (w 0x2f943b9405f94c6 0x63e080846482bb 0x1c2a0e9cb6f0c75 0x41c3bc41e5806a) (w 0x6402a817683db 0xc0c214405583ca 0x8dc0ab80c082ef 0x564060420389f6))) (q (q (w 0x1540f6420582ae 0x79400c80c480ab 0x6602a801b1712 0x1aea02ac3510d9d) (w 0x22020f2c00d09f6 0x620bfc18102fe 0xaec33341ed920e 0x19b42f385eb0cd6)) (q (w 0x17ac37142098bc2 0x82432f42138dda 0x1d343da804e8413 0x13e086863d0eee) (w 0xaec5e085eb1645 0x261210ac63b070e 0x10fc34e81ff010e 0x17ac02c4219805a)))) (q (q (q (w 0x1640cc877480b3 0x1bfc2f08c108457 0x6140d3801b042a 0x177c32242158456) (w 0x177c376422b8c96 0x8b600d800d0de6 0x8ce23985e10d69 0x8f63c385df0f21)) (q (w 0x8fe3b985e10f39 0x90e32585e10c79 0x852124c915112d 0x82400d42158332) (w 0x16602c87748413 0x3437185e10de5 0x3fc104424d8036 0x8fc155824c849f))) (q (q (w 0x8cc12d821116e2 0x7740f081bd053a 0x17340d441dd8036 0x13cc44b41e1837a) (w 0x222c0f081490423 0x3410a81dd0576 0x6f422041dd8036 0x7760cc81dc837b)) (q (w 0x774077c0ef0035 0x3a40d2820083c3 0x6c0068199110e 0x922074c1e103ba) (w 0x222c2e685c909e6 0x7bc15d801b001a 0x3a400d82c30476 0x22c579840483bb)))))) (q (q (q (q (q (w 0x171c56a84dd101a 0x6c443800d00b2 0x85400681dd0402 0x3a400d82c30416) (w 0x154a074c01b020e 0x90c19e805d09ea 0x3a400d81990206 0x7862e681ae83bb)) (q (w 0x524119c4f3047d 0xcf412681dd03c2 0x3a607482150332 0x7763ce85df0f2d) (w 0x78637f85e70e19 0x8fe37f85e10e1d 0x10143108b431011 0xda4100808b0a82))) (q (q (w 0x34443833d0522 0x782045c20d0036 0x7bc2e382bb1466 0x8fa100c01b04ee) (w 0x9dc0f785c71466 0x3a40cc808b0402 0xec12140e9842a 0x173427a81030aa6)) (q (w 0x9340a4801b042a 0xe2a01dc1990466 0x552100c19909ea 0x17340d7805d0206) (w 0x222c0a48201042a 0x6c006803b0576 0x8062e384d882ab 0xec15d81550421)))) (q (q (q (w 0x8540de403b8036 0x6c083803a82ab 0x6f621f88408077 0x97c106c199110d) (w 0x84600d82c30076 0x69c2e685eb1245 0x6c0cc8103042a 0x8fe10a84408467)) (q (w 0xc8456a84dd0401 0x8060fa81210032 0x28cc190827d11a9 0x171c1108093068e) (w 0x3410985cd0b92 0x1e1c35682090036 0xce45e482010e76 0x8540a3855509f2))) (q (q (w 0x3410980590476 0x1cec3c382c304c2 0x69410880110322 0x19140e18199110e) (w 0x58400d81030076 0x8cc3438709047e 0x6c01d85cd0206 0x1bfa049c01b01f2)) (q (w 0x19fa0b0c7090bd6 0x24a0c8c6870bd6 0x177c3cf409382aa 0x24c07741558f4a) (w 0x7cc00040938076 0x51c08f870903ea 0xc8439d822d0292 0x451987088003))))) (q (q (q (q (w 0x8542e384d909ae 0xec044815504ee 0x17ec01e81228003 0x28cc2fa812103ea) (w 0x138438481f116ba 0x171c39d87ab0002 0x8f40498277042a 0x51c0a2811f02aa)) (q (w 0x8b40a481dd09f2 0x8542e689250076 0x6c08d803b0456 0x17340d7803b067a) (w 0x83c5504001842a 0x28cc0fa801910ea 0x442f58472807b 0x4412f803c8023))) (q (q (w 0x342e3821302c2 0x9dc01d80e9042a 0x24c000828d0522 0x600d81070036) (w 0x401ec03b0419 0x226081801a8003 0x21d400c821f0e11 0x1d5427c86210f2e)) (q (w 0x1dca049c64500ba 0x1743a684f90556 0x69c2f587b50c7a 0x341098001042a) (w 0xec0cc801b0112 0xb0c11d80928237 0x34109800101d2 0x6c19e811b0112)))) (q (q (q (w 0x24e01d803d0332 0x24c13b8b9b02c1 0x3410982150b8e 0x3a431088750032) (w 0x191402e875509f2 0x66400d833d0112 0x46c01d8001007a 0x1d5427c85550446)) (q (w 0x22408d864500ba 0x6c00685cd0002 0x1e5a000c03b042a 0x16b201dc7730bd6) (w 0xf643a85410946 0x22639e85eb0e5d 0x122049c3fb089d 0x96c00840e9843a))) (q (q (w 0x48640b80188237 0x46e00d825f0235 0x48e44f8a6304d9 0x408684f7110d) (w 0xea0a2c1990b9a 0x14d428f847f09f6 0x408685c90b8e 0xaec10981f50b9a)) (q (w 0x1d320a3c01b001a 0xf44175812d0bd6 0x13ac5318049012a 0x84c27d85bf0076) (w 0x51415d8089001a 0x1734000810d027a 0x3fc10483e50036 0x1734000810d09fa))))))))) (q (q (q (q (q (q (q (q (w 0xf74074412d8036 0x11fc18685230732 0x163c27d803b099a 0x640fa8147025a) (w 0x16410985c90b8e 0x824429823b02c2 0x344a182bb01fe 0x1734000810d028a)) (q (w 0xeac40640e98036 0x1504311893b0a56 0xaec044800d01d2 0x40868853028a) (w 0x42074c01b0b9a 0x4344a180e9034a 0x51415d85cd0002 0x3a600d81070036))) (q (q (w 0x62096c24f0035 0x4409c803d08a6 0x66415d808b0522 0x6c074828d028a) (w 0x17c430e83ae828f 0x17242e3811f0296 0x11fc0fa85710b4e 0x408684fb0076)) (q (w 0xf400c80590b9a 0x22c14880110272 0x51c06780d1051a 0xa4c0a282bb0322) (w 0x8940cc801b01d2 0x642e681f50b92 0x2540458139007a 0x51415d8011025a)))) (q (q (q (w 0x3a414682910332 0x17ac39640cf8036 0x81c19b40d18e76 0x4e401e8019019e) (w 0x4b404a80d10116 0x6640a282bb0022 0x6c074828d0522 0x7d42e485c70a3e)) (q (w 0x43427d803b08fe 0x6402c85cd0002 0xa440088139007a 0x5140cc82bb0116) (w 0xee00d80e9051a 0x109c1d38325025d 0x48c36584471336 0x51c066803b0092))) (q (q (w 0x46c044801109f6 0x340cc81450576 0xa442e68001021a 0x4600d80e9051a) (w 0x3444582bb0425 0x6c00881070036 0xaec08381608023 0x78201dc01b0022)) (q (w 0x6c008803b020e 0x408684f701de 0x4606280018b9a 0x62400c401b8fee) (w 0xf600085d48077 0x1d52012c0010049 0x403a405780ae 0x1d6000839480b3))))) (q (q (q (q (w 0x6203bc00100ed 0x7ec00c4089874a 0x31629680188117 0x62067c52f0031) (w 0x415b40d18a52 0x3be00082b881d3 0x7aa08dc00108dd 0x150400c411f8002)) (q (w 0x4be1d08018825b 0x620a2c3ab0031 0x428341478a4e 0x52e00085048293) (w 0x16c20aac00108d9 0x7f400c41618002 0x64600082b28313 0x21ba0ccc0011039))) (q (q (w 0x260c00c41a58a32 0x70e0008502835f 0x620eec2e10031 0x297c00c41e194de) (w 0x7c600082f483d7 0x24020f9c7b30031 0x146456141f58a32 0x7f650c801883f7)) (q (w 0x620fbc00103ed 0x2c9400c42019142 0x82628c8b36840f 0x2b02106cafb0031) (w 0x44d7420f8a32 0x84e28c83968423 0x6210ac51908a1 0x4284421d8ce2)))) (q (q (q (w 0x88e43a8018843f 0x62112c0010c51 0x2b5400c422b91b6 0x8ce28c8b4a845b) (w 0x6211ecaa10031 0x296c00c423f9626 0x9265bf80188487 0x62126c85b0031)) (q (w 0x2e7c00c424f88aa 0x94e50e801884a3 0xad212dc00109c5 0x146444e425d8002) (w 0x986000864c84bf 0x302a131c5191861 0x14640d142678a32 0x9ae28c8c1c8347))) (q (q (w 0x62136c5191561 0x12bc00c427d97e6 0x42e28c810a8507 0x232144c51906d9) (w 0x9c400c408d8002 0xa2e28c82e484e3 0xca137c00104dd 0x8bc00c40338002)) (q (w 0xa3628c86a4845f 0x62147c5750031 0x14642e842918d7a 0x9fe000827e8527) (w 0x62140c2810031 0x8d400c429787f2 0xa661828018846b 0x6214dc4050031)))))) (q (q (q (q (q (w 0x220400c407d80fa 0x5d60ba8018853b 0x2a62113c001044d 0x4167429f8002) (w 0x146400083088543 0xaa60008352854f 0x62155c85d0031 0x146408942ad8766)) (q (w 0x32606480188227 0x62157c5ad0031 0x27400c40ed81da 0x5c60b88018813b) (w 0x4420bcc1790031 0x40ce41118002 0x72e0e58018833b 0x620ebc00103ad))) (q (q (w 0x4030405f80be 0x18628c87e48003 0x620c0c1810031 0x26a400c403f807e) (w 0x67e0cf80188563 0x62034c0690031 0x9cc00c417f82fe 0x9ce01a86fe8033)) (q (w 0xea159c0ab12d5 0x158c3ae82b582f2 0x9cc05580110ad2 0x13415981590ee6) (w 0x158c01d875c84e7 0x2ac27d87730ad2 0x1bfc0f8827300e6 0xa8c08c4073809a)))) (q (q (q (w 0x9ce2d0801083e3 0x58204cc0990021 0x24b434841618a6a 0x21b443581248547) (w 0x4dc23541258d96 0xace2758820826f 0x1b8a15bc45d0dfd 0x13e437442b9823e)) (q (w 0xde16d8036857b 0x19ca15fc0590dad 0xd0403a42c3915e 0x1e8c112870c80eb) (w 0xa8621582a0859b 0x90a167c3e50235 0x81c0f682910106 0x11da16ac6e7040f))) (q (q (w 0x72405982d50112 0x22414084250096 0x1b9c32882b88167 0x2cc21583e50dba) (w 0x2cc23881f28167 0xaf413940b385aa 0x7ce2a7874c8393 0x3ba12dc24704b5)) (q (w 0x14f419440ef84ee 0xc42140c9ab065a 0x263c39242b988ba 0xd438142bd81ca) (w 0x1e0216fc01105ab 0xff417642e189f6 0xb7c09f805285cb 0xb7e34f856300a7))))) (q (q (q (q (w 0x4fc1558b9d1079 0x76e0ed82aa85d3 0x4fc09c813d05bd 0x4e449c827b03b6) (w 0x434381813d027e 0x13dc279878505aa 0x4f409f81390d6a 0x21540ad884283b7)) (q (w 0x76c0adc13d027e 0xaae05b806083b7 0x1d8216fc56305c1 0x123c34f85690456) (w 0x4f409f8139092a 0xb7e27d805305be 0x1ad416f8b2f0219 0x4e449c870302b6))) (q (q (w 0x1e2416a813d027e 0x96440a413983b6 0x14c2b382e8827b 0x14e09c800d0dce) (w 0x188412682290445 0x12741e64139811a 0x56e42787b0827f 0x1c5a0edc02d0021)) (q (w 0x39437a424d83a2 0xedc1ae40e5857a 0xb441ce851b057b 0x4bc28d42d580a6) (w 0x6a16fc05305a2 0xd0418884f906aa 0xee41be83770b42 0xb7c168851b076a)))) (q (q (q (w 0x21405c401b80a6 0xf6c07882d48173 0x1fc15e42d587ae 0x13e4038802909b6) (w 0x24416a80490172 0x73200dc01b0732 0xd0418880110ad2 0x10fc27c80e500f6)) (q (w 0x3423d80fb0856 0xa600d80b50042 0x3419382f90fc1 0x13e41c88b5900a6) (w 0x2c404282d10052 0xa9c09740298036 0x1c601083410622 0x146a03fc0b500f5))) (q (q (w 0x1fc02982d100e2 0x1c9200dc01b0052 0xa633b87170bb6 0x442b480e70e35) (w 0x2ab41bd811d0ede 0x14c1a0831101be 0x3400d84f9069e 0x1fc05a80210146)) (q (w 0xd0418884fd021a 0xeec14f86a080e3 0x1fc058801b010a 0x1dca038c35f00e2) (w 0xa0408f40b9804a 0xd6409c858f0a6a 0x44c1ae842b0722 0x23419380df0ae6))))))) (q (q (q (q (q (q (w 0x2c4051801b09f2 0x21405a806d0042 0x13e405c406d80e2 0x1fc010801b00da) (w 0x180a036c3410622 0xd0418884f9004a 0x2c4042806d0042 0x122036c4f500fe)) (q (w 0x6c1cc8091027e 0x13e426d407180da 0x134008407f80da 0xd04188807f00e2) (w 0xc440e4808880e3 0x1c6038806d0682 0x1a44588856d03b5 0x2940508049064e))) (q (q (w 0xb441a0831100e2 0x136a038c06d010a 0x9cc044407f83be 0x1b403f83410622) (w 0x2ed41f380328143 0x12403a853f009a 0x6c27c807f0142 0x7fa00dc07100da)) (q (w 0x440168bb90d3a 0xd0418884f900fe 0x6c20d806d010a 0xce02982e68037) (w 0x249a036c053104d 0x14c20e407180a6 0x1fe029840c80eb 0x295a042c05314c5)))) (q (q (q (w 0x14c0fe40a180a6 0x2e60298928814b 0x1eda073c05315d9 0x14c121410d80a6) (w 0x4e6029824e8227 0x78a09fc053051d 0x14c14b41c980a6 0x76e0298862839b)) (q (w 0x5d20efc0530fe9 0x14c157417580a6 0x276029809c83c7 0x72a0fec053071d) (w 0x14c02f41cb80a6 0x5fe029817e80bf 0x19420ffc053040d 0x54c008405380a6))) (q (q (w 0x1b8c37f80350a7e 0x2bdc31d4207801a 0x1bdc0b782cb058e 0x290400d8c1e8487) (w 0xb2c16287be849f 0xb143dd42738e76 0x90c39b4281858e 0x9ca14bc4fb051f)) (q (w 0x5bc132427389ee 0x1d1c21f81af09ba 0x1cdc16582c7139e 0x13dc39d82730e86) (w 0x1cdc12182970e66 0x1cdc27e824282df 0x5bc39682810e4e 0x28622180a082df))))) (q (q (q (q (w 0xa0a0b7c16f0e75 0x13dc14741af816a 0x7dc37b416f82de 0x5be0b782970e66) (w 0x105a031c06301e5 0x1c22121c3df077a 0x195438687051572 0x99601a86ff0dae)) (q (w 0x8f613e8b8f0479 0x2c00280f71471 0x2ee2069c0ab01a6 0xbf4094804b0172) (w 0x44c4dd83e3010e 0x12e436802d0112 0x74a043c0350e11 0x74a139c00d09ee))) (q (q (w 0xb8c37f41d3801a 0x41c13983110e12 0x1040c6427d806a 0x115c1d389dd0376) (w 0x250c2db85b902e6 0x26e42cb812303aa 0x9940ca812704fa 0x41c08180ff0726)) (q (w 0xc441a0885309f6 0x1be400681d304e6 0x1bfa020c027006a 0xc4408380f90702) (w 0x10438782730e12 0xce41134041806a 0xc441a08103020e 0x3401a804904e6)))) (q (q (q (w 0x117a020c0ff0082 0x82c134412388ca 0x2d02093c239017a 0x175c46c41738082) (w 0x74e188819585d6 0xd4386808102bd 0x75602081190bae 0x10408c87d10621)) (q (w 0x10fc07785c2844f 0x137438780410232 0xd9c0e78149131a 0x46438380870622) (w 0x8ca077c0350082 0x7d40dc80550156 0x11ac19986190862 0x1be41888341087e))) (q (q (w 0x1b5c08c87fb01f6 0x6e602081f1006a 0x70c02a84b503f9 0x1c3c13184df137a) (w 0x18cc1b386f90372 0x1c1c0438311020a 0x4643fd81f10dae 0x1c3a0dcc0350082)) (q (w 0x8ec0dc41c38d62 0x40431981d501de 0x21c38283c5020a 0x21c15b803502e6) (w 0x3be01a831102e6 0x8dc15180df0249 0x9c03081a303f2 0xc441a080b5032e)))))) (q (q (q (q (q (w 0x1fec0f880350dae 0x12ea0cbc0410232 0x2b7a0c7c035031e 0xd040d081d3051a) (w 0x1ff443583110e0a 0x1fec0cb807b00c2 0xd40f886d70232 0x65403d40618082)) (q (w 0xa2c23d41958622 0x5ec25a8351042a 0x61c04381bb044e 0x654288895109ee) (w 0x1bfc0d081050c66 0x28c0788695175a 0xd0403080ab0162 0xc4438281190ff6))) (q (q (w 0x1ec077818f07ca 0x7c401a86d7032e 0x9645e240618082 0xd45d682b881df) (w 0x3c427b870881e3 0x10401a81190ff6 0x7c436b80ef02f7 0x61e01a86ff0082)) (q (w 0x61c05a8027046d 0x1040f880350dae 0x8bc0d782a2830f 0xd436b8061004e) (w 0x3ca0c7c04103e2 0x1b3c03581570ffa 0x1b5c03086f903d6 0x4643fd81f1006a)))) (q (q (q (w 0x28c0bd406b8082 0x1fec0ab818f00d6 0x7c401a86d70232 0x2f40bd406b8082) (w 0x61c0ab818f00d6 0x7c436b81190ff6 0x1ae01a86ff0082 0x1b5c08c82050ff5)) (q (w 0x1c3437f804103e2 0x30205ec03500d6 0x49c11b41878162 0x1ac38680bd030e) (w 0x7c401a86d70dfe 0x5f4386406b8082 0x18cc38281190622 0x1ac0b98087020a))) (q (q (w 0x70a05ec041006a 0x5cc0438367039e 0x1c1c08286330622 0x10401a811900d6) (w 0x94421f809c824f 0x18405e8621024e 0x7c401a86d700d6 0x13ec3fd40618082)) (q (w 0x104030806b8232 0x1ae020806a80c3 0xcc37f84c903f9 0x1ff44cd82ad02f6) (w 0x8dc05880b50c42 0x1be407782570216 0x7c436b8061029e 0xd402081190ff6))))) (q (q (q (q (w 0x2d4091807a817b 0x53c11b80910146 0x1fec0f886d700c2 0x42e01a80410232) (w 0x21a091c0350e0a 0x9c232817303aa 0x1c1405e812304aa 0xd436b806100d6)) (q (w 0x1c12035c04103e2 0x4643fd84fb03aa 0x1b5c12b825508ca 0xd4030804103e2) (w 0x42c013c087004e 0x15403f40bd82e6 0x3c437f40559372 0x182c05a881b00aa))) (q (q (w 0x2f407782370462 0x1840a786f90e0a 0x1b5c04381190ff6 0x9c02081f1006a) (w 0x1fec27d806b02e6 0x94013c0410232 0xd60138010804b 0x46a020c15d0ec5)) (q (w 0x156013801106d6 0x20ea030c0270441 0x764086406b834e 0x4fa043c767074e) (w 0x3744f083cf1836 0x159404386ec817b 0x2f406e800b0ace 0x51427c8ade810f)))) (q (q (q (w 0x21c05e80dd0016 0x1ea40e28776810f 0x2f61f283ff00a6 0xcc05e820115bd) (w 0x199c06785350782 0x4c089809f0106 0x10944cd80870016 0x42005c14501ba)) (q (w 0x20e013804d010e 0x51406e82a10849 0x2c3bb87a90ece 0x109421f80830dda) (w 0x42005c14501ba 0x86c043800b1412 0x9ec0b0400b804e 0x340c4871f019e))) (q (q (w 0x1bb2008c7ab028a 0x2824008400b8016 0x10b408f40118e12 0x44090843f0eee) (w 0x37409f84250856 0x2e0a2800b0312 0x47a008c027054d 0x1c22041c777065a)) (q (w 0xd204fc79f044a 0x2c04380bd8b42 0x21e19c829e8017 0xf206ecbc10299) (w 0x9c0d5403d804e 0x3c601381a881df 0x642074c02701d1 0x5bc21c410b804e)))))))) (q (q (q (q (q (q (q (w 0x4660138a2c821b 0x10ba00bc027002d 0x9c130412382de 0x4fe0138466824f) (w 0xaa2087c027021d 0x9c03b414f804e 0x13e013804e80ef 0x182013c0270131)) (q (w 0x157c1f6406183de 0x576006819e8133 0x10a20b0c56902cd 0xc9c06f84b30036) (w 0x59e4f080348037 0xd20b7c01100f5 0x99c01a417384be 0x1bb425886d882f7))) (q (q (w 0x61e37480bc82fb 0x136a0c7c6e90069 0xd20c8c6e903fe 0x2242124195809a) (w 0x188406882c8832f 0x67e11d810a81a3 0x9a0bbc08902ed 0x125c231815b009a)) (q (w 0x9e1b2821b0236 0x3cc12c809b06b5 0x79c08d87b117c6 0x18ec02d876d0e92) (w 0xd94048845b086a 0x9e01386f30eda 0x9c0b0819502b5 0x9e231876d0ad2)))) (q (q (q (w 0xd204dc0ab0569 0x24c3a2415b82c6 0xb5c2b4855d1032 0x56a049c60305a2) (w 0x156c01a415b837a 0x58e27d863a82c3 0xfa0b0c1610ef5 0x82c067403f87ea)) (q (w 0x19401a40cf842e 0x68e2b380bc8343 0xb641e283f301b1 0x6a6179803281b3) (w 0xd20d5c12903d9 0xbbc01941af80f2 0xe9c05683de8067 0x462d08010815b))) (q (q (w 0xd2030c0610059 0x13400684f906fe 0x1e54279879e8373 0x1d944d5802508ba) (w 0x6e43a980ff08c6 0x17c16e81cc8373 0x1a40e6405f810a 0x7fc01f856701b6)) (q (w 0x6542b3837f007f 0x34375804d0372 0x1a403b87a280d3 0x8fa03bc00d0dd6) (w 0x44c04486210522 0x1d9403b85a10096 0x343758091012a 0x18203bc0ff0cca))))) (q (q (q (q (w 0x1dc01a8061848a 0x199403487a30072 0xe600686eb01fe 0x1a60b5816901e1) (w 0x60414e84bf00e1 0x4642d4809880ef 0x2462af8035048e 0x1bb204cc12f0559)) (q (w 0x3c636f867313f2 0x43e375810f0dd9 0x24a01ec03d0091 0x73c074412f801e) (w 0x5ae108867282d3 0x52e244848b0295 0x1ea0c0c27b04b9 0x23c01a41b9849a))) (q (q (w 0x6f65d780348377 0x2f20e1c6370069 0x9c32541c58526 0x2de05b80c0804f) (w 0xd20e6c1690c65 0xc40d541cf8fee 0xc6138801b0112 0x80a0d5c4fd0c75)) (q (w 0xf9c0df40b7816e 0x2a40cb839900f6 0x5b437d40a98896 0x65e14a81e282db) (w 0x63a01dc0af0075 0xb8c03b40af809a 0x6fe0a68640831f 0x2ff20e9c6210535)))) (q (q (q (w 0x115c2c741d5843a 0x296044812d014a 0xd20ecc02500f5 0x8645dc41eb8322) (w 0x2240f0805e83e3 0xf841ce81a880bf 0xe43ba41a987be 0x7ae31081ea8073)) (q (w 0x13e40c8c6210321 0x6420fac035001a 0x2f6424041f989e6 0xd42d287090c66) (w 0x19401c80ff0206 0x88c5ce829a80cb 0x1284167829c8403 0x188427c81030672))) (q (q (w 0x19400680190402 0xd5c33d40198346 0x36c0a9824f0c76 0x15b403d868d0c56) (w 0x10c06f81768407 0xce42ed875b1046 0x93c22482990c76 0x1ec10180db02a6)) (q (w 0x40c07c80350ada 0x1940268019035e 0x1d52021c1a30072 0x2f8406d824f04fe) (w 0x15b403d80430c8a 0x6bc08180f9006a 0x66032804d0032 0x6140d784f9009d)))))) (q (q (q (q (q (w 0x18ec08186ff0072 0x6600c853f040e 0x1ea021c04d035d 0x30dc03081ff012a) (w 0xaec0d785a1176a 0x188403c8019001a 0x13cc03c814f01fe 0x55c31d40198032)) (q (w 0x196037863a80c3 0x18ea037c1590c75 0x69c10440958c46 0x3fe0d3821281f3) (w 0x18ea0abc9450c75 0x31c31d41598496 0x5de4a6863a818f 0x18ea101c6cf0c75))) (q (q (w 0x19c31d420596aa 0x62e0d3818a80cf 0x13a0a9c1530c75 0x49431d404f834e) (w 0x1ce039863a824b 0x18ea069c1a701a5 0xaac31d40b7816e 0x1b5c2d281f4834f)) (q (w 0x7d601c800d0032 0xe436b85a503d5 0x1bb20f5c00d0032 0x58c279805d02ca) (w 0x1b7c01c86d703d6 0x64081863103ea 0x122006c107001a 0x16437a40198a62)))) (q (q (q (w 0x341894039801a 0x41e0e687088207 0x18d209dc00d0275 0xb74050416581ee) (w 0x28401983dc8143 0xc8c05c4033810a 0x1902019c03305b6 0x2e5410040859592)) (q (w 0x68c10d80a18446 0x12dc0ff80188173 0x1bd40d18bfb0c42 0x13410d8bb50e12) (w 0x1bfc01a8163001a 0x58c09f87048033 0x4fe10d81f10e1a 0x18840bf83fb0079))) (q (q (w 0x7c409f803d8172 0x1c2437c81a30436 0x640b180c2827f 0x53c10d813f0033) (w 0x17c10d8018827f 0x15b40618bcb0092 0x1be40d1821b027e 0x640e380ea8033)) (q (w 0x3ae00686f50e12 0x10cc13b81090459 0x188427c86fb0213 0x1bd40d180eb0172) (w 0x1bfc00c8709001a 0x13e441b86fa81d7 0x1c3c26f80350186 0x86c37f80eb1772))))) (q (q (q (q (w 0x1c2400686f50e0e 0xf438640c38032 0x68c10d81f10b66 0x1c2400686f50df2) (w 0x7a01ec0c30032 0x3437a8bb900f2 0x15b402f8048803f 0x16cc386801f006a)) (q (w 0x64061803d1772 0x1bd437c81a30436 0xfc200cc709001a 0x190c085827901ee) (w 0x2fdc2d2824102d2 0x640d08637176a 0x36c03b4019801a 0x86c11a804d006a))) (q (q (w 0x6405c86210346 0xd5c0b28028803f 0x7c5dc81ae807b 0x54c00f814e80bf) (w 0x15b401f804880f3 0x86c006805f0626 0x6400f8bb90346 0x18dc0dd401980f2)) (q (w 0x6200fc00d0032 0x23c081403f802a 0x2fea024c03f0032 0x7bc01f801f0c4e) (w 0x13cc00c401f805a 0x23c1668049003e 0x6427980430032 0x88c34e82008033)))) (q (q (q (w 0x49c3bd401f887e 0x340be403f8ee6 0x62403540438032 0x2efc18940498156) (w 0x6ac00680190fee 0x17c010817a80bf 0x8400681b680d7 0x7a43bb407980be)) (q (w 0x17c0108034811f 0x35421d81988157 0x5e405a82a313d6 0xf5460387ef038e) (w 0x1e403580190156 0x1fba03cc1ab00be 0x1e400480350062 0x17c010862100d6))) (q (q (w 0x73c00c8bbe8043 0x13e427a80208063 0x8202fc0af0043 0xe9c301406b832a) (w 0x1c12f85630066 0x158c05340338036 0x6240a2812080f3 0x4ac09480c4814f)) (q (w 0x1f4003801b014e 0xacc0cb407d825a 0x4e40ba8ba713fa 0xca055c259025a) (w 0x17c03585630e6a 0x1e438d40338042 0xcc03585631836 0x1bca019c1ab001a))))))) (q (q (q (w 0x1b5c3768b2f0142 0x6ac00c800d0db2 0x17e31080330042 0x1a52035c07d0041) (w 0x17c01080070036 0x1e400d813480f3 0x8400381ab001a 0x124019805f00d6)) (q (w 0x6ac019805f000e 0x842003c4f50042 0x6e07d8673038e 0x3436c86d70dda) (w 0x13e400340218032 0x184058820e800f 0x7140b1808d000a 0x12600c82be8067))) (q (w 0x1bcc02180f701e1 0x1ba2021c0070032 0x492024c04902c6 0x17e05a81331096) (w 0x69c0038b1f051a 0x58c024c049016a 0xce019804d02de 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36876702119272117116084271),(3,207),(5,16107331696),(6,193),(8,942167),(10,1974318),(11,88859811120687052400967720),(12,55),(13,68008792477108217334644783),(14,105561304514624),(15,9335174021864163295346),(16,131956496318511),(17,569514683064129314324029595695),(18,8188125271),(19,76170222490771708669861967),(20,9298167925029730910272),(22,1458299),(23,4169432588351288385583),(24,16644882614),(25,131949113647150),(26,999542),(27,1117015867454496920),(28,7919788096),(29,8486470661088258187378),(30,41875225602382826157539959110346735663),(31,1117019166458462304),(32,8486511197880870289497),(33,138554572718177),(34,1080969473349263407),(36,126458266542126),(37,1040449721489907826),(38,2039931),(39,72543814246043466879852586),(40,10268663824),(41,1013431426757615810),(42,4501442450983110696974),(43,8855364976076176875535),(44,7919788091),(47,69521167655635012413341742),(49,84672462856327),(50,9597673518),(51,67706930150789752718278702),(52,31339235852329),(54,1139534415615557826),(55,127005875298350),(56,139103053611202),(57,9187487455639067426862),(58,1013429227600052418),(59,9335174024612338483314),(61,1753174),(63,1121520016837673154),(64,1116976274834145337),(65,8855446079355061403740),(66,69518547853146488570388539),(67,72543814246043466947289113),(68,14430134386),(69,100617462112370),(70,9150666050926625734753),(71,72543814002836442618273839),(72,4612231007314452684825),(73,569520427749565089913957826679),(74,1859630),(75,9298167925028925341712),(76,136904366006386),(77,1035946124077326450),(78,76473745587108476802629746),(79,16107094128),(82,76473745605120128278085746),(83,1139547607204520050),(84,626445115898964466230593593423),(85,626472924033942990762456326258),(86,14497276051),(89,118209714733110),(91,69521167556555817523879982),(93,614090803521236679886690058296),(94,966771),(95,1135043461982658740),(96,1035928528602734689),(98,134155586650226),(99,833259400894464046),(100,1139547609687761010),(101,9298167872247065698352),(103,115461137539186),(104,8375790184001348624498),(105,927842139089559599),(108,123709488128120),(110,8854941601973922029585),(113,74962256181087480773615663),(114,138551351279677),(115,1139526167869014170),(116,4362534960),(118,1139531664151781490),(119,26391433527310),(124,69519986811792372689428527),(127,69519986811792373293408303),(131,1080943079768670264),(132,626472919717040038660369031215),(134,37480390175749196260900892),(135,1080963974516621366),(136,76171182000680671216672816),(137,118207835979890),(138,105563519238208),(139,75264155540571665110024330),(140,544988885588344857),(141,6510280784),(143,6510313560),(145,15052993577442286829597),(150,139104933027954),(151,69521536590523082264854647),(152,8855365002463449587776),(155,9335174029561080242357),(157,16912441408),(158,1121523864993980569),(160,138552290533454),(163,134704335839346),(164,62129655382064),(165,7584129072),(166,355820107844632593),(168,1007717),(170,6510313552),(171,864771402401054766),(172,7932933218241753440302),(173,15101091958),(174,76473745587108477003858034),(175,4464643552723061112888),(176,1117015861078417504),(177,1892398),(179,1080990368768409712),(180,62126769504273),(181,6715317440110234353712),(182,1080977166776803386),(183,14362296435),(184,608052477799702617),(185,126458199490675),(187,968374537145081902),(191,76473745609629226134683762),(192,562985691509030959),(193,7600923335263932358715),(195,15436529779),(197,8486470661088258187311),(198,11544125578),(199,626472924033942952826351919183),(200,15436529783),(201,136347495137296),(202,2039926),(204,35738154917936),(205,968374537212289166),(206,508955691529609264),(207,12415672380),(210,1116998268691046464),(211,968374534259236910),(212,8523368657784516657302),(214,7490242865328479584320),(216,13087727702),(217,1035933475599474752),(218,68725987016733),(220,9150593984537098321984),(222,13825392718),(223,69518547749545002960019498),(225,12885868608),(228,1085466478256726161),(229,626472923665098192828168077426),(232,9150449805020545810496),(233,1139547610359152754),(234,5050889512039579064536746373070962),(235,9150621011633897259088),(236,14362296423),(237,123709890822338),(238,1139542662221308018),(239,1085484072456175761),(240,1121520016703463538),(241,9335173996571838972018),(242,127005874454574),(243,66526963753040),(246,124259243802738),(248,15100985467),(249,8265105228602035347534),(251,7718363195),(252,16174727287),(253,127005875036275),(254,9187523507529656582328),(257,7158165463545855164462),(258,75264635363083714307473454),(262,124259243827314),(263,824250001341431923),(264,35738087718941),(270,75263971167721363864731762),(271,62129386946608),(273,1139547610090455154),(277,134155586953330),(286,626472923775778646273631125618),(289,74961665952865759953879190),(292,1139547609687883890),(297,1121520564311597170),(301,544971292194054161),(302,35738154827823),(303,126458199466099),(307,136354877857907),(309,1035941171979771982),(310,1117005965272440910),(311,55313890820066290302410778),(312,124257096065138),(314,9150512881256066572303),(321,118207567454322),(324,123153557643360),(333,1139547610090717298),(337,968354193495605302),(338,508942495175229478),(344,118761685434482),(352,138553498493024),(353,55011880613501526771941424),(356,1040449725516931207),(369,119304595710031),(370,123709488251033),(381,4612194984014522097711),(391,4501298320399321505818),(406,8855446079355061403737),(412,1080987069696835665),(417,8486470663288824971407),(418,138548666654744),(420,43985767284750),(424,15101173899),(427,4612194984014454841361),(440,1117019164310954048),(442,131949650665584),(444,138553901146214),(490,1117024664419229808),(503,9664684048),(504,10469990428),(513,436892599261995022),(537,62126769537071),(539,136347697217651),(541,74961887021007882399752251),(548,127008090284167),(555,8597218685024632193230),(558,62128917250127),(577,138555109105784),(590,1117015867252736089),(591,8855301932278463569979),(621,126458199982199),(671,15033393248),(680,84672462856331),(695,123314861355260900778098742),(700,75264635291046463315312792),(708,100059182391339),(720,1007731),(727,4464621029226963279897),(749,68725986951197),(761,563003285641371677),(763,15089887040847405711394),(767,3350823),(768,118209782169742),(769,1035908187906162790),(775,1117015863091470423),(777,1080944184179867760),(780,9335151500565276950684),(784,1884387),(795,12885909568),(807,113257952993358),(877,76473265944725569427308700),(920,563003284097818672),(992,3947959048583220944913),(1000,508963937799643153),(1015,136354878636151),(1052,1117019159009247337),(1059,9150593984536427307062),(1061,118209782177926),(1067,136353804116026),(1096,1035913683047817277),(1106,10537320590),(1137,1008925627905581208),(1139,123155705282656),(1174,968374534997622918),(1193,118211594363033),(1202,1116998273120706712),(1234,968374534997680271),(1242,553996086655246361),(1250,74961702841849758124474568),(1278,1121530463137489065),(1290,1035945572509343772),(1299,68723839295536),(1306,120960373604556),(1354,1139544862251253964),(1375,1121523315238314134),(1380,563012080190840849),(1384,1974499),(1397,131956832059439),(1423,8486470663288824971398),(1431,563012080190840879),(1436,62126769504303),(1454,549472143847800858),(1457,481917598943272974),(1461,101712409403439),(1495,13825433678),(1497,136347495292971),(1498,16644006008),(1500,2064507),(1503,12214820918),(1504,131948911910955),(1510,1117010369157455950),(1512,126458199466090),(1515,1135033564296872055),(1521,9298122867041077305433),(1524,1117024663345487984),(1533,15436046438),(1534,69521167673662056447795350),(1539,136354877857850),(1543,1116971880411979792),(1548,1117024656970113136),(1563,10201554968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2d4107806f00bd 0x58202fc007034e 0x64371805f00e6 0xcc144816f0512) (w 0x18c407b82c28067 0x1b7c36b8589029a 0x1b640038033038e 0x17e00c86ed001a)) (q (w 0x2ce422e857d043d 0x10dc2d1864f02da 0xcc01c81c7006a 0x66c11c4061800e) (w 0x3bc0a1805b041e 0x6940e38bb3054a 0xcc00680610ab6 0x654030c05f016a))) (q (q (w 0x109c1d381ac80d7 0x454038860101ce 0x2afc00683c50362 0xf438e406f816a) (w 0x1c6c0fd806f0e4a 0xcc00687130262 0x158c030805f000e 0xb8c1f0406f80d6)) (q (w 0x3e4135820f0056 0xae05a80070316 0x109c1d380470545 0x432023c07101ce) (w 0x3841d8832f0b56 0x46c0aa8149033a 0x269419c811d04ba 0x12d409e814b001a)))) (q (q (q (w 0x212c30080470222 0xac0fd80b5157e 0x641e281b100d6 0x17c003806f038e) (w 0x972039c0610066 0x11c03980d301ca 0x64006884b0c02 0x7ec0e383c50362)) (q (w 0x1ac037802b157e 0x2d40308033000e 0x60c0cc402b80be 0x186003800d0df6) (w 0x46015801100f5 0x443848c1900b1 0x1c240fb87968057 0x6043d5406b8022))) (q (q (w 0x18044d28047008a 0x1c7c39e80191096 0x1be0058709001a 0x1ba039c0cd04dd) (w 0x2d403581fb157e 0x17c01580110066 0xac1ba816e8057 0x6043be40118022)) (q (w 0x1bfc4738601008e 0x1b8c00687170e5e 0x1741a4402b8032 0x11e3a683390c7a) (w 0xaa02fc2110cfd 0x1dec3b981fb157e 0x2d401a855b0ac6 0x71c00c86e30512))))) (q (q (q (q (w 0x443bb800d0e2e 0x44144816f0066 0x8ec0ac80ba8023 0x794391808d016e) (w 0xae00c800d0db2 0xec0ab80d70c01 0x3436c800703ca 0x29401440338032)) (q (w 0x1c0f280110e22 0xcc00c800d0db2 0x3400381310056 0x13400e40298022) (w 0x15a408d83e70e46 0x79438d802900f6 0x6400686d90262 0x44059401d800e))) (q (q (w 0x6405940298032 0x9a40c680c68057 0x22c0ac803392ca 0xc03281770406) (w 0x6c4006809b011a 0x5da01dc163078a 0x2ff458f821d01a2 0x2d400380658112)) (q (w 0x58c00880290076 0xd40b184da8053 0x1ae0148019177e 0x16bc61b816900a1) (w 0x8ec01a8bfb176a 0xc00280090406 0xa400e808d0fde 0x19a001c16300d6)))) (q (q (q (w 0x95c04e844b0836 0x16096820504b2 0x8a411e85790139 0x188406280050146) (w 0x16096813703a6 0x1902028c1950005 0x176c5648a1501ee 0x2f5c382875106c6)) (q (w 0x7400380510ad2 0x1ac001800500f6 0x58c00680110052 0x1cc408486f28007) (w 0x57c11d8bfc800b 0x1c6c00381710112 0x341b88723001a 0x2ff200ec08d016a))) (q (q (w 0x2d4014c08916d6 0xc008802b003a 0xb8c158401d800e 0x188410e4051816a) (w 0x1c05a808917fa 0x44015801d00cf 0x3409881d0803b 0xce4017406b800e)) (q (w 0x38c3a884b701fa 0x3f413a402f8eb2 0xd2408d83e7093a 0xd8c0eb836305d6) (w 0x1c001806b005e 0x6ca017c01d00f6 0x13400e807b001a 0x943a8406b805e)))))) (q (q (q (q (q (w 0x1c12037c04d000e 0xd42b48bd7144e 0x1ac0e3806f0212 0x7403d802f009a) (w 0x212a00ec0030022 0xbe04481130592 0x3438980510db1 0x182028c0070032)) (q (w 0x1d64000833901ee 0x2d402581c7000e 0x4400180510056 0x1a459c406b803a) (w 0x15bc5d985ff002e 0x1ac1b180350002 0x71c01580b50096 0xc008801900a2))) (q (q (w 0x61e2801d092e 0x1b6400bc0b5005d 0x10a015c019001a 0x1c00c86df0212) (w 0xc00e802b0002 0x27f40f140018022 0x1d6c09680c901da 0x1c37d8061165e)) (q (w 0x5c000402b838e 0x6e4000c011003a 0xbe00680070262 0x1c92021c711031d) (w 0x4438e8043007a 0x4c4389801d0006 0xbe017800d000e 0x6436f884708b9)))) (q (q (q (w 0x6f201ec001000e 0x10e0038bcd000e 0xd8c03d81e70e19 0xc3a025c0010086) (w 0x16c0798193019a 0x2ecc3d18b63029a 0x1461b181c703ce 0x1ec02881e71769)) (q (w 0x4017804306c6 0x1172025c04b0006 0x10c02580a30c1e 0xf6000807b007a) (w 0x6436b80050dbd 0xbc0e38011000e 0x47a002c03d0006 0xac055842b03e6))) (q (q (w 0x1ca4597875b00c2 0x4400e80070df6 0xc01781c70002 0x1c1a002c005007a) (w 0x4241b1870f05f6 0xae5978be2803b 0xd2402e80fd012d 0x71c00683c70056)) (q (w 0xd400e810906c6 0xbc01e8005009a 0x44001800100f6 0x27a000c00508ba) (w 0x4401d800397d2 0x1600c80010dda 0x59c00ec0b500c9 0x13400880190dda))))) (q (q (q (q (w 0x58c0008007000a 0x41ea809e800b 0x6400b86ec8057 0x440158003005f) (w 0x19c37640038002 0xc00880190002 0xee06f85508057 0x134000802b02cd)) (q (w 0x15c02a402b8006 0x13400387550672 0xac017807b0006 0xf60088001000a) (w 0x3dc066849f16b9 0x2f0401d861300c6 0x40058709001a 0xf4001804d000a))) (q (q (w 0x2a542158082800b 0x28c096807711c6 0x1cf4001802b005e 0x6437680050022) (w 0x17cc3d540038002 0x3438f86870006 0xbc00280a3065a 0x4400c86ed0056)) (q (w 0x199c04380f70002 0xbc03d80050146 0x6400086ed0056 0x1dca000c011000e) (w 0x74000853f03b2 0x1b8c003853f007e 0xe00880190002 0x23c17580fd008d)))) (q (q (q (w 0x3438b802900f6 0x1b8c003874d0eee 0xc3b980110032 0x23a002c0010ef6) (w 0x1b8c3bd80050146 0x3400087170032 0x29406540058006 0x44003872f0dfe)) (q (w 0x1c5c3bb8003038e 0xe002800d0002 0x1ea002c1950009 0x1dcc00285690006) (w 0x17a001c1630002 0x1dd40c2804f01ee 0x1c5c0018777038e 0x1c00086ff001a))) (q (q (w 0xe13380388003 0x1608381010101 0x99c00180590002 0x5ca001c001020a) (w 0xe001804d0092 0x7b422b822903f9 0xfec032808903c2 0x10fc0ae400b812a)) (q (w 0x7600581668023 0xd0c14180cf0065 0x22405a82e517fa 0x1c00c800d0166) (w 0x40f880348053 0x1fbc00681c28057 0x414002802f8052 0x1f42002c0010006))))))) (q (q (q (q (q (q (w 0x16941f78baf1072 0xbc0028007006a 0xc01487ef020a 0xa43f7809f0002) (w 0x1bca002c0030002 0x640c8810f003e 0x414042401f8002 0x15a45eb871b0e0a)) (q (w 0x2c07d807b0022 0x2e04a8007001a 0x6540058009025d 0x2e04a8271000e) (w 0x7c005873d0039 0x4002804d012a 0x2001c003000e 0x41400040058042))) (q (q (w 0xc0038aea8017 0xfec05a82b08007 0x462b1856900f6 0x271200ec1630005) (w 0x28d421082db0662 0x22c07d8619028e 0xb40ee843f002e 0x3401a85a11772)) (q (w 0xc01580070002 0x6c36b401f832a 0x6e00c800d0db2 0x1c8c2af801700f5) (w 0x7400d800d034a 0x860008003003e 0x4145d9814d181d 0xa6003855b04da)))) (q (q (q (w 0x6e00d801710ad 0x18aa015c2110d09 0xac21982790f82 0x407d81c700c2) (w 0x84014801b0016 0x7400f80030002 0x306400b8be88037 0xc00c801b0dda)) (q (w 0x9240724017803e 0x394036800d04ee 0x5ac36b401b801a 0x8600c800d0db2) (w 0x2d449683510351 0x41402280fb0042 0xfec224800d015a 0x5c00f856500f6))) (q (q (w 0x7e00e80030002 0x18d438e83570e49 0x10cc003800d0e26 0x3ec0bf80e50043) (w 0x7c000801702c6 0xa6005800d0006 0x16001800502c5 0x4b405381170c31)) (q (w 0xd440028021001a 0x102c03f81db0036 0xc07d81630052 0x2c00f8001002e) (w 0x3406e871e800b 0x2c32280070eaa 0x1d22002c01d000a 0x1594219829b04f6))))) (q (q (q (q (w 0x13406c807b006a 0x1cf40b180170ae2 0xb4c16887110df2 0x340008003000a) (w 0x2f2001c4f30003 0x100a002c00304ce 0xc0c3400b80ba 0x6e00a8000802f)) (q (w 0x405a84f301f1 0x180a00ec00701a6 0x15940ca401f804a 0x5c002801d00f6) (w 0x3fc452401d8036 0x34c00e81fb0162 0x5e003801b002e 0x224407f80730c01))) (q (q (w 0x2d40c5871b0e0a 0x3405e825f0ac6 0x6c00b804d000e 0xe0018187000a) (w 0x2ed429f80a917f5 0xc0038035175e 0x2d4089400581ae 0x24407b8026802f)) (q (w 0x120c160834506f2 0x1401a813b0282 0xc00b807b000e 0x1601880d701ea) (w 0x35c00280170fdd 0x28d2002c0030062 0x2ff44a98243006e 0xc405a82b10112)))) (q (q (q (w 0x26d200bc003000e 0x17dc0f383610246 0x9e407486930382 0x91c08c8287050a) (w 0x2c1f780fd186e 0x54429f8bfb05d6 0xfc431b8baf176a 0x1c000800d002a)) (q (w 0xd400b807b000a 0x2240cf8bfc8017 0x301c3f7843b016a 0x34002800b06e2) (w 0x160188003000e 0x30dc31b825b1769 0x40400a803507de 0x4002800d020a))) (q (q (w 0x13944b286da8017 0x14c03a8bfd017e 0xac4044822b041a 0x1c00680fb0202) (w 0x2d400080030c42 0xc4002800b0fde 0xd2002c00109e6 0x4002804d03f2)) (q (w 0x5e0ca80048017 0x7605a808903a9 0x7403d8569002d 0x342798ad10e36) (w 0xc0028001000e 0x3dc0df400d8016 0x139c0f140218ea2 0x72c26182570a2e)))))) (q (q (q (w 0x88c22380710392 0x2640ef825302ba 0x3f402081b4804b 0x534320802517ae) (w 0x1dcc0c28021142a 0x2f442b487050ea2 0x2b4400e807b002e 0x2c003801509e6)) (q (w 0x3400280010006 0x1c140088034802b 0x5400584f3009a 0x2f4200bc001000a) (w 0x3401a80110046 0x13cc568801d002e 0x6c00a804d020a 0x1c00080050016))) (q (q (w 0x7c03d40038006 0x1340078013125a 0x1b7400480c10e8a 0xc39780030032) (w 0x56a002c00109e6 0x2400380050126 0x13cc001800f0026 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2400950 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1283 u93 93),Z2258,Z3553⟩,⟨(R u65 Z443 65),Z1509,Z2512,Z3954⟩,⟨(R u80 (R u79 Z810 79) 80),Z1796,Z2859,(R Z4057 u93 93)⟩,⟨Z1021,Z2051,(R Z3093 u188 188),Z4142⟩⟩,⟨⟨(R u65 Z125 65),(R Z1364 u155 155),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3854⟩,⟨(R u79 Z543 79),(R u63 Z1557 63),(R u119 Z2621 119),Z4000⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,(R Z2935 u185 185),Z4076⟩,⟨(R u82 Z1120 82),(R u109 Z2096 109),(R u63 Z3135 63),(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1401,(R u109 Z2359 109),Z3912⟩,⟨Z607,(R u80 Z1649 80),Z2682,Z4022⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,Z2992,Z4098⟩,⟨Z1187,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),Z1187⟩⟩,⟨⟨Z329,Z1439,(R (R Z2404 u15 15) u45 45),Z3933⟩,⟨Z671,(R u98 Z1739 98),Z2762,Z4039⟩,⟨Z965,Z2016,(R u63 Z3025 63),Z4117⟩,⟨Z1226,(R (R Z2221 u111 111) u123 123),(R u63 Z3267 63),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1306 18),Z2265,Z3639⟩,⟨(R u65 Z450 65),Z1516,(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),(R (R Z2884 u55 55) u184 184),(R Z4061 u93 93)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2055,Z3112,Z4146⟩⟩,⟨⟨(R u65 Z129 65),Z1370,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3895⟩,⟨Z548,(R u63 Z1568 63),Z2630,(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u117 117),Z2958,Z4080⟩,⟨(R (R Z1151 u55 55) u151 151),Z2106,Z3184,Z4163⟩⟩,⟨⟨(R u65 Z237 65),Z1421,(R u109 Z2364 109),Z3916⟩,⟨Z611,(R u34 (R u1 Z1668 1) 34),Z2693,Z4027⟩,⟨Z935,(R (R Z1983 u55 55) u167 167),Z2998,Z4102⟩,⟨Z1192,Z2183,(R u63 Z3233 63),Z1192⟩⟩,⟨⟨(R u79 Z335 79),Z1446,(R (R Z2457 u16 16) u176 176),Z3937⟩,⟨(R u80 Z713 80),Z1746,Z2795,Z4044⟩,⟨(R u18 Z972 18),Z2025,(R u63 Z3035 63),Z4121⟩,⟨Z1231,Z2230,(R u63 Z3271 63),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),Z2270,Z3745⟩,⟨Z512,Z1541,(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨(R u80 Z818 80),(R u98 Z1836 98),(R u119 Z2891 119),Z4066⟩,⟨Z1076,Z2060,(R (R Z3119 u123 123) u128 128),Z4151⟩⟩,⟨⟨Z176,(R (R Z1389 u95 95) u123 123),Z2343,Z3901⟩,⟨(R u79 Z555 79),(R Z1628 u160 160),(R u119 Z2639 119),Z4012⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R Z2962 u123 123),Z4090⟩,⟨Z1161,(R u34 Z2128 34),(R Z3200 u190 190),Z4167⟩⟩,⟨⟨Z276,Z1426,Z2369,Z3922⟩,⟨Z626,(R u98 (R u65 Z1694 65) 98),Z2699,Z4031⟩,⟨Z949,Z1988,Z3010,Z4108⟩,⟨Z1210,(R Z2195 u171 171),(R u63 Z3239 63),Z1210⟩⟩,⟨⟨(R u79 Z344 79),(R Z1471 u157 157),(R (R Z2461 u16 16) u176 176),Z3943⟩,⟨(R u80 (R u79 Z755 79) 80),Z1779,(R Z2804 u117 117),Z4048⟩,⟨(R u82 Z999 82),Z2039,Z3071,Z4134⟩,⟨Z1236,Z2242,Z3317,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1332 82),(R u109 Z2307 109),Z3774⟩,⟨Z532,(R Z1547 u93 93),(R (R Z2615 u55 55) u179 179),Z3992⟩,⟨(R u80 Z822 80),(R u98 Z1840 98),Z2912,Z4072⟩,⟨(R u82 Z1113 82),Z2064,(R Z3123 u128 128),Z4155⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2354 u45 45),Z3906⟩,⟨Z562,(R (R Z1632 u16 16) u160 160),Z2664,(R Z4018 u93 93)⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z2977,(R Z4094 u117 117)⟩,⟨(R u119 Z1174 119),(R u98 Z2151 98),Z3222,(R u119 Z1174 119)⟩⟩,⟨⟨(R Z299 u66 66),Z1430,Z2381,Z3927⟩,⟨(R u109 Z651 109),(R u98 Z1731 98),(R (R Z2724 u55 55) u181 181),Z4035⟩,⟨Z961,(R u119 Z2000 119),Z3017,Z4112⟩,⟨Z1217,Z2205,(R u63 Z3246 63),Z1217⟩⟩,⟨⟨Z402,Z1503,(R u80 Z2479 80),Z3948⟩,⟨(R u80 (R u79 Z806 79) 80),Z1790,(R u127 (R u119 Z2849 119) 127),(R Z4052 u93 93)⟩,⟨(R u82 Z1009 82),Z2043,Z3080,Z4138⟩,⟨Z1264,Z2254,Z3488,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1286 u93 93),Z2259,Z3613⟩,⟨(R u65 Z446 65),Z1510,(R Z2537 u117 117),Z3955⟩,⟨(R u80 (R u79 Z811 79) 80),Z1798,(R (R Z2880 u55 55) u184 184),(R Z4058 u93 93)⟩,⟨Z1023,Z2052,(R Z3094 u188 188),(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1366 u155 155),(R (R u109 Z2324 109) u111 111),Z3855⟩,⟨(R u79 Z544 79),(R u63 Z1560 63),Z2623,Z4004⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),(R Z2938 u185 185),Z4077⟩,⟨(R u82 Z1121 82),(R u109 Z2097 109),(R u63 Z3137 63),(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),Z1402,(R u109 Z2361 109),(R Z3913 u117 117)⟩,⟨(R u80 Z608 80),(R (R Z1654 u95 95) u128 128),Z2690,Z4023⟩,⟨Z917,Z1976,Z2994,Z4099⟩,⟨Z1188,(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128),Z1188⟩⟩,⟨⟨(R u79 Z331 79),Z1440,Z2435,Z3934⟩,⟨(R u80 Z698 80),(R u98 Z1740 98),Z2768,Z4041⟩,⟨Z966,Z2019,(R u63 Z3029 63),Z4118⟩,⟨Z1227,(R (R Z2222 u111 111) u123 123),(R u63 Z3268 63),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2266,Z3641⟩,⟨(R u65 Z452 65),Z1519,(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R u80 Z815 80),(R u98 Z1827 98),(R u119 Z2886 119),(R Z4062 u93 93)⟩,⟨(R Z1072 u117 117),Z2056,Z3113,Z4147⟩⟩,⟨⟨(R u65 Z130 65),Z1375,Z2329,Z3896⟩,⟨(R u79 Z550 79),(R u63 Z1571 63),(R u119 Z2632 119),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2959 u123 123) u125 125),Z4082⟩,⟨(R (R Z1153 u55 55) u151 151),(R u109 Z2109 109),Z3197,Z4164⟩⟩,⟨⟨(R u65 Z238 65),Z1423,(R u109 Z2365 109),Z3917⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),Z2695,Z4028⟩,⟨Z937,(R (R Z1984 u55 55) u167 167),Z3003,Z4103⟩,⟨Z1199,(R Z2191 u171 171),(R u63 Z3235 63),Z1199⟩⟩,⟨⟨(R u79 Z340 79),Z1455,(R (R Z2458 u16 16) u176 176),Z3938⟩,⟨Z722,Z1763,Z2799,(R Z4045 u117 117)⟩,⟨(R u18 Z981 18),Z2027,(R u63 Z3036 63),Z4122⟩,⟨Z1232,Z2233,(R u63 Z3272 63),Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1325 82),Z2271,Z3756⟩,⟨Z515,Z1542,(R u98 (R u82 Z2586 82) 98),(R Z3985 u93 93)⟩,⟨(R u80 Z819 80),(R u98 Z1837 98),(R u119 Z2892 119),Z4067⟩,⟨(R u18 Z1087 18),Z2061,(R (R Z3120 u123 123) u128 128),Z4152⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1390 u95 95) u123 123),Z2344,(R Z3902 u93 93)⟩,⟨(R u79 Z556 79),(R (R Z1629 u16 16) u160 160),(R Z2644 u123 123),Z4014⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4091⟩,⟨(R u119 Z1162 119),(R u34 Z2131 34),(R Z3201 u190 190),(R u119 Z1162 119)⟩⟩,⟨⟨Z289,Z1427,Z2371,Z3923⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1695 65) 98),Z2707,Z4032⟩,⟨Z951,(R u119 Z1990 119),Z3013,(R Z4109 u117 117)⟩,⟨Z1211,(R Z2196 u171 171),(R u63 Z3240 63),Z1211⟩⟩,⟨⟨(R u79 Z346 79),(R Z1472 u157 157),Z2472,Z3944⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1780,(R u127 (R u119 Z2837 119) 127),Z4049⟩,⟨(R u82 Z1000 82),Z2040,Z3073,Z4135⟩,⟨Z1247,Z2250,Z3318,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1341,(R u109 Z2309 109),Z3823⟩,⟨(R u79 Z539 79),(R Z1549 u93 93),(R (R Z2616 u55 55) u179 179),Z3994⟩,⟨(R u80 Z823 80),(R u98 Z1841 98),Z2921,Z4073⟩,⟨(R u82 Z1114 82),(R Z2086 u45 45),(R u63 Z3125 63),Z4156⟩⟩,⟨⟨Z194,Z1394,(R u109 Z2356 109),Z3907⟩,⟨Z565,Z1643,Z2665,Z4019⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2978,Z4095⟩,⟨(R Z1176 u95 95),(R u98 Z2152 98),Z3223,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1433,(R u63 Z2388 63),Z3928⟩,⟨(R u109 Z653 109),(R u98 Z1735 98),(R (R Z2726 u55 55) u181 181),Z4036⟩,⟨Z962,(R u119 Z2003 119),(R u63 Z3019 63),Z4113⟩,⟨Z1222,Z2211,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1222⟩⟩,⟨⟨(R u1 Z423 1),Z1504,(R (R Z2482 u111 111) u128 128),Z3949⟩,⟨(R u80 (R u79 Z807 79) 80),Z1791,(R u127 (R u119 Z2850 119) 127),(R Z4053 u93 93)⟩,⟨(R u82 Z1010 82),Z2044,Z3083,Z4139⟩,⟨Z1265,Z2255,Z3495,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1290 18),Z2261,Z3635⟩,⟨(R u65 Z447 65),Z1512,(R Z2539 u117 117),(R Z3956 u117 117)⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1810 34),(R (R Z2881 u55 55) u184 184),(R Z4059 u93 93)⟩,⟨Z1038,Z2053,(R Z3096 u188 188),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1367 u155 155),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3857⟩,⟨(R u79 Z545 79),(R u63 Z1562 63),(R u119 Z2626 119),Z4005⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1887 109),Z2947,Z4078⟩,⟨Z1126,(R u109 Z2102 109),(R u63 Z3139 63),(R Z4161 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R u109 Z2362 109),Z3914⟩,⟨(R u80 Z609 80),(R u34 (R u1 Z1663 1) 34),Z2691,Z4025⟩,⟨Z922,(R (R Z1979 u55 55) u167 167),Z2995,Z4100⟩,⟨Z1190,Z2170,(R Z3229 u128 128),Z1190⟩⟩,⟨⟨Z333,Z1441,Z2446,(R Z3935 u117 117)⟩,⟨(R u80 Z700 80),(R u98 Z1742 98),Z2793,Z4042⟩,⟨Z967,Z2020,(R u63 Z3030 63),(R Z4119 u117 117)⟩,⟨Z1228,Z2223,(R u63 Z3269 63),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1319 82),Z2267,Z3647⟩,⟨Z455,Z1539,(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨(R u80 Z816 80),(R u98 Z1828 98),(R u119 Z2888 119),(R Z4063 u93 93)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2058,Z3117,Z4148⟩⟩,⟨⟨Z139,Z1381,Z2341,Z3899⟩,⟨(R u79 Z551 79),Z1606,(R u119 Z2633 119),Z4009⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125),Z4085⟩,⟨(R (R Z1154 u55 55) u151 151),Z2114,(R Z3198 u190 190),Z4165⟩⟩,⟨⟨(R u65 Z239 65),Z1424,Z2367,Z3918⟩,⟨Z618,(R u98 (R u65 Z1689 65) 98),Z2696,(R Z4029 u117 117)⟩,⟨Z941,Z1985,Z3004,Z4105⟩,⟨Z1201,(R Z2193 u171 171),(R u63 Z3236 63),Z1201⟩⟩,⟨⟨(R u79 Z341 79),(R Z1469 u157 157),(R (R Z2459 u16 16) u176 176),Z3939⟩,⟨(R u80 (R u79 Z751 79) 80),Z1770,(R Z2800 u117 117),Z4046⟩,⟨(R u82 Z997 82),Z2030,(R u63 Z3037 63),Z4123⟩,⟨Z1233,Z2236,(R u63 Z3273 63),Z1233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1328 82),Z2273,Z3757⟩,⟨Z522,Z1545,(R u98 (R u82 Z2587 82) 98),(R Z3986 u93 93)⟩,⟨(R u80 Z820 80),(R u98 Z1838 98),Z2897,Z4068⟩,⟨(R u82 Z1107 82),Z2062,(R Z3121 u123 123),(R Z4153 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1391 u123 123),Z2345,Z3903⟩,⟨(R u79 Z557 79),(R (R Z1630 u16 16) u160 160),Z2647,Z4016⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z2965,Z4092⟩,⟨(R u119 Z1165 119),(R u98 Z2145 98),Z3220,(R u119 Z1165 119)⟩⟩,⟨⟨Z293,Z1428,Z2374,(R Z3924 u93 93)⟩,⟨(R u79 Z646 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u181 181),Z4033⟩,⟨Z952,(R u119 Z1996 119),Z3015,Z4110⟩,⟨Z1213,Z2198,(R u63 Z3242 63),Z1213⟩⟩,⟨⟨Z349,(R Z1473 u157 157),(R u80 Z2474 80),(R Z3945 u93 93)⟩,⟨(R u80 (R u79 Z804 79) 80),Z1781,(R u127 (R u119 Z2840 119) 127),(R Z4050 u93 93)⟩,⟨(R u82 Z1007 82),Z2041,Z3075,(R Z4136 u117 117)⟩,⟨Z1248,Z2252,Z3327,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1356,(R u109 Z2311 109),Z3842⟩,⟨Z541,(R Z1550 u93 93),(R (R Z2619 u55 55) u179 179),Z3996⟩,⟨(R u80 Z829 80),Z1850,(R Z2933 u185 185),(R Z4074 u117 117)⟩,⟨(R u82 Z1115 82),(R u109 Z2091 109),(R u63 Z3126 63),Z4157⟩⟩,⟨⟨(R u1 Z212 1),Z1397,(R u109 Z2357 109),Z3909⟩,⟨(R u80 Z597 80),(R u80 Z1644 80),Z2678,Z4020⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z2989,Z4096⟩,⟨Z1182,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z1182⟩⟩,⟨⟨Z310,Z1436,(R u63 Z2390 63),Z3929⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1736 98),Z2753,Z4037⟩,⟨Z963,(R Z2006 u111 111),(R u63 Z3023 63),Z4115⟩,⟨Z1223,(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63),Z1223⟩⟩,⟨⟨(R u1 Z426 1),Z1506,Z2488,Z3950⟩,⟨(R u80 (R u79 Z808 79) 80),Z1792,(R u127 (R u119 Z2852 119) 127),(R Z4054 u93 93)⟩,⟨(R u82 Z1011 82),Z2045,Z3091,Z4140⟩,⟨Z1277,Z2256,Z3496,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1303 18),Z2262,Z3637⟩,⟨(R u65 Z449 65),Z1514,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1813 34),(R (R Z2883 u55 55) u184 184),(R (R Z4060 u93 93) u117 117)⟩,⟨Z1052,Z2054,Z3111,Z4145⟩⟩,⟨⟨(R u65 Z128 65),Z1369,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3866⟩,⟨Z546,(R u63 Z1566 63),(R u119 Z2627 119),Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1893 109),Z2948,Z4079⟩,⟨Z1129,(R u109 Z2103 109),Z3177,Z4162⟩⟩,⟨⟨(R u65 Z233 65),Z1413,(R u109 Z2363 109),Z3915⟩,⟨(R u80 Z610 80),(R u34 (R u1 Z1666 1) 34),Z2692,Z4026⟩,⟨Z934,(R (R Z1982 u55 55) u167 167),Z2997,Z4101⟩,⟨Z1191,Z2178,(R u63 Z3232 63),Z1191⟩⟩,⟨⟨(R u79 Z334 79),Z1442,(R Z2456 u176 176),Z3936⟩,⟨(R u80 Z710 80),(R u98 (R Z1745 u66 66) 98),Z2794,Z4043⟩,⟨Z969,Z2021,(R u63 Z3031 63),Z4120⟩,⟨Z1229,Z2229,(R u63 Z3270 63),Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1322 82),Z2269,Z3703⟩,⟨(R Z510 u66 66),Z1540,(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R u80 Z817 80),(R u98 Z1829 98),(R u119 Z2889 119),(R Z4064 u93 93)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2059,(R (R Z3118 u123 123) u128 128),Z4150⟩⟩,⟨⟨Z172,(R Z1388 u95 95),Z2342,Z3900⟩,⟨Z554,(R (R Z1627 u16 16) u160 160),Z2636,Z4010⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4086⟩,⟨(R (R Z1155 u55 55) u151 151),(R u34 Z2125 34),(R Z3199 u190 190),Z4166⟩⟩,⟨⟨Z244,Z1425,Z2368,Z3921⟩,⟨Z624,(R u98 (R u65 Z1692 65) 98),Z2697,Z4030⟩,⟨Z948,(R u119 Z1987 119),Z3007,Z4107⟩,⟨Z1202,(R Z2194 u171 171),(R u63 Z3237 63),Z1202⟩⟩,⟨⟨(R u79 Z343 79),(R Z1470 u157 157),(R (R Z2460 u16 16) u176 176),Z3942⟩,⟨(R u80 (R u79 Z752 79) 80),Z1777,(R Z2802 u117 117),Z4047⟩,⟨(R u82 Z998 82),Z2031,Z3042,Z4133⟩,⟨Z1235,Z2241,(R u63 Z3274 63),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),Z2275,Z3765⟩,⟨Z528,Z1546,Z2594,Z3988⟩,⟨(R u80 Z821 80),(R u98 Z1839 98),(R Z2911 u128 128),Z4070⟩,⟨(R u82 Z1109 82),Z2063,(R (R Z3122 u123 123) u128 128),Z4154⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1392 u95 95) u123 123),Z2348,Z3905⟩,⟨Z558,(R (R Z1631 u16 16) u160 160),Z2652,Z4017⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z2966,(R Z4093 u117 117)⟩,⟨(R u119 Z1168 119),(R u98 Z2148 98),Z3221,(R u119 Z1168 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1429,Z2375,Z3925⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1730 98),(R (R Z2722 u55 55) u181 181),(R Z4034 u93 93)⟩,⟨Z960,Z1997,Z3016,Z4111⟩,⟨Z1216,Z2200,(R u63 Z3243 63),Z1216⟩⟩,⟨⟨(R u80 Z397 80),Z1500,(R u80 Z2476 80),Z3946⟩,⟨(R u80 (R u79 Z805 79) 80),Z1789,(R u127 (R u119 Z2841 119) 127),(R Z4051 u93 93)⟩,⟨(R u82 Z1008 82),Z2042,Z3079,Z4137⟩,⟨Z1259,Z2253,Z3328,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1363 u155 155),(R u109 Z2320 109),Z3848⟩,⟨Z542,(R Z1551 u93 93),(R (R Z2620 u55 55) u179 179),Z3999⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R Z2934 u185 185),Z4075⟩,⟨(R u82 Z1119 82),Z2093,(R u63 Z3128 63),(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1400,(R u109 Z2358 109),Z3911⟩,⟨(R u80 Z598 80),(R u80 Z1646 80),Z2681,Z4021⟩,⟨(R u82 Z914 82),Z1955,Z2991,Z4097⟩,⟨Z1184,(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),Z1184⟩⟩,⟨⟨(R u79 Z328 79),Z1438,(R u63 Z2399 63),Z3931⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1737 98),Z2755,Z4038⟩,⟨Z964,Z2011,(R u63 Z3024 63),Z4116⟩,⟨Z1224,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63),Z1224⟩⟩,⟨⟨(R u65 Z440 65),Z1507,Z2499,Z3952⟩,⟨(R u80 (R u79 Z809 79) 80),Z1795,(R u119 (R Z2855 u117 117) 119),(R Z4056 u93 93)⟩,⟨(R u82 Z1012 82),Z2046,(R Z3092 u188 188),Z4141⟩,⟨(R Z1282 u93 93),Z2257,Z3506,(R Z1282 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
