import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139101174472877) (lf 127008828350631) (lf 10940022812)) (node (lf 1286173) (lf 15638012103) (lf 132507192074449) (lf 136351925076026)) (node (lf 7315234859) (lf 102158438002440724053245970) (lf 136905641238745) (lf 1876074)) (node (lf 12148170901) (lf 53332555817037) (lf 8658034801) (lf 12148170901))) (node (node (lf 900812294115631238) (lf 106115490054320) (lf 132506789404841) (lf 11677319203)) (node (lf 319523) (lf 58829979607051) (lf 4501537042520553046098) (lf 14362001475)) (node (lf 495430047092826150) (lf 14564368533) (lf 8255332443) (lf 136355548954736)) (node (lf 35737953443865) (lf 1135028616360984732) (lf 3342661) (lf 35737953443865))) (node (node (lf 113261375783046) (lf 1745091) (lf 110016824881924623227781164) (lf 16241680498)) (node (lf 1026919682631073954) (lf 495447641426616394) (lf 1126034063570387122) (lf 126457662455886)) (node (lf 106114751783085) (lf 1777753) (lf 139105067245789) (lf 106114751783085)) (node (lf 9150449853405299277976) (lf 15101296856) (lf 95667175669776) (lf 9150449853405299277976))) (node (node (lf 954862087519248530) (lf 113812943986823) (lf 7449927759) (lf 133052584837166)) (node (lf 11342766217) (lf 132505178595529) (lf 9298276040563618513076) (lf 15033172058)) (node (lf 8855234388183685070992) (lf 136904298930389) (lf 1056831) (lf 8855234388183685070992)) (node (lf 68723839311931) (lf 2007269) (lf 10939990040) (lf 68723839311931)))) (node (node (node (lf 1335443) (lf 7084401006900703232156) (lf 1044962122311188646) (lf 13087506460)) (node (lf 14832607389) (lf 14027399305) (lf 132507057856689) (lf 117660629778496)) (node (lf 12685025453) (lf 1089988771796639938) (lf 136905574121688) (lf 16644874360)) (node (lf 16443187381) (lf 68725987057693) (lf 8657969217) (lf 16443187381))) (node (node (lf 112160656195725) (lf 12953518256) (lf 136905372803241) (lf 12886237248)) (node (lf 1466531) (lf 7315529805) (lf 138005152948451) (lf 1876163)) (node (lf 131403519221927) (lf 9003002018649834406036) (lf 8255135803) (lf 138555109113976)) (node (lf 16711622837) (lf 6376087639) (lf 3342691) (lf 16711622837))) (node (node (lf 11879456905) (lf 1745101) (lf 139104127393965) (lf 105564793733166)) (node (lf 11745435815) (lf 1071971074416656582) (lf 2007157) (lf 136353267253326)) (node (lf 132503030849705) (lf 53332287332377) (lf 139104664527069) (lf 132503030849705)) (node (lf 549473243426676786) (lf 1859683) (lf 113259361976336) (lf 549473243426676786))) (node (node (lf 48930482233367) (lf 127008023109831) (lf 16175194319) (lf 12482797626)) (node (lf 15637815465) (lf 132506252353741) (lf 8121147507) (lf 16107044954)) (node (lf 12550840499) (lf 123709622395033) (lf 974959) (lf 12550840499)) (node (lf 68723570810909) (lf 65427854647335) (lf 13087473688) (lf 68723570810909)))) (node (node (node (lf 11208302727) (lf 4228341807) (lf 66528037642343) (lf 123155772080156)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 1085498367919587504) (lf 126456722931776)) (node (lf 15906349229) (lf 5973385299) (lf 136904768684216) (lf 133056342933606)) (node (lf 12349489318) (lf 123709890863261) (lf 3326211) (lf 12349489318))) (node (node (lf 13892722823) (lf 811075) (lf 61030211084363) (lf 14362001443)) (node (lf 1417379) (lf 15906513101) (lf 134706483716275) (lf 16241942642)) (node (lf 1071953480082866342) (lf 4353854988144777773078) (lf 138555311407290) (lf 1071953480082866342)) (node (lf 12416524441) (lf 53332555800657) (lf 3244397) (lf 12416524441))) (node (node (lf 1220755) (lf 1630279) (lf 1957999) (lf 117659421818926)) (node (lf 11745419399) (lf 62128917192783) (lf 139104933028083) (lf 14362124374)) (node (lf 106114751766673) (lf 136903762043093) (lf 1139548161054703804) (lf 106114751766673)) (node (lf 138001394393259) (lf 1089996469384528034) (lf 15369109520) (lf 138001394393259))) (node (node (lf 118759605084308) (lf 7896134315035445444742) (lf 16040714415) (lf 12482986042)) (node (lf 1400875) (lf 123709085524113) (lf 7986896983) (lf 15369764960)) (node (lf 12550824083) (lf 9150562459341049888920) (lf 778303) (lf 12550824083)) (node (lf 139101174472891) (lf 4353927053985891008550) (lf 123155503644696) (lf 139101174472891)))) (node (node (node (lf 13356032135) (lf 4722659250934311747616) (lf 66528037642281) (lf 131951865233436)) (node (lf 35736342700049) (lf 58829979623499) (lf 1990771) (lf 136352327729216)) (node (lf 61026184060971) (lf 14832804051) (lf 8389615723) (lf 16241279082)) (node (lf 1507494) (lf 1135030266232471756) (lf 3326245) (lf 1507494))) (node (node (lf 1433735) (lf 1859779) (lf 4501501009324950503466) (lf 1876131)) (node (lf 1876137) (lf 8707854109071898132620) (lf 138005018468531) (lf 13825163342)) (node (lf 35737416622097) (lf 14497276114) (lf 4722929499901061201980) (lf 35737416622097)) (node (lf 136902151184565) (lf 4722803383716721328160) (lf 3187075) (lf 136902151184565))) (node (node (lf 14161436819) (lf 47834057990151) (lf 7584210991) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 139104664576181) (lf 131955757547606)) (node (lf 132504104607913) (lf 123709622509721) (lf 1056891) (lf 132504104607913)) (node (lf 1126003273486450858) (lf 958565) (lf 133050571571216) (lf 1126003273486450858))) (node (node (lf 1532061) (lf 5973352521) (lf 62129722499121) (lf 126456320278586)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 4722911483303528562776) (lf 133055940280416)) (node (lf 8929061900174174208146) (lf 549490837760467026) (lf 8658067577) (lf 8929061900174174208146)) (node (lf 139100906021021) (lf 131407277777063) (lf 131951596797976) (lf 139100906021021))))) (node (node (node (node (lf 1204359) (lf 139101174472861) (lf 131407143297191) (lf 95667980976156)) (node (lf 414364153214640148) (lf 13490512009) (lf 132507192074417) (lf 138550948364346)) (node (lf 11879686315) (lf 133605092925651) (lf 136905641238713) (lf 16108003440)) (node (lf 16443154611) (lf 68725987057755) (lf 8658034785) (lf 16443154611))) (node (node (lf 900812294652502150) (lf 106115490054320) (lf 136904835915977) (lf 11678277678)) (node (lf 811043) (lf 13691871426) (lf 4501537042520553046066) (lf 14362894422)) (node (lf 495430047025676326) (lf 16443482325) (lf 8255332411) (lf 138554572243056)) (node (lf 66524816023577) (lf 6510338139) (lf 3162451) (lf 66524816023577))) (node (node (lf 1187857) (lf 1679561) (lf 139104396091597) (lf 16644333688)) (node (lf 1368103) (lf 495447641426616390) (lf 1099011914909499570) (lf 13825294414)) (node (lf 97318524526737) (lf 66526963769431) (lf 139105067180253) (lf 97318524526737)) (node (lf 1531963) (lf 15101296848) (lf 102264245534736) (lf 1531963))) (node (node (lf 47830433718291) (lf 127008023060679) (lf 7449927727) (lf 136351119769646)) (node (lf 15637749927) (lf 132506252353743) (lf 9150688575524852891828) (lf 1876058)) (node (lf 1466419) (lf 123709622493337) (lf 1007735) (lf 1466419)) (node (lf 68723570860085) (lf 1892455) (lf 95667712540696) (lf 68723570860085)))) (node (node (node (lf 1597587) (lf 9298010295745849426076) (lf 1071984270166769830) (lf 113260167282716)) (node (lf 990895282651824268) (lf 15638143177) (lf 132507057660081) (lf 12885639232)) (node (lf 11879686285) (lf 963886882651390098) (lf 136905574121656) (lf 16913309820)) (node (lf 12685058197) (lf 139103322218709) (lf 8657838145) (lf 12685058197))) (node (node (lf 112161729937549) (lf 581699) (lf 8855486620552901755048) (lf 1597603)) (node (lf 1859747) (lf 14832738507) (lf 138005152948435) (lf 15436636262)) (node (lf 16040468655) (lf 1761367) (lf 16980599027) (lf 16040468655)) (node (lf 12953526441) (lf 6376087631) (lf 3228009) (lf 12953526441))) (node (node (lf 14026940553) (lf 1876173) (lf 1135039063399366860) (lf 11677491246)) (node (lf 127005338443943) (lf 1712209) (lf 68727597867123) (lf 138552290541646)) (node (lf 106114751783057) (lf 53332287234073) (lf 139104664527037) (lf 106114751783057)) (node (lf 549473243426676778) (lf 63229100089443) (lf 117657408552976) (lf 549473243426676778))) (node (node (lf 119309428007061) (lf 118211393151111) (lf 16175194287) (lf 13087752250)) (node (lf 12416524425) (lf 123709085556881) (lf 8121147495) (lf 16241279066)) (node (lf 12148170899) (lf 136904298930329) (lf 974911) (lf 12148170899)) (node (lf 106115557187765) (lf 4353927054535982596166) (lf 113259898847256) (lf 106115557187765)))) (node (node (node (lf 13355786375) (lf 1581121) (lf 62129454243913) (lf 15369207836)) (node (lf 35736342732817) (lf 1663051) (lf 1085498367919390896) (lf 12885770304)) (node (lf 15906218125) (lf 6241820755) (lf 1121530463204868280) (lf 136354877866086)) (node (lf 12349489318) (lf 139103322218653) (lf 3350935) (lf 12349489318))) (node (node (lf 1433745) (lf 1630403) (lf 59930564976683) (lf 14362632278)) (node (lf 1482915) (lf 14027432077) (lf 134706483585203) (lf 16644595832)) (node (lf 1450033) (lf 119311441748167) (lf 2072701) (lf 1450033)) (node (lf 16711622825) (lf 4722803383716721393744) (lf 3342701) (lf 16711622825))) (node (node (lf 12013707411) (lf 47834058006599) (lf 7584211051) (lf 11677679662)) (node (lf 15503581351) (lf 53331750412305) (lf 136905641320661) (lf 15369683030)) (node (lf 132504104607917) (lf 119311441764505) (lf 1139548161054572732) (lf 132504104607917)) (node (lf 16845873339) (lf 827491) (lf 126453501706256) (lf 16845873339))) (node (node (lf 118759605084296) (lf 8486430125394151096454) (lf 1080995317645164718) (lf 123157785346106)) (node (lf 58827831877675) (lf 132505178546321) (lf 7986798679) (lf 126458870415456)) (node (lf 16308986035) (lf 9150593986187708924056) (lf 4722915986902753198142) (lf 16308986035)) (node (lf 139100906021045) (lf 131407277777123) (lf 15369175064) (lf 139100906021045)))) (node (node (node (lf 110511187370119) (lf 4722659250934311682080) (lf 108807751488355205353373736) (lf 133051376877596)) (node (lf 53328528744465) (lf 58829979639883) (lf 65428794531939) (lf 138551351017536)) (node (lf 34637770743847) (lf 16443416787) (lf 8389615707) (lf 16643981418)) (node (lf 1458342) (lf 1008927826794610844) (lf 3350935) (lf 1458342))) (node (node (lf 1695879) (lf 11953940565911115726914) (lf 4501501008774590709802) (lf 15436374118)) (node (lf 1482925) (lf 1695823) (lf 133605898215603) (lf 123159127523406)) (node (lf 62126769446959) (lf 118761685926086) (lf 4722929499900524331068) (lf 62126769446959)) (node (lf 106115288604825) (lf 4722803383716452892704) (lf 83572547584016) (lf 106115288604825))) (node (node (lf 86321931657363) (lf 56630151012359) (lf 7449960551) (lf 126455514972206)) (node (lf 7046766631) (lf 123709085573325) (lf 139104933028053) (lf 133055269191766)) (node (lf 132503030800529) (lf 136903762043081) (lf 1056887) (lf 132503030800529)) (node (lf 1548349) (lf 1876195) (lf 136349106503696) (lf 1548349))) (node (node (lf 12550643859) (lf 7047094345) (lf 132507192107241) (lf 12483117114)) (node (lf 95669055742114) (lf 1728595) (lf 4722911483303528562744) (lf 136354475212896)) (node (lf 7852236853) (lf 549490837760467018) (lf 8658067569) (lf 7852236853)) (node (lf 106115557138589) (lf 128108608413863) (lf 133051108442136) (lf 106115557138589))))) (node (node (node (node (lf 1335431) (lf 139100905971869) (lf 1071984270166999238) (lf 102265050841116)) (node (lf 12684861589) (lf 14564335817) (lf 132507191877809) (lf 13087801408)) (node (lf 12684992683) (lf 118211795902611) (lf 136905641107641) (lf 16242221170)) (node (lf 12685090997) (lf 53332555816989) (lf 8658034753) (lf 12685090997))) (node (node (lf 112711552868493) (lf 12953551032) (lf 136904835915945) (lf 12482723875)) (node (lf 1368227) (lf 1679437) (lf 4501537042520552914994) (lf 1597530)) (node (lf 11879702699) (lf 14832803989) (lf 8255266907) (lf 136355683172466)) (node (lf 12953526453) (lf 6510338135) (lf 3318163) (lf 12953526453))) (node (node (lf 44533509529617) (lf 1745097) (lf 139104396091565) (lf 16912769148)) (node (lf 56628003282983) (lf 495447641359466566) (lf 9224471048769685307570) (lf 131955220676686)) (node (lf 132503030849709) (lf 53332287348761) (lf 139105067180221) (lf 132503030849709)) (node (lf 34638710399019) (lf 15101264080) (lf 105562780467216) (lf 34638710399019))) (node (node (lf 47830433718279) (lf 118210990497927) (lf 7449731119) (lf 138550143057966)) (node (lf 12416589993) (lf 123709085573265) (lf 9298262528114529304756) (lf 15435874394)) (node (lf 63225878454323) (lf 136903762026649) (lf 1007727) (lf 63225878454323)) (node (lf 68723570860061) (lf 65427854876711) (lf 102264782405656) (lf 68723570860061)))) (node (node (node (lf 106663500726406) (lf 4362592315) (lf 1071983720075411622) (lf 117658213859356)) (node (lf 18143888220177) (lf 14564270217) (lf 132506789224625) (lf 123158187999296)) (node (lf 15906250925) (lf 1089987672217763986) (lf 136905573990584) (lf 15435907174)) (node (lf 16443220149) (lf 123709890928797) (lf 3162371) (lf 16443220149))) (node (node (lf 1187975) (lf 614467) (lf 9150634525732254580904) (lf 13825064995)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 138005152948403) (lf 1597546)) (node (lf 131403384971431) (lf 65426915254355) (lf 16980598971) (lf 131403384971431)) (node (lf 12953526425) (lf 6376054863) (lf 3342697) (lf 12953526425))) (node (node (lf 936845489248239752) (lf 1876181) (lf 1080994217999302828) (lf 13087653934)) (node (lf 11342766215) (lf 53331750412365) (lf 68727597867061) (lf 14362034262)) (node (lf 132504104607919) (lf 66526963769369) (lf 139104664395965) (lf 132504104607919)) (node (lf 12685107379) (lf 106994141352965631956762658) (lf 9664413712) (lf 12685107379))) (node (node (lf 101165338624136) (lf 127007486173319) (lf 16040911055) (lf 113262180548666)) (node (lf 15637881001) (lf 132505178579089) (lf 8121147479) (lf 16643981402)) (node (lf 16308936883) (lf 9150593986187843240136) (lf 909407) (lf 16308936883)) (node (lf 106115557187757) (lf 4353927054535982596134) (lf 117657945423896) (lf 106115557187757)))) (node (node (node (lf 1368199) (lf 35738221944865) (lf 62129454243881) (lf 126454307012636)) (node (lf 53328528777233) (lf 50033081294923) (lf 1085498367650955440) (lf 131954281152576)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 2056315) (lf 138553901154406)) (node (lf 1507506) (lf 139103053717661) (lf 3178789) (lf 1507506))) (node (node (lf 1695889) (lf 1663171) (lf 4501501009324950700106) (lf 1335386)) (node (lf 1417385) (lf 15906611405) (lf 138005018599635) (lf 16913031292)) (node (lf 35737416622125) (lf 118761685926086) (lf 4722929499901061333084) (lf 35737416622125)) (node (lf 16711622809) (lf 3579091739248066953248) (lf 3309941) (lf 16711622809))) (node (node (lf 1466515) (lf 56630687899719) (lf 7584211047) (lf 123156980039726)) (node (lf 127005338427527) (lf 62127843434513) (lf 136905641320629) (lf 126458199326806)) (node (lf 132503030833297) (lf 123709622509769) (lf 1139548160517701820) (lf 132503030833297)) (node (lf 12550824107) (lf 860261) (lf 9664544784) (lf 12550824107))) (node (node (lf 972878684850651272) (lf 8486466154191170060422) (lf 1974385) (lf 12483076154)) (node (lf 58827831894059) (lf 132506252353681) (lf 2039929) (lf 15033253984)) (node (lf 16308920467) (lf 51133398278219) (lf 2056431) (lf 16308920467)) (node (lf 103916399599773) (lf 128108608643271) (lf 126454038577176) (lf 103916399599773)))) (node (node (node (lf 92919001391241) (lf 4722659250934043246624) (lf 136905372803303) (lf 136349911810076)) (node (lf 53330676293657) (lf 50033081278475) (lf 65428794531891) (lf 13825065027)) (node (lf 4058562945784431853606) (lf 14832836821) (lf 8389615675) (lf 16912449642)) (node (lf 1515577) (lf 1135030266232471708) (lf 3178821) (lf 1515577))) (node (node (lf 13892968583) (lf 1646787) (lf 1941613) (lf 1335402)) (node (lf 1876141) (lf 44535523139655) (lf 1126034063570518226) (lf 13825253454)) (node (lf 62125695688721) (lf 14497276102) (lf 4612235521360850026556) (lf 62125695688721)) (node (lf 136902151184553) (lf 123709890961617) (lf 85771570872336) (lf 136902151184553))) (node (node (lf 99516339658901) (lf 118211393167559) (lf 7449960527) (lf 11677810734)) (node (lf 11879653543) (lf 132505178595533) (lf 139104933028021) (lf 136353804124246)) (node (lf 132504104607889) (lf 119311441666201) (lf 1056879) (lf 132504104607889)) (node (lf 35738222026805) (lf 1908965) (lf 138548129792016) (lf 35738222026805))) (node (node (lf 1532051) (lf 14027399367) (lf 132507192107217) (lf 131953878499386)) (node (lf 102266125508770) (lf 63228026216531) (lf 4722911483303528431672) (lf 138553498501216)) (node (lf 12416622771) (lf 549490837693284426) (lf 8658067553) (lf 12416622771)) (node (lf 139101174472885) (lf 131407143526599) (lf 136349643374616) (lf 139101174472885))))) (node (node (node (node (lf 1597575) (lf 139100905906333) (lf 1071984270166999206) (lf 105563585773596)) (node (lf 14832345237) (lf 15638077641) (lf 132507057856721) (lf 113262583201856)) (node (lf 15906218155) (lf 133605092909203) (lf 136904835801273) (lf 16643981413)) (node (lf 12416622741) (lf 68725718605853) (lf 8657969249) (lf 12416622741))) (node (node (lf 112711552966797) (lf 12953551024) (lf 136905372803273) (lf 12483584058)) (node (lf 1400995) (lf 7315497035) (lf 4501537041969656250418) (lf 15033983072)) (node (lf 11879702695) (lf 16443416725) (lf 8255266875) (lf 138554706460786)) (node (lf 12416622745) (lf 6510338127) (lf 3162467) (lf 12416622745))) (node (node (lf 11879456909) (lf 1876169) (lf 132507057627309) (lf 102266258800686)) (node (lf 56628003266567) (lf 14027448519) (lf 1126033512673722546) (lf 133054732320846)) (node (lf 106114751783081) (lf 66526426882073) (lf 139105067049149) (lf 106114751783081)) (node (lf 4501284810151336230954) (lf 123709823844560) (lf 13087408144) (lf 4501284810151336230954))) (node (node (lf 1253401) (lf 127007083520135) (lf 16175194343) (lf 105565599039546)) (node (lf 11879653513) (lf 132505178595473) (lf 9298276040562678857908) (lf 868442)) (node (lf 63225878437907) (lf 136904298930377) (lf 1007679) (lf 63225878437907)) (node (lf 68723839311901) (lf 56631493189671) (lf 105563317338136) (lf 68723839311901)))) (node (node (node (lf 1122439) (lf 4362592303) (lf 1908841) (lf 10469720092)) (node (lf 35736342732825) (lf 15638012041) (lf 1085498367919587536) (lf 15369502784)) (node (lf 12684992653) (lf 1744981) (lf 1121530463204868280) (lf 131956831289446)) (node (lf 12416606375) (lf 139103322218701) (lf 3187075) (lf 12416606375))) (node (node (lf 11745239175) (lf 680003) (lf 9150666052578913616040) (lf 13825761358)) (node (lf 1384611) (lf 14832771277) (lf 134706483716307) (lf 16107724912)) (node (lf 16040452263) (lf 4353854988144777773126) (lf 16846315707) (lf 16040452263)) (node (lf 16711688377) (lf 1843297) (lf 3178861) (lf 16711688377))) (node (node (lf 5570207763) (lf 1026937276964864194) (lf 1135037413527748780) (lf 113261375242286)) (node (lf 15503532199) (lf 53331750412361) (lf 112434528969722038816768052) (lf 123159664394326)) (node (lf 132503030849681) (lf 123709622509781) (lf 1139548161054703836) (lf 132503030849681)) (node (lf 12685107371) (lf 1035953273856082082) (lf 123154966773776) (lf 12685107371))) (node (node (lf 118757524668552) (lf 127008023044231) (lf 16040911023) (lf 117660227125306)) (node (lf 15637749897) (lf 132506252353737) (lf 7986896999) (lf 16912449626)) (node (lf 133603213615283) (lf 8265118743802991411352) (lf 909375) (lf 133603213615283)) (node (lf 106115557187741) (lf 4353927054535982366758) (lf 10201284632) (lf 106115557187741)))) (node (node (node (lf 1630343) (lf 4722659250934311747632) (lf 66528037642313) (lf 10469851164)) (node (lf 53330676293661) (lf 58829174317131) (lf 1085497268139327664) (lf 133053792796736)) (node (lf 1433647) (lf 14564368595) (lf 8389615731) (lf 16107044970)) (node (lf 12349489318) (lf 139103053652125) (lf 3309861) (lf 12349489318))) (node (node (lf 13892968593) (lf 1728707) (lf 4501501009324950700074) (lf 15033720928)) (node (lf 1482921) (lf 14832738445) (lf 138005018599603) (lf 117661569302606)) (node (lf 35737416622121) (lf 118761685926086) (lf 4722929499901061333052) (lf 35737416622121)) (node (lf 106115288703129) (lf 4722803383716721393696) (lf 3252619) (lf 106115288703129))) (node (node (lf 1728659) (lf 56630687948871) (lf 7584211023) (lf 11677769774)) (node (lf 15503515783) (lf 62128917192781) (lf 139104664576213) (lf 14362165334)) (node (lf 106114751733905) (lf 136904298930391) (lf 1139544861982818492) (lf 106114751733905)) (node (lf 138001260109995) (lf 893029) (lf 131951059927056) (lf 138001260109995))) (node (node (lf 1286291) (lf 7047028807) (lf 62129722695761) (lf 15369453626)) (node (lf 58827831861259) (lf 8265082710607389065360) (lf 66528440393785) (lf 131956428636256)) (node (lf 133603213598867) (lf 4501428942933745877066) (lf 2048238) (lf 133603213598867)) (node (lf 139100906021037) (lf 131407277777095) (lf 10201415704) (lf 139100906021037)))) (node (node (node (lf 756688309946753158) (lf 106115557171377) (lf 132506789404873) (lf 138548935098396)) (node (lf 53330676293649) (lf 58829174300683) (lf 65428660183123) (lf 13826023502)) (node (lf 495430047092826154) (lf 16443449557) (lf 8255332459) (lf 133057014022256)) (node (lf 35737953542169) (lf 1135030266232406172) (lf 3293509) (lf 35737953542169))) (node (node (lf 1695919) (lf 1679555) (lf 68727060930667) (lf 16107462768)) (node (lf 1876149) (lf 4058707078566841499718) (lf 1126034063570518194) (lf 15369617486)) (node (lf 62126769446929) (lf 14430126278) (lf 139105067245805) (lf 62126769446929)) (node (lf 136902151184537) (lf 123709823844560) (lf 10939924496) (lf 136902151184537))) (node (node (lf 954862087250813074) (lf 127007486189767) (lf 7449960495) (lf 131953073193006)) (node (lf 12416524455) (lf 123709085573321) (lf 136905641074869) (lf 138552827412566)) (node (lf 7084346957107568115856) (lf 136903762043033) (lf 1056863) (lf 7084346957107568115856)) (node (lf 35738222026781) (lf 1941733) (lf 85772107743256) (lf 35738222026781))) (node (node (lf 12483526802) (lf 14564270279) (lf 132507192107185) (lf 133053390143546)) (node (lf 1417261) (lf 63228026183699) (lf 4722911483302723125304) (lf 15436914790)) (node (lf 12685058227) (lf 1810525) (lf 8658067521) (lf 12685058227)) (node (lf 106115557073053) (lf 131407143526567) (lf 138548666662936) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae09e813f0c91 0x1cac2e0813b0b89 0x115c1d382be8e57 0x115c360472d85a2) (w 0x28c1f6472f88aa 0xa1412747318142 0x1c3c22c865a8e67 0x1154231865e8e6b)) (q (w 0x4e410e47358e6a 0x1bcc20886fa8e6f 0x1cee09f821c8e73 0x13e239ec35d049d) (w 0x174a39fc41109d6 0x6523a0c70f05b2 0x11542b9474381be 0xfb23a3c4eb0e8b))) (q (q (w 0x38c21747498186 0x1d3609d821c8e97 0x1d3e37483850c31 0xeea3a8c1df0c31) (w 0x19223a9c2d90136 0x149c33847558422 0x13b436a47578a4a 0x116c387475989d6)) (q (w 0xe94366475b88a6 0x13cc36e43a58746 0x1b823acc7590e26 0xe961d286cf0752) (w 0x1d7633184ed0ca1 0x191a3afc0f5023d 0x323b0c20f041a 0x10b23b1c0a902ee)))) (q (q (q (w 0x85a3b2c28107f6 0x624273476783c2 0x13340f185368ed3 0xac424841e38af2) (w 0xcf23b5c575092a 0x13fa3b6c27d050a 0x13ac2bc876f8822 0x9cc16e824e8ee3)) (q (w 0x41c2a8477384fa 0x78410c4775820a 0x1de606984068eef 0x19243488467083a) (w 0xf123bdc6990d2a 0xb8c1e2477d86d2 0x1a8c319800c8eff 0x1e0e1ae806e8f03))) (q (q (w 0x144a3c2c20d0435 0xf8438481bf06d6 0x564114478787ba 0x1e2e17783c48f13) (w 0x1e36338851b0d05 0x1e3e333858b0ce5 0x1a2a3c8c57f0df9 0x323c9c6e10b16)) (q (w 0x1ec31ac6a50c6a 0xea436f47958ce2 0x1ad400647978dde 0x18a400647998c8a) (w 0x1a9c00646298d0a 0x189c00646378c6e 0x1e6e03b86278cd6 0x8a43cec1090415))))) (q (q (q (q (w 0xb7c127479f844a 0xf041e2838f0716 0x1e8e13482c88f43 0xe3c3d2c2db0785) (w 0xda41b187a7849e 0xe2c12747a98f42 0x43411347ab871e 0x1cf23d6c2010aaa)) (q (w 0xfc35c435386a6 0xeb4366473d8ca6 0x1ea435b47af8756 0xea41d586d30d46) (w 0xf8410485508f63 0x1ece05e80bf07be 0x93a3dac4710aed 0x1a3c34387b785b6))) (q (q (w 0x1b4c1d486e28f73 0x18e631c800c8f77 0x58c0e447bd849e 0xf7c1f0854e8f7f) (w 0x1b7c27687288f83 0x1f160d6806c8f87 0x8043e3c141044d 0x1f2e069819a8f93)) (q (w 0x1f3636784ed0df5 0x19dc33687a90d05 0x50406047cf8cd6 0x1c2c32286650fa3) (w 0x1f5628b85388fa7 0x1f4e3e981470cc9 0x18ce36986330181 0x1f5e1ef83e10aa1)))) (q (q (q (w 0x191638586450181 0x1a023ecc201044d 0x16623edc66f09da 0x14322c9c0ad0b26) (w 0x1f4314459989a2 0x15da3efc6670fbb 0x51c3e847e18a5a 0xf6c1f084be8fa3)) (q (w 0x294054819a8fc7 0x1f9e03e86348fcb 0xcfa3f4c443091d 0x1a5a3f5c233046e) (w 0x1a5a3f6c69909d2 0x323f7c68909e2 0x88a3f8c19500aa 0x134425f47f3829a))) (q (q (w 0x15fc2bc86988feb 0x93c17483be8fef 0x144426d84270f56 0x107439147f98a1a) (w 0xbf41bc47fb8e2a 0x1ffe2c286dc8ffb 0x200636582e30e45 0xbbc34f86bf0f55)) (q (w 0x1344284480385c6 0x16042c48698900b 0x202617483c2900f 0x1a6c34a824f0f56) (w 0x1b52405c6850d1e 0x1bea406c6d9083a 0x1bea407c57d0af2 0x1a62408c5810b0e)))))) (q (q (q (q (q (w 0x1bea409c68d0b06 0x204e409858b0b0a 0x205632d841d0cbd 0x14440c680e90181) (w 0x89a40bc1090a1a 0x206e100881982a6 0x207605280a90325 0x13d41b58787102e)) (q (w 0x1e1e0d682250452 0xb2411a82ab049d 0x5fc0c948178786 0x19ec29486e6903f) (w 0xb6c40b47578eae 0x34c40f87d09043 0x13b436947d1903a 0x214030481d8e12))) (q (q (w 0x1cc190818b00a2 0x207e0d682250f8a 0x208e069846f0815 0x209638882fd0dc9) (w 0x209e0f081df0c3d 0x20a633c81df0c29 0x20ae30d81df0cfd 0x20b634582fd0d2d)) (q (w 0x20be30181e70cc9 0x20c611982390819 0x51424981070261 0x1934006483385c6) (w 0x1f9400648358c46 0x18241cc7eb106f 0x20ee0288325010e 0x20f635b84610da9)))) (q (q (q (w 0x18be34f862f0019 0x20fe1ed83e10979 0x123a420c7730929 0xc1419c4843888e) (w 0x36605280d8908b 0x124c24882870859 0x116c22a8716908f 0x13cc27786da9093)) (q (w 0x1bdc2c187209097 0x5a40ec48119022 0xf84285484d83d6 0x5c40ca484f87ba) (w 0xa14145849490a3 0x1c5c22f865e90a7 0x1164229865c90ab 0xd0c331485590aa))) (q (q (w 0x117c37a48578ca2 0x1b8242dc65510b3 0x217630886fd070e 0x86242fc4cb09f9) (w 0x3d40e5486183ce 0xd1c27e486383ca 0x219e001807e90cb 0xcda434c0e502bd)) (q (w 0x14d219bc233046e 0x58c251486b887e 0x21be1d1863490db 0x113a438c1850415) (w 0x79429d487387be 0x21de07a812290eb 0x21e635d83ab0dc1 0x165443dc5b90b19))))) (q (q (q (q (w 0x170a43ec0ad0002 0x124a43fc66d006a 0xc8403048818266 0x894036807303d6) (w 0xa3614680209107 0x1f52442c2930869 0x1634000488783ca 0xf2c21b458d8b1e)) (q (w 0x222621f853a8b1f 0x872445c1330435 0xf2c21d488d8266 0x5641058222911f) (w 0x224e05a80b71123 0x21e41d183a70d71 0x2256170824e90f3 0x14d244bc1e50a71))) (q (q (w 0x77c10c48998712 0x227618f84e29137 0x227e2aa818d0a9d 0x15542a7818d09c5) (w 0x228e0d582229143 0x123a452c48b0899 0x21bc31b48a7883e 0x1552437c8790076)) (q (w 0x16e42d148a98646 0x132c36545a38b3a 0x22b617183be9157 0x22be01d803f1069) (w 0x175a458c40f09fd 0x13fa459c65f0272 0x4ec45948b5868e 0x1cac45948b7822e)))) (q (q (q (w 0xd5412e833c9167 0x1d0e3a180d89173 0x1ee23d1c46d0f45 0x1ee6343868505be) (w 0x13ea45dc1e50c0d 0xd3c1e044fb8822 0x22fe00c833e917b 0x18a2460c31d049d)) (q (w 0xcf2461c6870076 0x3a421648c58032 0xf02463c48f0926 0xd5412748c9863e) (w 0x42410448cb869e 0x233e0ce8198919b 0x93a468c26b067d 0x132c25048d386ce))) (q (q (w 0x235e02a819a91ab 0x702440c43d1101 0x10f429a48d9816a 0x237607a866691b7) (w 0x139246fc8cb0679 0x238628485110312 0x10aa471c17f0411 0x2396284850d01da)) (q (w 0x10d2473c0e90a21 0xb7c3db48e98792 0x11a417182c88f6f 0x23b63f586a291d7) (w 0x23be31a83a90f01 0x66a478c0df01b1 0x23d602a88f38e86 0x17862f485e10019))))))) (q (q (q (q (q (q (w 0x23de35f83ab0dc5 0x89a47cc4c909f9 0x58447dc229030a 0x167247ec0b70176) (w 0x167611d800110f6 0x139a43dc46f079d 0x1bb247fc54d031a 0xf02480c6c90756)) (q (w 0x241619c89038632 0x18ba057c0af0019 0x362483c6350756 0xcfc0cd8403025e) (w 0x1fc402b80550356 0x1f963f588390fca 0x23823f8c2ef049d 0x22a484c50907c2))) (q (q (w 0x5cc060807f03fe 0x242e0cc819b0356 0x242a486c8890d85 0xacc17488fd00be) (w 0x232c18b830d0786 0x54016833f11ee 0xc00280070072 0xec00b833d06b2)) (q (w 0x243436548fd8fca 0x5cc0cd490b8d8a 0x23f41c8807f121b 0xc5c47b830d1196) (w 0x5400b833f067a 0x1f9400180070076 0xf1415783c08fcb 0x90c124837111fb)))) (q (q (q (w 0x1ae41d486b6921f 0xec47749118f5e 0x11342a749139222 0x24562ba824f063e) (w 0x244a48bc19d0325 0x4f409049138fca 0x246e00188f49233 0x2444238891308da)) (q (w 0x6ac11247e58fca 0x247608482249227 0xa141e0491f8452 0x76c2aa49218786) (w 0x249618f854e9247 0x15d4174847d049e 0x247c074816088fb 0x24a6114850b124f))) (q (q (w 0x24ae32783ad0ca1 0x24b633783a90ce1 0x24be32883a90ca5 0x1ba2498c3870a75) (w 0xf3a499c6d90752 0xe9c32a43cf87b6 0x162c34d49358c9e 0x9241cf49378afa)) (q (w 0xb641dd439d873a 0x24e619184bc873f 0x143249dc1df0f09 0x1ba249ec50901da) (w 0x5cc263493f8a52 0x5ac0ca49418a5e 0x251617583c29287 0x1ff24a3c4e90ae5))))) (q (q (q (q (w 0xa742ce49498a52 0xd5c19c4295852a 0x16762bf8860853b 0x21860c184b309c5) (w 0x15ca227c2b5089d 0x132427c494b8b12 0x253e0ac8490929b 0x115c4a8c2d10581)) (q (w 0x114c21f843492a7 0xa0c01149558a32 0x1252009c0eb0026 0x15d44504957883a) (w 0xda41b1824e9143 0x234e1b088d292b3 0x113a3f8c2e90fe1 0x256e24a848f021a))) (q (q (w 0x93a4aec29b0875 0x257e4298491088e 0x2586208834d09fd 0x153a4b1c52f0aed) (w 0x3c01149658a56 0x9a419f4023809a 0x146c1c1837a92cf 0x25ae232857292d3)) (q (w 0x13fa4b6c0eb0041 0x13ac2b9496f8346 0x25ce39a865b12e3 0x194a4bac173097d) (w 0xb4c16049778a36 0x25ee16582be92f3 0x180c4bec385076d 0x1084203497f8ca6)))) (q (q (q (w 0xd341db4981819e 0x26161c183b69307 0x8924c3c0dd01b1 0xe241db49898406) (w 0x263623085729317 0xe1433281f90c05 0x6c40cc498f8706 0x168411d4991819a)) (q (w 0x264e28e85728b43 0x86239fc73f0cbd 0xb2c1dc4995813a 0x26662438508932f) (w 0x15ca4cdc3830765 0xc8c1e0499d8a36 0x15ca4d0c31f133f 0x1cfc32d49a389e6))) (q (q (w 0x269612b82be8e7f 0x180c4d3c1e50391 0x26ae04e83b69353 0xeca4d6c0170591) (w 0x3b411449af8596 0x26ce17189ac9363 0x14d24dac3410781 0xd42e049b78992)) (q (w 0xb244d682749373 0x26ee1a083b284eb 0xefa4dec35711c9 0xb441d949bf86ae) (w 0x270e0da85e29383 0xefa4e2c257065d 0xf0a4e3c2b50562 0xc5c48149c9856a)))))) (q (q (q (q (q (w 0x272e0d581929207 0x109420380df0a21 0x273e0678406939b 0x5b425f49d1884a) (w 0xd144e149d389aa 0x101c00c82709387 0x1d2c20649d5880a 0x1074284474b880a)) (q (w 0x27660d7819893af 0x6524edc4d112c9 0x6bc32449dd8a0a 0x19543d589da93bf) (w 0x19642bd85870cca 0x27c2e049e18c9a 0x279639a857293c7 0x14444f3c0e30855))) (q (q (w 0x27ae16583c293d3 0x194a2cfc59f0475 0x60c27349ed8706 0x8624f7c4bd098e) (w 0x160427c49f1811e 0x106a4f9c41109d6 0x36e1f583f101b6 0x324fac09f1371)) (q (w 0x180c2e08077005a 0x19343118097013e 0x27de1a083b68c47 0xfaa11dc5a30475) (w 0x14a41bd45a384ae 0x25ce28d897293f3 0x24ac4fdc34f0671 0x5cc3b0492b926a)))) (q (q (q (w 0x27f61c58964926b 0xdfc1c1854f0cc9 0x28061bf83b893ff 0xf12501c163038d) (w 0x281e1e18a05863a 0x2592504c40f0921 0x9a419a4a0b8f56 0x283e20e848e941b)) (q (w 0x198a508c57b0ae5 0x14324f0c9e10b02 0x2ac1e74a13835e 0x5e60548178879f) (w 0x138a185c2370615 0xf8427244e387c2 0xf4605583d089cb 0xc32138c23304e1))) (q (q (w 0x29c07e430d846e 0x3ee05380fa81fb 0x1d92184c2370611 0x8cc139476587ba) (w 0x13861f084e084e7 0x139a3b4c3e10ed1 0x8d415144e787c2 0x11361ef844c8547)) (q (w 0x10ba215c3dd0855 0xf7c225442f87ba 0x10b61ee842c8897 0x2272459c2131165) (w 0x2ac43d489d87c2 0x21861f0886090f7 0x78a47fc32311fd 0xf5420d41e38a3a))))) (q (q (q (q (w 0x106e1ec84ce87ab 0xc02220c3d70881 0x28c1e64301845e 0x133e1ef88a4879b) (w 0x1d4a452c3a312d1 0x8cc3b947538b0e 0x1d9e10687668ee7 0x20ca4b4c587073d)) (q (w 0x87c3e8483388d2 0x218e28e88628fa3 0xa5250ac38d0781 0xef423e422d845a) (w 0x11f628d8376852b 0xeea50bc58b076d 0xe8c4c24a19874e 0x286e2c383b2930b))) (q (q (w 0x208250ec3a306f1 0x213c3fc48218486 0x210611988408ff3 0x24b0c58312c1) (w 0x165405640018b22 0x2b62cb80ac8b23 0x16aa2cac5b90b4d 0x16942cf45978b6e)) (q (w 0x62cd80008b3f 0x32052c0a50019 0x2ac00640b38166 0x29e053800c8157) (w 0x32054c0a90019 0x18ec00640b18162 0x1696320800c8b37 0x322d3c63f0019)))) (q (q (q (w 0x190c00645ab8c02 0x16e631e800c8b6f 0x302006c5bf0019 0x240604005800a) (w 0x30631580c08013 0x8c61e982310799 0xf3a1e6c6a90c71 0xf6c1e843d38472)) (q (w 0x16fe071876487a3 0x2182300c3db10f5 0xf8447f462b8636 0x2ae11c80aa8c73) (w 0x133a060c6a90181 0x11a44d944cf8562 0x166e355859a8c77 0x169a2d2c6b10b49))) (q (q (w 0x18242d545a78d5e 0x16de35985b68b57 0x322dcc6ad0b71 0x15fc3b3400d8b8e) (w 0x18f610888628b8f 0xa5231fc3a712a5 0x15f44c2429585de 0x190e12588208c83)) (q (w 0x25823b2c3a91291 0x944164476789d6 0x116c14d89a49043 0x218e22d857290c3) (w 0x23fe32e887b8a4a 0x19724a9c3170781 0x218432749619112 0x258432f898585c6)))))))) (q (q (q (q (q (q (q (w 0xf1432e85250596 0xc741c6860303ca 0x22bc32749a586fe 0xb2c0ba865d10c2) (w 0xb2c4c249b38786 0x2d42168494930b 0x26ca50fc873021a 0x193432c824f134a)) (q (w 0x24bc32386650ca6 0x277a4d2c65b0ca2 0x27ec4d249b3926a 0x14ac2618659049e) (w 0x19341e784bd0a5e 0x19241b08a12934b 0x26942bc857f0cc6 0xf3c25e852b0cca))) (q (q (w 0x26843268659049e 0x26863268659049e 0x26824d2c52b0aed 0x193432c824f1206) (w 0x39c00880d89207 0x6b440f81990452 0x288600b82729343 0x26841b8833f115e)) (q (w 0x23f449a864902ea 0x92432683cf0986 0x5cc03f49a19206 0x11cc17483c30722) (w 0x15c25f8577115e 0x66a511c64d079e 0x12e441a8a25802a 0x240c4d080571446)))) (q (q (q (w 0x288e00280a89343 0x5b40ba80e90212 0x26cc11282290a16 0x193426189350c92) (w 0x15c18549b38cb2 0x26841ab89b3144f 0x92432683cf11fa 0x13ac47f49a19206)) (q (w 0x193c02a88ae91ff 0xf3c26188ff0756 0x196c4d086530c9a 0x28a629285729367) (w 0x198a515c37f06f1 0xc1c45748ff91fe 0x23fc1d5892f0c9e 0x194c32d86631366))) (q (q (w 0xe444d448ff9342 0x196447282e9077e 0x24bc279887a9353 0x191c4d483570ca2) (w 0x14ac29781630cca 0xf3c32d84bd0986 0x194c29289030c9a 0x21ee47f89a10cba)) (q (w 0x193c4d0c29b06ed 0x26ce47e89029353 0x28b6001805911e5 0x21ec4d983570616) (w 0x21ee481824911fe 0x54c112817f0415 0xe444ad84930a0e 0x23f41e182e9056a))))) (q (q (q (q (w 0x197c331864905d2 0x19942bd85790afe 0x130c2ba852b0a5e 0x282a47fc659097a) (w 0x1604332865f0886 0x28be32c864d0af2 0x197c1748a2b0785 0x12fc29586650af6)) (q (w 0x26cc1ab830b00b2 0x23fc17d8a2f0cc6 0x19341e7887b0abe 0x194c29289030492) (w 0x225c301487b8cba 0x11ca44bc37f0722 0xf0c47fc2e905b6 0xba439f4a2f8aee))) (q (q (w 0x27bc1c78a2e9463 0x92432683cf0cb2 0x256c39f4a339206 0x28c41e18a310cb2) (w 0x14ac27380b7085a 0x26cc1a08a330aea 0x132448182490cc6 0x5cc1054a3190f6)) (q (w 0x19241c8891f044a 0x23f449a8a2f0a0a 0x88a517c4d109aa 0x21843284a338a06) (w 0xb6c32783390756 0x268a51ac3bf0596 0x26cc1ab8651125e 0x19341e784c7145e)))) (q (q (q (w 0x1494481865b08b6 0x21ec518865d0ca6 0x196c44b8a349347 0x197432985251206) (w 0x28c426886650992 0x268c297864710f6 0x28c44d184ad13ba 0x23c40cd489790f6)) (q (w 0x28be3b481949347 0xf0c32c864d0f56 0x15dc47f89b313ba 0x12cc25589030492) (w 0x1e1244bc87b112e 0xe3c40448ff83c2 0x15e42c086650cbe 0x26ce48188098cc6))) (q (q (w 0x125c48f81591445 0xad447e85010a0a 0xf0c17486590c9a 0xf3c29784c702ee) (w 0x240c17484d50c9a 0xdec219853c9463 0x180c0f285250396 0x132432e837f0722)) (q (w 0x191c33285610abe 0x19241748a310786 0x19942bd857f0cbe 0x14f648189b309a2) (w 0x28aa4d9c29b06f9 0xbec32e86530a4a 0x15ec32f82e90786 0x14f440484d10cca)))))) (q (q (q (q (q (w 0x240c43d88970abe 0x278432f453d8ca6 0x231a404c2b105d2 0x14642b9487b8886) (w 0x240e18c8938912f 0x24e625f831b098d 0x134c33285790cc5 0xa6c4aa4a3189ae)) (q (w 0x119c327865f146b 0x28a251bc57708da 0xfcc2bb4a3988ba 0xfce195875d0a12) (w 0x15da51dc8550ae5 0x11742b94a3d88ce 0x290615182c8947f 0x193c521c46d0aed))) (q (q (w 0xcd41fe8576948b 0x194c51b865c948f 0x193a51bc3c90cca 0x28dc4814a49941a) (w 0x1eb448a4a378716 0xf044aa86651497 0x28dc32e89350c92 0x197c3268659049e)) (q (w 0x293629e857708ce 0xa6c52688c90981 0x19641278a370ca6 0x293632e864d0a7a) (w 0x291c32883f30ae5 0x15ca1f9c52508ba 0xd3c4698a478eba 0x117432c864d07e6)))) (q (q (q (w 0x13b42b943f38a4a 0x294632e845d149f 0x194419a8251057d 0xefc33182cb14a2) (w 0x29341f9831f09a6 0x117432985250536 0x19641278a370cba 0xfce1e4853d0c9a)) (q (w 0x123c24a810d10e5 0x19744aa865e949b 0x14f41f98a4494a3 0xfcc46484bc87e7) (w 0x193432c824f146e 0x93c51b89530a7a 0xfce29e864d0cb2 0x21544a9ca290cb9))) (q (q (w 0x154c088844c946f 0x194a52ac9fd14a7 0x24ba52bc64f0756 0x290c52b4a598606) (w 0xdea1f9c53d07e6 0x24c252bc29b06fe 0x9443a5493183ca 0x196452883c9057e)) (q (w 0x2854469865d08ba 0x10fc498860313d6 0x295c14d86470cbe 0x14ac33286530c9e) (w 0xfcc28a85750a5e 0x14f43268659049e 0x134c4eb4a158cba 0x29761c3837a94b7))))) (q (q (q (q (w 0x1dc52fc0d70149 0x89a530c4b70336 0x29960028a6383fe 0x5d40548421091a) (w 0x298426189d502da 0x180a533c3c30aea 0x8343248a6714ba 0x145429e86590c9a)) (q (w 0x14bc323852b0cca 0x1974329864f0536 0x234c18f875d0ae6 0x28541e0834f062e) (w 0x1974327845d14ae 0x14543268659049e 0x197a50ac3f30ca6 0x1dfc32e81e51112))) (q (q (w 0xe34301866506fe 0x9b441a4a578782 0x2984261874b02ea 0x14f42ba86590c9a) (w 0x299c498860294cf 0x194c29786470a2a 0x199432e865f087e 0xb8c1e14a678a56)) (q (w 0x234c18f8a6714d3 0x285452b831d062e 0x14543268659049e 0xfcc29786470a56) (w 0xeac1a78a4887e7 0x194c1f98a59125e 0x193432c824f0a7a 0x9441e4874a87e7)))) (q (q (q (w 0x285616582bf086a 0xb6c15587a3148d 0x296602c830a94af 0x2512533c0d70331) (w 0x149452e4a6b8722 0x297632e829b0cba 0x197442a8525148d 0xe444f582c0948f)) (q (w 0x21541f98a5d0c06 0x14f4522865d0536 0xa6c3d1864e93d7 0x28f429e4a5d8526) (w 0x29be446849294db 0x29c600480051069 0x89c0dd81b702a6 0x1302539c659044a))) (q (q (w 0x10f44744a7585f6 0x27ae53689ea91d3 0x193c536c29b0581 0xb2c17482db10aa) (w 0xe3c1e1865d14ef 0x27ae4f5866507e6 0xd40cc80e10041 0x243c4d6881f035a)) (q (w 0x197414d8a5d0c9e 0xdec15782ab0a7a 0x192432e852506fe 0x14bc2ba83f30ec2) (w 0x29843a549ad93d6 0x104001801700fe 0xf0c4a282e905b6 0x14f432c864d135a))))))) (q (q (q (q (q (q (w 0x27ac297857507e6 0x295c218853a935b 0xdfc292829b0c9e 0xdec1c8860303ca) (w 0xfcc29e837f0a4a 0x191c29586650cba 0x10c64d689eb0a5e 0x193c21f829b1429)) (q (w 0xba416d865f10aa 0x14941f9853d0cb2 0x14ac33285750cba 0x10c621883c313d6) (w 0xfca4d6c1750329 0x256a50ac65d14ee 0x10fc4984a57883a 0xe443018a570cbe))) (q (q (w 0x197429286590786 0x222c24a4a618cca 0x2854530488b883a 0x14ac29786470862) (w 0xfcc29e89eb0aea 0x10c60f8855487e7 0x1554210810902bd 0x119c221848f0926)) (q (w 0xcfc137883493d7 0x298606e8192942b 0x247c49481610966 0x194a494c1af0452) (w 0xc1c19f43f387e6 0x193c13488af14ef 0x29e6329892f0756 0xfca53dc26f067d)))) (q (q (q (w 0x198a1f9c53d14f2 0x15ec2bc865f14b6 0x29e618e838b0cca 0x197c52a844b13c1) (w 0x19641278a791462 0x112e29e83f30c9a 0x112a518c36114b5 0x198a225c53d147a)) (q (w 0x15ec2bc865f1462 0x1994295844a94f3 0x193432c824f14f2 0x198a225c53d07e6) (w 0x197c2bc846714ae 0xad43d589e10cca 0x202429e86590c9a 0x20241e183f30896))) (q (q (w 0x12821f9c3f30896 0x132c27488098796 0x196c29082fd0cba 0x278419c865093c3) (w 0xe2c3328319063a 0x193432c824f0ca6 0x89a4f0c3f30cc2 0xeac4c24a7983b6)) (q (w 0x198a53ec2e30c9e 0x281412749e193c2 0x29fe2348576940b 0x1484540c86b0cb9) (w 0x198c1bf86650996 0x194c32f83f30cc2 0x193432c824f0716 0x24bc1d58a489507))))) (q (q (q (q (w 0x28f45414a498ca6 0xc744724a8593c2 0x193432c824f0646 0xa6c23e4a87950a) (w 0x11b432e864f08fb 0x15da544c2fd0aee 0x2a2e328833507ee 0x14245458a890cc9)) (q (w 0xe2c18e837f150e 0x93c32983230632 0xfcc330864d0cb2 0x29244de4a87950a) (w 0xc6418e8a87125e 0x193432c824f0646 0x29f432e4a87950a 0x194c18c83390ca2))) (q (q (w 0xc7419189d70cb6 0x29f63268659049e 0xf12544c3cb0b45 0x93c18e8a8714fa) (w 0x29f6542864d0cb2 0x19640dc81bd14e1 0x14ec21e8492950b 0x113c05a842c950f)) (q (w 0x26a2227c8c7149a 0x194417e852105c6 0xf141f9866106fe 0x93c329831d0cba) (w 0x26a6541864d0cb2 0xf1422e829b12f5 0xcd432782510cba 0xc744f089a9141a)))) (q (q (q (w 0x196412786530632 0xb8c22749a98c9a 0x2a0c4d48a491256 0x93c18c838b063a) (w 0x29f42ba864d0cb2 0x26a63b089de889f 0x278617e85211455 0x9d22d1c45b0b45)) (q (w 0x27843284a0d8546 0x27861f986610ca6 0x2782515c5210ae5 0x93c2278319053a) (w 0x23924f0c64d0cb2 0x2784524892b0efe 0xc7418c8323089e 0x113e3268659049e))) (q (q (w 0xf02495c1630949 0x115c2b949e1889e 0x29f64ea865a9493 0x148426583871501) (w 0x2a2e4d9865c9507 0x2a3617e85210c9e 0x1994547c4cb0e7d 0x15dc546846d1496)) (q (w 0xd0422783f30cc2 0x1964127834f0ca2 0x540524a4b8c9a 0x2a4627484fc951b) (w 0x154c2a781111229 0x68c54884cb0cca 0x113c2bb8a4b0c92 0xd8c2f1831f0682)))))) (q (q (q (q (q (w 0x19843268659049e 0x13a442f491587e6 0x278448a86629497 0x19744c2865a922b) (w 0x19441e1857708ce 0x196412789e1069e 0x245648a844f0c9a 0x27ca4c2c2fd1389)) (q (w 0xf2c21a49c58996 0x2a4e28f85729523 0x87254ac517128d 0x148c2b94a97833a) (w 0x245648a86529533 0x26c254dc43f0a6d 0xd3c4974a9d81d2 0x93c48a8a9f8782))) (q (q (w 0x2456227864d0cb2 0x2a8622e829b057d 0x29c2443c387110d 0x55c0848aa383f6) (w 0x2a9632c8229044a 0x8940a981591545 0xdf2551c6590452 0x9641298063045a)) (q (w 0x188432b832f0662 0x194417e851509d2 0xd04331830f0c9e 0xd3c48a83630bc6) (w 0x193432c824f13c2 0x582116c3f30cc2 0x94e11482250212 0x432d82550b41)))) (q (q (q (w 0x19415082990e96 0xcc41be825100c6 0x192c32b8659065e 0xc3c32e83d10c42) (w 0x15d428a866309d2 0xbf41b185e30682 0x93c4f0834f0ca2 0xfcc330864d0cb2)) (q (w 0x24541e1822d05c6 0x251c3314001889e 0x6000865280c7 0x193432c8a9f049d) (w 0x89a000c001089e 0x8a2032c15303da 0x28e432e422d891a 0x41b089e084ab))) (q (q (w 0x9663268659049e 0x153a150c4ef0ae5 0x1972227c4db14a6 0x77c10d4915947e) (w 0x294e1b083c093c3 0x96254fc1ab02c1 0x28b41864aa791fa 0x2aae0c684e29553)) (q (w 0x1984541ca830cbd 0x14841bb4aad8cc6 0x2ac614d837a955f 0x193c1bf8ab38cba) (w 0x2ade3308ab58a42 0x2a2a55cc1ad0449 0x1484545c65105fa 0x2a0e1748a829577))))) (q (q (q (q (w 0x2af6045805100bd 0x11cc03b830d1429 0xba455d8a830c06 0x193c2bb8ab70786) (w 0x92433186610ca6 0x228250ac3f304b2 0xe3c2bb83c30562 0xfcc32c8a150cca)) (q (w 0x194a450c2590492 0x28561f98661156a 0x8a408480e702c1 0x2a0e40f81ad044a) (w 0x1e455ac7610c92 0x2aee00b833e956f 0x243c03b830d106a 0xba45568603156e))) (q (q (w 0xfcc50a83c305d6 0x285632982590492 0xc00b830d067d 0xba455a890f0082) (w 0xe3c29683c305d6 0xfcc4508a150cca 0x1972450c2590492 0x2aac2aa4a159342)) (q (w 0x148448a4aab8a9e 0xfcc330866309d2 0x2286329864f1142 0x4cc17689e30f09) (w 0x12f24f1c491091e 0x135c18189ff11d2 0x19645384aad849e 0x29c421089e294e3)))) (q (q (q (w 0x80c10386470c92 0x155426c81db131e 0xdfc233844313fe 0x2ab44c7c3850c06) (w 0x285a4f1c6590c9a 0x4245384aad812e 0x8ee11d8300956b 0x197a180c2fb1341)) (q (w 0x149432e4ab79382 0xddc15e83b2957f 0xdd425042bd865e 0x28fe2908a3e86eb) (w 0xaf2560c29b1521 0x14841bd42bd85fa 0xe541cb824e9587 0xddc17d8338958b))) (q (q (w 0x2b2617d8376958f 0x16ca510ca210679 0xa6c32e4acb8b26 0x198c2748914959b) (w 0x249618e8924959f 0xcd2568c15514e1 0x1cb41bb825105f6 0x2b4e131833c8e5b)) (q (w 0x98c233841f0809 0x2b5e17d837895ab 0x80c56cc15d044d 0x24432485c10c06) (w 0x29c256dc09d0136 0x9f42474add836e 0xa1c2484adf8502 0xa6c4524ae18926))))))))) (q (q (q (q (q (q (q (q (w 0x2b960ae849495c7 0x12f2573c1330f09 0x2b544f14ae98606 0x197414d84350792) (w 0xe0c332852b087a 0x98c067840a93c7 0x14ac26b8ae895d7 0x2acc2b489e295d3)) (q (w 0x24543ae84eb0cb6 0x278e56786610cc6 0x29c4127842115d5 0x27fc103820509ae) (w 0x263c23389e30aaa 0x180c1bf86590c9a 0xe0c332852b070a 0x1d7456786611566))) (q (q (w 0x198c48a84eb0cb6 0x278e26c84be931f 0x24542b48acd12a1 0x29324c7c98f0cbe) (w 0x2ace2338243083e 0xcd22cbc5970b61 0x132c43545b184c6 0x263e4c7865290d7)) (q (w 0x101a567c0d70335 0x286a575c40d0502 0xb441dd4a1b85a2 0x263c55f865295db) (w 0x2afe137833c931f 0x652577c265049d 0x1fc41e14af180aa 0x2bd63ae891495e7)))) (q (q (q (w 0x2bd22cac5950461 0x2bca57ac66512ee 0x9f419e48bd917a 0x22841aa878a95ef) (w 0x195457a82bb15f3 0x115c54a4afb931e 0x198c3308afb0cbe 0x28543294a958cca)) (q (w 0x9f419a82fb12ee 0x19941e083c506fe 0x2bd454a83f306aa 0x228219ac98f0caa) (w 0x14843fe48a19242 0x2be456989e4952b 0x148454a865106aa 0x22841bf87ab0ca6))) (q (q (w 0xcd415d86590c9a 0x1984274898f0caa 0x149455843358cc6 0x194c1bf865d1143) (w 0x195419a83f31242 0x5cc0c94335931e 0x27960fb8a70931f 0x8a254ac19d0431)) (q (w 0x178c0df8af582ba 0x25404886490b82 0x265c4454af9812e 0x2bee16883b89117) (w 0x99419e4afd8cbe 0x2636277898c84cb 0x153a57fc1af0445 0x5f40bc4b018886))))) (q (q (q (q (w 0x35c581c19b0332 0x295e2338a56960b 0x123c0728ad105ed 0x109c1274ad18922) (w 0xd6c1a8824e960f 0x2c2e21184049613 0x2c36202827f13a9 0x2382587c1bf0451)) (q (w 0x10744eb8b118646 0xc7415787329627 0x91421388e08e67 0x2c5e21188e0962b) (w 0x144258cc4e50a19 0x6a42854b1b837e 0xc4c2d04b1d89ba 0x13740f985528627))) (q (q (w 0xa861508660963f 0x66a515ca2b0cc1 0x6a42864b2182e2 0x2c960c684e49647) (w 0x14424c6c5211319 0x2ca62128b278366 0x57a595c4dd14e1 0x92412c4b2d8206)) (q (w 0x115c40a4b2f848a 0x28fc329481588c2 0x255251fc65d0cc2 0x197c21f85350936) (w 0x28fc277865b083a 0xa6c3308521066a 0x126e32983830cba 0x236c57e846715a1)))) (q (q (q (w 0x6bc2f18649013a 0x92426484df036a 0x1424288865b048a 0x196451f84ef11c2) (w 0x198429083350576 0x199424d86530706 0x81c538449b8caa 0x127c1be44df840a)) (q (w 0x1174290843d086a 0x127e330865d0536 0x140c19e83fb0331 0x180c26f849f0aae) (w 0x13c4328837f070a 0x1984277865b084a 0x127c14d8ac2893f 0x194c32e8661147e))) (q (q (w 0x127e19a849b0caa 0xce4470c0570619 0x13c4284865109b6 0xcd424d8661147e) (w 0x2c5c553449b893e 0x126c59783350cb2 0x2a9e19e8650893f 0x2422561c25104ae)) (q (w 0xf2c56183eb081e 0x198424f865b09de 0x2cbc19a865d08ba 0x25ec4df449f8936) (w 0x2b4c19e87ab04a2 0x196451f84f10ca2 0xa6c22e864d0cc2 0xcd424d86530cba)))))) (q (q (q (q (q (w 0x165c220449b893e 0xaa423b810101b6 0xfac21a843b04f6 0x13bc1e58ac3057e) (w 0x127c299849b0cb6 0x195c32e845d0536 0x194c290833509ea 0xbb457240db8cc2)) (q (w 0x27404d86490b82 0x2c241af85e30c82 0x197c328841d08ce 0x19643268a49057a) (w 0xd043308521066a 0x406329838301b6 0xd0413dc41d156d 0x36c19a86530706))) (q (q (w 0x2741a08a168553 0x178c2338ae50c92 0xb4c32f85c106be 0xaa41d982cb05a2) (w 0xe0c08084f10ca2 0x36c1a086610ca6 0x254432f4101866a 0xcd42b48655083a)) (q (w 0x137c0138abc8553 0x9e58e89d114e2 0x80c324809d1431 0xafe0678198857b) (w 0x154c224850514e2 0x9c2ba82bd0aaa 0xd041bf83850c06 0xd4432686591612)))) (q (q (q (w 0xecc58e835f0bc6 0x9e27886510682 0xb4432f84670fd1 0xaa41e880270596) (w 0x195408086650ca6 0x198427886511612 0x193432c833501b6 0x9e51f8653159a)) (q (w 0x196a080c4ef1309 0x19843298027131a 0x19442788914804f 0x148406d802706ae) (w 0x9e19a86610ca6 0x2c8a06dc9dd097d 0x5542e042a989aa 0xaf616582d30926))) (q (q (w 0x196a23bc56306ed 0x196a24dc65109e6 0xaf41d9427b84f6 0x130c0b68a71088e) (w 0x127e25c8194857b 0xaf62bb8341057a 0x15d42cbcac90979 0x9ec1f183cf057a)) (q (w 0x9c32c864d1612 0x1404283829b0ac6 0xe0c50d865f0852 0x1fa619a865d0682) (w 0x197c3f4841d0935 0xe0c1a083351436 0x2b944d586488937 0xb4c32f85c108ce))))) (q (q (q (q (w 0x196c1d982cb05a2 0x245604e8a168fd3 0x6bc53884d50579 0x2454324815302b2) (w 0x196458480270ed6 0xcd41af85e30c9a 0x197c2bb83410706 0xaf61a083831436)) (q (w 0x25461c18597004d 0x25ee2238155092d 0x29c40ad88db092d 0xb2c16985c112f6) (w 0x286c32f85631336 0x254426484d50706 0x158c01382bd0aea 0xcd432686591612))) (q (q (w 0xf8c1e7829b0682 0x19341af85e30fd2 0xe0c1a0865d066a 0xe0c4e042bd8936) (w 0x19244d585e291b7 0x254628581af036a 0x2aca4bdc383066a 0x12c40ca498d850a)) (q (w 0x119c586897b0a0a 0x126c1a088db0cbe 0x13cc32d8335004e 0x195433282bd0ca2) (w 0x180a15ec64d0576 0xdfc1c2855309be 0x196c13d84250937 0x11de17d847684f7)))) (q (q (q (w 0x110c26fc4730aed 0xf3c25e847713fe 0xa6c15d864d07c6 0x192223bc52b0cba) (w 0x180c0ed8203132a 0x6741bf83850aa6 0x11dc13d850b0fd2 0x1934584835f0bc6)) (q (w 0xcd426883410cb2 0x9ea23bc0270a56 0x14ac4a8827b89e6 0xcd401384d10682) (w 0x195415e84770ca2 0x236e08885528fd3 0x29c43f4837f13fe 0x9ec2858b1d0366))) (q (q (w 0x134429584770ca2 0xcd40138341057a 0x111c538427b8caa 0x19745718664857b) (w 0x192404e83b888ef 0xb440da81af0bc6 0xcd401384d10a1a 0x10741e785968fd3)) (q (w 0x158c32687e90cbe 0x1424295865d0536 0xcd4013847709a2 0x1344295893d0936) (w 0xcd4013827b08ee 0x42c045427b8caa 0x9ee13d865288ef 0x95224dc8970cb9))))))) (q (q (q (q (q (q (w 0x154212ac65304f6 0x6144f2427b888a 0x225e2798aa68fd3 0x254625e8a59097d) (w 0xa0422b88970ae5 0xfcc1b384230cb6 0x225e19a802704aa 0x6524bdc1ed0445)) (q (w 0x25dc44b499582e6 0x2a0433248978cca 0xd9c44b85090992 0xcd412a802707e6) (w 0x266e13e83c4912f 0x225e3328977112d 0xd9c44b878b0cbd 0xcd412a802707e6))) (q (q (w 0xcd41b383c0912f 0x9c12a83f306fe 0xaec26f4897912e 0x142421184270a56) (w 0xfcc1b3889709a2 0x9e19a802704aa 0xcbc1bb82931041 0x10aa19ac34104ab)) (q (w 0x107432d44df81d2 0x208632e845b10aa 0x19243018aa50b81 0x178c04e80910136) (w 0x1dc45748978caa 0x11b4134840492ef 0x277604d89b89357 0x9d24f2c2fd065d)))) (q (q (q (w 0xeda4ffc2c904fe 0xd7c50dc5e313ba 0x195451fc0270c9e 0x114419a4a598682) (w 0x13c417e8573135e 0x193c2908a590ca2 0xd043308655004e 0x9a419e43358ca6)) (q (w 0x1944540c65b14b3 0x2a9633084f109de 0xfaa553c4c90fa9 0x94432d8ab78796) (w 0xcf255ec2c90f46 0x136c4724ac384d6 0x26ac32d4acd848a 0x19741e8882108b6))) (q (q (w 0x9c327864d1456 0x2b8e18d824e95a3 0x2b42018c0311069 0xcd4013864f154a) (w 0x10a420e80d895a3 0x2c5e26d824e95fb 0x192458d81bf0459 0xee404d809f0bc6)) (q (w 0x8b616582e70b82 0x6d42f18345065d 0x144432d840504a2 0x19741e8882108b6) (w 0x194417e8a2b08a2 0x193c3268aa515a2 0xcd43308655004e 0x113e227824e866b))))) (q (q (q (q (w 0xee2410c2870a11 0x218a515c2d9012a 0xcd43294aa58a3e 0x2b465618834866b) (w 0x26ea50dc3531435 0x2b2419f49bb8596 0x197428f8a5d1637 0x9c32782690cc2)) (q (w 0xecc32a4a5d8ca6 0xcf252eca5d0596 0x9a452e8b318682 0x95252ec0270c9e) (w 0x193c236865d0a3e 0x13a432982fd004e 0x9c5224b33935e 0x19845998650948b))) (q (q (w 0x1f5626587d49667 0x195452e88571665 0x2c6a52ec3350cc6 0x196a58dc2c90526) (w 0x147c52e8b3390c6 0xcd433184e90cba 0x7f453843358cc2 0x2cd62a98a5d8402)) (q (w 0x192459bc1af0449 0x76c297864703c2 0x29641af85e29673 0x2ce429d4b3b93ba) (w 0x167c2da841a9673 0x146459c86628837 0x16d632f865d087e 0x1cc135801d01b1)))) (q (q (q (w 0xd7c0da833d0332 0x2cec4eec9dd0bc6 0x28ea59cc0270c9e 0x15dc236865b09e6) (w 0x17042da8b390ca2 0x14641db83b305b2 0x9c32786650cba 0x198c32f83350caa)) (q (w 0x12f418380308b6b 0xb6459d85c1079e 0x193c32683b70766 0x14ac268865f004e) (w 0x195419a86630b6a 0x2ce615588c08063 0x194a59dc52b1489 0x2cec32d84f31452))) (q (q (w 0x197442a80310ca2 0x2c6a018c3350b6a 0x193c13483b30596 0x13ac51d45b5804e) (w 0x199428d85b49453 0x9c327846d0caa 0x13244a845b58ca6 0x16d45238652967b)) (q (w 0x194a2dac03109ea 0xc433285b512e6 0x11b44d283348b6b 0x16d62da80270c9e) (w 0x196c275873512a5 0xc601885b50ca6 0x14540da89b70a19 0xd142f1865d087e)))))) (q (q (q (q (q (w 0xd0432f8a590ca2 0x199452280270c9e 0xc5420d45b58cc6 0xc1c19c417b82f6) (w 0x19244948338862b 0x14d220dc62313ba 0x9e416b853b02f6 0x197421f841b0772)) (q (w 0x195c2b184f30ca2 0xd0432f84990c96 0x1cd424d865b0cc6 0x9c32786650b6a) (w 0x5ee01883350caa 0xcf213cc3351676 0x9e4472841b8502 0x195432c89c30ca2))) (q (q (w 0x5ec26885090a1a 0x198c0188341066a 0x9e62758a8082f7 0x215c13c8a370ca5) (w 0x9c327834109ea 0xc632a803102f6 0x1e8c0bdc2ad091d 0x9e616e8469083a)) (q (w 0x277a24dc3b70ca9 0x19542f18897013a 0x27440868a708b6b 0x1dac26a84a9091e) (w 0x6d4127850b05ba 0x263424d85b506ca 0x196c20e86590c9a 0x195451f865109e6)))) (q (q (q (w 0xcd4013864f08d2 0x13cc32d8a3d0062 0xc432a8a3f0ca2 0x15cc22d865c8b6b) (w 0xb9c52646238a2a 0xdbc04d82490b82 0x192e23486550bc6 0x27d43248a851545)) (q (w 0xb743b5848f021a 0x180c3258365049e 0x19344c6849b15f2 0x9c32784690cb2) (w 0xc420e8655147e 0x9c32784690aee 0x188c32d449b8062 0x193c23485770c97))) (q (q (w 0xb7444a4897804e 0x16d424d8896912b 0xc0c19c449b8062 0xb842138a4c8b6b) (w 0x2b4244bc469049e 0xcd424d8929862a 0x29c24a9c0270c9e 0x1464431497382b2)) (q (w 0xb7442149b78cba 0x2ca4154889714e2 0x13cc32d841d14b6 0xaa623486590c9a) (w 0x293426a80e50579 0x275c288848f092a 0x14642348b33083a 0x194415482bd8cba))))) (q (q (q (q (w 0x26bc33280270c9e 0xcd432a849b12a6 0xd04494449b8062 0x1992494c0270c9e) (w 0x24a432882a9057a 0x9c32786630682 0x195424d8341045a 0x198c013864f066a)) (q (w 0x2494127422d8062 0x193c23489a48553 0xc419a822d004e 0x20d400a840c845b) (w 0x9a44b38307096a 0x13ac31142bd88d2 0x193c01882bd0cb6 0xaf619a822d004e))) (q (q (w 0xa4c3298ac912cd 0x2c6c329449b8f46 0x126c1e789ef0666 0x1934124865d0a32) (w 0xc423483350cb2 0x8b427a80270c9e 0x193450d8665057a 0x9c32786550cb2)) (q (w 0xd0432a89af0682 0x90c124836c857b 0x188e4bb86028937 0xfd42618163134e) (w 0x193c2348a4d1482 0x191c28a8665004e 0xc7c18b89bb0a5e 0x1954325898d06da)))) (q (q (q (w 0x126c3ae8031066a 0xaf611684f5057a 0xc40138a7f0c9d 0x97452042bd857a) (w 0x196c27589b68937 0x192e013864f14b2 0x1992492c2ad143d 0xa4c1bd464b8c96)) (q (w 0x892494c4690592 0x254e2738769031a 0x2b942e080950c45 0x5fc55a497788d2) (w 0x124a4dbc2250452 0x5f4538844702a6 0x10841fa84c3136e 0x924234895312ee))) (q (q (w 0x25de4fa864892a7 0x194c27a892912a6 0x254e08882269253 0x5f453881530926) (w 0x25342618977136e 0x2904207842107ea 0x11a41db8929149a 0x215c3ae80270c9e)) (q (w 0x199432e851909ea 0xfd417d825487eb 0x9c32784690ca6 0x13d442b875d0ca2) (w 0xfd6332865d0a32 0x231a0bdc17b1499 0x19341fa8275124a 0x9c32784690cb2)))))))) (q (q (q (q (q (q (q (w 0x13d442b89af09ea 0x29041408a4c87eb 0x1d76170824308d2 0x195415e864b07ea) (w 0x9c3278031066a 0xc423489a5045a 0xc619a80270c9e 0x1924301820314e5)) (q (w 0x2b6c2f1809f012a 0xaf60a88adc845b 0x102a19ac2691661 0xc5c18643f581ae) (w 0x249602b89668c97 0x24a6202828b0e95 0x253612484431555 0x2c2a4bbc5211475))) (q (q (w 0x142a4dbc46d04be 0x11324ddc4250366 0xbf419849c38492 0xaf615e85e28663) (w 0x194c01883850c45 0xc6013864f0caa 0x15ca311c3530679 0x1edc1e149dd8eb2)) (q (w 0x9c3278031165e 0x29024efc64d0cb2 0x9641e289f584fe 0x2cbc3db89df0722) (w 0x1964013864f0062 0x231c54749df8c9a 0x1edc1ab82690cc6 0x9c3278031165e)))) (q (q (q (w 0x286e1a0864d0cb2 0x194417e84f104a9 0x90c32182b51436 0xf141e183410742) (w 0x193c0188b2f0f6e 0x145c3268659004e 0x180c3328653070e 0xe841e1425593be)) (q (w 0x9c3278b2f0f6e 0x90c4ef864d0cb2 0xc412a866107e6 0x196c22882a084ab) (w 0x95432e851908da 0xa8633280270c9e 0xa841f983670789 0x19640188b2f0f6e))) (q (q (w 0xa86013864f0c9a 0x132c435837514a1 0x194c234865f0796 0x196c150866309d6) (w 0x193c32e851908da 0xdd612a8665004e 0xd041aa8b3d0e7d 0xf3c2348575165e)) (q (w 0x193c12a864d08da 0xfcc1508663004e 0xf1401883750cc2 0x19640188b2f0f6e) (w 0x956013864f0c9a 0xd5c32884f112ed 0x215429080630062 0x64a031c6610ca6))))) (q (q (q (q (w 0x1eac1e142a182c6 0x196459787a686eb 0x193c01882550c9a 0x90c4fa4643804e) (w 0x18c23486430e7f 0x193c0188b2f0f6e 0x18e3268659004e 0x123c321c5490a11)) (q (w 0x1e9e1df87ab084e 0x2cbc3db80630789 0x193432c80270c9e 0x9544d280638062) (w 0x134445c895092ef 0xfcc12a852b165e 0x11b41e7803100c6 0x9c32789770c9a))) (q (q (w 0x277c514866293bf 0x11b432e865b0a4a 0x194c013864f12ee 0x1cfe234873e92ef) (w 0x2b7c1e7854912a1 0xefc520825d04be 0x90c4bb84690e7e 0x1edc031852b07e6)) (q (w 0x1964013864f165e 0x9e01882550c9a 0x3a42838a5d0449 0x892018c493091e) (w 0x18e2228545150a 0x15f433280318062 0x162c32485830cc6 0x143212ac5870cbe)))) (q (q (q (w 0x954542897789ba 0x123c074815314e2 0x162c32480630926 0x161c32f85830cc6) (w 0x2cd212ac57d0cca 0x154a4efc4290a02 0x5645388a5d09ba 0x277c2478495088a)) (q (w 0x297415a855093bf 0xa2c2148501049e 0x286e18e86590c9a 0x15242228a850a15) (w 0x19244ef8a1b091e 0x197c2c186630b16 0x9542be86650b0e 0x154c2218b16943f))) (q (q (w 0x109c2148a5d0aaa 0x144a514c6590c9a 0x5645428a7109ba 0x28de2478495088a) (w 0x124c2a881531655 0x2a141114a3b94ba 0x297451d84450912 0x287c51dca370852)) (q (w 0x198c2c5864904aa 0x19942c3865f0b06 0x297411142558afa 0x287e24685070852) (w 0x297453884dd0aad 0x287c248894f02a6 0x18c32c864d0e66 0x10a452e8226943f)))))) (q (q (q (q (q (w 0x54c5424a3f891a 0x287c51f84910a22 0x253c52e4a3f80c6 0x26143304a458aaa) (w 0x2a1418f850a948f 0x29142218445049e 0x193414287331452 0x198c2c586490cb2)) (q (w 0x19942c3865f0b06 0x93a522c2550afa 0xabc2a88a4d8646 0x121c2148a2914ba) (w 0x28a632c864d050e 0x297453884dd0aa1 0x2946248894f02a6 0x144c2a5c54b0445))) (q (q (w 0x29442458445150a 0x95451f8a451452 0x160c331858b0c92 0x15f433285870cbe) (w 0x28cc2a842558caa 0x10a423d848314ba 0x1374285448b8aea 0x54c0ac8a8514e2)) (q (w 0x2a142a5850a8a27 0x14222a5c513088a 0xdea514c54f0e66 0x80c3018a33870a) (w 0x196432687330aaa 0x19942c586490ab2 0x2bdc3284a3f8afa 0xabc557824f05fa)))) (q (q (q (w 0x6f452e855506fe 0x136c3308a3f0a22 0x152c24b8a2909a2 0x197414d848b0a26) (w 0x197c33282550aea 0x161c2be86490cc6 0x193432a858b0b06 0x95632786530cb2)) (q (w 0xd041ab81010ca1 0x107429e86610cb6 0x197c2bc8663084e 0x194c1e280270af6) (w 0x122e01382550c9e 0x19841e8898514f9 0xd9c1ab84d50ca2 0x29c4288850b0682))) (q (q (w 0x12540a98159150a 0x194c2ad864d0916 0x15ec32f82550c9e 0x15fc32485790cc6) (w 0x191a245c665004e 0xa740f686510eca 0xc641138229150a 0x194c24683c106fe)) (q (w 0x1fc41b0857f0c92 0x15e433186590c9a 0xbbc174844b0cc2 0x15ec32f82550916) (w 0x1422225c0270cca 0x198c289c361133e 0x1fc422580270af2 0x19942bd865f0916))))) (q (q (q (q (w 0x9c12a86590c9a 0xf0c1b387aa8897 0x1964326848b878a 0x198c22582550a7b) (w 0x8a22a5c0270b02 0x14042ab8a5d01d2 0x40432d49858a0e 0x19341e889d5133f)) (q (w 0x28a633086510c9e 0x1ccc1f982b1130a 0xd0414288d306ae 0xf024c2c6590c9a) (w 0x19643268a3f8f56 0x198c2c48649130a 0x2916013865f0b02 0x198c28485410781))) (q (q (w 0xa1c2bb80270b02 0x19242a58985148a 0x197c2c085890cc6 0x112c01382550ca6) (w 0x123c20e899e8a97 0xfcc22186510cc2 0xd041b388d306ae 0x19343d386590c9a)) (q (w 0x95432786530cb2 0x193414583748f4f 0x15641bb43758cb2 0x28f41e784c4930b) (w 0x261417d82fd0cc2 0x150c2a4822502fa 0x29c432883c306fe 0x56414d88cb14ba)))) (q (q (q (w 0x125432e8443088a 0x19643268375091e 0x9c33185850c92 0x193c32987a7078a) (w 0x152c225802704aa 0x155c4d88a5c86eb 0x1924514848d090e 0xc7c1a786630b0a)) (q (w 0xba4013834111a6 0x196432687f10716 0xf023d3c2ef07e6 0xf024c2c7f10716) (w 0xdd43f8838b0f4e 0x1964326844b0a96 0xdd601382550ca6 0xd5c1f98a470ca1))) (q (q (w 0x198c2ad834106ce 0x119c32d83c50af2 0x112e013857b0cbe 0x14f6225853d0cc9) (w 0x152e14d82fd155d 0x152424b815312e5 0x152c330895109b2 0x1eac1aa828b0ca2)) (q (w 0xf3c1e1837f0716 0x192432f84670cba 0x14f433185850b02 0x19942ba86590c9a) (w 0x9c12a83750896 0x9541e286530c9e 0x120428943cf804e 0x15e432f86630fe2))))))) (q (q (q (q (q (w 0x9c32c864d0af6 0x198c1ab8a8a8897 0xfcc32f86610b02 0x19643268285052a) (w 0x112c33280270ab2 0xfcc26888208903 0x193c24083c08a27 0x9541ba83cf0ca6)) (q (w 0xbf450a453d804e 0xdfc3d58af70ca2 0x193428986610a7a 0x112c33285590cb2) (w 0x9541ba83cf0902 0x144e329864f004e 0x198c2c089850cbd 0x112c33284810a26))) (q (q (w 0x193c12a8375079e 0x194c01386590c9a 0xc601889de84ab 0xdd612782b5091d) (w 0x1964326873f1436 0xf3e2348031063a 0x93c1558abd13fd 0x123c207841d084e)) (q (w 0xf3c29580630cc2 0x1934018831d0cba 0x19242ae855b0cb2 0x19942c186630b16) (w 0x161c32f84690afa 0x180c1c283b48063 0x8b426d85530406 0x1ccc50f85c1049e)))) (q (q (q (w 0xb2c17382dd05c2 0x196432683410062 0x198c2c586490ca6 0x11a42be86650b06) (w 0x29c2018c5870cbe 0x124c0a98a8512ee 0x28ec51b80630852 0x93c26d8a1280c7)) (q (w 0xc403182dd05c2 0x198c32f866508d2 0x160c2c3857d0c92 0x9c32c864d0b16) (w 0x283c4ff403184aa 0xf0c1558063856a 0x196432688d306ae 0xb8c23485790cc6))) (q (q (w 0x954013857b0cbe 0xb8c1e280310caa 0x199412a857b0cbe 0x8b60188655004e) (w 0xd9c46987ab0f49 0x95432c864d076b 0xf3e11680310caa 0x9542c08a690cbd)) (q (w 0x195401383cf0cc6 0xb8c39f87ab0062 0xf3c33185810cbe 0x95401386590c9a) (w 0x1e8411680310caa 0x954326822d0cb2 0x1012013c0310caa 0xb6c4694031883a))))) (q (q (q (q (w 0x9560de8510845b 0x13921e7c10d0aa1 0x1206285844b863e 0x662289c18d0a15) (w 0x152e538853d81ba 0x14ea3d2c10903f6 0x10fc3d286030712 0x159c2b082290cba)) (q (w 0x195411281db004e 0x1ac04547a58cbe 0x1d4c1d985e306fe 0x54408585c105b2) (w 0x158442f47a794e2 0x6943d348218ad6 0x89c07283410ac2 0x158427f47a7804e))) (q (q (w 0xaf42e049738ad6 0xe241db80950122 0x89c07287a70c06 0xaf61a080270ac2) (w 0x6140ff81ab14e1 0x180c1c489608f4f 0x158415e81db0f4e 0x1e9432f80270ace)) (q (w 0x193a15ec6550cca 0xb4416c87a59372 0x258601385610766 0x14340c688e714e1) (w 0x267e11282290212 0x1cc073804904a5 0x198c1a685e31373 0x8a44f68961133e)))) (q (q (q (w 0xd1432849618cbe 0x195415e8960933f 0x69453842bd8cca 0xb642e0815112c3) (w 0x158411380e50766 0x7b454249df804e 0xb443d24a159352 0x180c1db83b3012a)) (q (w 0x9c2b089df0f4e 0xee23d2c65f13da 0x178c2e082d90136 0x158454281bf02a2) (w 0x6b42f141bf804e 0x6fa4efc663069a 0x277c50a822713da 0xaf432f80270f4a))) (w 0xdfc6550cca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961702769784464954359854),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(9,109413823348873),(17,62871522110316104501043340),(19,95663820357678),(24,9187564047074940698822),(49,338961285274388450958775892590399424381122),(50,132504104689837),(82,106663836270726),(83,106664104706182),(84,106664641577094),(85,15234908294),(86,14905419600110310195234),(87,106663970488454),(88,106664238923910),(89,106664775794822),(96,107214464712872),(108,1035923583082487942),(109,9224493566767822217394),(125,11678351531),(126,12483657899),(128,34760417766588171598618703),(188,1089973376486105234),(189,9298244511517264969931),(223,76171182081789449672048686),(241,563016481123033141),(278,75264044999737504878420162),(280,194621209362531),(285,2312442308819152052944432278290450),(297,8855306451275415355536),(298,1121523865061171369),(300,8301953677456122576942),(306,118761685852295),(312,963883583378350214),(313,1035941177416278150),(314,589328979830612178112720994498),(316,9187564043225576104141),(317,9335178535360469106861),(326,977373487780929670),(330,626470506477604812164561510594),(334,136904298914002),(336,12349390899),(337,1671371),(340,626473226450018476239028289730),(351,15503655081),(384,63775338472162517446254671),(388,133055269994707),(389,117661972979858),(390,133055135768722),(393,123314123368387317909225538),(394,133605160050835),(408,35667554853156912508887062),(410,127008023109721),(411,14497276099),(425,8412692696941886718105),(442,4888650044064862661540323073261762),(462,138553499295900),(463,38689795628729638756548625),(466,15034138719),(474,76473745596118427319787714),(486,15369126022),(487,9335178535356912246957),(488,16242204866),(489,1884387),(490,13282196226605859799080),(505,1094498417932353582),(506,1071984270166769799),(525,128107601912009),(533,1080992019110232232),(534,1117020816129196200),(535,1117024664621220008),(536,9335178530961013350587),(544,13429788193594314162220),(549,1135041812513890484),(550,131957301805228),(551,5132068675008003042503825859084482),(571,8117414166480538542228),(574,37782879889577884168896591),(576,76171514204269013099806900),(581,9335174022963675136194),(589,8781618567368733720777),(591,138005018468536),(615,130306155094188),(623,1080992019110232241),(624,1135043461982863540),(625,1117027414004367540),(626,1135041812513849524),(627,1135043461982617780),(637,38690090871222506590363704),(649,1121523863249158325),(670,12349481129),(677,6789212564376499093550),(710,14351864145614343323654),(711,36876480744838482845556778),(712,14315123789751604543522),(713,15089887040847405711394),(714,213862662848611),(715,5071206589102670890961840435322954),(716,1139547611231617208),(717,126453636186214),(718,4611978786491785805853),(719,14942313105852063088706),(720,15052993570294320398402),(721,35667259750294327170621519),(722,133050705952882),(723,131951194325104),(725,85771705958428),(728,1040450275608510665),(730,133605160050901),(731,136349240836216),(732,9798991978),(735,136355079839911),(739,562985691509096496),(752,83572682702872),(768,131406874820783),(785,8412683683694915371161),(787,102264380375098),(788,105562915258432),(789,136355885244595),(791,113259496652878),(793,963869287847886934),(794,9798991962),(795,123155101302880),(796,136355885326525),(797,1085491219147604103),(798,563008781253206045),(799,62128917176394),(800,563003285842886688),(801,9335174027911947329752),(802,1135006073687965820),(805,133055471313042),(917,864786795631353905),(918,35893516906349038996672578884435828810),(919,126457662546031),(920,531485236149411875),(921,1026942225639678146),(922,131956831797359),(923,38688024583651682209234961),(924,9150621011627119288416),(925,38689795484596856347164689),(926,6040436782),(927,1085486821168242889),(928,8855473062466563088465),(929,1035925782508396678),(930,38690127764709004070862910),(931,38690127778219802952974398),(932,6161744005855139651682),(933,614090803816416130059610947782),(934,38689795484596856347287584),(935,1080949679992873053),(936,8855139778499468304443),(937,4169401061505165893649),(938,864786790262235195),(939,1523835),(940,136354878636151),(941,131956831281259),(942,138554640031945),(943,4058765615465050275887),(944,102266258858047),(945,1094481374629748870),(946,517964540790104123),(947,4464621029226963206169),(948,1135043461982617785),(949,1130536013192077488),(950,14430118089),(951,38690090871220856651710520),(952,4612231016111619637304),(953,72846267160992591470190726),(954,1139548161054187691),(955,38690238206454625577926688),(956,1071984270166999215),(957,68311392898444387619962926),(958,123709018415257),(959,132506252411087),(960,117657543163990),(961,968384431072116872),(962,4722659249834732945440),(963,136904298733721),(964,132504104665257),(965,132506252411081),(966,138550948356154),(967,1008911882130563130),(968,1135030260057505857),(969,123158188269658),(970,86320656105530),(971,138552827412575),(972,138548264091772),(973,102265118572602),(974,9298010295745849467036),(975,9298028310144627409052),(976,9335079445721628926146),(977,1040449725382910154),(979,7121294494497963745326),(980,9335079445721024839833),(981,9335079445721964413122),(982,1139548159443738797),(983,14362075215),(984,9335065928871204085851),(985,9335178527110843547804),(986,16778911919),(987,8412728724089973891266),(988,8301989711202151415872),(989,15369683039),(990,7822338331541016559750),(991,806211407669854267),(992,139105000005852),(993,1135043459901522039),(994,106113140949128),(995,106115489980589),(996,139101174358189),(997,15503605935),(998,1117015867252465760),(999,8301872586820950802490),(1000,8523422688884410425519),(1001,9298028306845622304814),(1002,4722929499351238279228),(1003,139105000005820),(1004,139101174366381),(1005,1117010367815278650),(1006,105565666721856),(1007,105562109378618),(1008,16980492475),(1009,137455262802098),(1010,131406740594783),(1011,12550455386),(1012,76471531802160004332847150),(1013,1761475),(1014,1117025761380720704),(1015,1089988770453708864),(1016,8892357587952331268290),(1017,1085473625686343855),(1018,9335178538109382705330),(1019,136352327803005),(1020,76473745654665222408388792),(1021,9298280537558256320614),(1022,4501523519625499467863),(1023,1117010363989803073),(1024,9298172437973059895374),(1025,9335137992517120303182),(1026,1139547611231748312),(1027,136352327802993),(1028,36876591452328371157786706),(1029,68009899673635630839889984),(1030,9187528005075795230806),(1031,136354475286653),(1032,136355549806721),(1033,136354475802753),(1034,9187527983085495377966),(1035,589328375773548755368344617158),(1036,132504104698029),(1037,139104395731117),(1038,136354811527287),(1039,12953264264),(1040,4612231017210124427320),(1041,127558852591791),(1042,1089997560506671187),(1043,1134992872366907451),(1044,8486340029205837258813),(1045,8929061886975671803965),(1046,1089976668779077696),(1047,9297942725251046023214),(1048,130857387450534),(1049,8892344067255361183910),(1050,95667310608430),(1051,13020315782),(1052,14429601926),(1053,14832533653),(1054,1035945575864721494),(1055,137455262802130),(1056,4888650044064936480041814698885254),(1057,8892402627796627202221),(1058,118761685950611),(1059,614091106047893552814687125672),(1060,16107036775),(1061,133055269232743),(1062,1126006022265544874),(1063,16711983288),(1064,12550865043),(1065,1085498366644265136),(1066,16107552879),(1067,9150548926544216793134),(1068,123152752181295),(1069,123156980162656),(1070,1135030261869445213),(1071,38690238458686994794610744),(1072,32342566127358913182040143),(1073,38690127764705705535979582),(1074,38690090871222504845148185),(1075,12483526791),(1076,7084382987553988771984),(1077,316950433490470860305430569052),(1078,6604483882421530288226),(1079,15033581663),(1080,9298010295746184970396),(1081,138554371571884),(1082,38690238463185095320100893),(1083,4058765615465050267686),(1084,15034073183),(1085,5132063720829920483788770644697288),(1086,2028404384168011861222355525255174),(1087,102259816349712),(1088,1085498366039531569),(1089,58337570707437528663867528),(1090,7489927593561005318242),(1091,38690238436167345779466269),(1092,38690238463187845106073660),(1093,2776770848967992793961636349407734983503085600),(1094,6530723898583773806624),(1095,36876480744837932821069866),(1096,5111763965556690314089785361506460),(1097,76171218835662161023672476),(1098,8892357580805304344770),(1099,623997044324460250020454170818),(1100,38690238463189494440665117),(1101,38688024583653332080656413),(1102,1117027414004408500),(1103,1139548160517701813),(1104,481936843349909583),(1105,106115489988777),(1106,68725987041354),(1107,8892402629997193986249),(1108,9335178535909889581244),(1109,9298086821201158496334),(1110,1085491220020134095),(1111,13892730926),(1112,8596759265629327523896),(1113,1080959577744744497),(1114,38690090871215907775381529),(1115,1080943079768596527),(1116,123709488226505),(1117,7084252354570109820987),(1118,8892357587952868188354),(1119,118211594215559),(1120,8412710712439907877058),(1121,105562914799680),(1122,118761685573767),(1123,614091106047893552814687387848),(1124,134705275699413),(1125,8412728726839155589314),(1126,7084401006900703273116),(1127,1359929),(1128,118211594543239),(1129,9187505493132019597506),(1130,37783433413511580656353362),(1131,1360019),(1132,9150449853405299318936),(1133,9335178535360200933549),(1134,7084387452663326171179),(1135,8412728725738905714882),(1136,16242082003),(1137,7084401006900636123292),(1138,75264635363109006095352008),(1139,1121515066820534441),(1140,8744779075131332714570),(1141,1085491219147604166),(1142,1597526),(1143,117657543163999),(1144,1035929630799093894),(1145,126455783997574),(1146,126455515340934),(1147,15369617503),(1148,9039481123398356762680),(1149,12953493680),(1150,15101264077),(1151,4722929468561154244640),(1152,136353267253343),(1153,1126033512673812693),(1154,123709555400917),(1155,113259496652895),(1156,9298280542513307254996),(1157,623994322949643622496663617596),(1158,16308986022),(1159,1117016417008984216),(1160,14362984543),(1161,12953551017),(1162,3579091739248066830361),(1163,11946737721),(1164,4169459590705384308753),(1165,15436464275),(1166,106115221561517),(1167,12953518253),(1168,15101296841),(1169,1139548160517701693),(1170,127008023109779),(1171,72544146228911994165379216),(1172,614090803816416130059611087046),(1173,6604483882421530288210),(1174,117660227199034),(1175,117659421892654),(1176,38690238463185095252992029),(1177,131955757547615),(1178,1094473127419191359),(1179,138551351058529),(1180,1126033512673747122),(1181,4722659249284238802973),(1182,136905573990569),(1183,131949650640955),(1184,133605831098555),(1185,12349513875),(1186,123709823754385),(1187,38690127778220902934364222),(1188,4243174525901812195387),(1189,36876591438814822623879230),(1190,76473782579687914745856205),(1191,8892402629997260972201),(1192,9224471048769685340372),(1193,130305081344173),(1194,563012083009732682),(1195,9187564047074940551344),(1196,8412728726838417309849),(1197,76171219038349435975999696),(1198,36876296263881448235851818),(1199,4888650044064862643525923624059053),(1200,7121276474052006182958),(1201,16309403835),(1202,1139544862452711644),(1203,127008023134415),(1204,4169401061505165950993),(1205,38690127764698557099524143),(1206,900821639964467334),(1207,38690090871215907842564121),(1208,38690127778218153685532734),(1209,544992735422570552),(1210,1126034063570518203),(1211,1139547609419415733),(1212,4058720597062305005585),(1213,869297544769175725),(1214,38689205319406831901343773),(1215,430850286501080689919161384992),(1216,1085498367583994025),(1217,38690090776634818377809945),(1218,76473450448213247899869378),(1219,1035925232752582790),(1220,139101174431901),(1221,38690238350587407785787421),(1222,1135039612752437449),(1223,133603213639846),(1224,11342651527),(1225,38690238445171796456489019),(1226,16308986040),(1227,7711315536895518933024),(1228,9187577559523492823249),(1229,123709555286215),(1230,38690238445171796456726590),(1231,7895990143215137570841),(1232,36876185524866912287866959),(1233,1035929631067586694),(1234,16980533486),(1235,4612235491670747398173),(1236,9187316319954550644782),(1237,1044962122311327951),(1238,16308961427),(1239,7711315536895518933080),(1240,128106058088617),(1241,4501487490828413321295),(1242,15101296729),(1243,1121523315976560841),(1244,72543519039613488040624281),(1245,136905574113449),(1246,616567892894588977933727752392),(1247,1121520017039089872),(1248,38689795628729639025442895),(1249,131957301878956),(1250,4612231017211802476632),(1251,130307229155533),(1252,130307229089997),(1253,106114818842790),(1254,9187550532427432263849),(1255,1071984270166999209),(1256,1121527164602957993),(1257,1126036812349587637),(1258,589329584920792352575284904130),(1259,1121530463808970968),(1260,16711688358),(1261,1139547611231781084),(1262,614087780615959448905094774846),(1264,38688024583653331543785501),(1265,9335178534809706602674),(1266,35667554853156912508887110),(1267,8855486620552901755047),(1268,616566683599825468032359530663),(1269,42041906565855799917329176297928507536),(1271,623997346814237133501460283602),(1272,38688024583653881836445721),(1273,544999334170386520),(1274,8781627574567988461769),(1275,8006463442074871758880),(1276,423388948615217211),(1277,123709488275666),(1278,9335151513212613828821),(1279,589328979941319664702833901762),(1280,8154037394664548073504),(1281,6604483851631446155306),(1282,68917073748276912806494402),(1283,15101239504),(1284,1085498367919128681),(1285,626471413319579506172942155970),(1286,589328979830612178112855212226),(1287,9187564047075276284112),(1288,37783433399998032659595326),(1289,136905573990593),(1291,3579091739248066830368),(1292,4722803380417381130272),(1294,549492487027908690),(1296,1035946675981107400),(1297,68915929865480813025755282),(1298,1458311),(1299,14363033811),(1301,38689795628729639024959505),(1302,126457998590099),(1303,1135043461982617778),(1304,9187573055923462873301),(1305,4501442454832139550749),(1306,4612194984015730270287),(1308,38689980141206372327481406),(1310,16779190503),(1311,9335079445721628868802),(1312,1071971074416672966),(1313,16779108559),(1316,38690127764709003466760254),(1317,4722929499351238246456),(1318,9039931538342447481026),(1319,38690127778218153081495614),(1321,136904298954965),(1322,5132068673496956502495927029375180),(1323,76171514199764864455123152),(1324,127008090284239),(1325,9187573055923462799573),(1326,9334921799940642766894),(1327,127006613495954),(1328,101167016583337),(1329,106114684657821),(1330,68915892971991016070684807),(1331,15503655047),(1332,132506252443855),(1333,123708816728209),(1334,4058765633059384066127),(1335,4888650045273050192476414616731680),(1336,810743601982406702),(1338,1126034063570124883),(1339,133605092802707),(1340,12953452605),(1341,127008023134343),(1343,16779190479),(1345,1080970025119195280),(1347,4888650036809388863586282358145084),(1348,292188609947429304022713688143),(1350,13020487826),(1352,36876480744838482845556810),(1353,38689980177243966513332286),(1354,6825871803763126665248),(1355,6825871803763126566944),(1356,38689980177243965640654907),(1357,38690238463189494776291388),(1358,15637946537),(1359,72542670453353451890245776),(1360,3948026620171965292614),(1362,38689980177242316977455166),(1363,9039481125597178724412),(1364,1089997567889662126),(1366,3579091739248066830365),(1367,4243174525901812154442),(1368,4501487490828480503887),(1369,1135039612752363721),(1371,35667554925223303713710150),(1372,12953551001),(1373,14430126215),(1375,127008090284167),(1376,302092130261716851470801526863),(1377,118761685901447),(1378,9335079443521531822237),(1379,65289926908632508301795402),(1380,7785075489943191248970),(1381,13466573562360965169186),(1382,76473745650164372365574357),(1383,15503605895),(1385,127008090284233),(1386,1085494518957662409),(1387,950326597893455963),(1388,132504104698001),(1391,1085498367919333575),(1392,1085498367919333552),(1393,9039931532844889342146),(1395,6530723898583639613472),(1396,1139544311555875029),(1397,1071983720075436198),(1398,38689795628729638756933664),(1399,68916704772860842610278535),(1400,1507475),(1401,8892357587952868163778),(1402,132504104665233),(1405,38689795628729639025369120),(1406,9187564044322335940742),(1407,136902151209136),(1408,9335178535360469369037),(1409,133053390569618),(1410,1089998115900113031),(1411,75264524651118265860980930),(1412,9187505488733838868674),(1414,589329584920792354225089265858),(1415,136902151110809),(1416,623997044472097264001439473880),(1417,623997044361412295409798979800),(1418,76171514204273961640591561),(1420,76171514204260216671240372),(1422,139104932921525),(1423,9335178538107838881973),(1424,12550717587),(1425,136905573990581),(1426,1135041812513849533),(1427,136904768684201),(1430,7084346957107501006992),(1431,1013427025824710702),(1435,16711688380),(1436,8412710712439840768194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285a15ec3590679 0xe141dc47a58712 0x222628c888893bf 0x93a4f6c13b0435) (w 0x28f250ac391071a 0xe145564a1b8a5e 0x28a62778a98943f 0x290251bc52b1479)) (q (w 0xc5c25e4a3b855a 0x4e447f4a45863e 0xc2a528c09f148f 0x5fc2a94a73862e) (w 0x2a06065840694fb 0xf0a542c92106e1 0x6ec1144a8b85ca 0x7ec0db8224951f))) (q (q (w 0x2a8e0a88a629533 0x22a555c1fb0449 0xa3c0114ab580a2 0x12fa077c04d01de) (w 0xcf20b7c16f09aa 0x3ec0ec428f802e 0x32e0658130957b 0x124a568c05503b1)) (q (w 0x13c41984adb8212 0x2b7607a84368663 0x10ea572c0c30241 0x2c442844af78792) (w 0x2c2e07a843a95f3 0x2c4605a8145108d 0x2c5e2b685710241 0xcf258dc03f10f1)))) (q (q (q (w 0x9ac4688b298c96 0x2cae1e583f084d7 0xce4598c27f04e5 0x23fa59ac33f1667) (w 0x34c0cc4b3b827e 0x2cfe2468508967b 0xe9443c892510dd 0x2d0604e85ee874b)) (q (w 0x2c6c437803b11e9 0x1bd21d2c3a510f2 0x24c49d486f81ea 0x1bdc17385ce90f3) (w 0x5e249dc13b0272 0x2c6e0cd8199034a 0x93a5a1c2690819 0x5e40ca4b4584c6))) (q (q (w 0x36405b80df168f 0x2ca419f4b499606 0x31c062887c9697 0x154415a839a818f) (w 0x4ec3c2487d8aa6 0x2d3e4278708969b 0xf6c1ee89ab0dfd 0x2d4e1e583ec96a3)) (q (w 0xf741ef848f0e05 0x2b7c145833c96ab 0xa2c20d4b57891e 0x2c962a68b248837) (w 0x2cc25acc0f5038d 0x2cc619f8339002e 0x2d6e5a480151605 0x2d7600a80170819))))) (q (q (q (q (w 0x1e125afc31d0671 0x30c08e4b618abe 0x2d96086844c96c7 0x4740e380c30541) (w 0xa8620e8406838f 0x2d9e1e2838d0f6d 0x15525b4c52d0a9d 0xec31a4b6b8892)) (q (w 0x2db61d4891115e2 0x1eec002800911dd 0xed61da87a08f77 0x4443dd4b6f874a) (w 0x2db408b89a28f77 0xec1d4863500aa 0x97c3d54b719222 0x66c0618b1696e7))) (q (q (w 0xec1d4863500aa 0x1eec2494b179222 0x24cc0d2822705c6 0x4cc09c813d0d16) (w 0x11b40cd80df162e 0x1545b683a516e2 0xd42e6803b0c6a 0xa8a3ddc3a91222)) (q (w 0x27f44a84b178556 0x1cf24fec4d10a56 0x1cf63dd87af0752 0x25d23d7c3cb0945) (w 0x123a3ddc52d09a2 0x2dc62348b6d884e 0xb0a4c9c57b1325 0x161c5764b7584ae)))) (q (q (q (w 0x2de6522895096ef 0x1c8a5bdc0e50a15 0x95c1624b7d8b12 0x15c42b38a3296ff) (w 0x17640a586969467 0x10c629684309703 0x2e0e38280050b49 0x2e160a381410009)) (q (w 0x2e1e098810501f9 0x2e2633b80050c4d 0xdea5c5c0050c69 0x221a5c6c5710ace) (w 0xa6c5c64b8f8996 0x29c05281309723 0x18fa5c9c0c1000a 0x2a340984b958536))) (q (q (w 0x2e5e17e8a1c951b 0x25425ccc0091711 0x28ca5cdc3e1049a 0x2b445464a338536) (w 0x2e4e0048b92973b 0x12925cec0f91739 0xc641864b9f85fa 0x2e8e16a8a6c9743)) (q (w 0x2e960f383871111 0x1a3c00280090c51 0x11ac0a28a8c974f 0x2ea6068819a951b) (w 0x2e8e2b8856f1745 0x1da2588c46b1621 0x18a25d5c4bf1272 0x11ac0984bad8072)))))) (q (q (q (q (q (w 0x12541588872975f 0xa6c3454bb18922 0x2ed601c80b29767 0x1eba5dbc3cb12b9) (w 0x5d45dcc6970996 0x1a442b5856702c6 0x66c0d681b50d32 0x2ebc01c80a69777)) (q (w 0x24345dc4bbd828a 0x2ee632482110cce 0x159c48684a50d2d 0x2eb45dc4bbf8ad6) (w 0x66c0b1856b0ace 0x1a440da86991776 0x15c5d64bb9835a 0x199c10886491777))) (q (q (w 0x63c5d584c30a5e 0x1a5c26484f50a66 0x2ee41e981ad0996 0x15ac12b83f09783) (w 0x159c2504bc38ade 0x22fc5994bc58ad6 0x2f1417d88bf867e 0x1a441e58bc30d12)) (q (w 0x1ba599c2bb0186 0x1da4122831f0042 0x2eb401984c300a2 0x84432480d11776) (w 0x1a5c5d5852f0cce 0x63c27a80df1666 0x6b41e98bc11772 0xfc06c4b338a66)))) (q (q (q (w 0x2ccc3438bc18076 0x2cce0d68bb901be 0x6b459981b50d31 0x1f7410886669667) (w 0x2ee606980d70c92 0x29b25e1c2d30771 0x2f162b8856f05a6 0x2f1e59981ad1771)) (q (w 0xf423aac7550ccd 0x2eb4206819b02ea 0x1a14108864908de 0x1a2c17e86889793) (w 0x10bc5df841b1797 0x58c206840908ce 0x243434b84cb0336 0x2bac1384bbf8d32))) (q (q (w 0x2efc00b87dc979b 0x6d40d8890d07a2 0x6b45998bc70d0a 0x2eb2599c1ad0cce) (w 0x8443248bbf91ae 0x2cce0d68bc71666 0x2f1e34882570d11 0x2cce0d68b330d25)) (q (w 0x4c25e7c18503b1 0x277a5e8c0e501be 0x2d4c34b4bd3812a 0x1a445e68bc897ab) (w 0x2f6614d82c497af 0x2e5a5edc5710ade 0x95c5ed4bdd8ace 0x2eec59a868917b7))))) (q (q (q (q (w 0x344348803f0d0e 0x844324869301a6 0x8443248bbf035a 0x14b45efc6670d16) (w 0x6b4599869b0aee 0x2f8e18c830a97c3 0x1a22454c8a909c5 0x18ac44e8339173e)) (q (w 0x1a5c2b585670992 0x2f74344462b82c6 0xc741c583390d1a 0x6c0374be586fe) (w 0x2f941cd824f12b2 0x154441d8ba10892 0x6c45d3862b0aa6 0x1a6c342868f036a))) (q (q (w 0x1a2c34b85751666 0x113200dc1ad17c2 0x154407d82b508d6 0x18ae2ba87750aa6) (w 0x41c226846b01f5 0x15d412483230aaa 0x6d42714be58c56 0x6c0ec862b17ca)) (q (w 0x1a6c3ee807d00f2 0x2f842ba81ad1666 0x62431581d88037 0x2ccc34d801b02fa) (w 0x6e5f08575035a 0x6140fb81b1174d 0x6b4599869b0036 0x2cce00a890c8037)))) (q (q (q (w 0x2f7c0d6801b0fba 0x1114588401b835a 0x2f3e0be8bce9623 0x138250ec2fb1439) (w 0xb6436244e19152 0xe1430f48a985a6 0x1f431b4bdf8706 0x27c4ef4be18ce6)) (q (w 0x170c302867105b2 0x158403e80770cfa 0x189a4efc20d0ae2 0x19ba4efc9df041a) (w 0x34c33c8b3116fe 0xfc33685710ade 0xa6c0cd801b041a 0x15c33686710cf6))) (q (q (w 0x83401f807d00aa 0xdfc5c84b7f8036 0x14b40fb85530b72 0x1ac41a08a4b0d6a) (w 0x250403084e300de 0x9043f380790042 0x189c317823d046e 0x2dfc05580b10b6e)) (q (w 0x158401c8033007e 0x69c00d820d033a 0x15425bfc1b1036a 0x19943f4852d0892) (w 0x1bc1a089591496 0x674597806109c6 0x1984331864d017a 0x1fa653d8b3080c3))))))) (q (q (q (q (q (q (w 0xe145ee8651143a 0x243433080610caa 0x158401d800f002a 0x6d40d881a70ace) (w 0x180c03e88350ca6 0x6c107876100f2 0x19dc004406196fe 0xe441c4a1d80fa)) (q (w 0x2e461c28bdc96ff 0x20dc107803914e1 0x83403080c1143a 0x6e0d881a70036) (w 0x1f40ea8a25014d 0x8445f040618fd6 0x34c0204bdd8caa 0x259c5e04be59662))) (q (q (w 0x18144be867097cf 0x2fa62b8856112fb 0x15845f4821112fd 0x2442f1497f8ae2) (w 0x2443024be98c06 0x25fc5f482110bca 0x94026497f8682 0x232c012c15105d6)) (q (w 0x25f5c677143a 0x2fac1088a71004a 0x6bc0d2897f17ba 0x9fc03b87eb0ac2) (w 0x2f9400d80130672 0x37c5f38b3101a6 0x15c19f80550336 0x1d845dc40019072)))) (q (q (q (w 0x2f9c59880d30002 0x15402b819b01be 0x180425f40019072 0x159c1bc40138aea) (w 0xd342f740258ae2 0x1d843aa497f8dda 0x2f7620d842c8eab 0xb0a5f2c7f10929)) (q (w 0x119c2174be785aa 0x102420680ed0836 0x29ec137819b0976 0x2fae0018b0501ae) (w 0x704068817d0335 0x1d525f6c01b0eaa 0x2fc60d58bef8072 0x6c1b9824714c9))) (q (q (w 0x2fce0ff8b8894cb 0xd541f982270422 0x22a532c00314ca 0x2e24465810b0722) (w 0xd541f982110cee 0x140a984729713 0x15dc5c48373048e 0x1fc02f8a65043e)) (q (w 0x1fa419e84b90606 0x2c6c01d8039002e 0xc3f5801b0336 0x2fc45f681a517d6) (w 0x299600080150002 0x453281af17dd 0x299608282268003 0x8c62c985a90461))))) (q (q (q (q (w 0xe441e182b30115 0x2c6e1838b348b53 0x2e2601c80330019 0x2dfa5f5c07d1071) (w 0x2fb60008b7f80fa 0x2fbe52c85071355 0x2fc65d3820f14e1 0x1fa25fac02d1071)) (q (w 0x2ca601d80171652 0x24341864bf79072 0xe244c14bf9862e 0x183c1c486ee97f7) (w 0x22ac3634bdf97be 0x15ac2b084fc9157 0x20861a6882097fb 0x5419f8bf90679))) (q (q (w 0x1f441c807d002e 0x40c07d4bf98002 0x2d2e2978b4a97ff 0xe82600c46707a5) (w 0x30161e08c0391fa 0xe82603c4d10aa1 0x7ac1124c09863a 0x113615a844c9817)) (q (w 0x762606c5530aa2 0x132453a4c0f83e6 0x304614d843894eb 0x304e12182450741) (w 0x248242ecbdf10b9 0x6f41144c159826 0x14bc02b84c0982f 0x113622685529833)))) (q (q (q (w 0x2fea4dac37f1369 0x101a5fdc5710ac2 0x93a60dc52f07a2 0xe6a60ec2eb05e2) (w 0xc8c56282af0f56 0x143414589e6983f 0x9144f44c218a16 0x27a661084e5063e)) (q (w 0x2f4605a80fd17a1 0x2aca611c1f10445 0x2ace122823d0fe2 0x125a453c467114d) (w 0x307c2aa4c25884e 0x119c2484c1f8aa2 0xeac5364c27883a 0x30ae29483789853))) (q (q (w 0x124c24b84670859 0x13740f98550985b 0x162c2b941f38a5a 0xebc1d28914985f) (w 0x30ce3f883be9863 0x13742ab81850a15 0x30de179824e986b 0x30e61e083231809)) (q (w 0x9ca61dc4ef07d5 0x30f6186833d0006 0x10ba61fc2050aa5 0x141c0768c418516) (w 0x311623484949887 0x1ca2623c1af12f5 0x203e40786fd0b06 0x1e4649b87910d19)))))) (q (q (q (q (q (w 0x312656282070aad 0x64a3fac52b0fe9 0x215c32a4c4b835e 0x313600d807090af) (w 0x313e34083470bc9 0x10ba628cb750d91 0x49c1144c53850e 0x1b5a000c0010332)) (q (w 0xfc35b8b8d0536 0x70c1bf80010d9a 0x17841a385b6971b 0x2f4088884698ab) (w 0x66c43880d318af 0x151c62a805500ee 0x11ac1148577035e 0xfc01982f9029a))) (q (q (w 0xf0447e83c50072 0xfc17c4c598682 0x3164113814d0296 0x23f41e281c3171a) (w 0x304a5c6c3410782 0x69411281fb03fa 0x316e0d7851098b3 0x2e14319800918a9)) (q (w 0x894114810918b2 0x1f6460a4c59848e 0x91c00480770282 0x1f6462a87808fb3) (w 0x316c62c81a50072 0xf045c682870002 0x2e360e18341078a 0x2462ac0a50331)))) (q (q (q (w 0x6340848b850182 0x213c28682250452 0xd1c2f84c59835e 0xd1437d4c5d8686) (w 0x1b7262ecc5d0bfa 0xd342f64c5f8002 0x317c0008c618d9e 0xd045c68c5918ba)) (q (w 0x6ac11440018386 0x462cc147171b 0x1a241a386988003 0x3240cc8bed0366) (w 0x2f045ba868698c7 0xb2c5df80d30d22 0x1a241a2868d078a 0x15c42b7834117da))) (q (q (w 0xf041438a4c977f 0xce2526c3c511fa 0x29342884bbb9776 0xd1434c868d0a1a) (w 0x2efc5dd8689068e 0x1a3c34285e718c6 0x610683410002 0x60c259805902f1)) (q (w 0xfbe12b83ee9777 0x15ac2958bd50d25 0x1b725dfc20d0ade 0x30aa5eacc5d18c2) (w 0xa6c38e4bed870a 0x31860c1819298bb 0x318e19c8bbb0329 0xce2632c8390f01))))) (q (q (q (q (w 0xd1437c4c6780ae 0x8041114c698bf6 0x1db43284c6b8282 0xa1c62d8663068e) (w 0x2cbc47e83c5049e 0x31b632c864d0682 0x19444d48c631425 0x19541a683450cc6)) (q (w 0x43aa85e318da 0x8442b081c30682 0x62c0738a708003 0x1cc11282290212) (w 0x6c1a08755189a 0x29411e80209353 0x313403980530066 0x65406480d10036))) (q (q (w 0x26a400d83410332 0x600082110386 0x14e12189590f15 0x301a4d4c57d14a1) (w 0x25a438b4a518a56 0x159c4d94c078baa 0xbf43568c638ae2 0xfc34f89410d62)) (q (w 0x2940558781046e 0x31b63f3807d17d6 0x18a637c46f0aed 0x232c1e240639672) (w 0x1fc460e816098e3 0x31d622f875e98e7 0x31de121824906dd 0x18021e8c23907a1)))) (q (q (q (w 0xcac39e46018472 0x133e08684ce8e7b 0x2c923f2c7e50749 0x15c5d04b258646) (w 0x279e1ee89e69743 0x2c7a40ac4651029 0x119c5074b1f8a5a 0x2ce611a8b38941f)) (q (w 0x23fa3d8c7b10749 0x245114c798afe 0x5be297816e9447 0x1f525b8c2e116e1) (w 0x15ec44447d58af2 0xcc61d483309113 0x2c42065c46f0195 0x15d460d4b11817a))) (q (q (w 0x2d0e2368b429837 0x269a430c3ab10c1 0xeac08049a78a36 0x2c561238b148203) (w 0x1cfa63dc4f113c9 0xe940df4285850a 0x1cfe1d38b76837f 0x2b7257dc58715f5)) (q (w 0x20fc4f74add8a4e 0x292e2bc8a4a93df 0x24c2117c22f0475 0x147c435423b8a3a) (w 0x2b361268acc9263 0x2cea582c0031609 0xf745264b3b8b12 0x2dde4278c20949b)))))))) (q (q (q (q (q (q (q (w 0x31223d2c0970f49 0x15e44a34c21817a 0x257e05e895e9893 0xdf2524c5871491) (w 0xea41bb4c7d8752 0x32061d183b898ff 0x31a641c20f023d 0x11ac2bb40a18142)) (q (w 0x2e962c48ba4818f 0x2842642c45d1851 0xeb41974c8788a6 0x322e2c183ba9913) (w 0x1d3252ac52b14a9 0x15e42b94c8d841e 0x29be2c28a6e991f 0x222a0e3c211038d))) (q (q (w 0xe8c1db488b88ce 0x288e0608a229923 0x2bea63dc3a918f5 0x5dc60c4afb874e) (w 0x2b7622f8adc82ef 0x287a498c5811261 0x15fc5234a1f8746 0x306628b8c48948f)) (q (w 0x2922624c45d12b9 0xeac51c43a7874e 0x23fe2c588fe9473 0x321a4f2c3a913c9) (w 0x13bc5524a498a32 0x321e2c48c8c954b 0x2a4a445c58b1115 0x19dc5cc4a9389e2)))) (q (q (q (w 0x24e427384be9733 0x32360688b0289cf 0x29c2649c385172d 0x124c1ee81111726) (w 0xb4c32a4c95892a 0x3bc14585c1078a 0x43c0888497185a 0x11ac2348a710c9e)) (q (w 0x6c0d581af192a 0x844114822711f6 0x13fc3314c978596 0x15ac2b0819d035e) (w 0x6940fe82229933 0x1b2c16985dc9937 0x16f4169860a993b 0x328608380fc993f))) (q (q (w 0x6941114ca38262 0x6945c94ca59726 0x90c4394ca78356 0x32ae00586289953) (w 0x1a440618bbf0aed 0x8340e1875501a6 0x124c6518495081e 0x70c3aa846b0596)) (q (w 0x6a40ca4bbf992e 0x2e9c121816b085a 0x234c1e2487390e6 0x324069868f085a) (w 0x70c3aa80d11956 0x7943ea4cab841a 0x32ac14583c4995b 0x1a343148873088e))))) (q (q (q (q (w 0x34401985c505a6 0x328c34380d30192 0xb2c24a8493007e 0x2efc0e1875508d6) (w 0xeca439cc97041a 0x1a425dfc5710ac2 0x21cc2b8856f16ea 0x70c3aa803f0d0e)) (q (w 0xf445754c97841a 0x2f240cd827102ea 0xcac01f8c9701a6 0x70c3aa846b041a) (w 0x2fe45784bc98006 0x2eb41068bc90d12 0x2f2610681c30eaa 0x1bcc30a8a330dc9))) (q (q (w 0x5fc0ca4a338e1a 0x25860d58960992f 0x8a400d8be90775 0x21cc00085710ac2) (w 0x2fa632a82111792 0x1e9e11487a7044d 0x6640bc800301b1 0xf741ef84909957)) (q (w 0x32c647d8bc8995f 0x10b4659c1af0451 0x4c42488ae101a6 0x32c45c981050222) (w 0x1c52658cbc9195e 0x89a65ac6cb04ae 0x2f245c68bc91962 0x243c17782589963)))) (q (q (q (w 0x2fe40d581af192a 0x8a411388fb0036 0x32c45e482110ac2 0x84465887a717d2) (w 0x8a45e447a79792 0x2fe45ba86509793 0x11a432d864f1792 0x15bc3d3846708d6)) (q (w 0x1e9e43982110ae2 0xcf2439c2c70819 0x324423427384e6 0x10b25e4c46b01a6) (w 0x2dd43444be99952 0x2dda64acbf90d22 0x15c2634ca981a6 0x171412b8be69963))) (q (q (w 0x2f9e01f80330d0e 0x2eb465bc1750335 0x15c42b78be69973 0x2f9e0e18755041a) (w 0x66c0ca80d31929 0x171416a85710ade 0x1d5401f86870066 0x2f5a64ac20d0386)) (q (w 0x32525ebc3d117ce 0x2eb43d3869500aa 0x2f9e10681c30eaa 0x3040524c959966) (w 0x32f665481989977 0x10ba65fc0910c0d 0xf32660c40715d6 0x1dba661cca70072)))))) (q (q (q (q (q (w 0x2f9a662c56b0ac2 0x330a532c13114ca 0x6645f38a6511ae 0x330e01c85a694cb) (w 0x90410087690979 0xf340548a23046e 0x6ac0cd8b030072 0x8a411388fb11ae)) (q (w 0x15d45f38c950386 0x25ca532ca650c02 0x250c00449738002 0x1c542088728998f) (w 0x332e1148be69993 0x166c2db87670bc1 0xdc41e24ccd8b4e 0x243c11e824105f2))) (q (q (w 0x33340198637014a 0x151c6044ccd9782 0x243c17c83c3078a 0xfbc35d45478fb2) (w 0x1bdc39c86f30d9e 0x15ac11385770a8e 0x1dc5e080c30ade 0x6c0d28bf9199a)) (q (w 0x32406880d3033a 0x4bc3d38c9517ce 0xfbe5328ccb0066 0x15bc3628b750db1) (w 0x314462f45478ae2 0x15c42b78547198a 0x2fe45e080010386 0x2f9c06480d3033a)))) (q (q (q (w 0x299466587a7192a 0x151c51986c08a8f 0x1dc1f783af1782 0x67400d8bf9199a) (w 0x325406480d101a6 0xfbe5328ccb0f4e 0x1b2416a80330bb5 0x28141e145478e42)) (q (w 0x1ce600587d9121e 0x1bdc16980330bad 0xb2c38186c50e72 0x46668cc50fb3) (w 0x2fe40d2819d01a2 0x34c0648bc10a8e 0x2f9c1f78a650452 0x1bca2a3c7a7192a))) (q (q (w 0x1bfc360873905a2 0x6c66685470fb2 0x6740d28bf91782 0x1e9c1f782cb0452) (w 0x3440648be7192a 0xefa1f7ca6501a6 0x914124831905f2 0x1e9c0df8be68a8f)) (q (w 0x1ce61f782110a66 0xdfc3ecc8890cb9 0x76c48782591242 0x8a4113801b17f2) (w 0x197c5f385610e72 0x84464a83ef0f4e 0x89c10089608e73 0x2f9c39c86650452))))) (q (q (q (q (w 0x2efa1f7c21107de 0x258411247398002 0x55c0a88a5d0f4f 0xb642e08a05837e) (w 0x2812519c3af08ea 0x14f40b04a05875e 0x834324847512c2 0x17a532c21107de)) (q (w 0x22c55a801b064e 0x194c1c286031312 0x4340df837f0aae 0x299405d81090216) (w 0xebc5198739140a 0x844106864907de 0x165421b473988ea 0x78c49881c50b22))) (q (q (w 0x159c2b0843f0a76 0x84432b86210ade 0xdfc33183e30cba 0x2fe448782591242) (w 0x19242b081af0036 0x15420e2c211041a 0x42b5852b11f2 0x8940d78663033a)) (q (w 0x84410686490ac2 0x15d41e8840483c7 0x138c4f2855104a2 0x199432981e30cc2) (w 0x198c3288419038a 0x43411281af17f2 0x15ac05d80ff0212 0x192420783ef0002)))) (q (q (q (w 0x1ce432a8b2f041a 0x29720e2c2110ac2 0x192411283ef0a7a 0x1f620f1c211041a) (w 0x78c332822503b6 0x844106864912c2 0x8fc29e8c728b23 0xdfc1e1892104b2)) (q (w 0x2cbc0e289610b22 0xfbc2b087390caa 0x84432c820d0c92 0x164664b8224838b) (w 0x54c0ac8a7112c2 0x19240e2865f0b2b 0x71610883ef041a 0x89408481e30415))) (q (q (w 0x83432481c307de 0x464c41e38422 0x6108820d0c92 0x78a310c41d0a15) (w 0x84410686490b22 0x152a0f1c1c50002 0xfbc55582250212 0x844106864903c6)) (q (w 0xfba0e2c1c50002 0x84410686490b2a 0x152e0d2859083c7 0x29c22c8c53d07dd) (w 0x19242a58591123a 0x152e10883ef041a 0x6bc33184110001 0x196c10686490a96))))))) (q (q (q (q (q (q (w 0x8440f1865f038a 0x66406880a48003 0x78e01f8686838b 0x235a108c001041a) (w 0x18ba2a5cb89024e 0xe401f812711ae 0x41f7854b05aa 0x173c16a86ba8a97)) (q (w 0x165617e8c7c8b23 0x195e28581830329 0x5b426a8ca90325 0x1c4420887248e73) (w 0x2e14004859a8fb3 0x69447cc1470282 0x2248ec6ff0d22 0x242db4961834a))) (q (q (w 0x28163848989800a 0x3940a081a5035e 0x8345d680009467 0xfc5eb868894bb) (w 0x1032532c20d0002 0x2fe45324b2f979a 0x4ac0cd81750006 0x4ae00083ef14ba)) (q (w 0x4aa2a5c54b10c1 0x41f78a33024e 0x2cd45dd8ca88257 0x70c0ca819901a2) (w 0x1a4a52ec4750002 0xaec52e86890a96 0x83434583e30422 0x84459e86908423)))) (q (q (q (w 0x83434c8001041a 0x1c2db42118256 0x152e3848cc7038a 0x297600387eb0f01) (w 0xdfc1c283c30c6d 0x16ac52e82fd004a 0xbe439c8aab0b4a 0x8fc01f80c10c6a)) (q (w 0x331c0e28007047a 0x4ac23a854b109e 0x8440a381410296 0x1b3a012c3ef0002) (w 0x288a095c6e10662 0x34c0cd840707b6 0x103c208891d08de 0x94106819d12e6))) (q (q (w 0xfbc00081470282 0x152e09381988423 0x8461f780010422 0xfbc10881a50a95) (w 0x152c1f742118002 0x34c348454b8002 0x25cc0be84110336 0x67400d80e50382)) (q (w 0xfbc10682110a96 0x9601284f50002 0x278a108c9610331 0x2fe40ca454b8a56) (w 0x49c0b5819a8e73 0x5240a28ba7175a 0xfbc00080250d2a 0x8442d3420d841a))))) (q (q (q (q (w 0x51c0a08039024e 0x2792108c14d0e06 0x844106496184ae 0x601283ef0002) (w 0x2ff2012c1a50449 0x54c623420d869a 0x2ec07d884c8423 0x228e0ac88a287df)) (q (w 0x7624b9c3870fa9 0x5cc5d549e38a5e 0x2976222855493cb 0x299622284e104f5) (w 0x329a5bac3911195 0x1c2a5c2c3db0c02 0x2eae38487050996 0x16dc3cc84cb1705))) (q (q (w 0x2eae5d580050012 0xf6c00280090155 0x2f060b48a22977f 0x3045e6c0090149) (w 0x25ee0a0897a97af 0x129a272c31b09c9 0x132c38f4be78796 0xe1c3764bfd8e46)) (q (w 0x8cc1644c098c3a 0xe1c44449ff93fe 0x31461c18888988f 0x28ae2b885611455) (w 0x278a62fc1e71111 0x76c44449e382e6 0x31f65e0819498e7 0x2f541db4c95819a)))) (q (q (q (w 0x329e29685509933 0x9fc4604cc589c2 0x230619c833f0fd6 0x1136296844d194d) (w 0x14b466289c309c5 0x540cc444d889a 0x11340868cc49387 0x2fa65f48bb09997)) (q (w 0x6540cc80cf1781 0x333e1a389f2999b 0x29d61bc8a750a71 0x10a4240c48118b5) (w 0x334e1a183b699a3 0x3356285844b0a21 0x2c14069803f165d 0x33661e8857519af))) (q (q (w 0x2efa018c5750061 0xf1266dc1a90366 0x242f04cdd86ae 0x337e2f980050be6) (w 0x1c0400480050b71 0x338e07c8ad099c3 0x33960048005014d 0x6bc0d58bbf09cd)) (q (w 0x24002862e99cf 0x40e54ce98d7e 0x118c22f870c8397 0x9c000864699d7) (w 0x13bc1e585a299db 0x33c60008c7499df 0x762679c3cb15b9 0x45ac4cf58a5a)))))) (q (q (q (q (q (w 0x14052819296b3 0x2d3c67bca230012 0x7f410080c109ea 0x13442854cf9844a) (w 0x3d422f843899f7 0xa6c37044398a4e 0x56460b4cfd8d76 0x153a67cccf919ff)) (q (w 0x1fc2680c509077a 0x15d468083e109b6 0x30ca680c491092e 0x340e28484db0a92) (w 0x33d2682c7ab078d 0x6bc67c4cf583e2 0x341e6578b9299f3 0x3426291851f0cf5))) (q (q (w 0x22c2c18bd30b55 0xac00686350b6e 0x92419383a50c6e 0x138c1e08009000a) (w 0xb2c1f08189113a 0x123c2ab815d02a6 0x15d467c894f0922 0x6944c44bd38a56)) (q (w 0x342e2c189829313 0x34361d286730bca 0x18da687ccf30b35 0x337c00480051a16) (w 0xe944c481ad034a 0x18dc1c286349313 0x240028d0b8b56 0x1431b4d11834a)))) (q (q (q (w 0x17c40db8d138012 0x6de2e78611011a 0x34562d580950019 0x16ea68bc009000a) (w 0x345a68cc0950122 0x34444c481b7034a 0xae015808a836f 0x2e0c05284071a1d)) (q (w 0x1467080c11732 0x6dc01581870012 0x133c1e183a519da 0xf44072815d029a) (w 0x110c113843d07be 0x15d467c8bd3088a 0x1242015c52b0a5a 0x6de2ba821f0a8a))) (q (q (w 0xeca4c4c6f11a25 0xebc1a68583074a 0x1b8a5e9c2cb06fe 0x200c3d588f71562) (w 0x2f4c4c482e305de 0x33840608cdf140a 0x145467c81ad034a 0x12440a9894f06fe)) (q (w 0x6dc0158543091e 0x142cd402b8aea 0x8920dbc6ff0012 0x245c1480383fa) (w 0x2bc40fe8b46929f 0x14ac015852d044a 0x260e4c185f68057 0x264a558c2e71889))))) (q (q (q (q (w 0x40e449938002 0x2e0e09d8216968f 0x204a5e9c31f0ed1 0x15ca687c79109ba) (w 0x29342884d118002 0x15ca689c36b0a1a 0x12c0104d17874a 0xf74284404b8512)) (q (w 0xa6c3864d1b87c2 0x347616182c104ae 0x22de45b872b0d29 0x347e2e38b7d042d) (w 0x30e61e085411871 0x3486232845f0d85 0x348e2c485850e41 0x18341c886a312b1))) (q (q (w 0x4c2692c3590da6 0x9044f74d27831e 0x15da694c239046e 0x5cc26047e58fca) (w 0x34b642881c49a57 0xb0a697c151044d 0x2362698c25708c2 0x162c50048d98176)) (q (w 0x132c26682309403 0x133622f85728463 0x85c29bc4f70a6d 0x34d60ce82169a67) (w 0x264a69bc19d190d 0x2d745974d3988a6 0x13de27b82189a77 0x13de27b85630a71)))) (q (q (q (w 0x15ca29cc0390f01 0x4cc63c483d907a 0x34fe1b5850c9a7b 0x18ca6a0c0010431) (w 0x34426a1c149028a 0x468b4d458a3a 0x352617283c49a8f 0x352e1e0838d1839)) (q (w 0x18326a6c29b0869 0x172c3c0809300ee 0x354601980391a9f 0x354e26389390615) (w 0x10ce29d843306f5 0x18ca6aaca310fe1 0x6ec3194d5783fe 0x2a64113822903fe))) (q (q (w 0x51c0a086328377 0x355a0ddc1bb1532 0x4c2bb4d5783f6 0x13540dc850c8027) (w 0x356e5ea84fc9ab3 0x2d1a6aec1b91555 0x7946234d5f83ca 0x8141038632988f)) (q (w 0x1b3c2c58ae6840b 0x1b4008828c95cf 0xa360c2818b00e2 0x1b526b0c58b0435) (w 0x11bc36a4d6388aa 0x34426b2c3cb0aee 0x11143194d678a46 0x238e08888e29ad3))))))))) (q (q (q (q (q (q (q (q (w 0x4a6b5c42717c9 0x2bca009c52b09a2 0x1dc3c04d6d94a6 0x22326b8c0391adf) (w 0x2a141e04d738002 0x35d62918d46950b 0x3072190c3210115 0x35de1e083c306c6)) (q (w 0x4e00988e313b5 0x238e29584d10aa5 0x155a41ec9111079 0x2f42267c3c3099e) (w 0x35a66b48d7988d6 0x15ca6bdc2010c65 0x4ec63c4d7d88c6 0x36060008a949aff))) (q (q (w 0x14444afc31f12bd 0x203431084671762 0x360e36a86a30db2 0x2b726c2c45f0dad) (w 0xa6c21c4d878792 0x35ba6c4c43f0873 0x362e30685cb005a 0xf526c6c097013e)) (q (w 0x9de1f683f104ee 0x124c42982b5049d 0xfc6234891087ab 0xad415b80ef092d) (w 0xf141e188d306d6 0x4e436c85cb05ea 0x1a8c36981330276 0x364628e81ca9b1f)))) (q (q (q (w 0xf0c1e2839111a5 0x365601d89109b27 0x101a6cbc0770f02 0x2d626ccc46707a2) (w 0x110c1274d9b82c6 0x367e5ac86d69b3b 0x1b5a6d0c4db1129 0xe544a883c915ba)) (q (w 0x134452888e3087a 0x7f46bd43958a56 0x924481844e9af7 0xf0a6d1c52b048a) (w 0x29a44884da585ea 0x369e44e83c094d3 0x1b621eac31d07a9 0xb8c24a4da982a6))) (q (q (w 0x36b60ed8b469b57 0x36be24582870f55 0x2ad42ab84dd00bd 0xd842d482b30562) (w 0x364c1e088d306d6 0x76c0ef860d0726 0x1022159c6a30da6 0x25c2ce4ab587a2)) (q (w 0x1b3c0008d710c1a 0x162c6a34db18cde 0x351e337851d0d9e 0x13da6d9c29b13f1) (w 0x351c36683831b1a 0x784367858b0002 0x19446c286dd0cde 0x34426a3c6df1b62))))) (q (q (q (q (w 0x58c5a34d858b16 0x78428e81951b63 0x351c0ce866f0dbe 0x6a40d986329a8f) (w 0x12542238b069b6b 0xbb461b4b078926 0x1b6261bcb0705db 0x162c6c04db7969a)) (q (w 0x19bc36f81e10d9e 0x2a1c2c589969b03 0x1b341c188ff0266 0x1474367858b074a) (w 0x23fe33786df03c2 0x1b5c4cbc0f50395 0x147447f846b0ca2 0x23fe33786df03c2))) (q (q (w 0x6d44d6802d0f01 0x27404f85ed0b96 0x2a1e6a386cf11fe 0x8640ce89ad0389) (w 0x162c00086a31b73 0x1b7c367866f03c2 0x36ec6bf86509b77 0x2a1c36c86df0cde)) (q (w 0x6d43df8194950f 0x4543809d0bda 0x1b7c0f0851d0d9e 0x2b9a3dfcd470cde) (w 0x2a1e33786df03c2 0x36040cc8aa71951 0x1b3c2c586cd0706 0x351c33786df03c2)))) (q (q (q (w 0x23fc32887bf0db6 0x2a1e543868891ff 0x36046c184631451 0x162c1d28001150e) (w 0x1b6c6a3866f0d9e 0x2d3434488ff0f7e 0x1b7c0f086cf0b16 0x1efe34488ff0cde)) (q (w 0x65247fc0011451 0x14746cf4a879b36 0x6540b1866f03c2 0x60c4f44aa7836a) (w 0x2a9c3284ae796ee 0x27c2f685cb0066 0x1b7c6a387bf013a 0x2eba3dfc6cf0d12))) (q (q (w 0x30bc3674aa79792 0x251c36d4bc9874a 0x2a960008aa4928f 0x2f2636d84e91791) (w 0x3362617c0fd175d 0x116c36a85770a56 0x162c6b94d478dae 0x3606337819d0d9e)) (q (w 0x26946a38527128d 0xe9433780010dae 0x251e36e86cf0b16 0x1a226c1c8630dad) (w 0x18324a3c7bf128e 0x2b842818c211136 0x36d46a18d690922 0x4351819d0352)))))) (q (q (q (q (q (w 0x15ca570c58b0cde 0x366e4e98d699096 0xf4c6cd852b1ad1 0x2c74406841d08b6) (w 0x1b642c580011a86 0x203633786d70a4e 0x153c1f680c31945 0xd041e583b706fe)) (q (w 0x103c28686db1096 0xf4c58e84dd13a6 0x1b5c59e86d508b6 0x29140ba830a9b37) (w 0x134425f8599097a 0xfb42228a089b3f 0xf2c06180c90c66 0x367c36d884b0332))) (q (q (w 0x1b5422d83d31b36 0x18ca504c6d7167a 0x2c74288850b12be 0x212c1e583ed081e) (w 0x14ac06180c90db6 0x2cf450481990daa 0x2b8436b8d47101a 0xe9435186d9128e)) (q (w 0x1efc34486cf0b16 0x162c6b9866e901b 0x257e27486da928f 0x14ac2a884b10335) (w 0x330407e83d1020a 0x2f4406981311946 0x2b8600089dc9413 0x114c33785270b16)))) (q (q (q (w 0x35cc6c08a089ae7 0x1b3c1d286890dae 0x194440684750f7e 0x1b3c1d28d729413) (w 0x1a2450486d7167a 0x137a504c651101a 0x137e2cc8cfb0516 0x33ec471828b1589)) (q (w 0x1dd46934d818b32 0x1b6a693c4d10fea 0x22346938a299452 0x162c229819d1b6a) (w 0x28a2446c66f0002 0x1b541e9888d0a56 0x114c337858b0002 0xb64500488d8dae))) (q (q (w 0x2cbc2ab80370b96 0xf443bc8b5d0a06 0x4c4651810514a2 0x36d444680d3128e) (w 0xa2c286488d833a 0x251e58e84dd0856 0xeec1db82d70625 0x14440b283410b26)) (q (w 0x105407f84a30942 0x18cc264840f0826 0x30c0648b7707da 0x18c436886a10332) (w 0x1b5442586db08ea 0x2dc4a342d78cde 0x269436d83cb05ae 0x11d436783a50daa))))) (q (q (q (q (w 0x2cf4229866f0a4e 0x203450486d7111a 0x1b3c2c583a50ca2 0x273a16bc7bf0d12) (w 0x1d3436c431381da 0x10560b6854a8827 0x2b82406cacb0881 0x2236367858b074a)) (q (w 0x1b5c22f866f0a4e 0x10ec1538440939f 0x33c43374a0195ba 0x3d429381ca9413) (w 0x10f46c34acb8cde 0x10840678491080e 0x107c17984949a4f 0x110c26b824e85e7))) (q (q (w 0x183456285550aa6 0x1a8c36981db03be 0xbcc3378acb0a56 0x22c19384e285e7) (w 0x172c1798bc8864f 0x450481330272 0x1b5c22f85270dba 0x33c2179c9cf0cde)) (q (w 0x19bc36c89cf8276 0x1a2436b82f31413 0x36d2179c2d70f7e 0x14ac2688d8104f6) (w 0x35a4565c6a30da6 0x1e140ed81df0c1a 0x19bc29384630002 0x14ac54a8d9e9793)))) (q (q (q (w 0x110254ac66f0002 0x10ec2c982a70b66 0xf2c5ac816515ba 0x18c43688a950db6) (w 0x149c23184750a66 0x4d409b866f01ea 0xf2c5004a959792 0x164c56585b30db6)) (q (w 0x76c0ef81dd0c1a 0x2f2409b8135152a 0x1b5c1e9852701ea 0x18c436886d508c6) (w 0x11d4299858b0cde 0x1114693863283bb 0x19bc3c28133184e 0x16ce36b841d163a))) (q (q (w 0x2b7c4ea8da11841 0x10143198445141e 0x18341ca83d113a2 0x2c742d981db03be) (w 0x1a8c36981dd083a 0x1b3c2c583a50cde 0xe560008a2883bb 0x13442d9cda312a1)) (q (w 0x1b541e983950a56 0x1b6422c86a30da6 0x1b644e786d69403 0x6620eec66f03ba) (w 0x2a5c0cc49cf96c6 0x7741794a298186 0x36343df868905ae 0x1b620eec6890d9e))))))) (q (q (q (q (q (q (w 0x1944235846f1ae6 0xbce2338db685af 0x19bc29384511119 0x22342338a08911b) (w 0xe9436786d705ae 0x22361a0873e85af 0x6cc504c0c90331 0x3612102c205152b)) (q (w 0x19bc36b852708a2 0x1b3c0ee8689074a 0x349e1bf8afa96c7 0x8145b1884b0026) (w 0x11c435b86d50d46 0x1b3c3df82d708de 0x77423586d90d12 0x19bc2c583948027))) (q (q (w 0x349c47142058daa 0x1b6435b8013040a 0x1144235846f08e2 0x77416b83a50d9e) (w 0x1fd2009c6890f7e 0x8160ed80011406 0x2842c985ad04ed 0x2d6414f816702ca)) (q (w 0x1b6c42583cb111e 0x1b6423486b7040a 0x1e1409d8137026a 0x1b4435086d507a6) (w 0x149c228858b0c62 0x194407a82d709ea 0x77436b866f0026 0x76c34486cf0f7e)))) (q (q (q (w 0x19442c581db05e6 0x1b3c0ee866f0026 0xa6c36640a18d12 0x149c56586db111e) (w 0x33ea102c66f01ea 0x294413d847b1b6a 0x2b7213bc57509a2 0x2d6414b8165101a)) (q (w 0x9dc36d83cb111e 0x4d4102860d03be 0x11a45e486b7026e 0x1b4436a8a0108ea) (w 0x149c22885330c62 0x4d636b866f01ea 0x1d340ce813b139d 0x28409a84670db2))) (q (q (w 0xb5c009865101ea 0xe9433780010dae 0x1efc34486cf0b16 0x1b3c6c681dd08a2) (w 0x43a240138d12 0x5fc0c281928143 0x1f544da89f2826b 0x1b543ac8d8282cb)) (q (w 0x1b7c2bf851d0002 0x2cf20c9c6890cde 0x7760008219033a 0x1b7c0c981e10afe) (w 0x24420c9c6890cde 0x19440c98205807e 0x9de3ac8d7c8327 0x1b5c07a81e11b21))))) (q (q (q (q (w 0x1b7c0c986890cde 0xa5e6c78c788327 0x1a8c2bb8db90a61 0x1b7c0f0857f0002) (w 0x194214fc6890cde 0x19bc14f8297852e 0x64c36f80130d12 0x1b543ac8862853f)) (q (w 0x46a3857285af 0x35c430642f38cde 0x1614179439583be 0x148c36e84e90d12) (w 0xa7c4d2866f0db6 0x13a44d286da85e7 0x14a42c280010ae6 0xa7c36b866f08be))) (q (q (w 0xbcc32886890dba 0x335c36a42f38d9a 0x269436d83d1154a 0x11ee14f86d70cde) (w 0x42d6cd8f18e9 0x19bc344847b0ca2 0x11ee00982f30dae 0x350c31984451a01)) (q (w 0xf2c1f6840f163a 0x30c06980c90daa 0x58c0cd46318d46 0x1b6c31882b30392) (w 0x14a43448001134a 0xa7c36686d70cde 0x16b432841c98026 0x15742c486d90392)))) (q (q (q (w 0x436b847b0ab6 0xbcc00986890cde 0x234c6da87f88393 0x1a8c3698443088a) (w 0xf4c17788a685e7 0x1b4c26889fd1416 0x1d6441e447b8d46 0x1a8c36985b28b5b)) (q (w 0x23242ab45b389a2 0x77c3068393150a 0x8140e4463183b6 0x1a860998b60840b) (w 0x18c448882e30926 0xa7c0e486cd0f62 0x1b4633786890026 0x1b4436c813b16c1))) (q (q (w 0x19bc36687b10c62 0x72414f80130d12 0x19ba102c2050ca2 0x157c33783951a82) (w 0x1b343d885ed0346 0x72436e8689053e 0x77c3508840872b 0x183401d825f0502)) (q (w 0x29a41c987ab0716 0x1b4c22182e31482 0x194420989110d46 0x1ec42f681a3072a) (w 0x1a2433780010d9a 0x7242af829f0026 0x27fa102c2050dba 0x1ea42f64395910a)))))) (q (q (q (q (q (w 0x1a8c369874d0346 0x2dbc48844138002 0x72414f86a30da6 0x119c2d641c9840a) (w 0xa5e2358296840b 0x29ac6c988d31a95 0x31e409f85cb053f 0x1b5c21f823b0c1a)) (q (w 0x1b642bf86a30da6 0x234c1e04297852e 0xa5c366463185d6 0x19bc36f81c90026) (w 0xf0a0c9c1930d12 0x11a410242978c62 0x19bc36685290002 0x16b2102c6dd0b0a))) (q (q (w 0x16b6000846f08e2 0x1b742c286cd0a52 0x1b742c284128c63 0x10e621e84388d43) (w 0x77c30683930aaa 0x1a8435b8b4d03b6 0x1b6431886510dae 0x1a2436e8585040a)) (q (w 0x64c0e485750026 0x35a2102c66f0d9a 0x1b642d986d50b12 0x4235860108de) (w 0x1b3429484510aea 0x3d444786da8c63 0x1b5436b847b0536 0x11a423382f30d6e)))) (q (q (q (w 0x64c0e484510026 0xbce33786cd0a52 0x122c14b82f10f55 0xacc2c48784852f) (w 0x18c432882f30db2 0x4c344866f040a 0x722102c1930392 0x19bc36685290b5a)) (q (w 0xbce34486dd0b0a 0x1b6436b846705ad 0x161417986510276 0x72434480010dba) (w 0x81433786cd0a52 0x10d423c82c085af 0x1b5c36d829b1aca 0x11c436c85b30d6e))) (q (q (w 0x11442ba846b0c02 0x363c32842f38d9a 0x14a410282d705e6 0x4c344866f0d9a) (w 0x1b72102c1930392 0x19445b082b30826 0x1b642af891108e2 0x4c344866f07e2)) (q (w 0x64e10281930392 0x4ec32884711221 0x8140c983f10db2 0x172a0c9c6890392) (w 0xdc46928093006a 0xf0c3bf8a070eba 0x1a240c9801305c6 0xaac50789fe8393))))) (q (q (q (q (w 0xf0c0e488d3056a 0x1a8c369877f05c6 0x2642f641c98026 0xf0457985cb06c6) (w 0x81635186d31b4a 0x1b343378db30dad 0xe343f88d928567 0x8141bf82b285af)) (q (w 0x1adc34481930026 0x1df42f641c98392 0x1eac30682ef011e 0x1a8c36982050726) (w 0x64c00986890392 0x463a86d68393 0x3544328866f040b 0x194409d86890326))) (q (q (w 0x1b640c986891aa2 0x6d468941c98392 0xbce178877c8567 0x244401d80351a9d) (w 0x7260c986890392 0x58c2d485291b59 0x270c0cd806b0d9a 0x24c020860d002a)) (q (w 0x35dc4ac85cb05b6 0xf0c33786a30da6 0x4c0c98d510782 0x23c6c543f18d12) (w 0x1a241f885ed0132 0xa2403743f18326 0xe4404383c5049e 0x1b4c3068d25071a)))) (q (q (q (w 0x2e0c36c40878d46 0x23c436e84670b0a 0x2bc446b819d036a 0x2040ef807f0006) (w 0x46a88651010e 0x4c0c981c90cde 0x4ec2e340878d12 0x180460086510db2)) (q (w 0x68c3ea86db13de 0x30740f08d930dba 0x1dc1c686df0616 0x23c2e5860d0726) (w 0xdfc04385ed0132 0x19bc35186d307e2 0x1a240e485750026 0xa340c840138326))) (q (q (w 0x18ca043c17f016e 0x6940d58d571a5e 0x55c6ab41938026 0x4c0c982250452) (w 0x7260d781948327 0x6ac3198d7b1a5d 0x35ea144c013034a 0xa24112822902ae)) (q (w 0x212438642898026 0x1174363428d8eb6 0x146c37343f18e32 0x145c37544138a32) (w 0x13b4278872488f3 0x157e320863488f7 0x2ac22d4c85d076d 0x117c54945ad8842)))))))) (q (q (q (q (q (q (q (w 0x18c628d8a748b67 0x11e2350c1391905 0x42461344798a36 0x148437746d18222) (w 0xe0c345474d8e4e 0x117422986c48eb7 0x172416885d68f7f 0x11e43a6483d9152)) (q (w 0x119423186c088f3 0x21061c48a2a8e9b 0x1252424c2d30d71 0x218e173842902b6) (w 0x22162f3820f0bc5 0x329a447c0c119c9 0x2542454c3e107be 0x149438c48c989a2))) (q (q (w 0x147c36348f18a42 0x1c144a749b58d86 0x273e41e83ba929f 0x29724fec37f13ed) (w 0x11643624a0183ee 0xdfc4914a0388ca 0x28ae1cd87c09247 0x29a6346820f0ca9)) (q (w 0x29d641a820f0c51 0x1ba2542c3831901 0x1732552c7230706 0x16ba565c5dd0706) (w 0x21a4288458d8b1a 0x1b3c2c586888b5f 0x2d860f387d4969b 0x2d1a52ec20714b9)))) (q (q (q (w 0x14743774b6383be 0x2f263ab857296df 0x4824f0c9e10c1d 0x10742884a299452) (w 0x8e4119840498eb 0x1b9c28f86ea9903 0x2400648f191e2 0x136c2864cd7800a)) (q (w 0x1d6010807499cb 0x66202ec05d00d9 0x14a45b74d0181c2 0x344e27486c696df) (w 0x69c693c16d0329 0x16b60ad85ac9a87 0x1b826a3c0f5038d 0xb2c6424d4f8a52))) (q (q (w 0x359610785729aa3 0x35a604b809f0b79 0x11ee23d895f0db9 0x257e37785250e39) (w 0xc9403744138826 0x2c2cd4d71863a 0x1b0c21f86c49ae7 0x36061c28afa9afb)) (q (w 0x360e00280090b55 0x212c36a84f10e21 0x86e107821a9097 0x361600280090b4d) (w 0x1b9a6c3c0970c15 0x2f9a6c5c71d0706 0x34040394be789e2 0x363626a850a9a03))))) (q (q (q (q (w 0x181a198c3310d15 0x110c5074d8f870a 0x366e08884909b23 0x33826cfc5230ccd) (w 0x1c626d1cb990a4e 0x36b6684867f0a4e 0x22a422681591445 0x246a94db583e2)) (q (w 0x13ec3404db79446 0x1c6a27dc6790cfa 0x368a6dcc68101ea 0x28126ddc20103fa) (w 0x30326dec20103fa 0xcea6dfc0bb03fa 0x288c6a9433b895e 0x1ca431e861c895f))) (q (q (w 0x19ea6e0c6810e36 0x14643414dc38a3a 0x15f43914dc58a4e 0x3d438b4dc78b0e) (w 0x351c5cc4dc98cfa 0x30467b4dcb99c2 0x2dc05d816099ef 0x373e277870c9b9b)) (q (w 0x15cc3c6cb6f0f19 0x148c28e872696df 0x1a0c28b867e9ba3 0x13b43644dd19ba2) (w 0x375622c85a69ba7 0x88a6ebc1ed1a5d 0x27434a4dd982a6 0x14a42f24ddb8bf2)))) (q (q (q (w 0x2efc2574ddd8bde 0x245c544af8012 0x36163818d849717 0x2e2a6efc47b0ae5) (w 0x6a44bb4b8b8dc6 0x2f044478cf492ef 0x26c2e5488f9152 0x174466b4de18bda)) (q (w 0x177c04d85bc99af 0x8046974d199a32 0x2b2c4b48aa49bc7 0xd1436f4aa5876e) (w 0x5746c24de58bfe 0x13b43194de782a2 0x37ae42e87d49bd3 0x12026f6c157182d))) (q (q (w 0x2dc06e80e9131e 0x217464c4def8356 0x1e260d587889933 0x1b926e9cdd30d6d) (w 0x1c526f8c6cd09e6 0x1b326f9c6df09e6 0x18326fac6ed09da 0x1b5a6fbc61d09da)) (q (w 0x3704276860d0c7a 0x182a6e0c7c30fb6 0x253a6fcc5eb0122 0x26bc2494dfb9832) (w 0x1c824d7c11110ba 0x18626fec6d909da 0x1a6a6ffc5f90122 0x54c41e475b8eb6)))))) (q (q (q (q (q (w 0x2d3c5114e0182a2 0x8860a882209c07 0x33826e1cdc51b85 0x1fd2531c61714c6) (w 0x149c33e4dc59446 0x30044f24e058e2e 0x381e2978963132a 0x382633c85270e19)) (q (w 0xcfa45fc8bf0331 0xe0c57d4e0b8806 0x383e1fc81989c1b 0x38460d28a2319cd) (w 0xcfa709c1ff0441 0x142c0cc8e1587f6 0x127e24f8195095a 0x15d40a98d9b0445))) (q (q (w 0x386618f84c29c2f 0x384c11281fb1975 0x387615783989c37 0x387e33c84eb0d01) (w 0xf4a673c1a519cd 0x6bc4f28e2187fe 0x5cc2978195121a 0x19146fd8a049c47)) (q (w 0x13a427587109bf7 0x389e2988a3c9c4b 0x1c92714c53114fd 0x13bc69c4e2b89de) (w 0x38b629885769a73 0x1647138e291669 0x38a6581819b0006 0x38be3918c190e3d)))) (q (q (q (w 0x38c63638c190d95 0x1c72719ce250ae5 0x1d2a71ac68301ea 0x9a45a8892915a6) (w 0x34e43904e3787c6 0x1ca439287130e36 0x35c6324d398d02 0x645a44e399606)) (q (w 0x31f271dca2d1606 0x8460d7884f0422 0x31f67128e2b0e25 0x1c82712ce310d91) (w 0xa2c58c4e2b9c5e 0x5a4240842b048a 0xafa58cc1af032a 0x2dc6684e2f8356))) (q (q (w 0xb447154cd18356 0x344c3644e259c4a 0x38ae277870e9a27 0x38c636084ef0d8d) (w 0x307a6ecc2011bb1 0x11140a984970eda 0x288c00288f2983f 0x38f41008c1e9c7b)) (q (w 0x1fac60084150a56 0x26942338cf917ba 0x3040028bcc97bb 0x307e6758572979b) (w 0xdca707ce0f19f5 0xcfc13f83fd15d2 0xf3c6064e3f8672 0xcfc13f8372879f))))) (q (q (q (q (w 0x3745e04c0d8672 0x22a461181950332 0x6ac71e4c2383e2 0x6bc24f8a3c9c83) (w 0x5642108bb0893f 0x28ec6164e43816a 0x391613484690f46 0x3612108ccd10421)) (q (w 0x3382723ca9903fe 0x2946254e4983fe 0x288c725c0050012 0x393654c81ff0182) (w 0x2cda727c10d02c1 0x39341124e51831a 0x37442b94e4d909e 0x395620e8c5a9ca7))) (q (q (w 0x395e6e6818d15fd 0x120472680e9161d 0x27a40cc4e599532 0x6406c49e9909e) (w 0x397629e82289cb7 0x360a655ccab0329 0x145c3224e5f82ae 0x184c6c14e61929e)) (q (w 0x8860f682209b07 0x8a40f581ed1cbd 0x372a72fc613044a 0x8a40ed81ff0266) (w 0x390c3c68aab044a 0x134c1b74dcb88ce 0x3954310849f131a 0x288c1268c0c86df)))) (q (q (q (w 0x127e0ca816d0972 0x385264cc3af1931 0x6540cc8e170972 0x392224fca3d093e) (w 0x2aac6e5822508be 0x32626e5c4671c86 0x127c6e58e159a32 0xebc1b784671c86)) (q (w 0x2aac5f9822486df 0x2fce27586fe893f 0x5645cc8a8719c1 0x89411481db03fe) (w 0x13cc36b4a879556 0x270c06c4dcb8e1a 0xdbc08b8e498332 0xdbc05a889086df))) (q (q (w 0x1e34543819502da 0x1a02448ce2706df 0x1794341860517f6 0x5646554a878002) (w 0x38b25fdcaab0452 0x88c0c1850b0906 0x6544498cab02fe 0x394a72ac11717f6)) (q (w 0x346472a8a8718fa 0x33ac1b7811717f6 0x290c4e7436f9122 0x16f416c86189123) (w 0x273e44486e885b3 0x2a1e114853d04a5 0x1b621b7c11706de 0x18325fdc70f09e6))))))) (q (q (q (q (q (q (w 0xb62729c61509e6 0x1c8a16cc3bb1316 0x19f21cfc5dd073e 0xe7a4c5c5c312d2) (w 0xe7e5ea82d985b2 0x142a72acd19075e 0x315272bc4811cae 0x346416c4e639386)) (q (w 0x39963f58e6285b3 0x26b47314e6780ee 0x2aac0ab80c09cd3 0x39ae7098e690452) (w 0x82a736cdc1074d 0x89411481511a4e 0x3152737c36f1cd6 0x39b46fc4a6794ce))) (q (q (w 0x21743c683b71bfe 0x302736c3af17aa 0x384e7098ded1556 0x103c15f8e1b0811) (w 0x132c4f984f90b36 0x13c41a28e130b6e 0x399c62a81930466 0x2bd42d380ab0b4a)) (q (w 0x1e642f08077005a 0x39bc1b7802d00ee 0x54464b820a8327 0xe243ea44f98452) (w 0x64c27c822495eb 0xe9c6fc419386de 0x2c3a1b7c3b71bfe 0x8227cce4d01ba)))) (q (q (q (w 0x1e72680c0731a02 0xdb459b8b0f09f2 0x20e411e82411a02 0x6644e18c5502da) (w 0x1c227cc9ad032a 0x60411e824106da 0x270c62a8e6702f2 0x60672c8077032a)) (q (w 0x89411480870f39 0x1fa1b6c4f90302 0x357a27cc9ad1cd6 0x189c3cc85ab02c6) (w 0x6046e88af1032a 0x64c1b6802d09f2 0x26c2af4181875e 0x16dc0068799069a))) (q (q (w 0x6040d781ad0bc2 0x38041d9419380ee 0x141c181ff044e 0x6943e1881d1bea) (w 0x2f540c9803b0356 0x6040d781ad075e 0x13e66908b6e869b 0x19c43368bc50cf5)) (q (w 0xec27c80010b86 0x89a1a6c34d0326 0xe6400281ff08ee 0xdcc02f8243048e) (w 0xd3419e8abb0606 0x6bc0d681a5075e 0x64c00b80770356 0x100470c405f8302))))) (q (q (q (q (w 0x1c6a0c9c33f181a 0x12ec204434d89d6 0x54c6cd822688ef 0x157e001804089f3) (w 0x45c64c807f124a 0x6b402f8d19035e 0x249441c479d8302 0x36446b481d8082)) (q (w 0x17c03f4c998006 0x6040d5879d1932 0x4527405f822e 0x298c5cc8a0508be) (w 0x5740408aa31aae 0x26bc438479d8f1a 0x2b641d78bd50f3a 0x16fc27c479d82ba))) (q (q (w 0xc1c46b8009067e 0x119c657879d17ea 0x6bc0d681a502ba 0x26be02f81810356) (w 0x6bc69480b11c21 0x3302527c3cd0356 0x293c2ba8aa31976 0x6bc0d280770156)) (q (w 0x21fa531c02d0356 0x19f433d8671172a 0x10c01a8e6d0002 0x6b44d7805f14c6) (w 0x235a021c181035e 0x5d418383150326 0x6b41d7804317ea 0x10e02f8181035e)))) (q (q (q (w 0x6943ce8575149d 0x2fd401681af035a 0x6040d580431932 0x189a0c9c05f022e) (w 0x64c39a879d9a22 0x10c64c8bf50eb2 0x45c02f802d0f1a 0x10e0c081ab035e)) (q (w 0x189c3cc80011831 0x1a0202fc5a50b6e 0x1794341867f1042 0x7fc40c41938002) (w 0x944052840c9033 0x2f543198b8b18f6 0x253c0608077160a 0xcac71c4821977e))) (q (q (w 0x69403b88191042 0x119c0d581af035a 0x6b40d78e149043 0x6041d788210302) (w 0x45c0218b05103a 0x1dc6ea805e9043 0x2f5441082d910ff 0xebc08b8b05103a)) (q (w 0x10c0c081af035a 0x208664c8b5a85b3 0x6040d5811705b2 0x10c71342d98086) (w 0x17c231859a935f 0x17a527c02d00ee 0x44442384511932 0x26bc5278871017a)))))) (q (q (q (q (w 0x6bc08b8ad902ba 0xb402181810356 0xb443f405f85b2 0x217401a836e935f) (w 0x17c4d781931ba2 0xebc5ea819d05b2 0x6040d7847b035a 0x38941d9436f8086)) (q (w 0x249419c8a030682 0x2fd442e882100ae 0x17c4d7819306de 0x6bc0d5804305b2) (w 0x45c0c0819d035a 0x388c4b14043875e 0x12e007804a80bf 0x1d720c0c5331b85))) (q (q (w 0x14bc69542d98a56 0x1d7608b88b686df 0x379a45bc4671301 0x44d3492582ae) (w 0x269e1238ab29303 0x25d247cc6ff11f1 0x11bc3bc49758a5e 0xeb61d68d308ef3)) (q (w 0x2fb24d7c3ab1541 0x11a443143a38746 0x293e0f88dba90c7 0x195a531c5251891) (w 0x8f402946578352 0x2196276886480a7 0x1cda44cc57d1131 0x33e46684737841e)))) (q (q (w 0x21d628e88749543 0x2952423ccaf108d 0x14bc4f24a558716 0x2ace0c28c9693cb) (w 0x151a532c0bb14c9 0x14b46624547862e 0x28e051823095b3 0x2d62118c0011a3d)) (w 0xb598a4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(9,117660630597718),(13,12416393279),(17,62871522110316104501043340),(18,12953551029),(19,95663820357678),(21,1139548710609158337),(24,9261387053816065310918),(33,76169447916673995838832687),(37,14027128969),(41,1085492869622997145),(46,828761847775830152),(47,138554774134971),(48,14429937835),(49,2776770848967932177025944903806706470218170562),(50,132504104689837),(58,534850550051423518200243028102),(67,851281496790737040),(80,38690127764709004070862907),(81,309521584144385946649568313384),(82,106663836270726),(83,106664104706182),(84,106664641577094),(85,15234908294),(86,14905419600110310195234),(87,106663970488454),(88,106664238923910),(89,106664775794822),(96,107214464712872),(99,16779190447),(101,1040428282691272873),(108,1035923583082487942),(109,9224493566767822217394),(119,8597119583838369095820),(125,11678351531),(126,12483657899),(128,4243215057748501389391),(149,8265105178570498179094),(154,12685058214),(178,557110801074918627490304679996),(183,1121529913046163637),(187,134156727574675),(188,1089973376486105234),(189,9298244511517264969931),(192,12483272827),(201,623996742129709650333498073144),(219,1035926881885814886),(221,7896075754493575372886),(223,9298240000218438680622),(226,106664977358994),(227,455598810753072131985264468010),(228,16711688370),(229,67074236309546),(238,69821923019667123640688672),(241,105564860956736),(249,1139547610761617589),(258,963817603217096751),(262,4464634536725028732953),(264,9298280542513911046331),(269,4722659249833994739744),(272,869297544769151121),(278,75264044999737504878420162),(279,282280555275775397087943393298),(280,76171181365643983679062064),(285,4722929492202801815581),(297,8855306451275415355536),(298,1121523865061171369),(300,8301953677456122576942),(306,118761685852295),(309,1089989321216376967),(312,963883583378350214),(313,8486475169637231820934),(314,589328979830612178112720994498),(315,5030607098805939805426688104841263),(316,9187564043225576104141),(317,9335178535360469106861),(322,132505715466441),(324,1139528365952344150),(326,16108011631),(327,14497276039),(330,626470506477604812164561510594),(331,9335174022963675021457),(334,136904298914002),(335,9187505493130475708561),(336,9187564047074940698790),(337,1671371),(340,626473226450018476239028289730),(345,136904298741913),(350,123709488152729),(351,15503655081),(363,75264524628598619060584605),(364,1130537113307701449),(374,8892357580805304238225),(377,123708548259985),(384,63775338472162517446254671),(388,133055269994707),(389,117661972979858),(390,133055135768722),(393,1071983720075305129),(394,133605160050835),(400,8117544790661948219532),(403,614092315121215039346534752396),(408,7084067686645966045206),(410,127008023109721),(411,14497276099),(413,9039999095636198351046),(422,136347428667495),(425,8412692696941886718105),(438,76170591646363654898786448),(439,134156727763131),(442,4888650044064862661540323073261762),(458,323987033015425018749485356989104517898338),(462,138553499295900),(463,2810231495004227749973440860819957180455960608),(465,436899197137412125),(466,1835103),(467,4501537040870077489214),(470,56630687957071),(474,9335174022963675128002),(486,15369126022),(487,9335178535360401998001),(488,1982691),(489,1884387),(490,596759038434531075377449156784),(503,1126006022265544878),(504,133054732320879),(505,1094498417932353582),(506,1071984270166769799),(521,2064507),(522,139104530219189),(525,15638126793),(533,1080992019110232232),(534,1117020816129196200),(535,1117024664621220008),(536,1139540462862344379),(537,2596457951153420684200885233352747),(540,8744238626131537256495),(544,13429788193594314162220),(549,1135041812513890484),(550,626472622208523625060424384684),(551,5132068675008003042503825859084482),(571,73450803871286449283686566),(572,16913416315),(573,136355683942519),(574,37782879889577884168896591),(576,76171514204269011489194164),(581,9335174022963675136194),(589,8781618567368733720777),(591,58337533813955978582966330),(599,75566829870472521126871208),(614,38690127764705704931737647),(615,9335151503315935133873),(623,76473745663680668939780273),(624,75567014414489848808702132),(625,1117027414004367540),(626,1135041812513841332),(627,76171551124784806201032882),(635,2596457950851631942132952361041952),(636,1085498367650832557),(637,5030631862444568640833098671931448),(649,1121523863249158325),(667,316950433490470862504117895225),(668,117659489419350),(670,12349481129),(675,8855450582408893153424),(677,1139544311555596466),(687,113261375807632),(710,13466420430076284846086),(711,36876480744838482845556778),(712,8265069165717538734161),(713,15089887040847405711394),(714,549502382565417034),(715,5071206589102670890961840435322954),(716,1139547611231617208),(717,126453636186214),(718,4611978786491785805853),(719,14942313105852063088706),(720,15052993570294320398402),(721,35667259750294327170621519),(722,133050705952882),(723,131951194325104),(724,623989485401690742865248583712),(725,85771705958428),(726,1085494517682217105),(727,616564265231515253681335664784),(728,1040450275608510665),(729,38689869460741929801596975),(730,133605160050901),(731,136349240836216),(732,9798991978),(735,136355079839911),(739,562985691509096496),(752,83572682702872),(768,16040878255),(784,1121530463808970936),(785,8412683683694915371161),(787,102264380375098),(788,105562915258432),(789,1139544862183882923),(791,113259496652878),(792,5071204093573932203135918358093884),(793,963869287847886934),(794,9798991962),(795,123155101302880),(796,136355885326525),(797,1085491219147604103),(798,563008781253206045),(799,62128917176394),(800,563003285842886688),(801,9335174027911947329752),(802,1135006073687965820),(805,133055471313042),(811,16712007861),(848,495431696293117969),(872,1121528813870096557),(917,864786795631353905),(918,35893516906349038996672578884435828810),(919,126457662546031),(920,531485236149411875),(921,1026942225639678146),(922,131956831797359),(923,4722659247634904252433),(924,14429863999),(925,38689795484596856347164689),(926,778327),(927,508960090113040416),(928,8855473062466563088465),(929,1035925782508396678),(930,38690127764709004070862910),(931,38690127778219802952974398),(932,6161744005855139651682),(933,614090803816416130059610947782),(934,126457662529583),(935,1080949679992873053),(936,8855139778499468304443),(937,4169401061505165893649),(938,105565599940671),(939,1523835),(940,136354878636151),(941,1135012665723953216),(942,1080969473349263407),(943,4058765615465050275887),(944,102266258858047),(945,1094481374629748870),(946,517964540790104123),(947,4464621029226963206169),(948,1135043461982617785),(949,1130536013192077488),(950,14430118089),(951,38690090871220856651710520),(952,4612231016111619637304),(953,72846267160992591470190726),(954,1139548161054187691),(955,38690238206454625577926688),(956,127558852821167),(957,68311392898444387619962926),(958,123709018415257),(959,132506252411087),(960,117657543163990),(961,968384431072116872),(962,4722659249834732945440),(963,136904298733721),(964,16174817449),(965,132506252411081),(966,16912957563),(967,1008911882130563130),(968,138553499058305),(969,123158188269658),(970,86320656105530),(971,138552827412575),(972,138548264091772),(973,102265118572602),(974,460557825350881335811943284830),(975,9298028310144627409052),(976,9335079445721628926146),(977,1040449725382910154),(978,4612122919274195460125),(979,869298093853868078),(980,9335079445721024839833),(981,9335079445721964413122),(982,1139548159443738797),(983,36876591452328371157786674),(984,1139528363737342043),(985,9335178527110843547804),(986,16778911919),(987,8412728724089973891266),(988,8301989711202151415872),(989,1139547611231699131),(990,7822338331541016559750),(991,131955220668523),(992,139105000005852),(993,1135043459901522039),(994,106113140949128),(995,106115489980589),(996,139101174358189),(997,15503605935),(998,1117015867252465760),(999,8301872586820950802490),(1000,8523422688884410425519),(1001,9298028306845622304814),(1002,563016481593065532),(1003,139105000005820),(1004,9150675058121249792105),(1005,1117010367815278650),(1006,105565666721856),(1007,105562109378618),(1008,16980492475),(1009,137455262802098),(1010,16778797151),(1011,12550455386),(1012,118211594535047),(1013,1761475),(1014,1117025761380720704),(1015,1089988770453708864),(1016,8892357587952331268290),(1017,1085473625686343855),(1018,1139547611231699122),(1019,136352327803005),(1020,76473745654665222408388792),(1021,9298280537558256320614),(1022,4501523519625499467863),(1023,1117010363989803073),(1024,9298172437973059895374),(1025,139101174431925),(1026,1139547611231748312),(1027,136352327802993),(1028,36876591452328371157786706),(1029,68009899673635630839889984),(1030,2515296122368525333366585419956258),(1031,138555109933185),(1032,136355549806721),(1033,136354475802753),(1034,1121524411997741135),(1035,589328375773548755368344617158),(1036,132504104575133),(1037,139104395731117),(1038,1040449723100692614),(1039,12953264264),(1040,1089997566144528552),(1041,127558852591791),(1042,1089997560506671187),(1043,1134992872366907451),(1044,8486340029205837258813),(1045,8929061886975671803965),(1046,1089976668779077696),(1047,9297942725251046023214),(1048,130857387450534),(1049,8892344067255361183910),(1050,95667310608430),(1051,13020315782),(1052,14429601926),(1053,14832533653),(1054,1080977169931051089),(1055,137455262802130),(1056,4612194978515822813201),(1057,8892402627796627202221),(1058,118761685950611),(1059,74962293218737005958398120),(1060,927794855592730641),(1061,133056343752823),(1062,1126006022265544874),(1063,16711983288),(1064,12550865043),(1065,1085498366644265136),(1066,16107552879),(1067,9150593984535890436142),(1068,123152752181295),(1069,123156980162656),(1070,138553498763357),(1071,38690238458686994794610744),(1072,3948067152569081397327),(1073,1121528812259319953),(1074,4722911482202070384665),(1075,12483526791),(1076,7084382987553988771984),(1077,316950433490470860305430569052),(1078,6604483882421530288226),(1079,1008859097048932395),(1080,9298010295746184970396),(1081,8781690634858510540966),(1082,4722929492202868924445),(1083,4058765615465050267686),(1084,4722659249284238778385),(1085,5132063720829920483788770644697288),(1086,76473782561663618685304988),(1087,5111781311528573857047354291241007),(1088,1085498366039531569),(1089,58337570707437528663867528),(1090,864786796167815192),(1091,38690238436167345779466269),(1092,563012083009683516),(1093,41377110001477604666076760561070604320),(1094,977343248056573984),(1095,76471679380617293550944424),(1096,5071196681952553910070912517603360),(1097,76171218835662161023672476),(1098,8892357580805304344770),(1099,623997044324460250020454170818),(1100,4612235521360850067485),(1101,38688024583653332080656413),(1102,1117027414004408500),(1103,1139548160517701813),(1104,481936843349909583),(1105,132504104698025),(1106,68725987041354),(1107,1085497268072218825),(1108,139103590383803),(1109,9298248997517256466510),(1110,1085491220020134095),(1111,13892730926),(1112,8596759265629327523896),(1113,1080959577744744497),(1114,38690090871215907775381529),(1115,132506655146153),(1116,123709488226505),(1117,7084252354570109820987),(1118,8892357587952868188354),(1119,1035946125889749176),(1120,1026942225505468620),(1121,105562914799680),(1122,118761685573767),(1123,614091106047893552814687387848),(1124,76473782584192063122358484),(1125,8412728726839155589314),(1126,7084401006900703273116),(1127,1359929),(1128,118211594543239),(1129,9187505493132019597506),(1130,37783433413511580656353362),(1131,1360019),(1132,1116998273120706712),(1133,9335178535360200933549),(1134,7084387452663326171179),(1135,8412728725738905714882),(1136,16242082003),(1137,1139547611231649980),(1138,75264635363109006095352008),(1139,1121515066820534441),(1140,8744779075131332714570),(1141,1085491219147604166),(1142,1597526),(1143,117657543163999),(1144,1982587),(1145,126455783997574),(1146,126455515340934),(1147,15369617503),(1148,8486371567602402451558),(1149,12953493680),(1150,15101264077),(1151,4722884457306845331515),(1152,136353267253343),(1153,1126033512673812693),(1154,123709555400917),(1155,113259496652895),(1156,9298280542513307254996),(1157,623994322949643622496663617596),(1158,16308986022),(1159,1117016417008984216),(1160,14362984543),(1161,12953551017),(1162,3579091739248066830361),(1163,11946737721),(1164,4169459590705384308753),(1165,15436464275),(1166,8486335537155981230144),(1167,12953518253),(1168,15101296841),(1169,1139548160516661309),(1170,869293696008462448),(1171,72544146228911994165379216),(1172,614090803816416130059611087046),(1173,6604483882421530288210),(1174,117660227199034),(1175,117659421892654),(1176,4612231017211802509404),(1177,131955757547615),(1178,1094473127419191359),(1179,138551351058529),(1180,1126033512673747122),(1181,67707557569739948162424879),(1182,136905573990569),(1183,131949650640955),(1184,133605831098555),(1185,12349513875),(1186,123709823754385),(1187,76473745650164369412497576),(1188,4243174525901812195387),(1189,36876591438814822623879230),(1190,76473782579687914745856205),(1191,1089970077414260850),(1192,9224471048769685340372),(1193,130305081344173),(1194,563012083009732682),(1195,9187564047074940551344),(1196,8412728726838417309849),(1197,76171219038349435975999696),(1198,36876296263881448235851818),(1199,16912449659),(1200,35667554893689309155221583),(1201,16309403835),(1202,1139544862452711644),(1203,127008023134415),(1204,4169401061505165950993),(1205,38690127764698557099524143),(1206,900821639964467334),(1207,38690090871215907842564121),(1208,38690127778218153685532734),(1209,4612231017210325729309),(1210,134156727894203),(1211,139104932790453),(1212,4058720597062305005585),(1213,869297544769167533),(1214,460560847443929816516740464672),(1215,1116976276981891161),(1216,562999985160208413),(1217,376372462033572772433760059424),(1218,76473450448213247899869378),(1219,1035925232752582790),(1220,1008905284121591904),(1221,594267439220693806283361828896),(1222,1135039612752437449),(1223,133603213639846),(1224,11342651527),(1225,4612217505313207337019),(1226,16308986040),(1227,549497982438301743),(1228,9187577559523492823249),(1229,123709555286215),(1230,38690238445171796456726590),(1231,7895990143215137570841),(1232,36876185524866912287866959),(1233,1035929631067586694),(1234,16980533486),(1235,1135039612752502985),(1236,4612122903329330552849),(1237,1044962122311327951),(1238,16308961427),(1239,481935193277063238),(1240,128106058088617),(1241,4501487490828413321295),(1242,133054732394574),(1243,1121523315976560841),(1244,72543519039613488040624281),(1245,136905574113449),(1246,616567892894588977933727752392),(1247,1121520017039089872),(1248,38689795628729639025442895),(1249,1507463),(1250,4612231017211802476632),(1251,130307229155533),(1252,130307229089997),(1253,106114818842790),(1254,9187550532427432263849),(1255,8855000164164052926524),(1256,1121527164602957993),(1257,1126036812349587637),(1258,589329584920792352575284904130),(1259,1121530463808970968),(1260,16711688358),(1261,1139547611231781084),(1262,614087780615959448905094774846),(1263,72542412014265190566076479),(1264,386275981203973015234436005920),(1265,133603280773290),(1266,9298276039463032807609),(1267,1080992019110232231),(1268,76171514204273412018733236),(1269,42041906565855799917329176297928507536),(1270,38689795484596856615723040),(1271,76171551124784806201295058),(1272,38688024583653881836445721),(1273,544999334170386520),(1274,8781627574567988461769),(1275,8006463442074871758880),(1276,423388948615217211),(1277,123709488275666),(1278,8154438232074015719456),(1279,71939572746743123132670154),(1280,9335178533709792370861),(1281,131955220668463),(1282,1116991675178483832),(1283,15101239504),(1284,12349464745),(1285,626471413319579506172942155970),(1286,589328979830612178112855212226),(1287,1121528814205984976),(1288,37783433399998032659595326),(1289,136905573990593),(1290,8412728729037172129949),(1291,3579091739248066830368),(1292,4722803380417381130272),(1293,133606837903547),(1294,810742502202171450),(1295,436899197540114461),(1296,1035946675981107400),(1297,1026919683100868776),(1298,1458311),(1299,14363033811),(1300,38689684804132413553106976),(1301,76473782494109624274878620),(1302,126457998590099),(1303,1135043461982617778),(1304,9187573055923462873301),(1305,869296444787777656),(1306,4612194984015730270287),(1307,139104530342119),(1308,4722897966455654572094),(1309,8781717646560535863494),(1310,16779190503),(1311,9335079445721628868802),(1312,1071971074416672966),(1313,16779108559),(1314,1126033512673779925),(1315,4611978784841914384401),(1316,4612217505313006010430),(1317,563016481593032760),(1318,1103510016911671490),(1319,1139516821281767547),(1320,1139547611231781052),(1321,136904298954965),(1322,76473561196239931508957388),(1323,76171514199764864455123152),(1324,127008090284239),(1325,9187573055923462799573),(1326,9335178533709792256157),(1327,127006613495954),(1328,101167016583337),(1329,481939042305957930),(1330,76473782579687914745594029),(1331,127006613635218),(1332,1008911881324986431),(1333,123708816728209),(1334,4058765633059384066127),(1335,4888650045273050160951217225138208),(1336,810743601982406702),(1337,119311374639250),(1338,864786795765743679),(1339,133605092802707),(1340,12953452605),(1341,127008023134343),(1342,9335178535359059763379),(1343,16779190479),(1344,8781695141208057569449),(1345,1080970025119195280),(1346,4722929486155488034848),(1347,1080970025790455952),(1348,292188609947429304022713688143),(1349,123709823770769),(1350,8892204438074592411794),(1351,106114684625049),(1352,36876480744838482845556810),(1353,38689869474259875979255870),(1354,16711540905),(1355,6825871803763126566944),(1356,106115020071065),(1357,38690238463189494776291388),(1358,15637946537),(1359,72542670453353451890245776),(1360,1121529364297031849),(1361,106114483200145),(1362,623994320662247343612918169632),(1363,74962293209725405033259178),(1364,1089997567889662126),(1365,106115221594269),(1366,3579091739248066830365),(1367,4243174525901812154442),(1368,1085495067438088337),(1369,1548469),(1370,1089998668676251814),(1371,35667554925223303713710150),(1372,12953551001),(1373,14430126215),(1374,9224218816401005461676),(1375,127008090284167),(1376,302092130261716851470801526863),(1377,118761685901447),(1378,9335079443521531822237),(1379,65289926908632508301795402),(1380,7785075489943191248970),(1381,1134986277444886544),(1382,9335174029561080512725),(1383,15503605895),(1384,1126003273486385299),(1385,127008090284233),(1386,1085494518957662409),(1387,950326597893455963),(1388,76473708765686720051503284),(1389,8892402629995650326701),(1390,486447590205251631),(1391,1085498367919333575),(1392,614087780615959448905094774843),(1393,9039931532844889342146),(1394,752161615071543343),(1395,5111783787408652626005323712716967),(1396,1139544311555875029),(1397,1071983720075436198),(1398,38689795628729638756933664),(1399,68916704772860842610278535),(1400,1507475),(1401,8892357587952868163778),(1402,4612231017210728382493),(1403,8375371309098996416554),(1404,76171514204269013838307544),(1405,508960090381475872),(1406,9187564044322335940742),(1407,136902151209136),(1408,9335178535360469369037),(1409,133053390569618),(1410,133056410632327),(1411,5050916750347700426100897631043757),(1412,9187505488733838868674),(1413,36876296263881447094837295),(1414,589329584920792354225089265858),(1415,136902151110809),(1416,9335169526511208620205),(1417,623997044361412295409798979800),(1418,9298280542513911234761),(1419,1810635),(1420,623997044361407791258066706600),(1421,8966153565948462915718),(1422,139104932921525),(1423,1139547609687875765),(1424,12550717587),(1425,136905573990581),(1426,134706416558269),(1427,136904768684201),(1428,133055336562823),(1429,35667554925223303646330918),(1430,7084346957107501006992),(1431,71939609680763667063554182),(1432,126458267320526),(1433,16308985991),(1434,1035946125889749126),(1435,16711688380),(1436,1026942225639629000),(1437,4612194960923368357905),(1438,15503655087),(1439,9187577559522083479729),(1440,684600475714592801),(1441,1040455773166624934),(1442,69823878766432928203858114),(1443,67074236309554),(1444,8929260061855977717894),(1445,1130521717259067538),(1446,1008923977161121878),(1447,15369437304),(1448,125908511481958),(1449,35667554925223303713710118),(1450,130857253339248),(1451,8892402629996120244425),(1452,481918149437308975),(1453,1089997566144528530),(1454,130857387704455),(1455,121510465020114),(1456,4612231017210392879133),(1457,549474892626935837),(1458,131957301805233),(1459,68917073748281311054282909),(1460,1139544861982818491),(1461,9335178522163913654445),(1462,9187564047075276095689),(1463,76169189401042688831897662),(1464,1121528814205788361),(1465,626467483757213892971438072002),(1466,68917073748281861346967709),(1467,9187577558973266985127),(1468,9224471048769685364950),(1469,1121530463204548777),(1470,1135039056150757441),(1471,14429937839),(1472,8929021365024385925136),(1473,38689795484596856615796783),(1474,8375691105908857102508),(1475,8781501461681713569958),(1476,11745247248),(1477,98967590600794),(1478,12953452713),(1479,38690238458685343916318749),(1480,4243188036150669860893),(1481,71939498793112749145948328),(1482,508965588275257423),(1483,4501523521274766909527),(1484,837768498281513018),(1485,1126033512875180246),(1486,619041957887140688030858600621),(1487,36876591452328370083913778),(1488,16242155731),(1489,4169446095851568488465),(1490,4612194984015260295197),(1491,864790096045736000),(1492,11946811527),(1493,76171477310752275358351477),(1494,105564861513792),(1495,1085464278964977830),(1496,9298244511517264707756),(1497,864749957629435968),(1498,106664776032402),(1499,302092130261712345671345496106),(1500,1040437078246555711),(1501,134704335896755),(1502,8892204438074592379026),(1503,124806650757288),(1504,1026923531391565992),(1505,38689205319407381053177873),(1506,3948040130970780164113),(1507,8486466149785069477952),(1508,6862765321050825408574),(1509,963875881091752000),(1510,1026919682631073959),(1511,1126002723596443818),(1512,1071958978312134825),(1513,1135043461982658745),(1514,1117015867252736089),(1515,8412526040113757872262),(1516,4058765633059384057926),(1517,3948067152569081389119),(1518,626471111014301590274818031784),(1519,138548934877277),(1520,123154295685178),(1521,121510397894802),(1522,596759038582136557562832109744),(1523,36876480731324933842026546),(1524,5111781311226268844891118148878504),(1525,14429937798),(1527,9187519004480523329721),(1528,7084360467906450227263),(1529,126459206115447),(1530,14429601937),(1531,16242106514),(1532,14429921343),(1533,1080990368768385136),(1534,9298249016208954138736),(1535,11879694507),(1536,16175194339),(1537,9298172444576304496796),(1538,1135030815652741276),(1539,72540862316605871957409824),(1540,1116978477884440669),(1541,106115422945461),(1542,9150593985088197378200),(1543,9335178504020361101482),(1544,36876296268389995665547306),(1545,138553297805468),(1546,138553566240924),(1547,136902151110825),(1548,4612231017211601076286),(1549,9261310487122358526118),(1550,8412728724089973784721),(1551,69517957543828079224799279),(1552,76473561164692741804105885),(1553,1139516821147680940),(1554,9187564045973885362352),(1555,1121528814205984944),(1556,495454788990402639),(1557,423388948615282747),(1558,74962293209714411527602344),(1559,8892168409827463495846),(1560,436899747295928345),(1561,72846193360509896266252482),(1562,9335174027362191507637),(1563,5050916750347700426093199841665169),(1564,1130538211745661084),(1565,4243246590093725286470),(1566,599232500218713724553526886600),(1567,9335178535359059763357),(1568,1117024664621359272),(1569,131957033476281),(1570,1085495067505451184),(1571,4612194984015260246045),(1573,136902151127206),(1574,118757524668479),(1575,9150422813659485626426),(1576,4612194984015663161404),(1577,1117024664621293736),(1578,106664977121414),(1579,614091106047866508673444847784),(1580,12953444521),(1581,136904768684225),(1582,1134975281925840971),(1583,4612194984015327404061),(1584,134702523916454),(1585,481935193411280959),(1586,9798991958),(1587,14497276051),(1588,8929233021562488823895),(1589,1139516820946280621),(1590,842269348793991231),(1591,16779108527),(1592,8412728725739174199490),(1593,851249056633938012),(1594,1121528813870317752),(1595,1008925627905581208),(1596,562985691509030944),(1597,517963990832963654),(1598,136355684073591),(1599,4501419935184466886730),(1600,130857454854339),(1601,495431696360267818),(1602,58829979648079),(1603,508942495779250208),(1604,4353827965996922167366),(1605,4464548966684519170080),(1606,1089973376150290567),(1607,37783433413511580320776254),(1608,4722803382617142657056),(1609,4501523521274699767837),(1610,8412557571908487667847),(1611,12685082805),(1612,126455515512979),(1613,139101174407344),(1614,9298086833846011830353),(1615,7600761199081552486428),(1616,15906324651),(1617,8781717634463827353766),(1618,589328374592849030665542664360),(1619,1139544861982556347),(1620,9187577558970179903655),(1621,73148498426729669305155752),(1622,4612231017210392829981),(1623,132507124932784),(1624,1126033512673460371),(1625,16711688368),(1626,9298194954321929101383),(1627,16308813971),(1628,1094480274312708160),(1630,1121530463741477039),(1631,7084252339176946802713),(1632,74962256325246109491724454),(1633,131953140580464),(1635,1026921881654329491),(1636,9298276032309361516649),(1637,5132068674705845428602065605001393),(1638,1040456870799016108),(1639,4464634545523806363673),(1641,38690090776634818378260512),(1642,9298280542513306992820),(1643,810742502202146832),(1644,9261355523119974400175),(1645,136904432885932),(1646,136904298914000),(1647,810742502202212376),(1648,98967590600810),(1649,9224218816400804126867),(1650,1139547609419653304),(1651,76171551102239317522006188),(1652,927840490828922958),(1653,15435948079),(1654,102266259095598),(1655,4243233079294843084879),(1656,58827831902255),(1657,4243237584543737667631),(1658,1139516821147631786),(1659,1026921882191233192),(1660,139104932995265),(1661,1139547611231748280),(1662,1008919573410086987),(1663,136905372475561),(1664,7969894260933338988678),(1665,5132066196709962170068373419524290),(1666,76472970819351584230146242),(1667,72846562092705195218010280),(1668,12483256435),(1669,1008892088236949597),(1670,67706708771828323725033504),(1671,1103505066894467201),(1672,4722915986902753198139),(1673,1117025762320244814),(1674,5756041755716806778913),(1675,8264717872852311588926),(1676,702645114417979425),(1677,16711983320),(1678,69517293334925792237977679),(1680,13825335343),(1681,136355549028417),(1682,8302030247994227081244),(1683,16308961461),(1686,106665178759343),(1687,106115489964177),(1689,21270183535853054407751550019735879728),(1690,6825871803763126665264),(1691,833228057832972320),(1692,623996742129952887600302719070),(1693,8781690634858846077094),(1694,797205857883873312),(1695,1121530462734844057),(1696,4722659249834733010976),(1697,16308936857),(1698,4722929497701635309627),(1699,455598810753283801718244900911),(1700,123709555335313),(1701,68917073725759463754014865),(1702,36876296268389996135407695),(1703,123153557487675),(1704,114906146496591),(1705,9224466535823403532434),(1706,616567590700032066023480500418),(1707,7896075762190894997590),(1708,1121529912375124149),(1709,5030592243526353851610422353756216),(1710,136902151151773),(1712,3578961118364319481888),(1713,1035945569623597142),(1714,38690127764707354199203887),(1715,4722897970854976274491),(1716,702640713217089569),(1717,5050916750347700484649892280025264),(1718,9187564041576979857602),(1719,117658281361494),(1720,121510330310792),(1721,126456924520550),(1722,8264717870653087006779),(1723,8412728728487013326993),(1724,1085469777194246313),(1725,9335016377732847435862),(1726,1080977168656080974),(1727,4612194960923368480800),(1728,4169401059855294529565),(1729,810742502202245148),(1730,1080962878159519856),(1731,7600761173241754034209),(1732,37783101309053013278023727),(1733,138545579434077),(1734,1121529913448792245),(1735,7084252339178893434944),(1736,9335174030110903369933),(1737,9187505493131415535773),(1738,14362402911),(1739,117658281042006),(1740,1090003616545956006),(1742,76473450488747293545136322),(1743,864793391291850816),(1744,626472924550663518751311913154),(1745,837768498281513083),(1746,132506252443793),(1747,9150688575524651630772),(1748,7896075755594160406614),(1749,8892402627797768069296),(1750,16241868923),(1751,76473745618638075261067458),(1752,98414478458939),(1753,3948026620722459303995),(1754,5132063721130491538044619876343980),(1755,619043470298964954959091957928),(1756,1116994970222714923),(1758,9335169500120178032760),(1759,9335178535360402038965),(1760,76171477184654783252717615),(1762,626472924476817994559859818664),(1763,138554572284001),(1764,1080966172666880043),(1765,126458199466090),(1766,1080963428250927248),(1767,126451824091242),(1768,138554706968699),(1769,1117010369157455950),(1771,106115422855313),(1772,1139543209829400749),(1773,8855301930079440609313),(1774,102264782938136),(1775,614091407393418292792618893374),(1776,7895891089862395871265),(1777,139101174341777),(1778,9298122867041077305433),(1780,7896017206049890050167),(1781,76170591479696929353261116),(1782,136902151053457),(1783,9298280515572252156073),(1784,126458199466074),(1785,1135033564296872055),(1786,136353804116058),(1787,1117010365802012700),(1788,7600761203479598972961),(1789,5111781311526360184714160065200190),(1790,1117024663345487984),(1791,8855139800492855271457),(1793,6789212565475876470904),(1794,131953878589552),(1795,1135043461848637627),(1796,126456320450662),(1797,1076487318964682919),(1798,4612194978517702271008),(1799,9335174031210952057016),(1803,9261351020068693541037),(1805,477900471950717255278740512902),(1806,1135030266232471761),(1807,1117019163908300858),(1808,16040878247),(1812,9298249016765018751142),(1813,1080990362393010288),(1814,138554707394746),(1815,15503728809),(1816,1089997567486255182),(1817,599232496971667882780742369342),(1818,1135009369000632363),(1819,74962256325246109492109519),(1820,1089998115900112982),(1821,8929260075601551114414),(1822,8486529193589159067816),(1823,5132063721434420291585633725071512),(1824,69521647212435234090238124),(1825,9298244511517197738153),(1826,5030634338627948937990485013037224),(1827,72542670471362901456396400),(1828,126456186650792),(1829,616563055494043405058103935144),(1831,8855504605810728960144),(1832,136905640911029),(1833,1035945572509343772),(1834,41875712499082457755135753243744542814),(1835,5111783787408652634993281513930896),(1837,1035937327380496551),(1838,12953518249),(1839,7121285486747745132572),(1840,9298248983227028275323),(1841,13020627090),(1842,14429913234),(1844,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35aa043c185010d 0x11943504bed848a 0xf5e1eb880c9893 0x13f22d1c4f30b45) (w 0x119408f480d8b06 0x331610782169977 0x2c1a1d4c3a91a39 0x2f461b4b07817a)) (q (w 0x334622f8876986f 0x2f9a240c1af0901 0x14b4665451f8a3e 0x284622e8a1097cf) (w 0x2b9a27bc55b09ed 0x15d45ae4ae7909e 0x10ce28c84329997 0x2282029c24700a5))) (q (q (w 0x135c52a48a18756 0x28e1ec80a289af 0xf521ecc23d17d9 0x55461b43d5995e) (w 0x284628c8a1094ab 0x306227bc56b09ed 0x28145d5845f041a 0x338466f8645129e)) (q (w 0x194717819d034a 0x8925f6c05f0422 0x28f45f681d383a6 0x332c41c4bed8086) (w 0x6b40e94c3780fa 0x74e0218a3d17da 0x360a5f6cbf90ae5 0x19144a78a0515ea)))) (q (q (q (w 0x76c0f781eb02b2 0x2bd603282250452 0x6b45028bab1ab5 0x2bd40ce81ab034a) (w 0x17c10881d318fa 0x74e0218065075e 0x74c108c07d17ed 0x22620e9c04300be)) (q (w 0x19145d58d83087e 0x226623c8ce11b0a 0x1c8436c8bfd10c9 0x74c1cf4af58bf2) (w 0x74c552439f875e 0x16dc1a18780954b 0x2a941a08073001e 0xe7e021807d073e))) (q (q (w 0x1f468a800f1105 0x10c03c839f1a32 0x395c4938228873f 0xe7e0e98117073e) (w 0x169c3cc886b0b49 0x11e403e85b70b72 0xebc03c885d005a 0x2c640608a6690d7)) (q (w 0x2bc411481eb1bde 0xe7c110886b166e 0x10c4ca81d30086 0x74c03c8e54873f) (w 0x10c1cf81ad035e 0x6bc0e9804310d6 0x40c11341d3873e 0x5cc67381ed13c6))))) (q (q (q (q (w 0x10c1cf81d30a5e 0x74c108804283a7 0x762021c04300be 0x2b6408680fb1b6a) (w 0x74e29681f107de 0x25a42e683850b79 0x1692108c3b70e9e 0x1f9c6858781172e)) (q (w 0x2cdc0e9439f875e 0x10c08b81f1044e 0x13841248b6483a7 0x13866e683cf09c6) (w 0x111453285750925 0xd044dc8bd48e9f 0x33c4670486b8452 0x4cc72e8b991107))) (q (q (w 0x89411481fd0402 0x155a493c1d30086 0x584727810b064e 0xdfc1088203044e) (w 0x2e62108c117076e 0x26e66f183279a22 0x21546d6847b0422 0x8461d78bd5022e)) (q (w 0x34442e1809b0bc9 0x8444dc88551b5a 0x249c0d581a5035a 0x10c08b8dad10aa) (w 0x359a108c47b03a6 0x36145cc894f08b2 0x26e64cb8ce0924f 0x7f40ac8aa59732)))) (q (q (q (w 0x8946ec822903b6 0x338400084cc9633 0x69440d84cd9732 0x8446d68b190356) (w 0x8460e9804308f6 0x32ac0608cc714cd 0x7f4100819901ba 0x6bc4278b370452)) (q (w 0x10c08b81d30422 0x1144570898a83a7 0x8462938c0683fb 0x25e62e189790cd9) (w 0x2b862e584ed0bb5 0x33c258ccde91409 0x1b5c36c813d827a 0x1c8409e871a96cb))) (q (q (w 0x1f6c5708b6509da 0x278c5ff822696cb 0x7f44d24b9783e2 0x45c02181d3172e) (w 0x74c5cb898b0422 0x14ac44881170086 0x21aa0fec04303a6 0x2e32108cbd5035a)) (q (w 0x368c688415782ae 0x200a448cb9910d7 0xec3ce4803834a 0x11443ac84731932) (w 0x20f41d9479d8eae 0xdfc3ce8a431317 0x80c11381610f5a 0x2a1c0d581ad1a32)))))) (q (q (q (q (q (w 0x14ac1d7821103fa 0x10c0e98b97134a 0x11fc1134161822e 0x1d643c4889083fb) (w 0x14ac0b0881b147a 0x2e5c40189a508a2 0x58608b804303a6 0x55c5cc8b1910d5)) (q (w 0x45c5cb81611bc6 0x200c0e989a508a2 0x383c26f41618086 0x5840d78cf90452) (w 0x58602181d3134a 0x74e2ed84eb0ba5 0x7c44548e411845 0x2d45ee8a648423))) (q (q (w 0x14b41f78a3d0422 0x2a7a108c1f11152 0x894113810d17ea 0x200c0f88ad900fa) (w 0x2d6c0d58af089bf 0x934004479d9042 0x378c0ab81ad181a 0x38e440e8af100ae)) (q (w 0xcac26f879d160a 0x2bc473244df9006 0x154472782268f5b 0x66c03f84b30406) (w 0x2fd441c8abb002a 0x21ae29587ad0356 0x21ac1838e3f1931 0x6ac26f89a5172e)))) (q (q (q (w 0x2226fc7ad035a 0x28f471c802b07ba 0x6ac401832b1042 0xe6a410c81b0f5a) (w 0xf7c3e085510112 0x2f7457483e10496 0x8445df88210a56 0x6ac40184df1036)) (q (w 0x1eb40d782118f5a 0x45c1d7804302c2 0x137e21f86f482c3 0x1bf437a885d1261) (w 0x103c24b48218df6 0x2a7e44385ee9123 0x1732574c19d10c9 0xfb25c6c5c30a52))) (q (q (w 0x46e1e584370236 0x15ca1f6c2370979 0x116428b843f0236 0xdb60d6836c8237) (w 0x58437b80791041 0x20865788a66886f 0x10de0b084370df1 0x1bf428b847b1a2d)) (q (w 0x437b84590df2 0x10de0b084370ce6 0x184428bc0770c6d 0xb45f086e1110e) (w 0x2fde0d28c0a972f 0x2ff63c480651312 0x2aac37088870c21 0x89411481091312))))) (q (q (q (q (w 0x19cc3c486fd0996 0x17c4574816117fa 0x2e5c21b8bfd06da 0x1b3c37c86fd0996) (w 0x46a1b6c1610df6 0x2a1a21bc5f70822 0x10dc2fa4ae9822e 0x11ec57a885f068e)) (q (w 0x1bb460487fc886f 0x1e40ce8479086e 0x332445a485f95d2 0x22d639485ff0e46) (w 0x1c7c1a387d909fd 0x22d442f85fb0e4a 0x1f6623d8ae9033a 0x1b64208811b0dad))) (q (q (w 0x1b7436d811b8daa 0x1f6623d87d90dbe 0x94c0f680b91999 0x281c1b8485f844a) (w 0x101257ac3c5116b 0x2bd417c846d058e 0x6ac03c8c15085e 0x243c3ec83d110be)) (q (w 0x10be1b681171506 0x1f6648782f915e9 0x24841b88241015d 0x46c36f485f8782) (w 0x46c21b8d388237 0x2a0c574819d08f6 0x46e21781171a72 0x46c21bcd110d05)))) (q (q (q (w 0x10bc39a8dd108f6 0x313c337411b822e 0x2e5e688867e95d3 0x45c23d87350236) (w 0x305208dc42f1ba2 0x14c452187d910fe 0x21fe08b8b051506 0xd1c6278a9f0bbd)) (q (w 0x344227ec4cb09fa 0x2a7e390868108b2 0x2a7a5fec1e512e5 0x25cc30644fd89fa) (w 0x1b7c36e86cd1aae 0x46a5ffc1db153f 0x46e1b6842f10fe 0x191450289731715))) (q (q (w 0x7ac72f842f929e 0x88411281db03de 0x281443286328443 0x69443fccdf1756) (w 0x55c1108c07833a 0x8a2110c11b1bae 0x1260d6881f0092 0x45c06c81351955)) (q (w 0x8941108157005a 0x2082605c11b0092 0xe1c3024c238182 0x332e6888cc98ce2) (w 0x1bb460489490d01 0x302c64b8c229293 0x8a4084811b02ae 0x11ec1934c0b844a))))))) (q (q (q (q (q (q (w 0x1164611cdd1064f 0x34561138d2f124a 0x308c55184fd086d 0x34545ff8dd108f6) (w 0x55c605819d034a 0x13f608d80490442 0x2e5a5ffc0351405 0x8846e88bff09fa)) (q (w 0x46e23d811b0092 0x7bc0f5842f1b05 0x886603822503b6 0x207c00780490041) (w 0x882024c78900a6 0x886024878900ca 0x6740d2815310fd 0x1243c48225044e))) (q (q (w 0x102217c36d0236 0xdfc1e182e31386 0x191450281db0faa 0x8a40848789022e) (w 0x21fe66587d489fb 0x182a4a4c9490e51 0x19b435c88ab110e 0x10bc55984fc9157)) (q (w 0x1b1a27ec36d0236 0x305457a82e312d6 0x253c0008aab12d7 0x8a408484fd0cfe) (w 0x3744024878908f6 0x10bc1b6811b0442 0x252443f843689fb 0x374423d8c231032)))) (q (q (q (w 0x22ac364487f83b6 0x305457a82e31002 0x214c45a480188ea 0x2064674877f05c6) (w 0x21fc22884651002 0x25aa400c1db153e 0x19fc4a780011032 0x11ec0d2821f1002)) (q (w 0x8846e880490f12 0x886217836d0236 0x884114815d09f9 0xa2c57a411b8236) (w 0xf02110c3c5092e 0x1bf2190c38d0642 0xdb637d86f91bd6 0x28121c6c1ab1845))) (q (q (w 0x2812217c1ed03d6 0xd8c57944fd83f6 0x380c72548018782 0x13d40f58def0182) (w 0x214e08481af109e 0x21fe05b80e90901 0x66400280091c35 0x214c1298c970416)) (q (w 0x21fc59b884f0212 0x46c08b81af0452 0x22d60bf81c89157 0x22d4240841d1955) (w 0x8a4429887f1156 0x45c08d81af166e 0x120612b86e48237 0x7c41008e5d124d))))) (q (q (q (q (w 0x11ec08d8803044a 0x19cc22c8d7490ff 0x22ae23d86f90dee 0x1a02193cdad064d) (w 0x133a3b7c0010ede 0x1e8444e892916e6 0x1dbc33c8b050082 0x19bc335867d189e)) (q (w 0x6b40ce847b0002 0x15d41e8880317ce 0x138608b822709c2 0x1dbe1e0889d099d) (w 0x2f40a884e10ae5 0x22ac6d6847b064e 0x21fc0d5822717ce 0xc9e08d880302c2))) (q (q (w 0x8044a78d671731 0x6ac42a832703e2 0x46c401811710fe 0x30ac5cc432788f6) (w 0xdfc5c582fd111e 0x5844c482270ede 0x200c3c4881b129e 0x2e646d689b889c3)) (q (w 0x18cc27081db03e2 0x200c193881b0f12 0x3745e643278236 0x2cdc11482010332) (w 0x200c19381af109e 0x40c673411b8236 0xc9e0b9852f13c6 0x1f3437e8d450ce5)))) (q (q (q (w 0x36144c98b9889c3 0x1f360d286450edf 0x2b44aa82990b3d 0x222429a81e90146) (w 0xc3c1908cc90c0a 0x19ac33486750f6e 0x28e338843f0c4a 0x2b61e289f515e9)) (q (w 0x2e8c336846d0146 0x1a042b3890f0ce2 0x105c00086790cf6 0x1a043b884ff0832) (w 0x170c3378c4f0cfa 0x28e00086830002 0x2dba0f4c2d50759 0x3fc0a8810b0146))) (q (q (w 0xc9c27087cd017a 0x89c112819d035a 0x28e0b0811b1226 0x1f6a056c90f0159) (w 0x33c438d410b840a 0x1f6c08584ed040b 0x89c19381330146 0x45c42a811b044a)) (q (w 0x54c58c84cc8147 0x894113878d034a 0x46c48980a31c0e 0x1bd45ac86728147) (w 0x270c1bf885e8217 0x76c341867b1112 0x42c3c681751a22 0x265406e89cb02c6)))))) (q (q (q (q (q (w 0x28c0ed811b043e 0x2d6438b429982c2 0x2a0c14c430f8cfa 0x3744e58163061e) (w 0x87c4ca81db02ae 0xa6608b811b0146 0xc863418cc91111 0x76c5cc867b03f6)) (q (w 0x28c10f89950212 0xa643c68d110236 0x46c051821f132a 0x19f46e481c68533) (w 0x1e3409981db0532 0x46c051821f132a 0xa660ab8b64838f 0xc9e58c81fb1b81))) (q (q (w 0x265408481c70532 0x71e08d80a3043e 0x5cc29781ed19cd 0xc860ed83208533) (w 0x2e640ff867b0cfa 0x8a414c88fb0356 0x344408d80a3038e 0x71c11482990f1a)) (q (w 0x370220bc11b0146 0x23ec20b8b1903fe 0x71c11482990356 0x45c42a811b0146) (w 0x4246938b98838f 0x1e2470380a30452 0xf0214cc11b038e 0xf4c2ba8a451206)))) (q (q (q (w 0x22c427c4417908e 0x8843f8841708ce 0x87c5cc8c4f0222 0xa640ce81a5035a) (w 0x19cc34086770cd6 0x28c0b0866f0fb6 0x46c0e387891c0e 0xc9c0008b6e843f)) (q (w 0x381c05182290212 0x87c08d81c70f12 0x240528b2e8443 0x2dba14cc0c1000a) (w 0x408d81c71c0e 0x20646e0421f843e 0x8840d2821f1632 0x46c0e387891c0e))) (q (q (w 0x16fc09a8ce0843f 0xf544ad88170212 0x1dfc17183c3140e 0x34843568701134e) (w 0x114422f885919d6 0x28c0e38789043e 0x18e44a840a382c2 0x243c522824f1242)) (q (w 0x19ac3e781c78f42 0x87e15d852b0a66 0x2d6435687a9038d 0x45c1e98473043e) (w 0x71e0f881db0a56 0x19b433d8a6d0ce1 0x11442e1866d05aa 0x71c521830f02ae))))) (q (q (q (q (w 0x5840ed81f10216 0x8a406e89cb02c6 0x269405c81ab044a 0x42e08d80a30a56) (w 0x58c0858757168d 0x7c411480dd1396 0x28c0d5822503b6 0x89c081888e8217)) (q (w 0x71e40181f113c6 0x19bc34088650bc9 0x89c1e784c9033a 0x46c295810b038e) (w 0x87e0518225035a 0x42c0e384511791 0x4051811b134a 0x5445b2421f843e))) (q (q (w 0x200c113821f1632 0x46c051810b038e 0x8045278aa4843f 0x42c0e3821f03b6) (w 0x42e08d80a31006 0x36dc10fc52b1735 0x42c40d87891802 0x28c29589a51006)) (q (w 0x25cc32940a38236 0x42e33086650c06 0x1be437b89c50de5 0x83466f411b8dfa) (w 0x11bc660420d9756 0x358c36c422181a6 0x374471985a90686 0x19cc5c78610861f)))) (q (q (q (w 0xc3c37e86f90dc2 0x1c3c23086c4861f 0x132c66743278e5e 0x194432d85e3082f) (w 0x198432f86630cca 0x19f420b86788833 0x179433786830cfe 0x105e14684791a22)) (q (w 0x19f433c8c4f1389 0x433786830cfe 0x105e23d84168997 0x19cc2e188410c09) (w 0x133600086830cfa 0x374434080011bbd 0x1386390871308aa 0x2eac3228a9b1b09))) (q (q (w 0x76c0f581ed19c2 0x7b453844f988f2 0x19ca29acced03d6 0x1c420c9c0010326) (w 0x1c522cfc71908b6 0x211a2d4c71d08b6 0x118435d462597d2 0x8344c446698de6)) (q (w 0x694519828d1bf6 0x5040a38225033a 0x37ea337c14709f2 0x2624502828d041a) (w 0x8a40f6819d0356 0x7b633788fb044e 0x2622106c34313e5 0x25ec0a381eb1132)))))))) (q (q (q (q (q (q (q (w 0x7b40d68229044a 0x2a7466041ed837e 0x20c42bb83d11836 0x3612337c0d308de) (w 0x24745ea87d30ee2 0x6940728a330282 0x8941138ab9033a 0x84c33781ed03de)) (q (w 0x36120f6c0a3037e 0x69448e8c2308aa 0x7be0a081470426 0x133408d8d19061d) (w 0x46e5ea814b09c2 0xf6c5df87d10049 0xc3e0a081470442 0x894266c0870415))) (q (q (w 0x504187811b035a 0xa342b9411b8296 0x64e0c98dd108f6 0x64c069846f0261) (w 0x82c0ce81ad020a 0x46c47d82270452 0x2eac4f988f88237 0x8940fd8d85140a)) (q (w 0x51c08d8bd503de 0x23e20c9c30f0282 0x26245028bab041a 0x2ae40dd8a991c8e) (w 0x51c0a0830f0326 0x1bfc5c941938236 0x3614110845108aa 0x7fc0d58b85071a)))) (q (q (q (w 0x64c47d82270452 0x28c0df81ed0236 0x64e05184188237 0x361431983470ee1) (w 0x28cc48e87d319be 0x84c112819d034a 0x51c27c8141028e 0x24c20c9c0a30326)) (q (w 0x199412c892106fe 0x1974330865f0cc6 0x28c48781930cde 0x42c33141938236) (w 0x6b411281db0146 0x76c54d8ce08217 0x7ac0a38d851cc2 0x42c0a38bab0212))) (q (q (w 0x89408481eb0fa6 0x1e40518193035a 0x8a40d584f88217 0x105a085c10b044e) (w 0x42c0518ced061e 0x1c944a486dc8327 0x333a0c9c10b0326 0x337c6c28a051756)) (q (w 0x64c0fd8d5711f2 0x5040a381ef044a 0x28c0858ced061e 0x5040a584cc8327) (w 0x253a0ddc1ad044a 0x1f4c47c8bab02ca 0x46c0dd81fb1c8e 0x33b41878141028e))))) (q (q (q (q (w 0x8940ed80a30216 0x281208dc193035a 0x6b4112811b010e 0x51c0a581410326) (w 0x21e051810b19da 0x11ec2b9803f064d 0x1a0208dc4cb1ba2 0x46c39087130142)) (q (w 0x42c6768dd108f6 0x21c11481ad0146 0x46e1e882208143 0x21c11481ab0142) (w 0x21e051810b19da 0x341a050c5350f4d 0x2840a6846b11f6 0x41455340a18f12))) (q (q (w 0x1941138ced0222 0x21c05080bd02a6 0xc8411240878146 0x2bc424f410b8cf6) (w 0x674114810b028e 0x19f434186810ee2 0x33b4000867915d2 0x42e051808700be)) (q (w 0x4c40d581051731 0x11bc59e88fb044e 0x4085830f01a6 0x28c043805f19da) (w 0x17c3c689dc8217 0x13f2085c10b010e 0x8a411281470282 0x64e0ff87c682cb)))) (q (q (q (w 0x34c2378b87044d 0x91403a41bb861e 0x2ea4261830b14e6 0x6340b6818b1286) (w 0x8a40a58147044a 0x1dbc3e94075835a 0x8a40a3814100ea 0xa341e9810b035a)) (q (w 0x17c67681bb0eb2 0x65203ac0870146 0xf4c085c17313ca 0x224c62b8624828f) (w 0x52e235814d0fe6 0x6ac5c98953108d 0x534657814b034a 0x38c617414b88d6))) (q (q (w 0x62e2358bb10c4a 0x5340c588190295 0x185422d86168297 0x1b9422d86e68317) (w 0x51c0a58cec837f 0x52e04380750146 0x3f40f6ccb71779 0x5340698baf1062)) (q (w 0x52c233896319da 0x1d604380750146 0x21545f640878f5a 0x21c03a847918fa) (w 0xf4c1f784e68297 0x52e0a5852f02e6 0x1ce45fc81710389 0x15cc0f7c32b11da)))))) (q (q (q (q (q (w 0x11e463e814b00ea 0x2134273420b851a 0x5cc297898f025a 0xf4c10589e512c6) (w 0x332429d414b8296 0xe1c372420b83fe 0x351c676420d90ea 0xa345f6807484b3)) (q (w 0xc86043814b0f1a 0x23e41c6ccf119d9 0xc8427586790e1a 0x21c0d2814b0266) (w 0x89c0ed820a8643 0x2e6421f83210f1a 0x52c04381ab034a 0x19ea105c28d1326))) (q (q (w 0x1e34146820b1a22 0x1e3414684370296 0x83430a420b8296 0x10fc11381b703fe) (w 0x13ac38a86790e1a 0x6940a583210416 0x3442105c0870356 0x1c3c33e820d89d6)) (q (w 0x52c3c6828d0416 0x187460488748417 0x1c8438d843f0d02 0x4cc12c43218e52) (w 0x894114816503b6 0x28cc1c641658d02 0x28140ff82270266 0xc840b281a50356)))) (q (q (q (w 0x1e3410586810e36 0x88a0a5c14b051a 0x1fa0a0c1ff0282 0x11b471b41659932) (w 0x19cc0f2836c83ff 0x2afa105c6fd0c22 0x2fd440e87e90c96 0x88e1e881ff00fa)) (q (w 0x15da12cc0750296 0x15c298833f0806 0x2c1440e8bf511ae 0x307446589048643) (w 0x72a1b6c2eb0fd6 0x43c011438d94f2 0x2f40a88d2f06da 0x280c1058c151bf6))) (q (q (w 0x694582881d006a 0x21c5fc81ab035a 0x52c12c8ced02c2 0x2f4c261402380ea) (w 0xc540ba833f0802 0x219c632830711ae 0x43e3d680878656 0x52c03a802300be)) (q (w 0x74408288708047 0xc3c11482270262 0x8c0698c6f08de 0x17c11140238296) (w 0x3192082c14b00ea 0x5461958b0500ee 0x414011814b00ea 0x310c23b819a820b))))) (q (q (q (q (w 0x2afc06b826f035b 0x1eb403b8c651576 0x33c437a41d18656 0x93a111c6730417) (w 0x23f45a242598b62 0x412187c7eb067a 0x8c0a5807503a2 0x4160d58b3c8047)) (q (w 0x8c0a5811b8236 0xfbc02f81ba87df 0x2072011c14b0046 0x744043414b960a) (w 0x2fe46fd41bb8f5a 0x28467587ad034a 0x8c03a878900ca 0xfbe60f8cec83a3))) (q (q (w 0x1e7220bc1a51555 0x4cc57241d183a2 0x28f41e88c368833 0x8c03a81d10642) (w 0x10de48189ee83a3 0x8c0a3878902c9 0x4cc1c6416583a2 0x33841c6c0f519e2)) (q (w 0x105c23ccb9908ef 0x1e343c481651032 0x8c0e8814719da 0x31945df8b5c828f) (w 0x69404380771032 0x119c721832b0f5a 0x7440a3805f02cb 0x1b020a3c02300ea)))) (q (q (q (w 0x254c05041d188ba 0x53408b8c59108e 0x127e011814708d6 0x2e4c07c81ed1c51) (w 0x20c40828b3d034a 0x32bc24f80d3175e 0x8c0a3814d08d6 0x2fdc5f3402380ea)) (q (w 0x1d601181f1044e 0x278c07d80b5038d 0x41601181f100ea 0x14b45328803111d) (w 0x228c0e381f11146 0x41601181f1020a 0x5342358b111949 0x272c44741479146))) (q (q (w 0xf4c2a5812d01f2 0x1d44b1817313c6 0x7c44548105028e 0x4163ce80758046) (w 0x28a096c16316b1 0x51e03a8ced0f5a 0x51c0d58c9910d5 0x41403a8ced0146)) (q (w 0x148c37c41058046 0x148c34041478ce6 0x127e1c286ec83db 0x1bea265cd4f0ce5) (w 0x2812266c6f309d6 0x2e646d181b7041a 0x1d440187c918b2 0x4160118105051a))))))) (q (q (q (q (q (q (w 0x200c40d8da308f1 0x1d40118ced0f12 0x31645c94075820a 0x11ac5888caf1936) (w 0x8c0828075029a 0x2f9c0d581c680eb 0x200c0f88227044a 0x378c23b8a1c820b)) (q (w 0x28c401814b17ea 0x38bc0118dad19da 0x52e011810500ea 0xc1c23bce0b11ad) (w 0x28c0a589a510d6 0x8c03a810519da 0x11bc4d2811a8297 0x46e01180750296))) (q (q (w 0x3040a5c7ab1179 0x28c401881b1312 0x38bc3f08ced02c2 0xac20f83dd08ce) (w 0x1d408d8023147a 0x326c40d8b928147 0x38bc1ee80a3029a 0x46c2338a3d0056)) (q (w 0x1eb2015c02300ea 0xf243a4407597f2 0x130418f8c0c8147 0x46e183831502ea) (w 0x107e31481a30bc1 0x1712070c0e101b1 0x25a400644798136 0x2eb404f8b8889c3)))) (q (q (q (w 0x179227cc07d09cf 0x243227ec667013a 0x23ca2a5c1730e86 0x11542cd45b182e2) (w 0x214453a44558b4e 0x83c32f46258036 0xcc4ef465f8d2a 0x164581466f8cce)) (q (w 0x23d42cd46758336 0xac3ee472f92e2 0x1dbe03a86888e87 0xac2b5896f1109) (w 0x1d0c107865b0822 0x215a312c02b0c4a 0x1d0c107862500ea 0x1d9c2cd4625875e))) (q (q (w 0x107e03e85e1083e 0x6c428803309c1 0x21443c0441f883e 0xebc1a18bd50036) (w 0x13e420f44e183de 0x107e015862509c2 0xac20f866f0ea9 0x1f42d3441f8002)) (q (w 0x420f867d09c3 0x18960b98d52883f 0x20e42d28521073d 0xe7e03e87e700f2) (w 0x1e42d5466f8a96 0x149c349474380fa 0x1a4433389710a4f 0x11e42f347678e6a))))) (q (q (q (q (w 0x189c29486348f3b 0x16e02d806c8f4f 0x16c4be852913c1 0x1e9c0ba819701c2) (w 0x6740d18dad1bba 0xce4009405b990e 0x65e1a0834301c3 0x1cbe20f87350e5d)) (q (w 0x1e9c02b819700b5 0x1d9c39780270276 0x16e015841f0cde 0x166c397c0770c29) (w 0x1d9c02d80970e8e 0x16e015841f0cde 0x16c3b3c8f50f4d 0x24fc4b8405b8cde))) (q (q (w 0x19bc33e841f0e6a 0x199a02dc05b0e1e 0x18942d245278a4e 0x2ac28a86350a42) (w 0x25c2337c7a71072 0x1a2a22ac59b08aa 0x334c36a47c79b1e 0x1f344fb83388f9b)) (q (w 0x1d1c3728615070a 0x107c22a805700f6 0x1d0401b86c08f9b 0x15c0cb8c8b15da) (w 0x16c3e6874708aa 0x258a01bc02b083e 0x15c47889410c02 0x66c05184c6832f)))) (q (q (q (w 0x14542088dad0147 0x65c70485630aca 0xdc337805500ae 0x26cc343403780b6) (w 0x1d1222ac6930d16 0x2cc2337c4eb083e 0x4c41c8057007e 0x166c04b872e8e83)) (q (w 0xac01b866f0d22 0x382420880a28cdf 0x139c02a80571b5a 0x158c2b2851509f2) (w 0x16c01580370cde 0x169c0cb8e04806f 0x1c3c14689708147 0x16c051841f006e))) (q (q (w 0x1f42db4037806e 0x1872051c03700b7 0x2bc403b819d1136 0x1a642db86810002) (w 0x28e05180370056 0x131c261852b17a5 0x187403b85b6832f 0x1a64051841f812e)) (q (w 0x9ca01bc02b006e 0x28e1868245062e 0x2cd2139c9710dc9 0x21ec12740a38146) (w 0xe0c0f084f689f3 0x5d451684c68acb 0x92c15688c68cdf 0x1cbe52082c90486)))))) (q (q (q (q (q (w 0x1d1612482dd09f1 0x9ca3a3c6410f31 0x9ce0df86710002 0x29f23e6c0590329) (w 0x2f1c34347cf8306 0x7460e8870c8fa3 0xcbc23482510e5d 0xeec17e862f0596)) (q (w 0x16942cd8c650202 0x1f4e01b8c7d0c6a 0x74422d84610d85 0x1f4c1a18c6483a3) (w 0x11ac4d18af08fa7 0x2e4430247e980aa 0x1fce000867f0ce2 0x15ca420c8490b99))) (q (q (w 0x36b463e80130fe6 0xcac3a088f28fe7 0x324c0c5474180aa 0x4c3f981bf0b3e) (w 0x1f4c6d680770e82 0xc2a0c5c02b073e 0x250449c80571072 0xf4c0c581730a5e)) (q (w 0x1d543ab83ee837f 0x13240ce880c8617 0x15402b84c3032a 0xc2c23589a50e8e) (w 0x1d6413980130686 0xf4c0c580370056 0x20e40dfc1bf0eae 0xc2e0cb819484e7)))) (q (q (q (w 0x9cc02a8057062a 0x62e1e9818b037e 0x16ea0dfc0551961 0x1d0a139c09f013a) (w 0x166a1cfc7dd012e 0x33b43b3883904ee 0xac1cf88f50eaa 0x2edc34342778316)) (q (w 0xe7e34b868b0d26 0x35a430380950b89 0x139c03b803307df 0x62e13b818b0056) (w 0xa3a13bc52f0c49 0x167e1d28d9506ae 0x72a312c1a30e6d 0xc0c577474183c2))) (q (q (w 0xe944658339067a 0x37246414747800e 0x2aec25c819a8ecf 0x1f4e6ca87e5002a) (w 0x1fce37487710ddd 0xeac36587710d89 0xeac36047718fe6 0x233c3b843ab8dca)) (q (w 0x5c19e8341002a 0x24046ca8473134a 0xec01c83ab0b3e 0x9ae001826a8757) (w 0xeac3b8c0031651 0x272424b43ab9b2a 0xb471e886901da 0x1f4c15e88d902da))))) (q (q (q (q (w 0x540cd80171386 0x167c1d2874705d2 0xaf601c83ab1b2a 0x92c47b82a30c75) (w 0xaf43b8459f874a 0xaf61d58d950b3e 0x35c00381ad14cd 0x2afc1a7830d04de)) (q (w 0xaf453d8003074a 0x12d451e41ad9b2a 0xc340d68467081a 0x29ec55f826f069e) (w 0xc6ca82bd01ae 0x152c00941ad874a 0xaf60d687e50f6a 0x365c01f88f500fd))) (q (q (w 0x6b448882bd0a5e 0xd3c3b442bd8e7a 0xc544d684c306ae 0xeae1d28175060e) (w 0x12d60ba8307098d 0xaf439e81ad18ca 0xeac63244c787a6 0x6b4263852b07a6)) (q (w 0x346a15ec2bd0e7a 0x8d416443ab86ae 0x1d240cc44c78466 0x18ee01f88f48b3f) (w 0x1cf40d68781035a 0x6b431d88388e8f 0x15c051463b8e8e 0xaf431d8911166a)))) (q (q (q (w 0xd5427c42bd835a 0x11a41718357069e 0x1d1e0d18a4a8c77 0x123a3b4c3c30749) (w 0x19b23e9c3dd07be 0x1f9635c860b0476 0xe943d5854316ad 0x8f4119874a8fe7)) (q (w 0xf3605583cd106e 0x1f4497863d1259 0x34943cb8c65007e 0x6b436b80ad0f62) (w 0xf0c1e286cd08da 0x18f639e83a5057a 0x208403e81af0025 0x1a8c0d6863d11de))) (q (q (w 0x18f648882bd0e7a 0x1e5e1e88a770155 0x2ce43cb88bd0e95 0x8d452c835706aa) (w 0x11b45a887a304d2 0xaf41f181ad074a 0x35f43f247b18c7a 0x1f406983208fcb)) (q (w 0xd543d5883911ae 0x23dc0d683a5078a 0x18f419587b111da 0x6ea190c769057a) (w 0xd543d5883900fa 0xe9419083c506ae 0x1ec447688f7035a 0x1da415e863d0656))))))))) (q (q (q (q (q (q (q (q (w 0x203602b89068f63 0xcf425c83fb0335 0xe4404348498672 0x295c42488cb0f5a) (w 0x1fcc1908a1b12b6 0xcac4768a3d0ed2 0x119c1d287d30c7a 0x241a043c7b1057a)) (q (w 0x307440e80d311ae 0x21c0d683a5069e 0x23dc15e832b11da 0xce40d6880c8643) (w 0x9a446f43218642 0x23b419082db16a2 0xaf41f183a50656 0x18f64888321810e))) (q (q (w 0x24ba15fc313057d 0x235c06180d31232 0x6b42b685710f02 0xaf439e82e50b96) (w 0x18f417183211266 0x2072043c087074a 0x1acc12741ad97ea 0xaf61ab83550e12)) (q (w 0x1eaa190c1e70435 0x24c2dd425d84ba 0x23c04c85bc874b 0xe961d285de8adb) (w 0x15c62eb80990bf1 0x18f605280af1981 0x2c3239ec0990019 0x317c3414769883a)))) (q (q (q (w 0x1ec6302867b0cfa 0x130a3f9c3030539 0x93a191c3190646 0x2222406c7030d5e) (w 0xc6419c484983c2 0xe962b683a4909b 0x215e2f2808f0c09 0x15ca42fc1e5132d)) (q (w 0x38d465d4573810e 0x15e439148658d96 0x2284377486b8b02 0x21ee38e86cb10e3) (w 0x21fe3df84570e2d 0x1a0c3028ba50cf9 0x1b9a449c6710cf6 0x3d465d4899939e))) (q (q (w 0x1a4c623869a9137 0x22ae34a86070d16 0x22c62bc857b0e41 0x1b12467c0870056) (w 0x1b023f2c7e50af6 0x30c246fc6c909d6 0x1b8434585ef12fe 0x23de04389a091df)) (q (w 0x12e40cd88c50149 0x242a462c339060e 0x173a47cc68703c2 0x27c2e449019676) (w 0x1bd2482c6bb0d0e 0x212634686f71092 0x241e2e6809f0d15 0x1dda485c09f0ba9))))) (q (q (q (q (w 0xa3c31747778002 0x68c3bb490f862a 0x15fc36485eb1223 0x1b2c343835706b2) (w 0x43c46349138d76 0xf5450a84891233 0xd5c1aa87d312b6 0x14bc2958575077a)) (q (w 0x34f41ea491d918a 0xe6437e868d055e 0x231418e8575123a 0xdfc45049278a56) (w 0x10fc43a860e9253 0x1bbc3748a150fee 0xd5c1bf89290dc6 0x1fdc488487586aa))) (q (q (w 0x1c74349871b0bee 0x14ac1ab835910ea 0x212437e4875918a 0x244c1bf88751093) (w 0x21d6493852b118a 0x28542f5808f0c15 0x1afc343835906aa 0x23c30b49118d76)) (q (w 0x5146628cec9227 0x350c3d68989033a 0x7843c8852f06e6 0x4cc346852b0dfa) (w 0x141c3d64927810e 0xf5407489271253 0x1bc412182af12b6 0x14ac2ba891d0732)))) (q (q (q (w 0x183a48ec8c5063a 0x2284493c5ef011e 0xe44444880c925b 0xc741bf81e1125a) (w 0x187a444c35506b2 0x1c2c2ff8a15011e 0x22261aa83591112 0x24b6455868f1429)) (q (w 0x1c042fb8a151225 0xd641aa892d1112 0x14ac1bf891d1092 0x212646288751222) (w 0x1b0c365885f0c15 0x21d604389f890bf 0xf540ac81650859 0xd5c1aa87d312b6))) (q (q (w 0x14bc2958575077a 0x141c1b9442d918a 0x2624444caab1532 0xabc4ad83d502b2) (w 0xe6437888190486 0x14ac2ba842d073a 0x10b642488c5063a 0x21c23f2c7e50d95)) (q (w 0x233c38e4871919e 0x1c2a3f2c7e510e2 0xd543f28a15119e 0x1bd23f2c37f06ae) (w 0x1b84438c6bb1142 0xdfc21687e51223 0x2124462852f0a56 0x21c49b89fc885b)))))) (q (q (q (q (q (w 0x27c01685d48fcb 0x33b467886930b72 0x2126043807709ce 0x17da489cb410d15) (w 0x1f9248ec693013a 0x1f961d7839d1092 0x1f92496c08713ed 0x14bc2ba83d50266)) (q (w 0xc741d78399055e 0x1f96295842d118a 0x23e649b88f90d95 0x2262497c087076d) (w 0x22ca498c68b03c2 0x169c2738695005a 0xa6c42480770c7e 0xb403b85b88c7f))) (q (q (w 0x1a4c04f85d51093 0x18fe49689310c7e 0x23e431f89c10e45 0x14bc28a837f0fca) (w 0x23141d7839d0682 0x21c295842d126e 0x33a444d8ce08c7f 0x4cc0a68ced1112)) (q (w 0x256c1ea881901d2 0x90c000852f0aea 0xc741cc82af0496 0x21c29583af073a) (w 0x21c6e383b68fcb 0x23e6043802a9167 0x2a8c6ae8ded19d1 0xd7c2f5809b0b92)))) (q (q (q (w 0xd041bf88b311f2 0x2a3c6c2409b9b8e 0x22ce5518a99124a 0xdcc6ae8ded1b09) (w 0xb4441e8aa31166 0x371c04d83b3075e 0xe741a0837f0fca 0x10b41d783990486)) (q (w 0x18fc462831d0a56 0x15d448c409b810e 0x28541ab87330a56 0x19dc46582b506aa) (w 0xd5450a87b10a5e 0x14bc295867706fe 0x170c016879a885b 0xedc31fc667013e))) (q (q (w 0xdfc216839d0ce6 0x199c2bf88c50682 0x14bc295809b0d06 0x594463442d810e) (w 0x19dc4ad828b06ae 0x59629585750a5e 0x2e640b288890739 0xa2c074848902a6)) (q (w 0x14ac2ba895b07aa 0x14bc33b8733063a 0x1a0c1ab88ce82cb 0x1f945ca86728fcb) (w 0x14ac33881650cfa 0x19b4216852f0cf6 0x1fac29788c50136 0x5963c58a148137))))) (q (q (q (q (w 0x10b647e884d0741 0x1f9604380011339 0x222635f81650859 0x15dc60089031809) (w 0x231607a8c489167 0x22ca3f9c7f31809 0xf9437f48b38136 0x119c5318a3919a2)) (q (w 0x57c5d880f50fee 0x1c043858d1b05ea 0x2e405e83dd0dc6 0x44598165078a) (w 0x26c0638ced1112 0x1c021f2c0870386 0xf942168165071a 0x26c0638ced0f1a))) (q (q (w 0x17521c6c0870386 0x9141cc43e5948e 0x26c2bb442d8486 0x22ce14780409113) (w 0x10b444484671441 0x242c37a438d871a 0x23f60438bc2919f 0x9cc2f880990b9d)) (q (w 0x242e04e863684e7 0x2466043880f0055 0x42ee813910c9 0x117434948658386) (w 0x118434849258d0e 0xf2421b492d8d0e 0x295c52d8e1c886f 0x125c58780ee9267)))) (q (q (q (w 0xadc15a82af02ba 0x24de2148b2681df 0x96249cc1c30375 0x21c23e4259907e) (w 0x24e61c6893888fb 0x1a4249fc28f106d 0x24fa4a1c69909d6 0xf4c48189ef060e)) (q (w 0x1b0a49cc09b1272 0xf123dfc7bf10fe 0x21c68842f185e2 0x24fe450871690ff) (w 0x28524a4cad31429 0xc5403f833d1336 0x254e49c8d1b0386 0x1a52472cd1b11c9))) (q (q (w 0x16e24aac57b0afe 0xdfc4878abf1142 0x254c2168a21062a 0x6f44738c16921f) (w 0x252668d894891cf 0x24c24b4c76d0789 0x24c6487838d06fe 0x243c18a8abf0c69)) (q (w 0x2e2c0c9847292d7 0x243c1ce857711ce 0x25ac1c688e509aa 0x26c49c8931085a) (w 0xdfc43d419392a6 0x1cb20c9c193071b 0x21ac394472d810e 0xee604383b890d7))))))) (q (q (q (q (q (q (w 0x26c1ab8a3d0375 0x1fa0ddc1c30326 0x70c1e989ef060e 0x64c18e809b06ae) (w 0x28e4380487b8376 0x1c2437f84eb11cf 0x21ec5ba86e30d7e 0xd5c00087f70376)) (q (w 0x1e3442f41bb8326 0x70c087485f8386 0x21ee2bc802a821f 0x43e0c98357021d) (w 0x21ee043887b0e11 0x243e22888c7064d 0x1b2446f85790fc9 0x228438d47e58d72))) (q (q (w 0x243c3f288f90af2 0x1b942bc89708fcb 0xad448787e50dda 0x21ec5ba88cb021e) (w 0xef41ab83550376 0x70c3c6800106fe 0x28f2087c0870326 0x137c37b41bb8136)) (q (w 0x1f96043837889bf 0x2fd243dc4eb0e1d 0x24c6139890f896a 0x21c249cc07717e9) (w 0x2aea438c6e106fe 0x254e043862f15ae 0xde42dc82fb1575 0xde64a980871142)))) (q (q (q (w 0xb42e682d30765 0x1dc1bc86b90c6a 0x740264953810e 0xdfc4a9401d985a) (w 0x15f41ce83410f1a 0x70c0c9810f10e2 0x23342a8404d871a 0x1fc41e2410f892e)) (q (w 0x18721c6c38b0327 0x21c641481df09d6 0x188e3be827d0c45 0x1ecc466c9690f55) (w 0x13404d81c30726 0xd361a6870c92a7 0x25a634385850d91 0x25ae37685850d15))) (q (q (w 0x201e4038d230d29 0x25be0e1831500fd 0x28e437a89830e35 0x25fc1db4973810e) (w 0x17aa4bdc0870dc2 0x26841a64915922a 0x25ce043837f12e6 0x9ca48ec91d0de9)) (q (w 0x247451c894317ea 0x204c1bf88ef12e6 0x31c5fa88b291df 0x27e2459c3150136) (w 0x21c4b9c6f519fa 0x2afc63781ac92fb 0x244c4bd497f862a 0x25fe04d897e92f7))))) (q (q (q (q (w 0x1b04043820d0d91 0x20ec3c1420d9026 0xcf45108d430506 0x1d5c000820d11de) (w 0x22cc3df831512a6 0x70c4bf833905f6 0x1aec22e86f4841b 0x1e0e43d87208507)) (q (w 0x1c22438c1c310e1 0x24c2e6487b97e6 0x1a2c04b860e9167 0x142468d8dae91df) (w 0xfdc19e495389a2 0xfde26885090aee 0x346c4b7841b1589 0x13410684d10a12))) (q (q (w 0x161c2c58694841b 0x9cc3ce868c92ff 0x1afc6d987008f3b 0xaa4c1c0870dc6) (w 0x1604362498f9022 0x160438b49938d92 0x9641e9499b8e36 0x9661228243097a)) (q (w 0x154410181fd1349 0x25bc026820d0406 0xf3c11341fd8136 0x8340fe896f0406) (w 0x28120fec09b009a 0x2f72101c9890b06 0xac40880c71146 0xf8431c896f0726)))) (q (q (q (w 0x134106809b03fa 0x134450941fd810e 0x7f6026820d03fa 0x1a1a106c3550f55) (w 0x12d403f496f9b0e 0x26c02689a51802 0x451c499d8386 0x1bca4d1c6f50d76)) (q (w 0x1bec4d184eb147a 0x26741c988130136 0x30c42f549b3809a 0xd4c48e8a390d0e) (w 0x41bf8341076e 0x239c35f491d810e 0x4409891d11cf 0xeda48ec393072e))) (q (q (w 0x21ec4a183531262 0xdfc4d28a3d1802 0xe4c40983970682 0x26c4d9891d010e) (w 0x24764ce81fd009a 0x1b8c370835312f5 0xe5c409891d1263 0x1341bf899d0726)) (q (w 0xdfc4be491d83fa 0x1ece3d9820c92f7 0x70c02681fd12f6 0x25bc1db497b8136) (w 0x287c30b499d810e 0x1d4434a49b38d26 0x26e60438db28ea3 0xdfc4bd899d1366)))))) (q (q (q (q (q (w 0x7f448e88070682 0x1b84556860e92f7 0xdfc3d9897b0d16 0xd0402681c30136) (w 0x1aea4bdc08703fa 0x33b409d80f51976 0x268c27586f31046 0x1bec0e180010dea)) (q (w 0x2b14145827f010e 0x7f4378868d0dee 0x25ec1c9891d100e 0x2454343427f809a) (w 0xedc1a98ddb074e 0xe9e043834111ce 0x21c1bf8bf51315 0xd0404d811b100e))) (q (q (w 0xccc52f84088237 0xf7441f887b060e 0xe9c08d835307b6 0x7f4000809b06fe) (w 0xe5c1c9891d100e 0x9fc294804d12f6 0x25ec1c983971262 0x1341bf891d100e)) (q (w 0x8344b9411b83fa 0x1340fe837f1306 0x31c108427f810e 0x46c026827f075e) (w 0xebc08d898f0136 0x46a108c08704fe 0x1bb437085830056 0x7f410886e3041a)))) (q (q (q (w 0x25f208dc087009a 0x31c724421186ae 0x5fc08785070852 0x70c50783d30fea) (w 0x26c02684d110fa 0xc741cd82b5055e 0x43e0fe811b06ae 0xecc4b782d11bb5)) (q (w 0x43c043897f076e 0x46c108835f0682 0xeda087c37f03fa 0x37fa13fc0871bf2) (w 0x9fc1db83b305a2 0x24fc362427f810e 0x43c67c827f0b0e 0xd7c1a0837f0422))) (q (q (w 0x43e0fe811b009a 0xd041bf8a170d15 0xd7c2f7860f0122 0x46c1ab810f0dc2) (w 0x662048c08703fa 0x2e2c0de8cfb01c6 0x24467c8dbf0402 0xc7404d887d021e)) (q (w 0x46c26881fd06ae 0xc043804091809a 0x2b1437186bf107e 0x26c1bf87570122) (w 0x46c1ad804d0386 0xcac476808703fa 0x1ca42c2869a809b 0x1d5451c40918fee))))) (q (q (q (q (w 0x25d40b98a2e81c7 0x2134602839c821f 0xf4c56b89ee8237 0xdfc08d831d147a) (w 0x46e04384130136 0x6b20dec7b10ccd 0x31bc0b9807d159e 0x26c1bf804d037a)) (q (w 0x23c2f0411b8236 0xb41d241ad8b56 0xde20d6c07d035a 0xf4c4f783070826) (w 0x46e1bf809b0236 0x46c0dec31913f5 0x6f4087411b873a 0x19c404d8a3d07a6))) (q (q (w 0x7f61ce811b009a 0x2262108c20f13d9 0x183c0f3837f03fa 0x46e08d868b0dde) (w 0x1a0c34085790045 0x7f6043811b009a 0x9fe61689b1092d 0x7f2180c8b110d5)) (q (w 0x1a4a02fc11b00be 0x46e043868717b2 0x7f6377857f0d15 0x17c1ce83570fe5) (w 0x170c47e867280bf 0x92c52b43538cda 0x10b418e83730732 0xde668d893286e7)))) (q (q (q (w 0x28521cdc09b018d 0x21c563439d934e 0xece06b890c874f 0xede4f1807b014d) (w 0xd7c1cc82af06e5 0x1e521b9c379063a 0xe721bcc6710766 0x19ca1ceca1b0cee)) (q (w 0x387c51c463f8c7e 0x19ec70f80e28f2b 0xe6c08780e38cda 0x2441e9809b1206) (w 0x592087c04d0376 0xd4a3d8c67706ae 0xdfc31f83d3121e 0x1ec433386830afe))) (q (q (w 0x26c0dd805f009a 0x346c0b24353821e 0x5cc06d416586ae 0xd4c0b2842d1442) (w 0x17c0dd83d3021e 0x21c1bb410f8136 0x31c6b2865286a7 0x1b9434586ed09d6)) (q (w 0x125a1bbc08703fa 0x7d428181d90206 0x36c49b8b8b132a 0xabc15a817312ea) (w 0xddc0b781650732 0xf4c481810f0ce2 0x13404d81bb03a2 0x19ca06dc41300be)))))))) (q (q (q (q (q (q (w 0xe6c676839d0086 0x1a0c2bc805f01b6 0x28e2087c087009a 0x15e40878e1f00ea) (w 0x19b433d86830d02 0x43e02f8079009a 0x64a0b2c39d06e5 0x3bc4bc416f86ae)) (q (w 0xa6c0b786730732 0x19dc336867b08ba 0xf4c4818079010e 0x43c04d804d02ca) (w 0x19c206dc0db00be 0x13406d80ef80f2 0x10dc51a40db80be 0x1a0c33e847d05f6))) (q (q (w 0x1e41bf866d0cf6 0x26c026805f01b6 0x5961ab8948821f 0x11bc13780d50819) (w 0x64e26f86fc81ab 0x2bec27e835f0e59 0x19ec33e86730536 0x59403c81bb8cda)) (q (w 0x17c026810f06fe 0x1341bc80db0826 0xc0401541f580be 0xdce0fa80db010e) (w 0x3945cc8aa312f1 0x21c6ae8227044a 0x19f4339829b18e6 0x1efc336867b0d06)))) (q (q (q (w 0x3bc0b2837f00f2 0x17c02681f506e6 0x43c077416581b6 0x2b1a077c05f009a) (w 0x43e043837f06ae 0x2e620ddc37f0375 0x10c676814118b2 0x19cc0dd81af13a6)) (q (w 0x19f414d857b021e 0xf4c336867b0d06 0x3bc0268079010e 0x17c20980db02ca) (w 0x2df434d40438136 0x2241db40ef92aa 0x19c402f81731752 0x2222021c04d0086))) (q (q (w 0x36c0b2804308e6 0x19cc27e8d0c8087 0x22618c8b5e80bf 0xe3206dcafb0cf9) (w 0x25c349410f841a 0x25bc35d41418c2e 0x6ee1ab895282cb 0x38a0facbbf1b89)) (q (w 0x199c2c280c7147a 0x2b2412c40e38d02 0x21c336867b0536 0x31bc6438cec84b3) (w 0x387c27d4373810e 0x68c12c84c906e6 0x199c2c288570bca 0x38e071867d0d02))))) (q (q (q (q (w 0x1eac07186770c45 0x19dc1bf838f0f66 0x1d5451e879481c7 0x19b43408585018e) (w 0x19b41bf80db0cce 0x38c3338673012e 0x1d5c021809b0c0a 0x36e026867b0ce2)) (q (w 0x21c1328a3d0315 0x38c1ae805e81c7 0x19cc34086670b0a 0xd7427e8afa80bf) (w 0x19cc02f867d0e5a 0xe4c562867b0536 0x19c4336875701b6 0x13404d837f0cee))) (q (q (w 0x994053405f8086 0x18e43d5820d13c6 0x36e25a897507c2 0x38e04385251341) (w 0x25d431c806113c5 0x20e212cc9631802 0x31921aec05f0766 0xcac1ae84731752)) (q (w 0x17c12c896302e6 0x1e5c1fe8b3484b3 0x9640018307096a 0x17e02f809b12c6) (w 0x1604339810f0cf9 0x1a0433b802b0b06 0x13402f8043010e 0xf4c1fe833a821f)))) (q (q (q (w 0x71a06dc0db041a 0x18ac06d88111146 0x5cc67a802b0fc2 0x17c08781f10fae) (w 0xae043809b0086 0x26c1bf89f707ed 0x25c3c780430056 0x13433386730c0a)) (q (w 0xf4c2cb405f810e 0x1d5c268837f00be 0x19b4338867b0536 0x26c021802b0376) (w 0x142202fc087009a 0xe5c5628b090836 0x10c01584d100be 0x2aa02fc04d0cee))) (q (q (w 0xc1c3dd809b8766 0x1eec1e984d106de 0x58465e8cec81b7 0x19f410686730b0e) (w 0x17c0d78cf91426 0xac26880db0cee 0xae043804d0086 0x8e411b89410cd5)) (q (w 0xce2015c04d0056 0x22461e40439742 0xcba02fc02b0672 0x21c1dd4089810e) (w 0x43e043875281b7 0xdf20ddc08706f5 0x21c16041c7810e 0xb0604382c284b3)))))) (q (q (q (q (q (w 0x3062161c0870589 0x21c64742c5810e 0xcee0438aae865f 0x23fa1aec0871115) (w 0x21c013436f810e 0xdce04387a4804f 0x29221bbc0871855 0x21c6454379810e)) (q (w 0xdf60438a9286f7 0x28421c6c08719d9 0x21c2194397810e 0xe6e04386308733) (w 0x252a1cec0870b65 0x21c4b843b7810e 0x58604381608777 0x2821fbc0870ff9))) (q (q (w 0x21c29a40a1810e 0x8e043802287fb 0x11520c5c0870315 0x21c01b441b810e) (w 0xad45078274806f 0xd5c03188d2810f 0x11a435887050efe 0x18e17183c305c6)) (q (w 0x109c58a86431159 0xb8c031836716da 0x3944a7406388d2 0x434284851109ba) (w 0xd9c1ec8b6d084e 0x1ac4682442d8e0a 0x325c4a744338e0a 0x140428385570212)))) (q (q (q (w 0x110c24784930852 0x10b43d5843311a6 0x17a216c6b10e0a 0xd5c4df8b151626) (w 0x14c2219c7050db6 0x141c112857703d6 0x5640a9848f129e 0xf0c46983d5056a)) (q (w 0x1a5c3588705078a 0x10b621687270afe 0x157438c8c290dd5 0x10b416580630d8e) (w 0x956214825480c7 0x6e41128b250a15 0x120c0a983c3129e 0x18c5508cb3090a))) (q (q (w 0x122c14a8984885b 0x1a5c2bf8727052b 0x1c143588063085a 0xfb611c83ec80c7) (w 0x276c2688443049e 0x15da216c52b0f82 0x1a2221bc4bd1802 0x1a4222ac6df0afe)) (q (w 0x22223ec7150afe 0x54c11444df8ab6 0x5b470144fb835e 0x142c21484fb032a) (w 0x1da227dc4f5035e 0xc62ba80310466 0x14d611c83db0fe1 0x161e385857f0d1d))))) (q (q (q (q (w 0x165e35a857f0d09 0x6622d9c38710e9 0x165c57946238032 0xd9c21684fb0b0e) (w 0x111c530864489f7 0x1fc44698be5091e 0x33c41f9462b8d6a 0x1a4c3338ba70292)) (q (w 0x2bca1f9cbb10266 0x2ec41f981590182 0x1fc442188d287e7 0xfcc2ba8e170b2e) (w 0x14bc256862b0afe 0xf841b3842d0aea 0x13ec282850109aa 0xf0c242822887e7))) (q (q (w 0xa6c2d944858b2e 0x157471a811e8c57 0x121457946318ac2 0xf841b3842d0aee) (w 0xfce1f984fb0a0a 0x10b64a884d51b6d 0x12ba1f9c3f30781 0x142428884d501ca)) (q (w 0xf645b68427021a 0x95c16143d99a36 0x1b2c2bf8686890b 0x18c52983f289f7) (w 0xa4c13a868687e7 0x9d22d9c5b31142 0x199a31cc575162e 0x1a6c34986070b66)))) (q (q (w 0x109c4ad45b38b2e 0x1cb62bf871c8c7f 0x158401389950c61 0x125c08d857f0266) (w 0x254412b85010a0a 0x11a4600846b09f6 0x11540fe855d0aea 0x1a4a08dca0f08fa)) (w 0x4cc4b1866719e2 0x18c1b0811b07aa 0x165c1e288d3056a 0x318c3f30b0e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,516155),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(9,117660630597718),(13,12416393279),(14,5030634340138847922045896944132236),(17,138555109679232),(18,12953551029),(19,11677450286),(21,133605495595214),(24,621521164245903007966790598862),(27,9150666050923337351265),(33,133055739789527),(36,132506252222617),(37,14027128969),(38,1094496219915993147),(41,132506252288153),(45,136351992299640),(46,828761847775830152),(47,8486497688185728516296),(48,14429937835),(49,9187568552323432063090),(50,132504104689837),(58,1761343),(67,338961285274388450051860162445843688390850),(68,531473140380483654),(72,138555109671041),(77,1094501718279282834),(80,132504104566830),(81,8929260077801043804294),(82,106663836270726),(83,106664104706182),(84,106664641577094),(85,15234908294),(86,74962182479713672441225368),(87,106663970488454),(88,106664238923910),(89,106664775794822),(96,107214464712872),(99,16779190447),(101,1040428282691272873),(106,1040455773166362759),(108,1035923583082487942),(109,576514084523606048),(112,972892981119369302),(113,481935743771099215),(119,138554572800129),(125,11678351531),(126,12483657899),(128,4243215057748501389391),(130,1139547061274288315),(133,1135043461848514747),(135,508960090112598033),(141,2810232856632500795031083124107855729952030849),(149,8265105178570498179094),(150,806203161198420015),(154,12685058214),(158,508965585724760081),(160,864776897476436001),(163,1089994267609227360),(165,76473450448213247832686786),(168,1089998117846597789),(171,12953395345),(176,106111462809647),(178,8265069192108703334433),(183,75264524628598618658078914),(187,134156727574675),(188,1089973376486105234),(189,9298244511517264969931),(192,12483272827),(197,9150620962150102802529),(201,1135039062525976672),(203,74962366951659658565591218),(214,842258902426329121),(219,1035926881885814886),(221,67076384055370),(222,123709890945237),(223,137455262777491),(226,106664977358994),(227,67076316872778),(228,16711688370),(229,67074236309546),(232,15436726383),(233,1117019161089728528),(238,69821923019667123640688672),(241,105564860956736),(244,508963388580814865),(246,1116994970424639603),(247,118210050777151),(249,1139547610761617589),(250,76473745663674068514472104),(254,138551351058522),(255,9150666051479267893455),(257,9150593965844059193473),(258,1116958682245365807),(261,1008859097048940591),(262,76472970819354333613318338),(264,4722875425365692899360),(269,4722659249833994739744),(271,1139544311757291734),(272,9150666051479267565736),(273,1008908577555218479),(278,75264044999737504878420162),(279,282280555275775397087943393298),(280,76171181365643983679062064),(285,4722929492202801815581),(297,8855306451275415355536),(298,1121528812863496361),(300,60478508884042),(302,626466576952150699860255367362),(306,118761685852295),(309,133055337062535),(312,963883583378350214),(313,1008889889078911009),(314,589328979830612178112720994498),(315,1094498968627798162),(316,9187564043225576104141),(317,9335178535360469106861),(319,74962293209714411527741616),(321,123159127646304),(322,132505715466441),(324,1139528365952344150),(326,16108011631),(327,14497276039),(330,76473745654672919795343554),(331,9335174022963675021457),(332,4827785482884358016825210912997544),(334,136904298914002),(335,9187505493130475708561),(336,9187564047074940698790),(337,1671371),(340,626473226450018476239028289730),(345,136904298741913),(350,8302012232500166361208),(351,130857387704489),(352,60478508884038),(353,60478441734214),(354,563016481593212990),(363,75264524628598619060584605),(364,1130537113307701449),(374,8892357580805304238225),(376,123709555286161),(377,123708548259985),(384,138555110064257),(388,133055269994707),(389,9150679559528766914738),(390,133055135768722),(391,8523422706478408720596),(393,1071983720075305129),(394,133605160050835),(400,38690238206446928191029277),(401,1094498969097773234),(403,131956832059503),(407,4612235524110300332094),(408,7084067686645966045206),(410,127008023109721),(411,14497276099),(413,517964540790063178),(422,136354877857898),(425,549489738181656650),(430,5050916748227246654317405447618592),(438,1026944424528715921),(439,576523981604839483),(441,563003285641371677),(442,4888650044064862661540323073261762),(443,50583642456123),(444,563014832191529022),(445,544988887132012576),(446,4722884457307113709630),(454,12483674158),(458,323987033015425018749485356989104517898338),(459,4612217505313005887550),(460,38690238395622304749420587),(461,619043468453849145890480807996),(462,4722884455656503885871),(463,599225245777933430392732778538),(465,436899197137412125),(466,702645114417717281),(467,7969961780838795010122),(468,8485997719899022688335),(469,136904567431383),(470,56630687957071),(473,133606166454407),(474,9335174022963675128002),(475,4501537040870949789758),(476,576514084792041504),(477,4722915988552020713534),(486,9150666055327893569670),(487,9335178535360401998001),(488,1982691),(489,1884387),(490,72846562277375322143342768),(491,307042983687456028022492430370),(492,41543425789981635949169736271605137609),(498,43525941669562376266309664),(502,137455330025667),(503,864776900026572833),(504,133054732320879),(505,9187564039927376126066),(506,1071984270166769799),(507,549502382632558679),(510,869298643609649198),(521,2064507),(522,139104530219189),(523,12953493661),(524,797228950647980079),(525,927847084542541888),(527,9150188608887213006881),(533,1080992019110232232),(534,5071218968503138000181224262697128),(535,9150454359204419666040),(536,1139540462862344379),(537,5111783787408689496964479354552406),(539,1126034063570641106),(540,8744238626131537256495),(544,13429788193594314162220),(549,1135041812513890484),(550,626472622208523625060424384684),(551,5132068675008003042503825859084482),(554,1135024766727495766),(571,1076487318964682899),(572,7084198295981418356761),(573,136355683942519),(574,1135033562820517990),(576,1035877398157582407),(578,495452589698703434),(581,9335174022963675136194),(589,8781618567368733720777),(591,1116958684795871261),(599,75566829870472521126871208),(602,1126033512673763475),(611,130855844044995),(613,123157785567328),(614,1117019166458437728),(615,9335151503315935133873),(619,9335147007962980720844),(623,581012736281559110),(624,131953945788528),(625,1117027414004367540),(626,1135041812513841332),(627,864787345521254433),(635,37783396511001936975593504),(636,42041866001038708603197611320584765634),(637,1135020368680984654),(638,7084387477404552478753),(649,1121523863249158325),(651,123155839500384),(655,4243233078744013488178),(659,105565599522880),(666,1085492319867273425),(667,316950433490470862504117895225),(668,117659489419350),(670,12349481129),(675,8855450582408893153424),(677,1094501165839007878),(687,113261375807632),(690,309521584218150399996185763872),(694,702640711069343769),(696,8855121781696299016225),(697,576527830432464958),(707,138553834602625),(710,13466420430076284846086),(711,36876480744838482845556778),(712,8265069165717538734161),(713,15089887040847405711394),(714,549502382565417034),(715,138551552901249),(716,1139547611231617208),(717,126453636186214),(718,4611978786491785805853),(719,6788933304361264406626),(720,15052993570294320398402),(721,3948071662766516789327),(722,133050705952882),(723,131951194325104),(724,138553901154415),(725,85771705958428),(726,1085494517682217105),(727,616564265231515253681335664784),(728,1035930730310557830),(729,23021304889735684741248943362224551611764203806784),(730,133605160050901),(731,136349240836216),(732,9798991978),(735,136355079839911),(739,562985691509096496),(752,83572682702872),(768,16040878255),(784,1121530463808970936),(785,13356171399),(786,38690090632493787752112145),(787,102264380375098),(788,105562915258432),(789,4612167953620597694493),(791,113259496652878),(792,343046002966292628860562788260344375017519),(793,963869287847886934),(794,9798991962),(795,123155101302880),(796,621515421110313504439887528130),(797,5132046386344455527119172654457026),(798,614090803816416128957951393926),(799,623997044324505294813760454857),(800,563003285842886688),(801,9335174027911947329752),(802,1135006073687965820),(805,133055471313042),(811,16712007861),(815,1080969475363045439),(820,1035951073422860384),(823,9224466538023232061587),(826,133055068455078),(848,495431696293117969),(872,1121528813870096557),(917,864786795631353905),(918,138547123011649),(919,74962293218733705947373766),(920,531485236149411875),(921,1026942225639678146),(922,131956831797359),(923,4722659247634904252433),(924,14429863999),(925,38689795484596856347164689),(926,5387097861541171830809),(927,508960090113040416),(928,563017027993165866),(929,12550455324),(930,42041866001038708603197608571604369602),(931,4612231017210124443673),(932,6161744005855139651682),(933,614090803816416130059610947782),(934,126457662529583),(935,626472622208528139655235109037),(936,8855301932278463569979),(938,105565599940671),(939,1523835),(940,136354878636151),(941,1135012665723953216),(942,1080969473349263407),(943,4058765615465050275887),(944,102266258858047),(945,1094481374629748870),(946,517964540790104123),(947,72542411870136806203064367),(948,5050916750347811169620683816288450),(949,1130536013192077488),(950,14430118089),(951,105558888153151),(952,16242106503),(953,72846267160992591470190726),(954,1139548161054187691),(955,4722929468561154310176),(956,127558852821167),(957,68311392898444387619962926),(958,123709018415257),(959,132506252411087),(960,117657543163990),(961,1117024664419229808),(962,4722659249834732945440),(963,136904298733721),(964,16174817449),(965,132506252411081),(966,16912957563),(967,1008911882130563130),(968,138553499058305),(969,123158188269658),(972,138548264091772),(973,102265118572602),(974,1008911879848984609),(975,9298028310144627409052),(976,9335079445721628926146),(977,1040449725382910154),(979,102264380375163),(980,9335079445721024839833),(981,9335079445721964413122),(982,1761464),(983,36876591452328371157786674),(986,16778911919),(987,8412728724089973891266),(988,8301989711202151415872),(989,1139547611231699131),(990,7822338331541016559750),(991,16107815023),(992,139105000005852),(993,1135043459901522039),(994,106113140949128),(995,864776896872423488),(996,139101174358189),(997,15503605935),(998,14161477779),(999,1139548159443640499),(1000,8486466157489234174016),(1001,132507124932816),(1002,563016481593065532),(1003,139105000005820),(1004,614090803336724210853124178064),(1005,1117010367815278650),(1006,105565666721856),(1007,105562109378618),(1008,16980492475),(1009,137455262802098),(1010,67076384055378),(1011,12550455386),(1012,1085498917272051846),(1013,1761475),(1014,1117025761380720704),(1015,1089988770453708864),(1016,8892357587952331268290),(1018,1139547611231699122),(1020,76473745654665222408388792),(1021,9298280537558256320614),(1023,1117010363989803073),(1024,8892357587952868016281),(1025,16980123829),(1026,1139547611231748312),(1027,136355549544577),(1028,36876591452328371157786706),(1029,68009899673635630839889984),(1030,1080980472493310064),(1031,138555109933185),(1032,136355549806721),(1033,136354475802753),(1034,1121524411997741135),(1035,589328375773548755368344617158),(1036,132504104575133),(1037,139104395731117),(1038,1040449723100692614),(1039,12953264264),(1040,15503737016),(1041,127558852591791),(1042,1089997560506671187),(1043,1134992872366907451),(1044,8486340029205837258813),(1045,8929061886975671803965),(1046,1089976668779077696),(1047,9297942725251046023214),(1048,130857387450534),(1049,8892344067255361183910),(1050,95667310608430),(1051,13020315782),(1052,14429601926),(1053,14832533653),(1054,1080977169931051089),(1056,927820694585819217),(1058,118761685950611),(1059,74962293218737005958398120),(1060,10537279594),(1061,133056343752823),(1063,16711983288),(1064,12550865043),(1065,9298280515572386455729),(1066,16107552879),(1067,6862891440529069260833),(1068,123152752181295),(1069,123156980162656),(1070,138553498763357),(1071,9298086840439994277935),(1072,3948067152569081397327),(1073,1121528812259319953),(1074,76169927342866526766587951),(1075,12483526791),(1076,7084382987553988771984),(1078,6604483882421530288226),(1079,1008859097048932395),(1080,74961887021007882399752251),(1081,8781690634858510540966),(1082,50583642390587),(1083,4058765615465050267686),(1084,4722659249284238778385),(1085,136354878759031),(1087,576527830432464955),(1088,1085498366039531569),(1089,6641602578034282856495),(1090,864786796167815192),(1091,38690238436167345779466269),(1094,977343248056573984),(1095,76471679380617293550944424),(1096,1085497266528452713),(1097,9298239979325233831994),(1098,8892357580805304344770),(1099,623997044324460250020454170818),(1101,3947959050233226592303),(1102,1117027414004408500),(1103,1139548160517701813),(1104,58830046847055),(1106,68725987041354),(1107,1085497268072218825),(1108,139103590383803),(1109,9298239982623768707131),(1110,1085491220020134095),(1111,13892730926),(1113,648567828726947869),(1114,136902151217333),(1115,132506655146153),(1116,123709488226505),(1117,7084252354570109820987),(1118,8892357587952868188354),(1119,1035946125889749176),(1120,1026942225505468620),(1121,105562914799680),(1122,3947959051882494025745),(1123,614091106047893552814687387848),(1124,76473782584192063122358484),(1125,8412728726839155589314),(1126,76472970819354333546209474),(1127,1008885488482263073),(1128,118211594543239),(1129,9187505493132019597506),(1130,37783433413511580656353362),(1131,1360019),(1132,1116998273120706712),(1133,9335178535360200933549),(1134,7084387452663326171179),(1135,1117019165250478158),(1136,16242082003),(1137,1139547611231649980),(1138,9187577558973267247304),(1140,8744779075131332714570),(1141,1085491219147604166),(1142,1597526),(1143,864776896872398881),(1144,1982587),(1145,126455783997574),(1146,126455515340934),(1147,4501487489728901693519),(1148,16644579456),(1149,12953493680),(1150,4722803382616336891921),(1152,554640663541551467771298537504),(1153,1126033512673812693),(1154,8265069192107898028065),(1155,864770299802632225),(1156,9298280542513307254996),(1157,8264798944239116623897),(1158,16308986022),(1160,123159127523420),(1161,864774697849143329),(1163,11946737721),(1164,138555109933249),(1165,15436464275),(1167,12953518253),(1168,15101296841),(1169,1139548160516661309),(1170,113262583472192),(1171,702645110793838625),(1172,136904835801303),(1173,6604483882421530288210),(1174,1035941176878686272),(1175,576514084792107040),(1178,1094473127419191359),(1179,136905372663977),(1180,14429692049),(1181,67707557569739948162424879),(1182,136905573990569),(1184,133605831098555),(1185,1117019164310954048),(1186,123709823754385),(1187,76473745650164369412497576),(1190,76473782579687914745856205),(1191,1089970077414260850),(1192,9224471048769685340372),(1195,9187564047074940551344),(1196,8412728726838417309849),(1197,76171219038349435975999696),(1198,36876296263881448235851818),(1199,16912449659),(1200,35667554893689309155221583),(1201,16309403835),(1202,1139544862452711644),(1203,127008023134415),(1204,1117005970171502670),(1205,136352327802970),(1206,900821639964467334),(1210,134156727894203),(1211,139104932790453),(1214,8265069139327850340411),(1215,131954281291873),(1216,562999985160208413),(1219,1035925232752582790),(1220,1008905284121591904),(1222,1135039612752437449),(1224,11342651527),(1225,1117024662808698958),(1226,16308986040),(1227,549497982438301743),(1228,9187577559523492823249),(1229,136355549028458),(1231,7895990143215137570841),(1234,16980533486),(1235,1135039612752502985),(1236,4612122903329330552849),(1237,1044962122311327951),(1238,16308961427),(1239,481935193277063238),(1242,133054732394574),(1243,1121523315976560841),(1244,481935743771074619),(1245,136905574113449),(1246,616567892894588977933727752392),(1247,1121520017039089872),(1249,1507463),(1251,130307229155533),(1254,9187550532427432263849),(1256,1121527164602957993),(1258,589329584920792352575284904130),(1259,1121530463808970968),(1260,16711688358),(1261,1139547611231781084),(1265,133603280773290),(1267,1080992019110232231),(1268,76171514204273412018733236),(1269,42041906565855799917329176297928507536),(1272,38688024583653881836445721),(1279,71939572746743123132670154),(1280,9335178533709792370861),(1281,131955220668463),(1282,1116991675178483832),(1283,15101239504),(1284,12349464745),(1285,626471413319579506172942155970),(1286,589328979830612178112855212226),(1287,1121528814205984976),(1289,136905573990593),(1290,8412728729037172129949),(1292,4722803380417381130272),(1295,436899197540114461),(1297,1026919683100868776),(1298,1458311),(1299,14363033811),(1300,38689684804132413553106976),(1301,76473782494109624274878620),(1302,126457998590099),(1304,9187573055923462873301),(1307,139104530342119),(1308,4722897966455654572094),(1309,8781717646560535863494),(1310,16779190503),(1311,9335079445721628868802),(1312,1071971074416672966),(1313,16779108559),(1314,1126033512673779925),(1315,4611978784841914384401),(1318,1103510016911671490),(1320,1139547611231781052),(1322,75264524673627466696597649),(1323,76171514199764864455123152),(1324,127008090284239),(1325,9187573055923462799573),(1326,9335178533709792256157),(1329,481939042305957930),(1330,76473782579687914745594029),(1331,127006613635218),(1332,1008911881324986431),(1333,123708816728209),(1335,4888650045273050160951217225138208),(1337,119311374639250),(1338,864786795765743679),(1339,133605092802707),(1341,127008023134343),(1343,16779190479),(1344,8781695141208057569449),(1346,4722929486155488034848),(1347,1080970025790455952),(1348,292188609947429304022713688143),(1349,123709823770769),(1350,8892204438074592411794),(1352,36876480744838482845556810),(1354,16711540905),(1355,6825871803763126566944),(1364,1089997567889662126),(1368,1085495067438088337),(1370,1089998668676251814),(1371,35667554925223303713710150),(1372,12953551001),(1373,14430126215),(1374,9224218816401005461676),(1375,127008090284167),(1376,302092130261716851470801526863),(1377,118761685901447),(1381,1134986277444886544),(1382,9335174029561080512725),(1384,1126003273486385299),(1385,127008090284233),(1386,1085494518957662409),(1388,76473708765686720051503284),(1389,8892402629995650326701),(1390,486447590205251631),(1391,1085498367919333575),(1392,1117010364996706320),(1393,9039931532844889342146),(1394,752161615071543343),(1395,623997044361407791257462661287),(1396,9150548933144977547322),(1397,1071983720075436198),(1400,1507475),(1401,8892357587952868163778),(1402,9150598488137800417432),(1403,8375371309098996416554),(1404,76171514204269013838307544),(1405,508960090381475872),(1406,9187564044322335940742),(1407,136902151209136),(1408,9335178535360469369037),(1409,133053390569618),(1410,133056410632327),(1411,616566986126356214876518875309),(1412,9187505488733838868674),(1413,36876296263881447094837295),(1414,589329584920792354225089265858),(1417,623997044361412295409798979800),(1418,9298280542513911234761),(1420,9150548929847785488503),(1421,8966153565948462915718),(1422,139104932921525),(1423,1139547609687875765),(1424,12550717587),(1425,136905573990581),(1429,35667554925223303646330918),(1430,7084346957107501006992),(1431,71939609680763667063554182),(1433,16308985991),(1434,1035946125889749126),(1435,16711688380),(1436,1026942225639629000),(1437,4612194960923368357905),(1438,15503655087),(1439,9187577559522083479729),(1441,1040455773166624934),(1444,8929260061855977717894),(1445,1130521717259067538),(1446,1008923977161121878),(1447,15369437304),(1448,125908511481958),(1449,35667554925223303713710118),(1450,130857253339248),(1452,481918149437308975),(1453,1089997566144528530),(1454,130857387704455),(1456,4612231017210392879133),(1457,549474892626935837),(1459,68917073748281311054282909),(1460,1139544861982818491),(1461,9335178522163913654445),(1464,1121528814205788361),(1465,626467483757213892971438072002),(1466,68917073748281861346967709),(1467,9187577558973266985127),(1468,9224471048769685364950),(1469,1121530463204548777),(1471,14429937839),(1472,8929021365024385925136),(1473,38689795484596856615796783),(1476,11745247248),(1477,98967590600794),(1478,102264246067216),(1480,4243188036150669860893),(1481,71939498793112749145948328),(1484,837768498281513018),(1486,619041957887140688030858600621),(1487,36876591452328370083913778),(1488,16242155731),(1491,864790096045736000),(1492,11946811527),(1494,105564861513792),(1495,1085464278964977830),(1497,864749957629435968),(1498,106664776032402),(1500,1040437078246555711),(1501,134704335896755),(1502,8892204438074592379026),(1503,124806650757288),(1504,1026923531391565992),(1506,3948040130970780164113),(1509,963875881091752000),(1510,1026919682631073959),(1511,1126002723596443818),(1512,1071958978312134825),(1515,8412526040113757872262),(1517,3948067152569081389119),(1519,138548934877277),(1520,123154295685178),(1521,121510397894802),(1522,596759038582136557562832109744),(1525,14429937798),(1527,9187519004480523329721),(1528,7084360467906450227263),(1530,14429601937),(1531,12953542837),(1532,14429921343),(1533,1080990368768385136),(1534,4612231017210325721117),(1536,16175194339),(1537,9298172444576304496796),(1538,1135030815652741276),(1540,1116978477884440669),(1543,9335178504020361101482),(1544,36876296268389995665547306),(1545,138553297805468),(1546,138553566240924),(1550,8412728724089973784721),(1552,76473561164692741804105885),(1554,9187564045973885362352),(1555,1121528814205984944),(1556,495454788990402639),(1558,74962293209714411527602344),(1560,436899747295928345),(1561,72846193360509896266252482),(1562,9335174027362191507637),(1564,1130538211745661084),(1565,4243246590093725286470),(1566,599232500218713724553526886600),(1567,9335178535359059763357),(1568,1117024664621359272),(1569,131957033476281),(1570,1085495067505451184),(1572,355820107844632593),(1573,136902151127206),(1574,118757524668479),(1576,4612194984015663161404),(1577,1117024664621293736),(1578,106664977121414),(1580,12953444521),(1581,136904768684225),(1582,1134975281925840971),(1583,4612194984015327404061),(1584,134702523916454),(1585,481935193411280959),(1586,9798991958),(1587,14497276051),(1588,8929233021562488823895),(1589,1139516820946280621),(1590,842269348793991231),(1591,16779108527),(1592,8412728725739174199490),(1594,1121528813870317752),(1595,1008925627905581208),(1596,562985691509030944),(1597,517963990832963654),(1598,136355684073591),(1599,4501419935184466886730),(1600,130857454854339),(1601,495431696360267818),(1602,58829979648079),(1603,508942495779250208),(1604,4353827965996922167366),(1606,1089973376150290567),(1608,4722803382617142657056),(1610,8412557571908487667847),(1611,12685082805),(1614,9298086833846011830353),(1615,7600761199081552486428),(1616,15906324651),(1617,8781717634463827353766),(1619,1139544861982556347),(1620,9187577558970179903655),(1621,73148498426729669305155752),(1622,4612231017210392829981),(1623,132507124932784),(1625,16711688368),(1626,9298194954321929101383),(1627,16308813971),(1628,1094480274312708160),(1629,355818458644340778),(1630,1121530463741477039),(1631,7084252339176946802713),(1632,74962256325246109491724454),(1633,131953140580464),(1634,4722659249834531618863),(1635,1026921881654329491),(1636,837755300987248698),(1638,1040456870799016108),(1642,9298280542513306992820),(1643,810742502202146832),(1644,9261355523119974400175),(1645,136904432885932),(1646,136904298914000),(1647,810742502202212376),(1648,98967590600810),(1649,9224218816400804126867),(1650,1139547609419653304),(1652,927840490828922958),(1653,15435948079),(1655,4243233079294843084879),(1656,58827831902255),(1657,4243237584543737667631),(1659,1026921882191233192),(1660,139104932995265),(1662,1008919573410086987),(1663,136905372475561),(1664,7969894260933338988678),(1665,5132066196709962170068373419524290),(1668,12483256435),(1669,1008892088236949597),(1671,1103505066894467201),(1673,1117025762320244814),(1677,16711983320),(1680,13825335343),(1683,16308961461),(1686,106665178759343),(1689,21270183535853054407751550019735879728),(1690,6825871803763126665264),(1691,833228057832972320),(1693,8781690634858846077094),(1695,1121530462734844057),(1696,4722659249834733010976),(1700,123709555335313),(1701,68917073725759463754014865),(1702,36876296268389996135407695),(1704,114906146496591),(1705,9224466535823403532434),(1706,616567590700032066023480500418),(1707,7896075762190894997590),(1708,1121529912375124149),(1712,3578961118364319481888),(1718,9187564041576979857602),(1719,117658281361494),(1720,121510330310792),(1721,126456924520550),(1723,8412728728487013326993),(1724,1085469777194246313),(1725,9335016377732847435862),(1727,4612194960923368480800),(1728,4169401059855294529565),(1729,810742502202245148),(1730,1080962878159519856),(1732,37783101309053013278023727),(1733,138545579434077),(1734,1121529913448792245),(1736,9335174030110903369933),(1737,9187505493131415535773),(1740,1090003616545956006),(1742,76473450488747293545136322),(1743,864793391291850816),(1744,626472924550663518751311913154),(1746,132506252443793),(1747,9150688575524651630772),(1748,7896075755594160406614),(1749,8892402627797768069296),(1752,98414478458939),(1755,619043470298964954959091957928),(1756,1116994970222714923),(1758,9335169500120178032760),(1764,1080966172666880043),(1765,126458199466090),(1767,126451824091242),(1769,1117010369157455950),(1771,106115422855313),(1774,102264782938136),(1776,7895891089862395871265),(1777,139101174341777),(1778,9298122867041077305433),(1784,126458199466074),(1785,1135033564296872055),(1786,136353804116058),(1787,1117010365802012700),(1790,1117024663345487984),(1793,6789212565475876470904),(1794,131953878589552),(1798,4612194978517702271008),(1803,9261351020068693541037),(1807,1117019163908300858),(1808,16040878247),(1813,1080990362393010288),(1814,138554707394746),(1816,1089997567486255182),(1821,8929260075601551114414),(1826,5030634338627948937990485013037224),(1832,136905640911029),(1833,1035945572509343772),(1837,1035937327380496551),(1838,12953518249),(1841,13020627090),(1844,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c063852f0b65 0x46c0fe85610c62 0x18c1bf8361142a 0x234c15a8a0f06ce) (w 0xf141f985870b2e 0x15fc450871c8b67 0x46c4ff84fb0b66 0x2ce446982b5141e)) (q (w 0x18c1e2836106ce 0x161c2cb83f306fe 0x1fa08dccdd03fa 0x240c191852f00aa) (w 0x1fc450a8a3107a6 0xfcc031811b05de 0xf6208dc5870b2e 0x300429a87ab11a6))) (q (q (w 0xe2c1c7895107b6 0xf6629584d107da 0x346c28484270f55 0x13441f683d906ae) (w 0x346c0b743d98a56 0x12ba0b7c245047a 0x95468d8c131032 0x5bc213850909aa)) (q (w 0x18c1f983d90236 0x5bc2ba863e82df 0x346c1f983d905de 0x30e4509416f80c6) (w 0x18c1f983d90236 0xfcc1ec811b1032 0x2854602424580c6 0x2efc51180c10646)))) (q (q (q (w 0x5bc12a8d1b048a 0xfcc1ec811b1ab2 0x300a0b7c57700c6 0x240c015842d1032) (w 0x5bc2ba84691802 0xf6408d8d1b04aa 0x36da0b7c06307e6 0xf8426a8505123e)) (q (w 0x15dc6008cff12a2 0xd8403183d90236 0x9161f9816f06ae 0x5fc261855f14e5) (w 0x30212ac2250f3e 0x53412a8a1503f6 0x8a4112815d02a6 0x27fc1e985010a0e))) (q (q (w 0x33fc52b895b1672 0x9142ba852f0fa6 0xd5c03183d90236 0xfcc0b783bd06ce) (w 0x7ee12b81b682df 0x91614d83a90dad 0x95617e829b18fd 0xc3a191c52d0e4d)) (q (w 0x1392187c3c10632 0xea64eb8c750312 0x1ac438288cd0781 0xfb62968c6e87b3) (w 0x8c21f9c0570b49 0x8c609d850d033a 0xd261a4834b0b41 0x27521a5c7770cfd))))) (q (q (q (q (w 0x2c4c45683d10672 0x1ac438283a9162a 0x19821d4c41d08ce 0x101c099842d95ca) (w 0xd841e88be50ef2 0x15ac35887050752 0xea620e84670ad2 0x283a26ac2e91b21)) (q (w 0x136c4a787f1088a 0x135446989d7126e 0x1c1420e83a9163a 0xd5c1ec43a98d62) (w 0x22f21ecc3a91096 0x1c140dec7f1037a 0x157e1d4884b0d62 0xce418c803f1551))) (q (q (w 0x157c21989bf0b43 0x212c279835707b2 0x9a1d4c3a90e22 0x14b452143d9967a) (w 0x186c0f3882b0e4e 0x6a4630850c8867 0x16ce18d830c8abf 0x26f418d87b71879)) (q (w 0xea435887050eda 0xf1442583570672 0xce218dc84b06ae 0xc6c3828357061e) (w 0x15ac2ad873a861f 0x316c34b83a90e3e 0x9c2318c511033a 0x18c231fc2f1005a)))) (q (q (q (w 0xc3c31f85d90132 0x6d42fd8c5b0d2e 0x26439b46318a22 0x2be2388c55b0c7f) (w 0x176417883c10f56 0x18c441186610e22 0x1a5c0ce81b50bf6 0x1ac43828c5b0a22)) (q (w 0x8c433f46318636 0x186c34b807d03ce 0x285450985a50e4e 0xf0452686610f56) (w 0x1ac43828033005a 0xc6c21183a90e3e 0x87404c85fa8463 0x15ac2ad819d036a))) (q (q (w 0x2cf42164711827e 0x15ac09f87110332 0x284a216c5d90ad2 0x8c42168697149a) (w 0xea438f86b10c62 0x35c02042318636 0xea46218199167a 0x2082216c2310636)) (q (w 0x15d42aa4631835e 0x86c1e881db161a 0x112c4a787ab0892 0x2cf428580cf0cc2) (w 0xd9c187855b0332 0x10b432b870511a6 0x2641d4871f027e 0x1ac418d86310d2e)))))) (q (q (q (q (q (w 0x8c41b585fb0bb2 0x176409f8099152e 0xea438f856b0ab6 0x1a5c118836b0bf6) (w 0xc3e358831b0c62 0x4ec393808f0641 0x29ac330848b0c36 0x1a5c187803305d6)) (q (w 0xdac46985fb0c62 0x156c35887050462 0x8c618d83a90e3e 0x8c2187c6b10c61) (w 0x10cc10d4321806a 0x6d403b85fb0ada 0xec33088210b4a 0x4fc2ad86b1007e))) (q (q (w 0xc3c34b83210bb2 0xea438f831b0462 0xc3e1e8840c8463 0x9b623680d704da) (w 0x10e1ac80430781 0x1eb218dc8d717e9 0x23e434b856b1a6a 0xc86118847b0ab6)) (q (w 0x23640be84211725 0x2cf4021819b1b32 0x1c7c013846701a6 0x15ac382813f0272) (w 0x156c47c869718fa 0x10e099823108f6 0x100c2df8be50e3d 0xce419f813b069e)))) (q (q (q (w 0xcc18d83f30cc2 0x4cc02185d9005a 0x1a5c63e86b10e0a 0x8c423d855b11f2) (w 0x1dc03e882a8087 0x34c40e431b97ea 0x16921d4c00311ae 0xc6c63e83a90ee2)) (q (w 0x23e434b80430642 0x10e118847b0ab6 0x20aa118c3d10625 0x156c10c859d0646) (w 0xf12189c61b0ad6 0x4ec34b431b87aa 0x10c37c855b02c2 0xc44196822e8643))) (q (q (w 0xcb419c86da845f 0x31d2188c34105f6 0xc8e23d8c69036a 0xc462b183110fc9) (w 0x1444286842715c5 0xb341c083b8865b 0xe06635894e859b 0x2cf40ca8ae70306)) (q (w 0x156c0b080270332 0x6bc2b580430df2 0x156c0b083d88753 0x6bc2b580430df2) (w 0x43c5c043d98d2e 0x584013818d15fe 0x1be42b5855b0d2e 0x212c1af85fb0086))))) (q (q (q (q (w 0x112a087c34107b2 0x10ac285810f0702 0x9c1ec884b06b6 0x10c37c855b02c2) (w 0x1a5c0d784750ad6 0x66406483a8821f 0x1be42ad8161004e 0x11d40d7856b0086)) (q (w 0x43a1c0c6971426 0x9c0d783811412 0x1be42ad869702c2 0x1a5a087c56b0086) (w 0x43c1c0c55b11f2 0x5346598380821f 0x584013810f0e3e 0x1be42b5855b0d2e))) (q (q (w 0x1f34051410f8086 0x664068803f166a 0xce20b0cb3d1096 0x1540bc43818a0e) (w 0x212a1d4c1610352 0xc4a1ecc0d318ce 0xf641ad85051842 0x253c0ce86b10aee)) (q (w 0x17ec04e81b30352 0x10c37c8161036a 0xc4e069884b021e 0xc4c2248b0907b1) (w 0x6a44a780d31096 0x1c1435881610366 0x66c06880a5025e 0x1762189c6b10752)))) (q (q (q (w 0x1c7c10e813f005e 0x14b46718a8d0b4a 0x1ac418980f903ee 0x253c0ce856b0ab6) (w 0x17ec04e81b30352 0x10c37c8161036a 0x4fc38f4313821e 0x540178baf0bb2)) (q (w 0x19fc07c807b0b4a 0x16743bb81330c36 0x6742b5855b043a 0x2740d981a9129e) (w 0x1be40b081b50bf6 0xc4c393810f0086 0x1ee2ad834a805f 0x50c2ec809f0439))) (q (q (w 0x66c072817d129e 0x4c40998161033a 0x10c37c856b0ab6 0x31f4069846f021e) (w 0x11bc1184161805e 0xbc63e80d30332 0x3e402a8b028463 0x5f40b08231129e)) (q (w 0x31f406981990336 0xb2c06d402f805e 0x8c6233895682c3 0x253a189c44515b5) (w 0x111458e83d113a2 0x275a1a5ca0f083a 0xe0c188435b89b6 0xc4602186f90dd6))))))) (q (q (q (q (q (q (w 0xd0402183230db5 0x2afc1f983388647 0x1552191c3230753 0x2f0422281f71742) (w 0x396c71d819b0a5a 0x31f449b833d0672 0xf6601787051096 0xd0418887270646)) (q (w 0xc8e1d483d88623 0xc8c23d81610695 0x1be42ad83d908ce 0x8c2191c3110086) (w 0x5841ecca0f021a 0x107449b8657129e 0xc4402186f90ab6 0xfcc1d4847a87e7))) (q (q (w 0xfce03c861a8753 0xcf419c8e3b06e6 0xc8c39383a91096 0xbc08780430df2) (w 0x2d2c5ad43238622 0x43a199c333145a 0x16c42d2407b80f6 0x2bf42854373805e)) (q (w 0x5ac0ce844b0332 0x23cc1b98b5b00f6 0x11a42bb833311a2 0x31f4191884b005e) (w 0x28b459a407b8a66 0x67439b43338006 0x156c5fa89c30bb2 0xdce0178661021e)))) (q (q (q (w 0xbc03d83330146 0xdcc2d2407b9096 0x141c65543739096 0x22540b5848f0852) (w 0x16c419988f308d2 0x1c9c22183730006 0x31f41a88b0900f6 0xbc35887051096)) (q (w 0x54430d407b8646 0x43c02186f9143e 0x546188807b0dd6 0x1c920b5c52d1479) (w 0x79c1c484f706ba 0x43c02186f90ad6 0x5ac39383f300f6 0x1da20a8c15100f6))) (q (q (w 0x119c358837387a2 0x5544a7438988f6 0x10741c485ad1562 0x21a4310438988f6) (w 0x8c41a583d90896 0x107432b838902c2 0x1ec233815108f6 0x1be42ad83110646)) (q (w 0xbc08782130086 0x15ac2ad8a2880f7 0x1c7c190810f0ad2 0xbe017866100f6) (w 0x176403b802d0b49 0xbc04b809f0c36 0xbe02186f9021e 0x15ca021c4590ae5))))) (q (q (q (q (w 0x20ec037407b805e 0x83c1db410f8782 0x5863c3802282a3 0x23ca188c45902a1) (w 0xb541604321944a 0xd2e5d982588647 0x10321c4c3870735 0x62c34c439b88de)) (q (w 0xede5ed86928753 0x9621f9c2fd06a5 0x2eb2201c69505aa 0x10b6000866700fa) (w 0xc840b883b71185 0x1a2c00086670d22 0xa6c20143b7885a 0xb446184670b8a))) (q (q (w 0x100e2b7800316ba 0x1f72219c2e307b1 0xf44349868b0806 0x12640008667076e) (w 0x5cc5dc8320876f 0x10b40008667121a 0x1a4a190c3b70d2e 0xa6c34943b781c6)) (q (w 0xc86190876e8807 0xd4a216c5210ae5 0x1564250444986fe 0x2c7c319444b8ab6) (w 0xf4458645218026 0x2bcc15580868adb 0xd841b3835708d2 0x2442cb88d305d2)))) (q (q (q (w 0x21e3c880ef0b0e 0x46c0fe82fd09bd 0x2441ab84550682 0x7f226fc79101de) (w 0x32d426f459d8202 0x244043835708aa 0x12642cb83730f22 0x2441ab80ef0236)) (q (w 0x1c521b9c0870f22 0x46c1b984670b3a 0xd5c22a834101de 0x21c27d87910122) (w 0xdce2c68440810f 0xec2838afd0331 0x11a401f88eb02f6 0x119c586417b85d2))) (q (q (w 0x9440bd87d1083a 0x234c1a0855b0112 0x21c2bf85870b2e 0x115417e849907a2) (w 0x244077811b06ae 0x22b2043c1fd0f22 0x46c24c858715f2 0x1e4407780870122)) (q (w 0x7f414983f282f7 0x2c4c0bd842704ea 0xb8c23488ad06fe 0x12642c385970ab2) (w 0x1e4404880ef0236 0x1a4a0bdc455010e 0x103c67783f38e5a 0x5ec27d845512b6)))))) (q (q (q (q (q (w 0x161c1df8b1308fa 0x21c3c8811b0932 0x7f2220c09101de 0x2a2423e44df935e) (w 0x15742ad840f083a 0x13ec22a80910236 0xfcc3c880ef02f6 0x5ec26f84fa8aff)) (q (w 0x137e1f984410596 0x137c12b89d508f9 0x110417783d10afe 0x3bc08d84990b2e) (w 0x13ec22a87910122 0xb2c4d7444182f6 0x161c57c83bf03fa 0x13ec12b80870932))) (q (q (w 0x119c23e845502f6 0x3bc08d844107e6 0x168a0fec7910122 0xfcc1e581fd081e) (w 0x13ec220846708fa 0x3bc08d845502f6 0x6f2048c7910122 0x1e4404885870b2e)) (q (w 0x21c3c883c501de 0x2e9c2c58988810f 0x24457880b08123 0x14342148d0f1586) (w 0xcdc04387f90a22 0xe3c24d87aa81df 0x204c17188ad0fa6 0x46e2348337010e)))) (q (q (q (w 0x346c45688b90f55 0x1424687809082f7 0x2dc421381bd888a 0x6a404841fd810e) (w 0x21c0bd80e507e7 0x110608d80ef066e 0x110418985a10aad 0x110c247850304f2)) (q (w 0x5ec07281fd049e 0x346c44a8469010e 0x110608d80ef066e 0x29440c281090121) (w 0x7f412784430882 0x5ec68d80ef01ca 0x3be04383370236 0x311424984271b39))) (q (q (w 0x46c68d889501de 0x3be19b808708d2 0x25fc37b85890d19 0xefc12e833c8883) (w 0x201c68d84410f6e 0x3be19b808701de 0x93419b87a10881 0xb1c19e425d810e)) (q (w 0x11a40c280910626 0x143449e833702f6 0x3bc12e811b09b6 0x11141f94455810e) (w 0xcdc0bd83190aae 0x46c26d850d127a 0xce408dc08704ba 0x57a077c0ef08aa))))) (q (q (q (q (w 0x24a4247417b8626 0x11042348351112a 0x2f4048425d86ae 0x97222ac0bf0172) (w 0x11040438b090886 0x976077835708aa 0x11f6353858b0d09 0x7cc65381f70121)) (q (w 0x11f412e41f3810e 0xc3a12ec0ef06ae 0x155a187c127134a 0x14ac05d8313113a) (w 0x108418789eb02be 0x9a42218493091e 0x131c27c87ab049e 0xd3c1aa84690fa6))) (q (q (w 0x974409880705c6 0x199a077c08701de 0x1cba12ec6810b0a 0x131c3d58adf114e) (w 0x22b423482e30fa6 0xc3e0438813100e 0x126e34b85850e49 0x131617d82fd098a)) (q (w 0x22b44b5837f06ed 0x1a5a26fc8071026 0x70c00982fd12a2 0x187227dc96b07a6) (w 0x58c27d858516c6 0x70c00984df098a 0x25ac1c583930ab2 0xe3c520825f07a6)))) (q (q (q (w 0x131c04388ad0f56 0x11a440982e30fa6 0x16143ee425f900e 0x3bc12f825d00b6) (w 0x290413085430a92 0x22b43d5838f061e 0xb8c3e984c7010e 0x97640384691026)) (q (w 0x97e3dc85891019 0x1102130c4db0a11 0x1d9437c425f84be 0x1d9434b430f8b16) (w 0x137e21481f2898b 0x162c34844fb8922 0x109c506457f8de6 0x124c62284c70886))) (q (q (w 0x1a5a2c3c4690462 0x1ba22c6c71f0b12 0x2f2c2c486d905fa 0x131c5b98a408b2f) (w 0x1f4c17184548b3b 0x162c34945a188d2 0x265c01345ad8dea 0x156427d878f007e)) (q (w 0x136c59f84690ac2 0x21c23e82dd049e 0x16b412e85a105c2 0x136c4cc81db05c6) (w 0x168417082dd049e 0xb8c043825d08fa 0x1e3c1bf830e8b63 0x266427d8a510aae)))))))) (q (q (q (q (q (q (q (w 0x93c26d8b3f08d2 0xb84043847d05ba 0xdfc26282e30b42 0x13ec52885570f1e) (w 0x11a459f85b11332 0x136c3c980ef169a 0x168417082dd049e 0x21c12e82e308fa)) (q (w 0x10a40728c4485c3 0xc4c0c28090861f 0x18e42ab44c5810e 0x107424485030aa2) (w 0x161c23484c7084e 0x13ec0de848e89f7 0x21c0778469098a 0x6f612e82e1061e))) (q (q (w 0x1eac5b884270c85 0x131c2d081bd115a 0x21c12e82e108d2 0x12262448510837b) (w 0x155444f83130121 0x51465545b1810e 0x14b428684dd0122 0xa8c15583bf0b62)) (q (w 0x283c24782750852 0x6f42cc848916e2 0x11a417084c70b0e 0x6f612e80ef010e) (w 0x9760de83c50881 0x93404382410f41 0x97416f82db04be 0x6f60de84410576)))) (q (q (q (w 0x90637c858b0d2d 0x97640383670881 0xb7e38d85850d25 0xb865028585174d) (w 0x204c234830f0989 0x6f4142825c861f 0x16dc2c2862886cf 0x3bc51e82748913)) (q (w 0xb8c1b38469098e 0x31ec34b45d99026 0x161463d87248bf7 0x25ac0de83410bf6) (w 0x4c40988eb04a2 0x1764295852d01de 0x135412745d9810e 0xb8c1b084c704ea))) (q (q (w 0x49c6cc44d588d2 0x1884187886911c6 0x110c127831f063a 0x161c20e8a0f07b2) (w 0x135423e846904ea 0x6f41b385a10bb2 0x12ba093c08701de 0x14ac26086d102fe)) (q (w 0x102c1e880df11c6 0x9d6310841d080a 0x902205ca37010d 0x9d4128840b18f6) (w 0x3bc5a684690682 0xc7c04387330f26 0x11f42d08895062e 0xfc6554275837a))))) (q (q (q (q (w 0x7cc08484910a0e 0x2ec05a84450aae 0x6f418f8469010e 0x24464b85568817) (w 0x21c2858429090e 0xfce0d983f2895f 0xc7c399840b095e 0x49c13a847d112a)) (q (w 0x6f41b385a109aa 0x102e2ec808701de 0x102c257c52b0979 0xc7c18b827507a6) (w 0x135423e8127112a 0x3bc04385a10bb2 0x97a093c367037a 0x110415d825f85b6))) (q (q (w 0x1a3c342824e85b7 0x122a18bc80d0b12 0xc5c18fc24b047e 0x201c220836105b6) (w 0xd9c0de8087024e 0xb6e1e5844a824f 0x1c3c38b840b85fa 0x112e2c486d90dd2)) (q (w 0x1a2c348840b0d25 0x153c264844b0d12 0xc5c2c682ad0556 0x11041e983611192) (w 0x21c2ba8469100e 0x49c1b381bd01de 0x14b458586668817 0xf2c25084c90a9e)))) (q (q (q (w 0xab44ed858d05fa 0x156c2ac844111a6 0x8d414980870aba 0x2ce434580ef0d12) (w 0xd9c0de81270d1e 0x10a40bd85568897 0x110c2c3848f0a02 0x6f4077808705ba)) (q (w 0x102c22582a302f7 0x49c3478b390d22 0xb7608b8367037a 0x201c225c7450545) (w 0x8d41b3808705ba 0xb76347840b024e 0xb7425ec03f004d 0x112a16ec5610d26))) (q (q (w 0xd9c04388070e12 0x16142058127046a 0xfc0bd444b85ba 0xd9c59c840b02f7) (w 0x8d422581bd11a6 0x2da46e444d5824e 0x9c250843b0992 0xf2c01f82fd0e2e)) (q (w 0x1ba438787170b1a 0xab44ed84d50db2 0x156c2ac8b3911a6 0x3bc04385610aba) (w 0x49c11a829306ce 0x112c0de82dd0b12 0xb742c4840b16aa 0x97e171825e81df)))))) (q (q (q (q (q (w 0x6f415d836101de 0xa8a077c44b06ce 0x110422a8b3902f6 0x6f4205844b01de) (w 0xa8a077c12706ce 0x110413a8a0f0886 0x3bc09380871026 0x201c1718a0682f7)) (q (w 0x9d60bd81bd06c2 0xb7634585890dd1 0x97a205c3c302f5 0x9d40bd83670576) (w 0xe3c3e9831684bf 0x97c20580871672 0x3bc236817b04ea 0x3be0de8367024e))) (q (q (w 0x49e34485890db1 0xe520bdc8a70551 0x1f042ae85591612 0xf2c221843d08fa) (w 0x1f3c1e987f50482 0xc3c310857f0b5a 0x11140488d0f0aa6 0x218c04384690b62)) (q (w 0xf0c40980ef0882 0x343c2a9830f0a1a 0x218c2d884450122 0xf0c409844108d2) (w 0x11020dec08701de 0x97e07782e705ca 0x1a2213aca7f0881 0x97417842a98ffe)))) (q (q (q (w 0xe2c1c78a7f062e 0x3bc04381bd04ea 0x92c24541bd84be 0x21c12e8361062e) (w 0x97c0de8575098e 0x290213ac441100e 0xe3c3d585090502 0x9d41df8d1b0a82)) (q (w 0x131c04388070882 0x9d612f81bd0aea 0x35244098b230121 0x124c24780e902aa) (w 0x21c07785430a82 0x9d412f81bd0aea 0x1434187855686cf 0x124c0aa80911a1e))) (q (q (w 0x218c0de8575010e 0x97c1b383bf1026 0xca2187c27501de 0x143427d81870236) (w 0x14fc048824f0a12 0xc3c22284430a8a 0xefc409886303fa 0x131c04380ef06ce)) (q (w 0x168412f81bd0aea 0x31ec5a6411b84ea 0x110c5208b0904a2 0x168412f8575098e) (w 0x9043c9811b0682 0x204c04381bd0a56 0xa8c4ff41fd84ea 0xae2151c4c71612))))) (q (q (q (q (w 0xa8c21d8293008e 0x15fc01383cb01ea 0x7f42498a0f029e 0x204c3c785ad0482) (w 0x3bc2b0855d0ab2 0x15d4043852b0a5a 0x9d42d0825f037a 0x9d40778da50236)) (q (w 0x16b43af8026808f 0x1eac099814f0f1e 0x46c142804707aa 0x14b426382750b42) (w 0x3bc12f81bd0aea 0x11e04385610aba 0x1344be858b073d 0x1e4c023855d0ab2))) (q (q (w 0x3be2d680f506fe 0x11c343858b0d75 0x15742ad83ea8237 0x59c25341bd8796) (w 0x59e2ad855905fe 0x257407b80f306e5 0x14cc2ae855902ce 0x6f4115825b0e62)) (q (w 0x11d4043855d0ab6 0x10d41e5811b0882 0xa94221848f081e 0xf2c0808b4d1612) (w 0xd04043855d0ab2 0x204c23e84550882 0x2c02079c11b0536 0x29144a88b09009a)))) (q (q (q (w 0x3cc12084d10a56 0x204c02380870f26 0xf4c23e84550882 0x137a026c57f0b5a) (w 0x1104409848f0a02 0x9042688b7881e7 0xd0404387930202 0x3de5a6811b1026)) (q (w 0x3cc0b3c4431612 0x1343c7852d07a6 0x110440980870afe 0xf42026c47d08aa) (w 0x110c5848b0d146e 0x21c026841d141e 0x11542208813008e 0x6cc048404d88fa))) (q (q (w 0x204c04387f502fa 0x204c1f9850a81e7 0x204c5bd81f2837b 0x6f608481bc83e7) (w 0x3dc58480ef1601 0x11f422a8813010e 0x119c2bf8c010aea 0x1584220846b004e)) (q (w 0x33cc12040ef8f1e 0x21c3c780ef09a2 0x16b4233857f1026 0x1104026846b004e) (w 0x15646a640ef8ac2 0x1e4c07bc3cb0aba 0x119c2bf85ad0236 0x21c26882410882))))))) (q (q (q (q (q (q (w 0x7ca0fec04d1026 0x7ce220848308fe 0x110440984df092d 0x7f40f981670457) (w 0x1154409808701de 0x15fc600857508fa 0x3be220804d08ce 0xdfc3c789b90f25)) (q (w 0x125c280854f0456 0x11042d6811b1026 0x1342ba80ef087a 0x6f42a84167810e) (w 0x11042418575010e 0xf2c4368194837b 0x132426885050482 0x3bc21e8167037a))) (q (q (w 0x134233857f0b5a 0x204c043855b0ab2 0x30a43c9404d8882 0x16b4165811b0aba) (w 0x30d4048404d809a 0x21c24681450292 0x962077c4411026 0xb7a0b3c29b0aba)) (q (w 0x6f602686ad11a6 0x11c34f88d312d1 0x18c24d41f3809a 0x1c4c35588d280c7) (w 0x7f602686910b0a 0x59c35288d312d5 0x32bc0f982cb037a 0x59e02682e908d6)))) (q (q (q (w 0x8ae003800b0911 0x2c34644825703f9 0x25ac03183d105fa 0x232c296852b0026) (w 0x8ac17080bf113e 0x11c043855b12d2 0x13417483bd0682 0x2e2c4b081b684b7)) (q (w 0x30446987c10062 0x30d4290853519d2 0x96c0b7835706c2 0x59c24681450292) (w 0xd0402380870ab6 0x11ac02682e9077a 0x40464081fc82cf 0x1a8c003800b0c6a))) (q (q (w 0xd040b7835711a6 0xf7c0f9848708d6 0x96e02682e902ce 0x8ac02384990ad9) (w 0x126c29580c684bf 0x232c243846b04be 0xf7c043825b0456 0x97e02682e902ce)) (q (w 0x8ac579852b1489 0x1341ef825b077a 0x21c0b3825f07a6 0xa8e08082a884eb) (w 0x97c0fe827500c6 0x96c11588cb12d6 0xd040b383df03e6 0x25aa0b3c04d05d2))))) (q (q (q (q (w 0xd840f981bd1852 0xba4165855d049a 0x1c24579425b809a 0x119c640425f8456) (w 0xeb40fe4275883a 0x7cc3f886a304ea 0x97c17482bd0596 0x21c299880b0b0a)) (q (w 0x1341de847505de 0x57c2ba8cae84bf 0x21c05c80bd0f82 0xae412d825e8573) (w 0x1341de82f502ce 0x59c503804c82cf 0x232c1458b0c84b7 0xe3c1e1425f849e))) (q (q (w 0x134023825f0573 0x15d43e9822b04b6 0x7f216fc08702ce 0x13e412183550546) (w 0x1f4c1e8896b05be 0x59c1a080870aea 0x25a4026806304b6 0x25aa151c22b008e)) (q (w 0x232c0fe82a90202 0x11c4b4804d0682 0x2f417041fd8456 0x253216fc0bf0172) (w 0x119c12f42e1871e 0xb7c17081fd07a2 0x11c043822b0546 0x7f6026806304b6)))) (q (q (q (w 0x9d435281011ae5 0x7cc46980070d46 0x7f41ab80630682 0xdfc12a41f3809a) (w 0x1f0436987010dc6 0x21c2ac81f30d7e 0x7f41ab8063008e 0x59c043831f009a)) (q (w 0x71a12ac04d03fa 0x1c3441281c78536 0x11c2ac86c10dca 0x40455b86e68547) (w 0xba62ae855b04ae 0x1b0c1e587490269 0x11c2ae855b05d2 0x33a40808b8a85d3))) (q (q (w 0x155c18982a305d2 0x123c20780e90a02 0xc41c784430926 0x1f4c00983d103e6) (w 0xd5c12a85750a5a 0x11c043806303fa 0xc60b3804d0682 0x18e02681670785)) (q (w 0x7ce38985850d21 0x119c0bd88e904bd 0x96c0b3855d0ab2 0x6f44b5829b0a56) (w 0xb7c1158063071e 0x12640b78969010e 0x5ee023804d0062 0x6f6043852b12a1)))))) (q (q (q (q (q (w 0xbec337894100fd 0x1524247846b0112 0xf4c0f98257037a 0x83414582a902f6) (w 0xb7c03187ab0726 0x14ac0b789690456 0x59c12d80310932 0xd0402380870ab6)) (q (w 0x23a44644031809a 0x1c3a031c52b13b6 0xf0a044c6910b12 0x15642ca4167983a) (w 0x201c1ab81270536 0x16320bdc031009a 0x15742ac817b00c6 0xd8418b838f06ae))) (q (q (w 0x134018825d100e 0x2322026c29b010e 0x13416e40638a56 0x1624362404d8062) (w 0x1c5a0bdc0470d0e 0xc40bd804d0b12 0x5ec0268692837b 0x1a4a018c1bd0062)) (q (w 0x94416a804d935e 0x1eac178833d0b8a 0x1a3c2208031010e 0xf0434586950d0a) (w 0x9c20dec4410062 0xeda0f9c27d002e 0xf0434582fd06fe 0x6f409384410062)))) (q (q (q (w 0xf0422041fd8b1a 0x1f4402642558062 0x171416a868b008e 0x271c505404d8d2a) (w 0x13421187ab089e 0x7f4295880509a2 0x11044038031010e 0x1360de86850d1e)) (q (w 0x1340dec2f1147d 0xc4220868f0d0a 0x26bc38b404d810e 0x7f6026858905ba) (w 0x16342cb80e30e2d 0x95c0448423100a 0x1eac1bf880703fa 0x1abc093825505ba))) (q (q (w 0x21c01884410e06 0x222071c04d0b12 0x103c21183c907d6 0x156c29588051192) (w 0xe2c3d588070aba 0x162401887030d5e 0x21c2208255009a 0x96e14d833a83fb)) (q (w 0x162416e837f0e2e 0x7f42c68597009a 0x4400f41fd84aa 0x14441488ab501d6) (w 0x95c0448423100a 0xb2c3be81fd04a2 0x201c01881bd01c6 0x110404382550f56))))) (q (q (q (q (w 0x1342c487030d5e 0x1db42454011824e 0x1c0c12a87ab0022 0x110402685890d5e) (w 0xce2008c087100e 0x1b4c14a401f8062 0x15dc00f8b4d0552 0x4417e82fb010e)) (q (w 0x22619b86a2809b 0x13617e8031009a 0x21c026852d01c1 0x13617e82fb0062) (w 0x10da070c78b147d 0x5bc120852b09a2 0x38404340e3810e 0xb7c40980110062))) (q (q (w 0xbec02680e30456 0x346c070404d8022 0x1344b580870062 0x1e4c02686a50022) (w 0x20145d0404d809a 0x3ae04388130062 0x15d42a784db11c1 0x21c4098031100a)) (q (w 0xbb42d7412781d6 0x153c2aa84db0212 0x16b20fec0870062 0x7f4296878f1136) (w 0x124409980ef004e 0x15840758127091e 0x11544098011010e 0x30f418440eb88fa)))) (q (q (q (w 0x2d34182807e81df 0xb2c0488861040e 0xcb42ab84c5030a 0x16b4077824909b6) (w 0x115401880470a5a 0x10a4213879308fa 0x44075841d0afe 0x49e043881313b6)) (q (w 0x49a0fec4db01dd 0x276c0fe854f0aea 0x109c0188047010e 0x204c00880eb083a) (w 0x7f629580ee824f 0x29444648c010989 0x7f407785990056 0x49c18c824f055e))) (q (q (w 0x3ac2138429083a 0x440188047010e 0x3ae23e84551026 0xc404380f30b31) (w 0x2a4412040ef9026 0x10742bf83d301de 0x204c008855d0ab2 0x902077c5ad0536)) (q (w 0x204c018880501ee 0x98c18440f3810e 0xd6c2338405049e 0x20141e880f30afe) (w 0x111422185ad01de 0xc404380eb087a 0x11f422a88130022 0x14fc51e40eb8f26))))))))) (q (q (q (q (q (q (q (q (w 0x7c0f940ef93ae 0x119c02383d1080a 0x12640778a0f083a 0x21c40980eb01c6) (w 0x30ea077c0110062 0x24412b81091122 0x7c2aa889f169a 0x16b41e580870aba)) (q (w 0x3ac07180ef0afe 0x2d32048c0111026 0x123c20783390b46 0xf2c01880910aea) (w 0x38c077857f0b5a 0x246008881301d6 0xb2c00f88611699 0x16b42bf87930122))) (q (q (w 0xc449b80eb01de 0xa6c22480111026 0x1e4c02685590b5a 0x10f456085ac803f) (w 0x38c077857f003e 0x1564409879301d6 0x1a9200fc0110aba 0xdfc3d586ad11ee)) (q (w 0xf7c2138487077e 0x156402681c68123 0x2443218c3281c7 0xf7c3528559009a) (w 0x7c04380310022 0x7c048826101c6 0x21c0188011009a 0x1ab468140e38ab2)))) (q (q (q (w 0x7c04883df01c6 0x21c0188011009a 0x218435640918ab2 0x30cc35580890d4a) (w 0xefc165850907c2 0x96c35640e384c2 0x13416d40eb8d4a 0x132400f801102de)) (q (w 0x3bc47b86e481df 0x3be1bf804d0ab2 0x156c2ac892b03b1 0x3cc1bb867a81e7) (w 0x39459680ef0dce 0x3ac0de87f1092e 0x5bc0268511018e 0xf84264837f04c2))) (q (q (w 0x244071854d0a82 0x21c0188011003e 0x1fc2026c0310a12 0x3204071ca0f07c2) (w 0x98402689d708ce 0x7c0088031010e 0x2adc356404d8122 0x384355808904ae)) (q (w 0x10741ee840f0ab6 0x4400f816f009a 0x1362ae80870062 0x13411582df01c1) (w 0x440188087003e 0x7e64089d48023 0x125a026c00b0019 0xf444e640918c86))))) (q (q (q (q (w 0x396214880508ce 0x38a075c2cb10c1 0x5ea071c9d706b6 0x1a7c35f811b01c2) (w 0x21c02380310022 0x51439b864e8023 0x38c61385c9120a 0x1a1c674844514aa)) (q (w 0x119c640835b0022 0x275c26e80e5083a 0x1ef2018cc75033a 0x240028443136e) (w 0x22541ec8a0f177e 0x3941f084dd0062 0xd6c20e84671902 0x442b9400993ae))) (q (q (w 0x11e1f08da08063 0x2d6a043c0031605 0x14b401f803b11ea 0x3960048a7f0a56) (w 0xbec17e83390d6d 0x7441b786c681df 0x1b04296852b0cda 0x7dc6a0866c81e7)) (q (w 0x23c079827b03b6 0x6d461085eb0c16 0x14242868427033a 0x25dc67484450d3e) (w 0x31408e40f3926e 0x10ec15383d7026e 0x31600080f515ba 0x3de00085230ae5)))) (q (q (q (w 0x46e23581451739 0x2440b185030329 0x17240aa82ed0946 0x1afc36183cb0c7e) (w 0x46c32784450aaa 0x74407b866d03ee 0x136c2688e310d8e 0x33a436080f30992)) (q (w 0x26d434f893712ee 0x30c2048c0f309a2 0xdfc3d586bb0692 0x164c222869d0aaa) (w 0x1af40cf862d0342 0x24dc4bb8ce901fe 0x136c34f824f054a 0x67428884270d7e))) (q (q (w 0x2434380f30122 0x193a08dc0e50022 0x7dc33680c5018e 0x26d436183cb0236) (w 0x11d42998091033e 0x1b1c07f86c10c5a 0x1a1c07984d103a2 0x24dc4bb8ce90022)) (q (w 0x167a048c00901ca 0x103c36186c70796 0x2442f581b50a22 0x134471886c103a2) (w 0x44004868701e6 0x3bc250409181ca 0x145436186b90796 0x134471886c70122)))))) (q (q (q (q (q (w 0x1a1c00880f30992 0x2600480e50d82 0x2464ea827d0809 0x412062c1f716d5) (w 0x91412c40e5966e 0x1ac42788b9e81df 0x15e401140f38d46 0x1b7c11481af0dba)) (q (w 0x8e009828902ba 0xb407fc07d0f01 0x1e02011c023020b 0x23e401681af15e2) (w 0x1b6414486df0af6 0x2fdc31940238046 0x8e0118dd702ae 0x8e01181050025))) (q (q (w 0x254082cd6f0c19 0x46e01186cf0b96 0x3c3e280851571 0x3784344860d0236) (w 0x172c367809f012a 0x207c00940858046 0x207a04ac00f00f2 0x18340498689001e)) (q (w 0x25601185cb012a 0x23e431985811b51 0x2cdc0d5811b8dba 0x1a2420b8227044a) (w 0x17b4046860d0132 0x49e01185cb012a 0x49c6ab81ab1385 0x26404686890c1a)))) (q (q (q (w 0x8c2e580950bda 0x17b40468104812b 0x25401185cb103e 0x39e0d5822901ce) (w 0x1243c3830102c1 0x35ec306808d0bda 0x8c2e580e71aae 0x69408d4023810a)) (q (w 0x89c1128b370356 0x285440040238046 0x3fc009404980a6 0x1252011c0950046) (w 0x1ada042c42108ce 0x144a04ac6d915f6 0x6e46c640e7830a 0x4162bd857281ff))) (q (q (w 0x1eaa08dcc870ca1 0x15ca093cd7705e6 0x11742b9413788a6 0x58622f857282bb) (w 0x106a0b7c319144d 0xcba0bdc8f1105a 0xe1443a419f8002 0x6e61c388a08343)) (q (w 0x11b401d88f50b4d 0x247c00841c788e2 0x7f6678871683e7 0x1382115c1af03e5) (w 0x5c4661424181a2 0x32a2120c2410336 0x11144234245831a 0x214c1144255816a))))) (q (q (q (q (w 0x10aa12dc1af166e 0x27a428580b70516 0x97e1a1892e84bb 0x962130c45f10fd) (w 0x27439f426388ae 0x9f61c983c284e3 0x288a144c84b0ae5 0x11442b94291828a)) (q (w 0xa8e278802e852b 0x113a152c3310d11 0x108c00287ab018a 0x14b40038ab5084a) (w 0xe3c29680c4854f 0xa8623382a0818b 0xaa637587af0dcd 0x267c16dc20f0641))) (q (q (w 0x15ca16ec88514d2 0x31ec32942df85b6 0x129417e82a885d3 0x54433042a991e2) (w 0x33920a8c71f0d2e 0x164437b42ef86c2 0x79c2de42f3907a 0xc261518a3885ff)) (q (w 0x13d40d78b4f19ed 0xc5e42e8910861f 0x1a7a18cc2fd0a3d 0x35541ec431f898e) (w 0x6a46934329817a 0x6d41b58510865b 0x34c2378d3a8663 0xd2613a86ae8677)))) (q (q (q (w 0x6bc0ca8171115d 0x4323856111f2 0x1f401d8a7486c3 0x193c1b080010c8e) (w 0x2cdc0e6862686c3 0x6bc57880011386 0x158447c81af032a 0x2cdc0f8825a86cf)) (q (w 0xd841b382da84b7 0x19b21b3c03f06c3 0x18bc000836700fa 0xd861b083670072) (w 0xe40978b210c5d 0x1adc2798104825f 0x1b143608b350d96 0x2b9c256828d0f6a))) (q (q (w 0x2eec7018c6b0f1a 0x2cf406480d10306 0xd840cc8195197a 0x41647c81af09ea) (w 0x72a1b3c135166d 0x424701437390de 0x8a406e825286ef 0x55c0bf8376872b)) (q (w 0x6bc27a8b370452 0x4140d78a8682ff 0x5fc0ca410591f2 0x41647c81af020a) (w 0xdde6c285811409 0xc040ab88031bc6 0x55c0bf81c882af 0x3241ca4157820a))))))) (q (q (q (q (q (q (w 0x6ac0cc81ab02ae 0x200c3e48a048193 0xef410680ac82ff 0x200c4d2889d099e) (w 0x2b611387a10f52 0x1abc6c28201038e 0xc0440888030e06 0x19bc01d85b6838f)) (q (w 0x11b41e783d3113a 0x89c05687a10aea 0x1c246de86b302fe 0x204440181c70b02) (w 0x32408289930602 0x94c1228134815b 0x6bc1158d85166e 0x2b40648157020a))) (q (q (w 0x3240ab825282ff 0x2cf20e3c0ad035e 0x251c67b41c9835e 0x3240e38c6b0392) (w 0x71e05681af109e 0x7260d781f30c89 0x3fc625828b13cd 0x2dda07fc16d1ab2)) (q (w 0x9720b6c1af1ca2 0x5b4625855f0306 0x2cf40d781c901fe 0x15ec0e38253035e) (w 0x32405681af02fe 0x380a056c10502ae 0x6bc625836703e6 0x4d411240c989ea)))) (q (q (q (w 0x15e432240ff834a 0x3fc09aca05020b 0x1dfc1e183d502a6 0x32440782e3063e) (w 0x380a064c0ad08d2 0x312c07f822902a6 0x32447c84f5035e 0x270c57e40c9815a)) (q (w 0x29fc0ca8e031c2e 0x2cda0abc1af09ea 0x55e0ab816d916a 0x205c15a83fb091d) (w 0x2f5c20b8c150742 0x281c1e18015130e 0x54c23482e30fa6 0x5fe0ab88f9101e))) (q (q (w 0x124c2df8a3b0591 0x203c171817f1b56 0x11a4064815711f2 0x3260568789015a) (w 0x1e2440d88030405 0x33e447c815799f2 0x1eaa0bfc0ad0192 0x1f4c3d083c3050a)) (q (w 0xc7c0c1c46905c6 0x11a4064817f05c6 0x200c67440c9815a 0x32405687891036) (w 0x23e42bc86c882ff 0x22d40a98ce8838f 0x6bc3c48b370452 0x2b40bf86cb038e))))) (q (q (q (q (w 0x53411440c98192 0x1b2a0bfc0ad0192 0x6ac0e38b931036 0x32bc0bf81a5035e) (w 0x2b4064846b029a 0x16fc069872e82ff 0x6bc1718dab1066 0x32bc0d281ab1726)) (q (w 0x21ca0e3c46b029a 0x9543a780d307a2 0x71c40789a50402 0x6bc0d588f91726) (w 0x11ac0a68caf034a 0x3240a6817f0452 0x7c407240ad815a 0x2b4064c8f90602))) (q (q (w 0x5361fd89e681cb 0x396056825b01c9 0x10ba0bfc25b0159 0x4d401281eb020a) (w 0x33a40608182804b 0x194012880302ae 0x39405688f90f12 0xd842b9402582fe)) (q (w 0x2b61348a7680cb 0x2502060c0191219 0x29e05380ab046e 0x6fc30083ff0a95) (w 0x5cc29780030336 0x66c710896281cb 0xcf46a9410582e6 0x3940fb810b0a0a)))) (q (q (q (w 0x6241f080050182 0x65406f852f097e 0x9da060c1730336 0x39406089e300c2) (w 0x258c07280a512c6 0x4144a082370336 0x6c40c840c182e6 0x2c241324105819a)) (q (w 0x6cc0cc410b849e 0xf4a066c0cd02ff 0x6244ba81770136 0x17da04dc19511e2) (w 0x15640ce81b113e2 0x338430b81950ace 0x7c40fb81f90d26 0x26e0ed809b0826))) (q (q (w 0x35c1e980611aa5 0x243403e8061814e 0x23c404d89e30a2a 0x5de4ca88f08137) (w 0x278c5e781f71715 0x37c209807d00c2 0x26c2928177121a 0x3722030c8f10a2a)) (q (w 0x1843ab409b8276 0x37e1a782bc80c3 0x220bbc4d1095d 0x92426b400999f2) (w 0x6962c482108323 0xc8a0e3c2750651 0x55c00841c988ae 0x7ae2378a8082af)))))) (q (q (q (q (q (w 0x87a101cbc506c1 0x160c0c5421187b6 0x87e00187e88317 0x256a071c27501c5) (w 0x1f4c46342258fa6 0x916000889a8457 0x242129c4f10859 0x441d440919902)) (q (w 0x976631836084ab 0x4ba132c58109fd 0x83c514412f88e2 0x5fe067817e841f) (w 0x87a0c5c4f50315 0x6a44a3421f88ce 0xa2e13a876884ef 0x204215ec0851c89))) (q (q (w 0x55e47c891902ae 0xb2637685790ddd 0xf7c382802b12c9 0x1204366432387c2) (w 0x9fa077c0ef0582 0x44440d8819182a 0x9213fc153044e 0x157413f82cb04b2)) (q (w 0x1c6a0abc8f902ae 0xb240ab829b0af2 0x1c74012881b11f2 0x23e416481570536) (w 0x3fa0abc81b004a 0x158409a88fb0832 0x284232878911f2 0x72a09ac02502ae)))) (q (q (q (w 0x4cc122427f8a52 0x3d413f81db044e 0x223a13fcb9919c2 0x200c5c5827f03e2) (w 0x55c0508789026a 0x32606480a1804a 0x4d633e85810d01 0xe3409982451335)) (q (w 0x6ac62c822902af 0x32447c8135004a 0x55c11341ab8142 0x6ac1bb82010f92) (w 0x23e41808803026a 0x28601280a10192 0x33dc05081af0a79 0x13d45a782291006))) (q (q (w 0x282064c0a1035e 0xa040a64135861e 0x32464b879e829b 0x20412d8b3703e6) (w 0x1862040c0a1035e 0x4d420b861f0af6 0x8a40f980dd0192 0x20604080a1035e)) (q (w 0x20604089d90141 0x32a440a812107f9 0x3fc06180e7031a 0x4cc59b8109026a) (w 0x9405081af0452 0x43358820804b 0x9405081af04b6 0x4d407f818d16ee))))) (q (q (q (q (w 0x2cdc0d782290212 0x6bc72e40258142 0x282012c0a1004a 0xfe428840c99966) (w 0x5640b6813481cf 0x9405080c902a6 0x28609c85ce804b 0x17ba064c0110511)) (q (w 0xee41a28de50706 0x19ca07fc32b01b6 0x34c1cd413589fa 0x17940d1868082a7) (w 0x7ac07480ca82af 0x3a646d854e8197 0x1a6c1c18afb0d0d 0x1bba0acc6950d16))) (q (q (w 0x444511416d98ba 0x6363fa88e313b6 0x446471811113b5 0x1bf20d5ce0d0ce1) (w 0xe0c36541af98f2 0x18140f3868283d7 0x136461f41f1904e 0x7ae0f586b883e7)) (q (w 0x1c4a100c1490521 0x182113c6c908c2 0x8a63ab88f102e6 0x96e37185250e01) (w 0x9fe18e873306e9 0x19da009c0250025 0x9a140c6e30a52 0x24c2e742898276)))) (q (q (q (w 0xa461f786110d1a 0xb2634a82d10d0d 0x352a132c41104c9 0xb465358c711196) (w 0x15d424785430449 0x26b428284c2844b 0xf4c185831502ea 0xc540ba8307015a)) (q (w 0xc2e0da8d3e8603 0x7442b78ceb0979 0xc76122870c861f 0xa1e143848d0855) (w 0x942818b3d14e9 0x1c000866b194e 0x20400843298016 0x114c194808906fa))) (q (q (w 0x203412786b10d5a 0xe2c05e80e30846 0x43452883c1071e 0xa1c1e240818212) (w 0x1c62040c0b50102 0x1b1a071c1bb0536 0x294405e86b1076a 0xdfc0718109021a)) (q (w 0x29441e086eb11e2 0x15da071c109021a 0x14242a088f1052a 0x43452882a30782) (w 0x20400880010212 0xaa4372424f804a 0x173439b865308de 0x7640b18577037a)))))))) (q (q (q (q (q (w 0x19c42f7868b011e 0x132408180bd0d4a 0xa8c1e085090a82 0xcc4084810d14a2) (w 0x14440ce80250022 0x23c41bf83f70102 0x4240868a510782 0x76417e892a850f)) (q (w 0x40c14386050c1e 0x150426488f10726 0xa8c1e080810a12 0x93c084810d14a2) (w 0x8c10e40e381c6 0x40e01286890022 0xd84084c8a10dad 0x1b34288819d0206))) (q (q (w 0x2041bf813301c6 0x22446640818782 0xf0405e80810656 0x1cc0c3806e8103) (w 0x1a1434787aa80df 0x184c30487aa80e7 0x84438240e38726 0x61e268893c8207)) (q (w 0x84630581df0d0d 0x1a92018c0250061 0xa741e088d301e6 0x132406280bd0b66) (w 0x58c56888f101d2 0x7dc2aa810703b2 0x3a405d8da70a5a 0x9406440f38a5a)))) (q (q (q (w 0x14b4521830f11e2 0x2f446082bb06c2 0x2b441c5830d018a 0x3cc296810703ee) (w 0xbf442588088193 0x22435686b10d56 0xef43db86a5066e 0x3640cc424f91e2)) (q (w 0x2d44698505000e 0x93c1e240b5817a 0x2f4079838b0992 0x2b642a887b5016a) (w 0x290c0fb80bb0192 0x662064c0c50a5a 0x45404081290a0a 0x11cc07c80330052))) (q (q (w 0x2ec56c85510aee 0xe4c0fb80c50a5a 0x3ba014c0c901e6 0x23040978b8905aa) (w 0x1efc2398241017a 0x2b441868ad10aee 0x3142968029020e 0x324079838b03ee)) (q (w 0x3664658ad28053 0x1eac06c82530d6d 0xd8435c86c70d3e 0x1972077c0c5017a) (w 0xbf412982db11ee 0x15dc23788f106fe 0x3243df80ef0a5a 0x3cc01480250022))))) (q (q (q (q (w 0x1a2408d86d881f3 0x14440ce80f90046 0x2ec27188d30846 0x15dc237838b018a) (w 0x1eac01280290a5a 0x236207cc0f3017a 0x63c00d8267054e 0x4241298a670152)) (q (w 0x3e43ba81d915a2 0x14b41bf81f70176 0x3243df802901de 0x2f43d580250022) (w 0xbc0a840f981e6 0x15dc23788f101f2 0x3243df80290a5a 0xa8c16f40f9804a))) (q (q (w 0x23c407c86cd0ca6 0xa4296857708de 0x9400880c90f7e 0x1a8c53a830881f3) (w 0x1c00586a50d5a 0x14b42bb846f01f2 0x3243df802901de 0x326012801101e6)) (q (w 0x3243f580d90f55 0x3cc06280bd0052 0x1eac3f88c248053 0x29d412940c98716) (w 0x1a9419b86b10d46 0x20406480070016 0x5ac18780c7016a 0xa4532844504f6)))) (q (q (q (w 0x9400880bd01e6 0xa60fb80c50a5a 0x278c0728b33014d 0xa60fb802912c6) (w 0x2066208c530789 0x29e37d809f0bb5 0x210205ac0031635 0x24bc06d8c9f070a)) (q (w 0x309c1588230818b 0x346c0c281f48193 0x3664718599030e 0x179a077c1750f95) (w 0x3ce2ef85f1012e 0x82207cc08f0c21 0x105408888e30f76 0x45650a83c28213))) (q (w 0x1d7206cc11101b1 0x1d6a08dc2e505c6 0xd0c1bd41298a56 0x304136884a825f) (w 0x2a3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,516155),(2,1026919682631073927),(4,1139547611097399374),(6,80274013601808),(8,1572993),(9,14362820694),(13,12416393279),(14,5030634340138847922045896944132236),(15,71939646596776410226475208),(17,14362001441),(18,193),(19,11677450286),(20,139103321940141),(21,133605495595214),(23,16241320050),(24,67078129041470),(27,9150666050923337351265),(33,4722915986902954262575),(35,76473745672688416541237442),(36,8892357587951122882713),(37,14027128969),(38,107212048482320),(41,132506252288153),(45,136351992299640),(46,828761847775830152),(47,8486497688185728516296),(48,1458299),(49,9335174031210079502548),(50,576527830432464974),(55,118759403757704),(57,9335065932722649694272),(58,1761343),(61,8928800659505587011646),(64,1117024664621424808),(66,1085494517749383337),(67,133053390569607),(68,14497112150),(72,71939646596776410226499790),(74,72543445311136153897451552),(77,8855274860648692310059),(80,8264789916149141086255),(81,8929260077801043804294),(82,106663836270726),(83,9150593946049359388705),(84,106664641577094),(85,15234908294),(86,1094501717474140307),(87,106663970488454),(88,106664238923910),(89,106664775794822),(90,1094501167718318227),(96,1990843),(98,62265435742893121473282080),(99,16779190447),(100,1121528813870227632),(101,1040455770481967273),(102,16711491719),(106,1040455773166362759),(108,1139547611231650008),(109,576514084523606048),(111,1013429227600052344),(112,9335137994166656237762),(113,1139534415615557660),(114,133606703325331),(115,9187555036026388283559),(116,1139548161054572717),(117,7711220964601677668431),(119,133606166356115),(121,8265006121922442043416),(123,576525631207882811),(124,8264843959344669401113),(125,11678351531),(126,12483657899),(127,76167935022434130166677536),(128,4243215057748501389391),(129,139103590596722),(130,97867877523591),(132,76473745663672971687362716),(133,75264044954698759489994887),(135,1013428675495010440),(136,1139547611231649965),(138,8412728721890346549405),(141,8301976199303757439023),(147,9335079445720152088721),(148,9261360005271272529984),(149,8265105178570498179094),(150,806203161198420015),(151,544988887064903712),(154,8265006138415116664865),(155,4722915986902954631230),(158,508965585724760081),(160,864776897476436001),(163,1089994267609227360),(165,76473450448213247832686786),(166,131957033328807),(168,963884132261224567),(169,127008761233583),(171,9150422813657874776121),(172,76171182000724101455937568),(174,4722915986902551748670),(176,4722915986902551609391),(178,8265069192108703334433),(179,8412728728488221622417),(182,138546787246155),(183,14832812243),(187,1139547611231699154),(188,1089973376486105234),(189,1089984372406935616),(191,16711999657),(192,12483272827),(193,1139543211977072834),(197,126452830773345),(198,626472924476817994562544238760),(200,1139544312495481045),(201,1135039062525976672),(203,74962366951659658565591218),(207,4612235524110300332091),(208,436899196600541213),(210,508942496047685664),(213,56219662807058773520629792),(214,842258902426329121),(215,76170591209447962200899616),(219,1035926881885814886),(220,563008783400951837),(221,67076384055370),(222,9335079445721628819601),(223,137455262777491),(226,106664977358994),(227,9187573055923462873261),(228,62127709143057),(229,67074236309546),(232,15436726383),(233,1117019161089728528),(238,69821923019667123640688672),(241,105564860956736),(244,508963388580814865),(245,1135020362305347662),(246,1116994970424639603),(247,118210050777151),(248,1135009371148263485),(249,9335178534809303949469),(253,69519876230419213707763783),(254,1080925487179890735),(255,9150666051479267893455),(256,8892357563211104788655),(257,481938492550012945),(258,1116958682245365807),(261,1008859097048940591),(262,76472970819354333613318338),(263,4722861914566005481504),(264,7600923335263932358715),(269,4722659249833994739744),(271,16175194259),(272,9150666051479267565736),(273,1008908577555218479),(274,1130536013192208592),(275,1117019165250486383),(276,123),(277,74962293218737005958660296),(278,75264044999737504878420162),(279,294664187425529203101050404882),(280,1121528813870252208),(285,4722929492202801815581),(288,131953946124400),(290,481928594797756463),(297,4722884457306039967806),(298,9150620994036342464576),(300,60478508884042),(301,1876091),(302,58829979664447),(303,4722911471757045719072),(304,4722915986902551584815),(305,62127776325706),(306,4464643552723061112888),(309,133055337062535),(310,133056410804359),(312,4169401058206027358233),(313,1008889889078911009),(314,136905372786883),(315,9335174029561080225960),(316,9187564043225576104141),(318,139103322112157),(319,596759038582136555364144447682),(320,15369453691),(321,123159127646304),(322,132505715466441),(324,783688461932019761),(325,616566986126441793166587379918),(326,16108011631),(327,14497276039),(328,1008911880117420065),(331,9335174022963675021457),(332,4827785482884358016825210912997544),(334,136904298914002),(335,9187505493130475708561),(336,1121528813870399654),(338,7896071217903967928342),(345,136904298741913),(348,139103322112205),(350,614091105789544548094541627568),(351,130857387704489),(352,60478508884038),(353,60478441734214),(354,563016481593212990),(356,8855365002463449587776),(358,4722803382066581446688),(360,8412728725738234290321),(363,75264524628598619060584605),(364,1130537113307701449),(365,12885418031),(366,67707741969669577639665727),(368,76473782579687914745897165),(372,6419984899992422236206),(374,8892357580805304238225),(375,1139547610023633080),(376,123709555286161),(377,1080987069696835665),(383,5756032738067560767504),(384,133605092876435),(389,136905574064281),(390,133055135768722),(392,549504033309073455),(393,9335137999663073304749),(394,133605160050835),(395,1135030265225379936),(396,4243233078744281964594),(397,72846562295391919676080304),(398,8485961684503054647343),(399,130855843946574),(400,12885426239),(401,1139536614236209266),(403,131956832059503),(406,16712097973),(407,4612235524110300332094),(409,1035946125621051539),(410,127008023109721),(411,14497276099),(413,1040455773099507887),(420,136904701403248),(421,7084045179092720017472),(422,136354877857898),(425,549489738181656650),(429,9335174030110903435477),(430,5050916748227246654317405447618592),(432,639039),(438,1026944424528715921),(439,576523981604839483),(441,8264690836957003472943),(444,563014832191529022),(448,1121524414750015673),(452,619043468453849145890413445149),(459,4612217505313005887550),(460,38690238395622304749420587),(462,4722884455656503885871),(465,436899197137412125),(466,702645114417717281),(467,7969961780838795010122),(469,136904567431383),(473,133606166454407),(474,9335174022963675128002),(476,576514084792041504),(477,4722915988552020713534),(486,9150666055327893569670),(488,1982691),(489,1884387),(492,1121528813870252205),(498,43525941669562376266309664),(502,139103724593327),(504,133054732320879),(506,1071984270166769799),(507,549502382632558679),(513,864741161536413760),(522,139104530219189),(527,9150188608887213006881),(536,1139540462862344379),(537,9187564043226247192749),(540,8744238626131537256495),(550,626472622208523625060424384684),(571,1076487318964682899),(572,7084198295981418356761),(573,136355683942519),(578,495452589698703434),(591,1116958684795871261),(602,1126033512673763475),(611,130855844044995),(613,123157785567328),(614,1117019166458437728),(624,131953945788528),(626,1135041812513841332),(627,864787345521254433),(635,37783396511001936975593504),(651,123155839500384),(655,4243233078744013488178),(659,105565599522880),(667,316950433490470862504117895225),(668,117659489419350),(675,8855450582408893153424),(690,309521584218150399996185763872),(696,8855121781696299016225),(697,576527830432464958),(711,36876480744838482845556778),(714,549502382565417034),(717,126453636186214),(718,5132038959006451269743379106881740),(722,133050705952882),(723,131951194325104),(724,138553901154415),(725,85771705958428),(730,133605160050901),(731,136349240836216),(732,9798991978),(735,136355079839911),(739,562985691509096496),(752,83572682702872),(768,16040878255),(784,1121530463808970936),(785,13356171399),(786,38690090632493787752112145),(787,102264380375098),(788,105562915258432),(789,4612167953620597694493),(791,113259496652878),(793,963869287847886934),(794,9798991962),(795,123155101302880),(797,5132046386344455527119172654457026),(798,614090803816416128957951393926),(799,4722659247634904195089),(800,563003285842886688),(802,1135006073687965820),(805,133055471313042),(811,16712007861),(815,1080969475363045439),(820,1035951073422860384),(823,9224466538023232061587),(826,133055068455078),(848,495431696293117969),(872,1121528813870096557),(917,864786795631353905),(922,131956831797359),(923,4722659247634904252433),(924,14429863999),(926,5387097861541171830809),(927,508960090113040416),(928,563017027993165866),(929,12550455324),(931,4612231017210124443673),(933,614090803816416130059610947782),(934,126457662529583),(936,8855301932278463569979),(938,105565599940671),(939,1523835),(940,136354878636151),(942,1080969473349263407),(944,102266258858047),(945,1094481374629748870),(947,72542411870136806203064367),(949,1130536013192077488),(950,14430118089),(952,16242106503),(953,72846267160992591470190726),(956,127558852821167),(957,68311392898444387619962926),(959,132506252411087),(960,117657543163990),(961,1117024664419229808),(962,4722659249834732945440),(966,16912957563),(972,138548264091772),(973,102265118572602),(974,1008911879848984609),(977,1040449725382910154),(979,102264380375163),(980,9335079445721024839833),(981,9335079445721964413122),(982,1761464),(986,16778911919),(987,8412728724089973891266),(990,7822338331541016559750),(991,16107815023),(992,139105000005852),(993,1135043459901522039),(995,864776896872423488),(997,15503605935),(998,14161477779),(1002,563016481593065532),(1003,139105000005820),(1004,614090803336724210853124178064),(1005,1117010367815278650),(1007,105562109378618),(1008,16980492475),(1009,137455262802098),(1010,67076384055378),(1011,12550455386),(1013,1761475),(1014,1117025761380720704),(1015,1089988770453708864),(1016,8892357587952331268290),(1020,76473745654665222408388792),(1021,9298280537558256320614),(1035,589328375773548755368344617158),(1040,15503737016),(1044,8486340029205837258813),(1047,9297942725251046023214),(1048,130857387450534),(1050,95667310608430),(1051,13020315782),(1052,14429601926),(1058,118761685950611),(1060,10537279594),(1061,133056343752823),(1063,16711983288),(1064,12550865043),(1066,16107552879),(1067,6862891440529069260833),(1068,123152752181295),(1069,123156980162656),(1070,138553498763357),(1071,9298086840439994277935),(1072,3948067152569081397327),(1074,76169927342866526766587951),(1075,12483526791),(1076,7084382987553988771984),(1080,74961887021007882399752251),(1082,50583642390587),(1083,4058765615465050267686),(1084,4722659249284238778385),(1085,136354878759031),(1087,576527830432464955),(1088,1085498366039531569),(1089,6641602578034282856495),(1090,864786796167815192),(1091,38690238436167345779466269),(1094,977343248056573984),(1097,9298239979325233831994),(1098,8892357580805304344770),(1099,623997044324460250020454170818),(1103,1139548160517701813),(1104,58830046847055),(1106,68725987041354),(1108,139103590383803),(1109,9298239982623768707131),(1113,648567828726947869),(1115,132506655146153),(1117,7084252354570109820987),(1118,8892357587952868188354),(1119,1035946125889749176),(1121,105562914799680),(1122,3947959051882494025745),(1125,8412728726839155589314),(1127,1008885488482263073),(1129,9187505493132019597506),(1130,37783433413511580656353362),(1131,1360019),(1132,1116998273120706712),(1134,7084387452663326171179),(1135,1117019165250478158),(1138,9187577558973267247304),(1141,1085491219147604166),(1142,1597526),(1143,864776896872398881),(1144,1982587),(1145,126455783997574),(1150,4722803382616336891921),(1152,554640663541551467771298537504),(1153,1126033512673812693),(1154,8265069192107898028065),(1155,864770299802632225),(1156,9298280542513307254996),(1157,8264798944239116623897),(1158,16308986022),(1160,123159127523420),(1161,864774697849143329),(1163,11946737721),(1165,15436464275),(1168,15101296841),(1169,1139548160516661309),(1170,113262583472192),(1171,702645110793838625),(1174,1035941176878686272),(1175,576514084792107040),(1178,1094473127419191359),(1180,14429692049),(1181,67707557569739948162424879),(1184,133605831098555),(1185,1117019164310954048),(1186,123709823754385),(1192,9224471048769685340372),(1196,8412728726838417309849),(1199,16912449659),(1203,127008023134415),(1206,900821639964467334),(1210,134156727894203),(1216,562999985160208413),(1222,1135039612752437449),(1224,11342651527),(1226,16308986040),(1227,549497982438301743),(1228,9187577559523492823249),(1234,16980533486),(1235,1135039612752502985),(1236,4612122903329330552849),(1237,1044962122311327951),(1238,16308961427),(1239,481935193277063238),(1244,481935743771074619),(1245,136905574113449),(1246,616567892894588977933727752392),(1259,1121530463808970968),(1280,9335178533709792370861),(1281,131955220668463),(1283,15101239504),(1284,12349464745),(1292,4722803380417381130272),(1301,76473782494109624274878620),(1308,4722897966455654572094),(1310,16779190503),(1312,1071971074416672966),(1314,1126033512673779925),(1315,4611978784841914384401),(1324,127008090284239),(1325,9187573055923462799573),(1326,9335178533709792256157),(1329,481939042305957930),(1331,127006613635218),(1332,1008911881324986431),(1335,4888650045273050160951217225138208),(1337,119311374639250),(1338,864786795765743679),(1341,127008023134343),(1346,4722929486155488034848),(1349,123709823770769),(1354,16711540905),(1370,1089998668676251814),(1373,14430126215),(1374,9224218816401005461676),(1381,1134986277444886544),(1382,9335174029561080512725),(1386,1085494518957662409),(1392,1117010364996706320),(1395,623997044361407791257462661287),(1396,9150548933144977547322),(1397,1071983720075436198),(1400,1507475),(1402,9150598488137800417432),(1403,8375371309098996416554),(1405,508960090381475872),(1408,9335178535360469369037),(1409,133053390569618),(1410,133056410632327),(1411,616566986126356214876518875309),(1412,9187505488733838868674),(1420,9150548929847785488503),(1422,139104932921525),(1429,35667554925223303646330918),(1431,71939609680763667063554182),(1433,16308985991),(1434,1035946125889749126),(1437,4612194960923368357905),(1438,15503655087),(1441,1040455773166624934),(1444,8929260061855977717894),(1447,15369437304),(1448,125908511481958),(1449,35667554925223303713710118),(1452,481918149437308975),(1453,1089997566144528530),(1456,4612231017210392879133),(1459,68917073748281311054282909),(1466,68917073748281861346967709),(1471,14429937839),(1473,38689795484596856615796783),(1476,11745247248),(1477,98967590600794),(1478,102264246067216),(1480,4243188036150669860893),(1484,837768498281513018),(1491,864790096045736000),(1492,11946811527),(1494,105564861513792),(1497,864749957629435968),(1498,106664776032402),(1502,8892204438074592379026),(1503,124806650757288),(1504,1026923531391565992),(1510,1026919682631073959),(1512,1071958978312134825),(1519,138548934877277),(1520,123154295685178),(1521,121510397894802),(1525,14429937798),(1527,9187519004480523329721),(1528,7084360467906450227263),(1530,14429601937),(1532,14429921343),(1533,1080990368768385136),(1534,4612231017210325721117),(1536,16175194339),(1540,1116978477884440669),(1543,9335178504020361101482),(1544,36876296268389995665547306),(1546,138553566240924),(1550,8412728724089973784721),(1558,74962293209714411527602344),(1560,436899747295928345),(1572,355820107844632593),(1574,118757524668479),(1576,4612194984015663161404),(1578,106664977121414),(1583,4612194984015327404061),(1586,9798991958),(1587,14497276051),(1590,842269348793991231),(1591,16779108527),(1592,8412728725739174199490),(1594,1121528813870317752),(1595,1008925627905581208),(1596,562985691509030944),(1597,517963990832963654),(1598,136355684073591),(1599,4501419935184466886730),(1601,495431696360267818),(1602,58829979648079),(1603,508942495779250208),(1606,1089973376150290567),(1608,4722803382617142657056),(1610,8412557571908487667847),(1614,9298086833846011830353),(1616,15906324651),(1617,8781717634463827353766),(1622,4612231017210392829981),(1623,132507124932784),(1627,16308813971),(1628,1094480274312708160),(1629,355818458644340778),(1631,7084252339176946802713),(1632,74962256325246109491724454),(1634,4722659249834531618863),(1635,1026921881654329491),(1636,837755300987248698),(1638,1040456870799016108),(1642,9298280542513306992820),(1643,810742502202146832),(1644,9261355523119974400175),(1645,136904432885932),(1646,136904298914000),(1647,810742502202212376),(1652,927840490828922958),(1653,15435948079),(1656,58827831902255),(1662,1008919573410086987),(1664,7969894260933338988678),(1668,12483256435),(1669,1008892088236949597),(1673,1117025762320244814),(1677,16711983320),(1680,13825335343),(1686,106665178759343),(1689,21270183535853054407751550019735879728),(1691,833228057832972320),(1693,8781690634858846077094),(1700,123709555335313),(1704,114906146496591),(1705,9224466535823403532434),(1712,3578961118364319481888),(1718,9187564041576979857602),(1720,121510330310792),(1723,8412728728487013326993),(1724,1085469777194246313),(1727,4612194960923368480800),(1728,4169401059855294529565),(1729,810742502202245148),(1732,37783101309053013278023727),(1733,138545579434077),(1737,9187505493131415535773),(1743,864793391291850816),(1746,132506252443793),(1752,98414478458939),(1756,1116994970222714923),(1764,1080966172666880043),(1765,126458199466090),(1767,126451824091242),(1769,1117010369157455950),(1774,102264782938136),(1784,126458199466074),(1785,1135033564296872055),(1786,136353804116058),(1787,1117010365802012700),(1790,1117024663345487984),(1794,131953878589552),(1798,4612194978517702271008),(1807,1117019163908300858),(1813,1080990362393010288),(1814,138554707394746),(1816,1089997567486255182),(1833,1035945572509343772),(1841,13020627090),(1844,16309043384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc20b5c0c104d9 0x3041b08ceb11e2 0x54415d8361004e 0x32320a8c03d02d6) (w 0x69c02e416b8006 0x22c089855680bb 0x3a4104408b840e 0x15c6a941138aa6)) (q (w 0xf120c2c1731282 0x25620c3cd1b06da 0x7661e28d77056e 0x33020fac7d50c3d) (w 0xf020fbc40701da 0x26e438d42078056 0x2efc150424f8d02 0xd442da4267979a))) (q (q (w 0x169c6bf862884db 0x18ac2de427b8f32 0x1d1c33142878b9a 0xe1c1a942958bc6) (w 0x146c32e86030536 0x54c00b8b2e8547 0x1f2c25b8576854f 0x1d52154c46f07a2)) (q (w 0x1f441a42b1921a 0x1d5433082b101ae 0x612154c2db0552 0x19840b9852f0e72) (w 0xcea158c2db0eaa 0x2cf215bc3610576 0x34c15382df97f2 0xaa415882a788de)))) (q (q (q (w 0xa9a154c3610576 0xd82153c3610576 0xb6c32882fd0546 0xa52151c2a9054e) (w 0x19541a0835706b2 0x146c14d8203074e 0x180c1c3832106c2 0x2fd42e0865d05b6)) (q (w 0x1d541518bf910a2 0xf4415482db054e 0xa9a101c2a90932 0xe4055429587a2) (w 0xa5465b82b70547 0x1d52153c2df01a6 0x80c15382a980f2 0x401c86268407))) (q (q (w 0x31b2153c07900ee 0x16e215bc19b01a2 0x166c3c085a50632 0x243415b816302e2) (w 0xe40f7820318da 0x19ec45083608407 0x410182a71992 0xa9e1e982b08407)) (q (w 0x198449a852f0711 0xc8441786030ac2 0xb6c10185330eaa 0xfdc03a86508563) (w 0x146c30183870562 0x80c154820305b6 0x15f45424203804a 0xac610185728553))))) (q (q (q (q (w 0xb6c33080390b49 0x198216fc055004a 0x433f82db056e 0x1ec16fc02505be) (w 0x274312407b8022 0xc2618d83c285cb 0x1c6422f88f100f5 0xfc203dc0250cc2)) (q (w 0x7846d8430f807e 0xf6420e80908633 0xbc18785728637 0x44478807b05be) (w 0x110c115402f804a 0xb1c616407b8486 0x34c0fb815315d6 0x15ca115cb3d08de))) (q (q (w 0xc84008822b124a 0x9432483d111e2 0x1a1c5d982c28457 0x19240a982510d26) (w 0x4dc3bd42c7804a 0xc84008822b09ea 0xf44478869307c6 0x2d0c1634137804a)) (q (w 0x328c09b85690fde 0xf4415f80d3024a 0x754012864908de 0x49601286490f96) (w 0x1a542e281c903c5 0x5f45d382010286 0x4c40658b3d0f96 0xf440a98251024a)))) (q (q (q (w 0x192423780d30d1e 0x9465c40cb804a 0x9432480d30196 0x4961498af68197) (w 0x19209bc75d19e1 0x160427585f708b6 0x17cc2f5863b0bf2 0x17d41ab85fd0bd2)) (q (w 0x146419740658452 0x116c1b080650bfe 0x17f42fa84eb0bee 0xb142ff406586ae) (w 0xf4445e81fe8287 0x1e8c15583570932 0x17ac1a787b700ca 0x7262f985e91196))) (q (q (w 0x17ac056803b0bc1 0x19603281c9005e 0x14b42ff82030bdd 0x2212056c0010bca) (w 0x7260568c6f004a 0x16ea0eac2d504c5 0x17cc14d81d502ce 0xd3c3d585ef0bd2)) (q (w 0x15dc23385f90bee 0xd542f985e900ca 0x75622e82c482cf 0xbc1d980e50bc1) (w 0x15dc0b385ff03aa 0x17dc03283570bfa 0x50c01740e58392 0x17f4072852f0a5a)))))) (q (q (q (q (q (w 0x1942fb845d06ae 0x13a407b40e58392 0xd5c2fe852b005e 0x19407285e508ba) (w 0x50e01280110bee 0x178c07a813b1975 0x3942f281c918de 0x942f385f700ca)) (q (w 0x108466f41678286 0x155444f848f0626 0x17e423387f10886 0xd543d5814302ce) (w 0xd3c2f985e91196 0x59e1c381ba8287 0xd540b381150bbd 0x17bc14d80e51bba))) (q (q (w 0x50c2ff85f700ca 0x17cc2f4834f0fe2 0x5762bc815c82cf 0x32c0f0813f1a65) (w 0xb442dd813d02ba 0x17e421f823b0bbe 0x50c2ff857902ce 0x3942f28ddd0bde)) (q (w 0xd5c2fe85e90be6 0x3960e480650bee 0x15ca0a1c4e906f1 0x1942fb845d0452) (w 0x17f42fc858109d6 0x57607285f506ae 0x17942bb81ef08e5 0xaec0ae8001015a)))) (q (q (q (w 0x17920aec0e500ca 0x17dc22e8ddd033e 0x3942fa84eb00ca 0x52c2ff83570bfa) (w 0x17cc2f4815d06aa 0x59e44285728297 0x11ac21882290022 0xd543d5807b0886)) (q (w 0x1942fb845d1196 0x17f407285f509d6 0xd3c0ae87f106ae 0x1ee0a585f30bd2) (w 0x17d4275845d02cd 0x17fc2bc85f70a32 0x2b42b9414b8bfa 0x13ac22e814b018e))) (q (q (w 0x15e42fb85190bea 0x19401285fd0bfe 0xd5c03d815d01ca 0x1ee103802e80cb) (w 0x1941478c670bc1 0xabc3b682f8815b 0x72c10a811c8297 0xb403b85e082bb)) (q (w 0x3ce139821301e6 0x59e07980250bcd 0x67e070820d1179 0xba008c0250021) (w 0x126471641bb8a5e 0x33a45318b8a8393 0x8d4475869e83ab 0x269401741e38466))))) (q (q (q (q (w 0x81e45486768403 0x23c2109c0110561 0x18600180610ec6 0xba10ac0111471) (w 0xe3c2ce40b5816a 0x8d607985e68457 0x199a131c2030d05 0x445c142939156)) (q (w 0xabe17e88d48557 0x5e207bc01101ed 0x12fc01741798932 0xb1e260802e8563) (w 0xf42168c4c3005d 0x12c401742df8932 0xc3e25d802e85f3 0xba189c4b7005d))) (q (q (w 0x4410e43298952 0x85e0088216843b 0x36a186c4990619 0x4449740db8022) (w 0xcc6295802e865f 0xba1a7c4d1005d 0xc1c01743038606 0xd4e259802e860f)) (q (w 0xba1aac4b9005d 0x4429d43678956 0xdd600883b886db 0xba1bbc4990a61) (w 0x134c017417382e6 0x5d60ba802e86f7 0x1e1210cc0110431 0x12643f6437d8022)))) (q (q (q (w 0xe2e24c89088713 0x28621c6c941005d 0x243401743958022 0x6460c8802e8737) (w 0x221a1cfca5b005d 0x26b401743a78022 0xeb6008887e8753 0x8ea1d9c903005d)) (q (w 0x1264582423b8022 0xee64a8802e876f 0xdba18ac315005d 0x2914017436f8022) (w 0xb6616c802e877b 0x2d221e7c0111921 0x126458143d18932 0xf5e008887887ab))) (q (q (w 0x33121f5c49916b5 0x265401743ef8022 0xfce4ba802e87e3 0x11321fcc49919b1) (w 0x441cc43fb8932 0xff620a802e8733 0xe721ffc49915cd 0x4439b439d8022)) (q (w 0x101e24c847a880b 0x212a10dc0110435 0x441dd440b8932 0x104624c8c7c8777) (w 0x344a209c4991c61 0x39a401744158932 0x51e24c8146882f 0xda20cc66f005d))))))) (q (q (q (q (q (q (w 0x12d401740378022 0x65e0cb802e8837 0x19d2210c4990ee1 0x126413544238932) (w 0x28e24c80a284d7 0x7720dfc1bf005d 0x4447e41dd8022 0xae015802e884f)) (q (w 0xb82043c499010d 0x4416642e18932 0x94e0088252859b 0x83a215c4991569) (w 0x18c017420f8022 0x5de0bb802e80c7 0x1392216c0110c7d 0x4412f442f8932))) (q (q (w 0x3fe00880fe84bf 0x23c2060c0c1005d 0x126466a44318932 0x71e0e3802e886b) (w 0xba21bc4990c95 0x1f8c01744419666 0xcb6196802e8893 0x312088c111005d)) (q (w 0x12640bd40c58022 0x7ce0f9802e82f7 0x9820c6c18d005d 0xc0401742618022) (w 0xa5624c82948603 0x10a172c01105c9 0x4a401740438022 0x5ae24c816a8253)))) (q (q (q (w 0x58206cc0d9005d 0x3bc01741618022 0x426084802e81df 0xba136c26d005d) (w 0x32dc0174185830a 0x460088536805f 0x11e2225c7510cf9 0x1843ab444d813a)) (q (w 0x13bc01840618016 0x13bc05a86ce889f 0x2f8222ac6f309e6 0x1543e5445d8006) (w 0xeb222ac03f08aa 0xfc22e84550506 0x1dc148406180c2 0xc3222ac0350507))) (q (q (w 0x127c37d445d8a8e 0x1b9c101871c88f3 0x7941cc81ca88f7 0xc20f2c51d070e) (w 0xd8401843998862 0x1b9223ec41303a2 0x145421e8c110b1e 0x145423e81d101e2)) (q (w 0x14b423d803081e3 0x3c428a81d11b9e 0x10f407b867a887b 0x3c60e880f11b9e) (w 0x10f62b7845f004d 0x199401382030ca5 0x3ec0eb87ca88f7 0x3c608380f101fa))))) (q (q (q (q (w 0x3f600082630ce1 0x3c607881bb1941 0x1a4c343862b0c0d 0x98e10a869283af) (w 0x3c4083803f01f5 0x2de05b827681e3 0xe62079c09d01e5 0x13c407b40fb89e2)) (q (w 0x8b45b383c0820f 0x14b4500422d9b26 0x29e053869884ef 0x149c265809f1719) (w 0x38e071855688fb 0x199c30280970ce5 0x182404785e888ff 0x11e430e44818d0a))) (q (q (w 0x35c2097c375025e 0x1c6192807112da 0x4ae152809d0255 0x10c41a283f70dc1) (w 0xe4c1bf802302ce 0xe4c01281670256 0x244c13186868257 0xec22a8628854b)) (q (w 0xa96278809d054a 0x40437983b70a2d 0x1a3413980350d76 0x4ac03482a50dc2) (w 0x8c0b381350002 0x1a603c8393004a 0x1dc095c02d0c51 0x8d4346844d026b)))) (q (q (q (w 0x24e413941678726 0xe4c034802502ce 0x3e604e80f880d3 0x8d407c8cbf0d19) (w 0x59e190826281f3 0x101c0b380350d0d 0x171417888d31196 0x179c039868b011a)) (q (w 0xe3c240868f0c0e 0x184a039c06901f2 0x94a0b3c5f3011e 0x182c301846505b6) (w 0x94a131c0350066 0x17ac44285e308ca 0xd40198263011e 0x6f446583a50046))) (q (q (w 0x1cc1d28167124e 0x1a424080f9071e 0x98437a4069804a 0x335c0498d8280e7) (w 0x4ac3954263974e 0x1872095c1170276 0x1a4a152c5db0126 0x2eb432484650696)) (q (w 0x230c01685c505aa 0x119c14542f18c52 0xe0c04f869a8517 0x18da192c9071596) (w 0x7a1a2c03909ce 0x18a200fc24707ba 0xd2e0068637013e 0x99a00fc3db003d)))))) (q (q (q (q (q (w 0x51463a89d70312 0x336c14c438f8292 0xa6600f81b30352 0x10ac1a3825105d1) (w 0x6cc06780ed0cc6 0x9c00d88850ca2 0x35c53a40ed804a 0x3b45e0807d0336)) (q (w 0x33340128659004e 0x18ba076c3ed0cb2 0x1f9c2ca85b90536 0xc2174c43100fa) (w 0xb7c19d43ed88a6 0x3b6076847b007e 0x10ae0f888bb0d35 0x31fa226c2530c65))) (q (q (w 0x1c2c29687c106fe 0x1b8c10182fd0536 0xfcc0f786330e02 0x159c1b08bf10cee) (w 0x2e41f083db0002 0x1afa0f7c0bd017e 0x1c0429687b5042a 0x80c10986448407)) (q (w 0x1c040db840b08b6 0x2e405f8b7f0ef2 0x10c437183dd017a 0x80e1ed83e107e6) (w 0x7bc101839d004d 0x2e405f80bd0c66 0x1c041ed83e107e6 0x1c2406f838a8427)))) (q (q (q (w 0x1f541ee824d0496 0x1e4309838703ce 0x2e45d386450426 0xfcc37180bd017e) (w 0x22fa0f3c3db07c2 0x17c21b83590382 0x1c0c23384690666 0x91c27a84e90086)) (q (w 0xfcc21880bf0172 0x7bc101802707b6 0x14b41f085770f82 0x37c68d405f83ce) (w 0x1134125805f0e12 0x79c296857708a2 0x2e41f083db07e6 0x1b8c0f780bd017e))) (q (q (w 0x335c01687bc80bf 0x8640b3809900ee 0x1aa4126824b048e 0x2f405f80b9174e) (w 0xf8418585f303de 0x1c2a0b3c84f033a 0x76c0f081df01c6 0x38e1ef83e1048e)) (q (w 0x2e9c02f867702ce 0x59e05c80bf017a 0x1afc00f81fb135d 0xf7424782e30596) (w 0x2fc05e863307be 0xde4381401f8172 0x19142ba8701003e 0xf841ed81030772))))) (q (q (q (q (w 0x2e437181ef049a 0x94a081c0bd017e 0x7bc00f870308a6 0x2c6408186330dc6) (w 0x59c05f80b9017a 0x1f041c98208803f 0x2f41f080bf0aa2 0x119c37f41c187be)) (q (w 0x50c15787030796 0x7c2ba81c10c8a 0x40c31986e303de 0x2fc05c80bd1632) (w 0x17c14081670e12 0x40e0f78030803f 0x1c020a1c7790dfd 0x2d4435f401f803e))) (q (q (w 0x7bc018846508c6 0x1c0422d803082cf 0x59c0138779036e 0x2e40f783dd07b6) (w 0x57a0b3c0bd017e 0x119c0158caf1b4a 0x21ec27489ab0ef2 0x2e41ed83ab0e12)) (q (w 0x7c0b383dd017a 0xfba0e0c05f0502 0x1914380843f0022 0xeac38484e90646) (w 0x2e45d3867701c6 0xa040b380bd017e 0x26ac0e0870300be 0xf743bc8027003e)))) (q (q (q (w 0x88414481ef07b6 0x70438183ab10f6 0x17c140801f02ce 0x2fc05c8ba707b6) (w 0x1c02008c1ef017a 0xd6419c401f88b6 0x38e12d810280bf 0x53c154809f0ba1)) (q (w 0x11ac2478caf0596 0x1bc45d383df07ba 0x2f405c86450022 0x1c0204fc6e3017e) (w 0x3cc3204103887a 0x2d3c1c581b50682 0x40c07184e90e12 0x1bc45d383dd049a))) (q (q (w 0x2f405c86450022 0xfcc04f86e3017e 0x26e20b3c3e107b6 0x1b8c38081c18706) (w 0x2e432280110de2 0x11220f3c0bf017a 0x2e45d381e1025a 0x1afa096c0bd017e)) (q (w 0x32bc0af82e703ce 0x19dc1ef83dd091e 0x27c05e80b902ce 0x4b6096867683cf) (w 0x4b40eac3cb03a9 0x11a438081b701ea 0x9c0f3857508ce 0x19140b38677013e)))))))) (q (q (q (q (q (q (q (w 0x7bc05e80bf0172 0x11a40ea81b6813f 0x2f405c80bf08ce 0x17cc04e821a825b) (w 0x13a43848b4f036a 0x4b4657813301c6 0x2e9c013870101ea 0x7bc05e80bf0172)) (q (w 0x1b4a096c0110de2 0xc427884ef16a2 0x123c657814f05ee 0x92c123812d08d6) (w 0x440f783df07ba 0xe5435f412d84b6 0x6d45a8834100d2 0x2d3c36986ff13ae))) (q (q (w 0x13a427884ef0e12 0x894165803107c2 0x4b40ed85570fae 0x7bc1ef83dd07c2) (w 0x27c12d80110de2 0x59e5ac8700825b 0x58c0ed80c7004e 0x4b419884490fae)) (q (w 0x28aa096c09f03de 0x19dc103852d03f2 0x44126824b025a 0x50c081409f813e) (w 0x27c1ee83db003e 0x1f5c0ed8166803f 0x58c33b81ef004e 0xee204fc3310892)))) (q (q (q (w 0xf841ed84710646 0x80404f8331049a 0x116427880e2813f 0x7bc013801f0e06) (w 0x27c07b86768207 0x7c381870108a6 0x4b6277814281ef 0x27c1ee83db01ee)) (q (w 0xd04079873e81ef 0x2d4468d81b50d7e 0x13a42778709169e 0x2f405f80b9174e) (w 0x7c38180110de2 0x3dc08186d301c6 0x1c0c04f870108a6 0xf6c096409f803e))) (q (q (w 0x314437140e387ba 0x7c38180110de2 0x2e9c04f864503c2 0x19dc05e80bf0172) (w 0x1e4309409f8e02 0x2fc05c8ba7012e 0x27c00886f1017a 0xf8469b850e81e7)) (q (w 0x2fc05c8ba707ba 0x223400f8703017a 0x1bfc4d586bf01e6 0x13c427787090da6) (w 0xf841ed83f309d2 0x27c00886f107ba 0x7bc013801f0e06 0x4407183f28023))))) (q (q (q (q (w 0x4604f83e107b6 0x96c0f783ed0e01 0x94008801f0e06 0x10ac0f886668023) (w 0x27e63c87c2803f 0x1dca05cc30d0055 0x443d440bd8022 0x38e00887aa817f)) (q (w 0x232a079c011102d 0x443a540f78022 0x4b600887f08207 0x234a0a1c0111379) (w 0x444ac41678022 0x160088004836f 0x2c220eac011112d 0x4445e41db8022))) (q (q (w 0x7be0088c1c83cf 0x2f020f8c0111129 0x4466341f98022 0x80e0088c9483f7) (w 0x832103c0111b25 0x445ba42098022 0x84e00882ec841b 0x3820dec0110379)) (q (w 0x4402440e18022 0x8560088c708093 0x2f32093c011024d 0x441da421b8022) (w 0x42e008810a848f 0x9fa0c6c0110319 0x4414f424b8022 0x96e0088266849b)))) (q (q (q (w 0x35b208ac0110229 0x440ec42678022 0x67e008819e83b3 0xb5a13fc011052d) (w 0x4411542818022 0x8b6008822c8457 0x362008c011071d 0x662144c34106fe)) (q (w 0x80e05d81a90406 0x9e613c81db14b1 0xefa14bc1df06f9 0x2c040ed429f8456) (w 0xb5e1a7833101b2 0x1a6a176c139041d 0xf9c43b430b8402 0xac16b430d8586))) (q (q (w 0xc84186843a85af 0x119414d80f50d22 0x248c4cb430d8a52 0xa6c198852910ea) (w 0x10e415d81d70d36 0x10940d9843483af 0x33606680048647 0x19f20bdc17b0d11)) (q (w 0x251407b42418482 0x1dc016879886fb 0x94120865e8707 0x5bc0bb42418002) (w 0xa5410041118222 0x94190876108de 0x19c417e825c82df 0x5bc33d83d30222)))))) (q (q (q (q (q (w 0x403a80131732 0x6a40fd8bb48223 0xc843b081110176 0x2ee01280010cd6) (w 0x1d41a08c4d15d1 0x1d8401c862700a2 0x44601280010642 0x8041988601037d)) (q (w 0x1f2c33c81110202 0xd8401c862700aa 0x1d400983210ec2 0x407e8671004a) (w 0x99205dc0fd0176 0x15ac000868102ae 0x18a07ec0250642 0x282405d41118322))) (q (q (w 0x55e01283210ec2 0x1d8423780fd0cf1 0x6cc0d88ae90642 0x2fe400080bb004a) (w 0x1d8405d824117a2 0x60ab80250642 0x1d840008d7902ad 0x605d80250642)) (q (w 0x1934000817114cd 0xa540ca802505b6 0x197205dc00107e2 0x95c2b7856b1656) (w 0xb6c32d80750ca2 0x30c1b080bb004a 0x9415340fd8332 0x1a9207ec0fd0176)))) (q (q (q (w 0x5cc2dc851f05fa 0x1c35186ab02c6 0x1d405d8d2d032a 0x1d600080fd10a2) (w 0xd8400082bb05d1 0x5cc15b40bb8072 0x61205dc0010176 0x1d41f18bf907a6)) (q (w 0x9416d847b0a5a 0x80c06640fd8002 0xd1c0148663019b 0x2fe400082db05ba) (w 0x9403a801b110a 0x11ec32980fd0202 0xb6c1b080bb14ea 0x6e012800100fa))) (q (q (w 0x3b40148b9114d1 0x196c23d86530c06 0x1e403a8bf905b6 0x2ee00d80250002) (w 0xaec055833b0b35 0x1f403a8bf906c2 0x6c05d80390002 0xadc06b865a8177)) (q (w 0x6ec0c280ab0736 0xb6c00d80bb02e6 0x403e807517f2 0x14e4328401b804a) (w 0x416d807d0036 0x603a802517f2 0xc60e8801b8062 0x1d600281f9181d))))) (q (q (q (q (w 0x86205dc7cb004d 0x3b600086950896 0x6a07ec11711e5 0x280c05d4101851a) (w 0x3b205dc001064e 0xc2708077004a 0x3b602a8195033a 0x9c05d8dc902b9)) (q (w 0x24c2eb8033006a 0x19f40cd80c301da 0x9434a86191c0a 0xc270807700aa) (w 0xae410a40558002 0x3b600081208177 0x47208fc001023d 0x4091411d8002))) (q (q (w 0x48e000821c8243 0x8620abc001042d 0x4162415d8002 0x5be0008a6e82c7) (w 0x9a0b8c00106b9 0x41bc40278002 0x6fe0008cba82e7 0xeea0fdc001072d)) (q (w 0x412942178002 0x8760008d608433 0x582021c0010085 0x415541618002) (w 0x94e000844e8483 0x3ea12bc0010731 0x443b40fb8002 0x9763df801a8003)))) (q (q (q (w 0x2f8a0c2c1bb0309 0x116c12940b98172 0x4d601281348377 0x422129c4ef16a5) (w 0xa041334109804a 0x8ae236822a84cb 0xc6a03ac52d00e9 0x13b4157426788ce)) (q (w 0xa36236829e8503 0x259a14ac19d0245 0x6a14fca59086e 0x2fec00d42a789e2) (w 0x175409c83d68557 0x104400d42af8c2e 0xae63ab801a856f 0x29ea162c4650035))) (q (q (w 0x9c216dc3d3061e 0x50c47286fd0682 0x13ac394846b0e46 0xd4c12185770e2a) (w 0x2aec08585ff06aa 0x13ac394826d036a 0xb6c0cc80d50e2a 0x945d480d10d36)) (q (w 0xf601e86cb0d6a 0x1c543fd826f07e9 0x32740b6825881a3 0xe5206ac6cb0706) (w 0xd0437e82730596 0x43419c829d091e 0x1dac1aa864502aa 0x66c2bb81b50366))))))) (q (q (q (q (q (q (w 0x9434d86230cae 0xec136810b0d96 0xce2085c0190d6a 0x66c2bb850706aa) (w 0x42e00c810b0c46 0x17fc61880d517bd 0xd041ab835f0dfa 0x9434d810b067a)) (q (w 0x1b2c23a80d108c2 0xc0c05e40d18076 0x6c27986df067a 0x141c281825305a2) (w 0x14542498491081e 0x16a438a871d018e 0x63c00a80c307a6 0x6cc32281450262))) (q (q (w 0x2c1a05ec46b0352 0xce41b383031332 0x1ad405e844703b6 0x13cc36f846b018e) (w 0x51438a84eb0e52 0x1e642838314817b 0x51405e80f10922 0x34406381b30c8a)) (q (w 0x1ca427986df08d6 0x315205ec71509d6 0x34419680bd0752 0x13cc36f86b508d6) (w 0x2f638a84eb0e52 0x34607683e90581 0x1e6206ac19d02b9 0x6a078c07d0882)))) (q (q (q (w 0x2f64af85a9017a 0x4e434183d70c3d 0x68c216410b8d36 0x12413285ff0e52) (w 0x42e34d86b50216 0xd443a829b0d95 0x42c2ee8da506fe 0x9438e80bd004e)) (q (w 0x2f637780f10d06 0x6a078c3010169 0x348400d410b8e9a 0x4c646e8692821b) (w 0x50e31784570b4d 0x6a0c7c2190f01 0x1e9c1d641a98452 0xa7435942438c4e))) (q (q (w 0x8dc27984eb0f02 0x9b600d82598b36 0x6a138c4610909 0x76c4eb427389d2) (w 0x56c04242c18192 0x56e06180ec810b 0x5f60c4817d058d 0x6260de820906f9)) (q (w 0x6f62eb808d0c31 0x222104c4310219 0x22611f832b01be 0x6a06fc75704b9) (w 0xd64087423f9406 0x241c19287e484bb 0x4e410542c785f6 0xb1c33985cf0d1a))))) (q (q (q (q (w 0x11f401c80271576 0x94016829100f2 0xc0c05c808a8417 0xa3c035800506a6) (w 0x26440cd8abb010e 0xa4403c820b0332 0xb4001802504ba 0x5601d8015001e)) (q (w 0x1bc1ac805d0521 0x3c0168025002a 0x17623e801a802b 0x1ae19e8437067d) (w 0x6f2037c2c51209 0x2b40f381ad05e2 0xec3ce802b00f2 0x1c0018025005a))) (q (q (w 0x9143494087802a 0x22e3ae88c30cce 0x170c2e482450ba9 0x9c3ae808b0132) (w 0xac01c80ad03ce 0x94016803b0f3a 0x21c00a80070006 0x17140468606802b)) (q (w 0x108400a4087874a 0x2bc42008196802b 0xa6c0a0408b91ae 0x119419f82510586) (w 0xcc013803502ca 0x23bc03f80570522 0x75c349408d804a 0x18440ef83728283)))) (q (q (q (w 0x11fc04681978d1a 0x941488033004e 0xd2a0d6c939011b 0x6b4012801500ee) (w 0x21c056408d811a 0x170c04c8666835b 0x19439e8628837b 0xe4403b83c706b2)) (q (w 0x192105c015004a 0x1960128359010e 0xf120d6c0250359 0x82c10a406580ca) (w 0x43a032c7eb00ca 0x26405683590096 0x18a400680b3015e 0x1dc3f58015004a))) (q (q (w 0x15c02f404b80ca 0x23402581ad00fe 0xce41828bf48097 0xf141ac833703de) (w 0xcc013405f86b2 0x6b6317846500cb 0x1a6a105c02b0785 0x199c3038699195a)) (q (w 0x23c0fa861c842b 0xdfc106801f042a 0x9400580bb0786 0x9f43cc40bb86ae) (w 0x6b404781630b56 0x82c05d86290b6e 0x5401283c506ae 0x17e01a805f015a)))))) (q (q (q (q (q (w 0x2bc2d3813b1105 0x18a431380b30162 0x7bc0198027108a 0xcdc17a8015004a) (w 0x3dc0058bf48067 0x23402f82eb0066 0x53c01340338096 0xce11480328097)) (q (w 0x56019801517d5 0x233c04b88490c2d 0xce01283af0d26 0x6a02fc145004d) (w 0x13b400d408d880e 0x2b60ce8240812f 0x3b2057c2bf0441 0x9a04dc1210136))) (q (q (w 0x7c0ae40b383ba 0x5404b80228177 0x3b62188272812f 0x13da07bc3350025) (w 0x5ba090c6cb03d6 0xb8c4758a41055a 0x10340618000828b 0xd0c52c8012829f)) (q (w 0xb7c0ff41638682 0x4fc091416f880e 0x2be05780268247 0x9a09fc153004d) (w 0x33f42ca415388de 0xada0d6c4310dc2 0x5ac01b41dd8862 0x7b60f6801a83d7)))) (q (q (q (w 0x1aac30a80490be9 0x7d6235802683df 0x9c2063c0c7004d 0x44434420b8536) (w 0x99c145823118ea 0x4620e84670122 0xf640428b1d04b5 0xd441ad4085883a)) (q (w 0x119c04282130122 0xc5a042c275083a 0x24642e801f02e2 0x1de20b8c2a70025) (w 0x2a540c6420d85be 0x76c2178338831b 0x5da0edc0c90582 0xb7c042421387a6))) (q (q (w 0xe9c24e8980810b 0x1b0c0f2860a842b 0x1aec22b86f683cb 0x8f411981028443) (w 0x9d413c41038472 0x10f4019885a84bb 0xce01986f484cf 0x1d5c0804271932e)) (q (w 0x1ae40f286ca84e7 0xcbc12f80f683cb 0x97e03b859a81ef 0x19b213cc2d30551) (w 0xa241ba41e583ca 0x2284386427d8e7e 0x52c1e042898dca 0x1ea0a5c35719ba))))) (q (q (q (q (w 0x2ac31e407b86ae 0xe601c80268517 0x9a020c1170081 0x45c0af41498292) (w 0x34e069802682bf 0x9a147c1170e69 0x45c239403f807e 0xb0608b8854855b)) (q (w 0xfaa161c11707a1 0x2ef401342c7822e 0xb6e5d4802685a3 0x9a16ecb89004d) (w 0x31bc01341c5838a 0xbae1fc802685d3 0x9a178c779004d 0x45c20c42fb967a))) (q (q (w 0xc0e08b891a85fb 0x2af2182c1170665 0x1f2c013430f822e 0xc8619d80268637) (w 0x9a151c2a3004d 0x2dfc013406180c2 0xcbe1a28026864b 0x9a077c0ef004d)) (q (w 0x7ac013403d807a 0x836106802683d7 0x9a08bc11704cd 0x5ac013418d831a) (w 0x8e00a8022804f 0x33c20b5c1d10571 0xe144504045808a 0x79e01581e684cf)))) (q (q (q (w 0x174a199c0390b4d 0x19c03281ef0126 0x24c6a485c280cf 0x7be42b860506d6) (w 0x97a19ac36b0efd 0x194148425f8072 0xce6459860e866f 0x1a3219dc0430cf9)) (q (w 0x8b40f7415982b2 0x7be012866b0cce 0xcba19ecd090035 0x6a141c0650506) (w 0xdac1e243438582 0xd16335820710ae 0x185a199c0550665 0x2482049c5d50126))) (q (q (w 0x541d287d90726 0x177404c85fe868f 0x9400f899686a3 0x17e4047861886ab) (w 0xd660b0871a811f 0xc220dec1bd0bc9 0x12e0fa82f50096 0x19b41a280eb0ce1)) (q (w 0x7bc011867b0cf2 0x175404c85f681d7 0x3fc1b2839e868b 0x11d41a482cb03e2) (w 0x2ac05282a081ff 0x342420881008157 0x1bcc10b86fa8203 0x2be16f80ae83e3))))))))) (q (q (q (q (q (q (q (q (w 0x4c210bc17501f9 0xd409b4131804a 0x1d641808838826f 0x1ce11480728693) (w 0x176a050c0a10445 0x6a2111cdb90d42 0xd221adc03f19d6 0xd2601d835b0822)) (q (w 0x95612a818b083d 0x9a43d18125029d 0x3d422f822908da 0xd76021803e824b) (w 0xb7c63d8251029d 0xa7a0a7c45f08da 0x20da1afc96700ae 0xd0c01f436180ee))) (q (q (w 0xd8430b43438452 0x58c1db83cf070a 0x58437386ad0692 0xfc1ac8229007e) (w 0x216400d43598452 0xd66114803f06b2 0xd241ac835f080d 0x131c01d836086b3)) (q (w 0x3dc06d885d0596 0xd2423681630402 0x1d0437e40db86b2 0x1bd434680f50402) (w 0x1ca207bc0250ce6 0x1a646dc82010e82 0x9407b80db0d02 0x8a41a4846d007e)))) (q (q (q (w 0xec41c40db86b2 0x1dc05240f78602 0xf2430382bf1982 0x1a2c34d828117fa) (w 0x40c1db8229004a 0x2a2a0b1c34908da 0x4743ae811b0456 0xb04012813102c6)) (q (w 0x30c0ff8013007e 0xb7c23682bf1982 0x30c19d809b0692 0x36c01f82c11982) (w 0x11b416f82bf0452 0x58433d409b8692 0x586114803f0237 0x1a2c1468341029d))) (q (q (w 0x1a4c092801306ee 0x15dc171803f004a 0x512092c34908da 0x11b413480e50346) (w 0x117c63d86e681cb 0x92452082510036 0xa14072801306e2 0xddc05f828d0682)) (q (w 0x78c2bb8161024a 0xfc15d809b05c6 0xd2411480db08da 0x3964cb86928137) (w 0x117c38e803507c9 0x7c08d80e50036 0xb8c0f189a7022a 0x8a404d82010686))))) (q (q (q (q (w 0x11b401f82bb004a 0x6a204dc0db0692 0xfc04d871b08be 0x39607b80128137) (w 0x46e04d84e909da 0x4ec10080f7013d 0x27e236872102de 0xaf430e8133052d)) (q (w 0xb7c2038ad5022a 0x31e2092c2e30d66 0x784604836d1102 0x3dc16c87c3022a) (w 0xb8c2bb81250402 0x1a0434c86b3013e 0x36c04d85630236 0xd24236803f004a))) (q (q (w 0x943cd847e8137 0x11b403b828a813f 0xd414840db8076 0x20dc173831e8237) (w 0x46c03b834b079a 0x49601d846d0576 0xfc1608229012d 0xd415240978136)) (q (w 0x40c06d80970d32 0xd2404d846d004a 0x16fc1bb802e812f 0x281c079824b106e) (w 0x60c4d385770786 0x25c17181e30efe 0x11b404d803b024a 0x25e15d80250692)))) (q (q (q (w 0x2b3204dc75706b9 0x36206dc331077a 0x18a06cca7317c6 0x11c2ab40db81b6) (w 0x86c22283d90da2 0x3ce130871c808f 0x32606481331905 0x26c38781bb0e2d)) (q (w 0x4ec107409b8eae 0x13bc71586910207 0xfc14780250136 0x36c17e88388137) (w 0x25c01d803f0662 0x9ec01d862681b7 0xec04d83d301b6 0xec10b8025007e))) (q (q (w 0x4a04dc03f0136 0x8041a184f1053e 0x189a06dc09b08da 0xfc06d802504f6) (w 0x4dc34940db8076 0x49601f80250cce 0x259c16f8bef0f99 0x34dc1d4413781ee)) (q (w 0x1d5c092804309e2 0x4dc0098055007e 0x26e04b809b01b6 0xec01f83030585) (w 0x36e04d84690402 0x5fc58e824b008d 0x36c20e82750542 0x24100828505be)))))) (q (q (q (q (q (w 0x25c04d84690576 0x26c23481c88013 0x13cc2cd40478012 0x3dc009803b06b6) (w 0xec01f8217008e 0x9d405540db808e 0x26c06d803b0157 0x3fc1ec40f7812e)) (q (w 0xea401781b30436 0x36c12e801301ee 0x26c0048047065a 0x1cc3394009812e) (w 0x392017c03f0012 0x1bcc01784ef09e6 0x24ec118402f8012 0x30c08e40478266))) (q (q (w 0x1882039c2df0542 0xfbc0ea819d06f6 0x80437e81e10192 0x3d4017804700e6) (w 0x1a9c34686f510b2 0x26c23480090ce6 0x2604b803f004a 0x15dc0af82251b49)) (q (w 0x11b401f802502fe 0xb8c1188433083a 0x26c04b80db0012 0x1dc01a834a8013) (w 0xe92017c03b0236 0x11e11680350566 0x1a4c116824706a9 0x2401781ef0d0a)))) (q (q (q (w 0xfc01280970eae 0xdac0da8d0080e7 0xd402680990bc2 0x1cc023823d0016) (w 0x25c012802f0076 0x54c05740098012 0x28a023c1eb005f 0x9c0048b3500ae)) (q (w 0xbc4211838080e7 0x11c03980d305f6 0x243df817105be 0x34c05140478eae) (w 0x9e004802707aa 0x8840a3817100c2 0x10c023c009008e 0x36e408f40438862))) (q (q (w 0x10c27483890276 0x240238a03004a 0x2411f80468087 0x1d740df40618eae) (w 0x1a2c6c08607026a 0x9400486870262 0x34dc0ca4097808e 0x1ac0a6865702f2)) (q (w 0x34dc578409b87aa 0x11c02180970136 0x4c27880608087 0xdbc38740438086) (w 0x2433e80471406 0xedc2d340618086 0x10e021805500c2 0x1bdc09d8a03041d))))) (q (q (q (q (w 0x94346800900c3 0xda021c0470086 0x25e06580478072 0x1a1c021827d02b1) (w 0x25c01280090592 0xbec15181f6812f 0x11c0a980d301de 0x2dc1e9818c808f)) (q (w 0x19b40d586828137 0xc6401e40af8012 0x26c057883905b6 0x2407882730056) (w 0x10c0238757012e 0x3bc01c8c64807b 0xf6021832b007a 0x6c09180651719))) (q (q (w 0xc00381c5033a 0x2419380370eb2 0x34ea001c03d012e 0x34c0a9831b0626) (w 0xf4004800305d2 0x16406c40038086 0xd3c10983d30562 0x383436040378662)) (q (w 0x9cc2798df31be2 0xc01b80130012 0x2a2001c043007a 0x20c401ec31b0072) (w 0x1660a980d301de 0x802001c0430006 0x1d741224097855a 0x1a2c057c1d7026a)))) (q (q (q (w 0x9433386870d26 0x2bc33340b78012 0x1a4c01280090d0e 0x940018043015f) (w 0x280c08180250d16 0x169a001c0030012 0x10c02340c9805a 0x24e40d08618808f)) (q (w 0xa6c39182a905e6 0x1b1401586e90136 0x1d5c021867d0556 0x1c5c00487bf008e) (w 0x154357803d0006 0x1d7410740478006 0x2450180250d2a 0x1540648003008e))) (q (q (w 0x5cc37a40038006 0x4c01b84f30dfa 0x10c26581f10de6 0xc37b80090442) (w 0x184449c8900806f 0x26c37e81930476 0xdc37b802b0dc2 0x1a3433984cb03e2)) (q (w 0xc0048221004a 0x25c0d740378086 0x4ec02180090ce6 0xc34686f7006e) (w 0x3bc01e4037804a 0x10c00186a7008f 0x943468061006e 0xa72001c0090006))))))) (q (q (q (q (q (q (w 0xae4205802700ae 0x40400483270006 0x10e01c8836806f 0x2cec143406180ee) (w 0x23b4030807e812f 0x9cc3ac832b01e2 0x106c05c409b806e 0x84c0c881090222)) (q (w 0x4a05cc3d30662 0x18d4317859b10c2 0xb2c01c85b91072 0x36e0048077040e) (w 0xa4c00f80d50389 0x9400480db0172 0x356001809b006e 0x39601288930525))) (q (q (w 0x19427980970d81 0x1540098dcb1be6 0xa4c07280d5016a 0x2401280db0172) (w 0x9cc001809b006e 0x1c0058258806f 0xde0018273006e 0x1ac051801907a9)) (q (w 0x1eb200cc009060a 0x1e0c09d8759052a 0x9cc0128943006e 0x1a4441481a4812f) (w 0x2fd40098bfb09e6 0xdc012824d0606 0x26e001809704e6 0x19e42e182d501a1)))) (q (q (q (w 0x4a051c0090cda 0x2427784f300f6 0x6600c840a80f7 0x943ae831d0145) (w 0x1b0404d8327006e 0xc139809700f6 0x25c03d870f0012 0xc4204bc00304e6)) (q (w 0x1a1435782590f4e 0xdc04b80070016 0xbc01bc003004a 0x1a0c0fd867a805f) (w 0x37a04bc0090cda 0x504345409b8012 0x11a05cc1350147 0x1a2a017c037005e))) (q (q (w 0xbc0128389015e 0x22c19f40af8136 0x2fd40ba8315060e 0x2bc2b481028117) (w 0x1c6a057c09b005e 0x1d9a068c4ed048a 0x1546fe8bf50eba 0x9401780af0d2a)) (q (w 0x61a017c09b0ad2 0x26c278801306ae 0x4c0a58003005e 0xbc04d800909e2) (w 0x4f4349402f8006 0x2be01286670b8a 0x11c05b8d37082d 0x322017c037005e))))) (q (q (q (q (w 0x35601780c980aa 0xbc02a803d006d 0x1d74122871680ab 0x19f436280d500aa) (w 0xbe0048025005e 0x23b43d384ed0621 0x1abc01286850d66 0x2c11c8233027e)) (q (w 0x15601b802f000e 0x6940bb81e10d69 0x224009831109e2 0x4fc02a84f50eae) (w 0x8cc342866b0d5e 0xdc0178239046e 0x9ca001c0250006 0xbe00180150eb2))) (q (q (w 0x235c06180010065 0xa0c50188370003 0xb40048025013e 0x7c0ab40338006) (w 0x944108127033a 0x1561538022806f 0x1d5c00480651406 0x7c12040898006)) (q (w 0x2084093819d0526 0x1940168361004a 0x1a1a019c02f0066 0x2401286670172) (w 0x33c10d409f80ca 0x235c02b88d902fa 0xb419888371042 0x1f0c604824e8173)))) (q (q (q (w 0x2e400d84ed1ba6 0x224019809f124e 0xd840328a030eae 0x540048025005a) (w 0xce001802f0046 0x29c22b84ed00b9 0x8c0048025120a 0xf202ec0330006)) (q (w 0xeb201ec0d311ae 0x199c34c852709da 0xbe40744089804a 0x2041b4840901c6) (w 0x3ca040c331021e 0x1e340ab809703c2 0x13b410287da812f 0x66c0448081012e))) (q (q (w 0x35c00b800f000a 0x6740d881a7076e 0x8c00a88210082 0xf43ae80091406) (w 0xcc001802f00ba 0x60400d400f804a 0x2b8404c85fc8103 0xd44040808989da)) (q (w 0x280c00780af068e 0xbc019805d007a 0xc01180150012 0xccc3ae81fc801f) (w 0x94007867d0192 0xbe5788c54801f 0x242c09a4033836a 0xcc11a80f900ee)))))) (q (q (q (q (q (w 0x2084163405d805a 0x1dc0da81c5082e 0x9402e82910f3a 0x24193805480bb) (w 0x1a5202ac0030eae 0xb40174081811e 0x23e181807e805f 0x7c01780ad0525)) (q (w 0xcc040806504fe 0x174012802d049a 0x398a017c003001e 0x15c434a403380ee) (w 0x3ac2e383508103 0x541e98111016e 0x36c3ae8033033a 0x3c02e82b300aa))) (q (q (w 0x156012802f0006 0xa6204bc0250379 0x27e0a980390162 0x1d740578cf10689) (w 0x1dc0198055013e 0x9404080150012 0x3c02e82b3012e 0x179a019c003005e)) (q (w 0xcc02ac3a5010e 0x3c02e802f0566 0x26a007c003004a 0x1acc001802309da) (w 0x4fc355402f801e 0x8c026804103d2 0x1a7c11980070472 0x4ac0ad81988067)))) (q (q (q (w 0x13600581b500ca 0x1a9c005800704d9 0x36243564065813a 0x4fc08381770d6a) (w 0x8dc11c86a500ca 0x1342f4869f0466 0x50c019802f0eae 0x1abc003800b0012)) (q (w 0x9434280230cd6 0x832001c00f0006 0xcf2007c003083a 0x62c31b402f83a2) (w 0x1044004802e8067 0x941118698805f 0xc8446b8026809b 0xbc00480d305be))) (q (q (w 0x1a2c2018874804f 0x9433386870f8e 0xe1412740658012 0x13a420a86ed0c3a) (w 0x46410e40818012 0x119433682110396 0x94032808104ae 0xd8421880270012)) (q (w 0x19ca032c02f076e 0x941b08065032e 0xbc1db8431004e 0xbe09c821c804f) (w 0x18740c482150e51 0x101c1b086810dda 0xcf2032c02d09d2 0x2402580651a42))))) (q (q (q (q (w 0x24b2032c003004e 0x20600480250196 0x4b41b180710781 0x2ca038c0530612) (w 0x774030861d03be 0x9407686810d32 0x19e4105867a810f 0x26e004866d0ce2)) (q (w 0x13204ec2ed0b85 0x13604380ed00ca 0xbaa032c00903a1 0x19451e8377033e) (w 0x34840268003004e 0x1782013c009009a 0x18a416e80490132 0xc0128077065e))) (q (q (w 0x20400d404d8072 0x5420380251b3e 0x9419b4065804e 0x69c0364081809a) (w 0x1fc131802100a2 0x14c038805f0292 0x194040804b074a 0x940fa8039009a)) (q (w 0x20da010c0270006 0x1dc163404d876e 0x1460108077009a 0xa4401683030065) (w 0x40264033804a 0x84004816508ca 0x144012802708fe 0x95401986fa8003)))) (q (q (q (w 0x94148802d0002 0x60288021004e 0x7c10c87d50ddd 0x1046d2812706fe) (w 0x8c0018009004a 0x40288021004e 0x1a460a8af48067 0xc00a8da505ea)) (q (w 0x9c012803300aa 0x3482000c00100a2 0x7b2010c0210012 0x14443380210002) (w 0x60138015080e 0x5aa010c0090215 0x3c00480730816 0x1d5c010800f8002))) (q (q (w 0x10200cc00f0032 0x348415c40218012 0x96a013c00f0012 0x2140ed832302aa) (w 0x13c400986570012 0x64001841d004e 0x3c1db80210002 0xe40c540018032)) (q (w 0x6c3a682270cd2 0xb41b0400f8012 0x264417285f48033 0x62c27580050ba6) (w 0x1446285da800b 0x7cc0638a5d069a 0x250c46f80030662 0x1d640158e1f004a)))))))) (q (q (q (q (q (q (q (w 0x1b92002c0090002 0x8627587150aca 0x842ed89a90e51 0x387c0128943000a) (w 0x1d6407880431272 0x160008229001e 0x9e59a835301f9 0x3124013802d03a5)) (q (w 0xd341fe80f50226 0xcc410080c71802 0x1d6401588df0006 0x387c26680050012) (w 0x4114800f1286 0xb3c1174027804a 0xb341ba8641009e 0x187437680830746))) (q (q (w 0x217401087070e52 0x13340028871004e 0x3c46f89431c3e 0x400480250452) (w 0x8a40048030800b 0x6e40fa830a801f 0x1a2c3038693061a 0x2401286670d0e)) (q (w 0x79c3ac40218006 0xc0048005001e 0x402380058002 0x1a6c13c85c4804f) (w 0x94343868d0d16 0x434013402b8012 0x11a019c2290012 0x80401540438002)))) (q (q (q (w 0xc00284670002 0x291c04e402b8032 0x1b2c0f08120808f 0x136004866d0d92) (w 0x19c434182790b85 0x1c7446285dc809f 0x362c4628aca80a3 0x13dc4d485da80a7)) (q (w 0x13c02881e100a6 0x231437a4051809a 0x282029c6bb0b9e 0x64013802b00a2) (w 0x1423380010402 0x1a1a015c0330006 0x2401286670146 0x1a0a02fc00100a3))) (q (q (w 0x682032c68109ee 0x1a630f86ef02da 0x1a427b824f0dd9 0x17c18b804d00ca) (w 0xac00f885d0086 0x2401282010066 0xc00284670002 0x75c6a881148057)) (q (w 0x1a1c065868b0d26 0x269c00480250cce 0xc233802b0402 0x342021c001000a) (w 0x4c6e987db0272 0x18400c81e715c2 0xac00180010012 0x170a015c0430066))))) (q (q (q (q (w 0xcc2b48683008e 0x22c01382010086 0xc00284670002 0x13600481e4808f) (w 0x3d462482870bb9 0x22c023804d055e 0x4100802b0086 0x9c001800508ce)) (q (w 0x13b41c3824e804f 0x374c3e18df51bee 0xcc01580270026 0x2400284670402) (w 0x1ba002c0010006 0x29c27680250012 0x8a401180250032 0x9c2013c0050102))) (q (q (w 0x20dc10f8201003e 0x9c148847f005a 0x8a400180250102 0x321200fc0050002) (w 0x1a2c34985c5008a 0x9e00480250d0e 0x25c01380890035 0x12403080191a42)) (q (w 0x8a401180150012 0x660018005003e 0x24c0f2820b00cd 0xf401083a50672) (w 0x240fa804b0402 0x4002801f0046 0x23a013c0190006 0x640138331147a)))) (q (q (q (w 0xc0a015c0010006 0x7441b8133006e 0x2bd41d081d9056a 0x546d282f5140e) (w 0x4013805110ce 0x1400c802b182a 0x9c0208003003e 0x16004801910ce)) (q (w 0xa6c10088a50d35 0x434981f50d16 0x9400486870006 0x17140948426802b) (w 0x1441868135147a 0x1a3434980150d16 0x2401286670d0e 0x1402e80030002))) (q (q (w 0x6601c8838802b 0x2400c80ef0169 0xb4414c401d8002 0x7e17d80ef01a6) (w 0x240fa801d001e 0x3e00280010006 0x17416b8939009d 0x19cc0008003000a)) (q (w 0x4a013c0090cda 0x3a013c0270136 0x3e3ab8009021a 0x2aa015c0d902ed) (w 0xce0028003005a 0x44c60083b300c5 0xb5c198834f0402 0x41968009004a)))))) (q (q (q (q (q (w 0x7a01bc003000a 0x7d400280010012 0x13cc12f801f8006 0x76007801d0026) (w 0x119c1008033009d 0x4339866d004e 0x1dc002805d0006 0x300401540278012)) (q (w 0xc00482d70402 0x1722015c0050002 0x21940f0805d005e 0x1400e80770056) (w 0xbe00a80270012 0x31242ea81c10b99 0x3d44d485d48073 0x219401780398072))) (q (q (w 0x1dc0158027002a 0x14c00e89390012 0x7401380151272 0x704379401d8012) (w 0x372c6f984f30d82 0x3c00e80131be2 0x2403b802b004e 0x31dc17b83d8804f)) (q (w 0x18844c681b50532 0x74008832913ae 0x9c2338a3d0066 0x2401280770056) (w 0x460018001000a 0x7600080f10031 0x4c27982890d81 0x21740078009003a)))) (q (q (q (w 0x7a00ec011006e 0x400e80ef0032 0x19b45fa804e8033 0x4401b831700ba) (w 0x1400080f10012 0x1a45fa8038803b 0x54078801d10be 0xdc0048019062e)) (q (w 0x19e200cc0010022 0x394c27986c10c56 0x4c6f88dcb1be6 0xdc00780090032) (w 0x4401b80910022 0x24012805d002a 0x712007c003000a 0x401040118752))) (q (q (w 0xc002800f04ca 0x9413280ba802b 0x3c1008011033a 0x1400081f5002a) (w 0x12c1d240198006 0x3c13280150032 0x40018011036a 0x71c12d4015800a)) (q (w 0xcb400881b3002a 0x3c0018001000a 0x5603d801a8023 0x2469087570cf2) (w 0x66002800f0022 0x1b94386862b0c29 0x2f400c80150d82 0x440048d210eae))))) (q (q (q (q (w 0x3c13280370002 0x22da008c003000a 0x71c12d89bb0652 0x3c1968011147a) (w 0x60018001000a 0x1aac27984610485 0x20e400980090d3e 0x1600080070016)) (q (w 0x1a7c11982c5027d 0x13b400482390f4e 0xc00282750d66 0x2c00388390026) (w 0xe0e180018002 0x2002c7e10001 0x734000400982d2 0x3e03c80008017))) (q (q (w 0x2008c07d0001 0x73c00040138a5a 0xe00187de802b 0x200cc7e70001) (w 0x7e4000401d871a 0x861fd8000803f 0x2013c05b0001 0x1384000402b8e86)) (q (w 0xce1878000805f 0x201bc0c10001 0x9dc00040298052 0xf60c280008073) (w 0x2021c1510001 0x80c0004045864a 0x1260668000808f 0x18ba000c0750001)))) (q (q (q (w 0x4401580190372 0x1adc133860c8097 0x1ae2026c6d70d9a 0x342c1fb404f8432) (w 0x146008800f0032 0x14e169802d0b99 0x1a6a02dc0510f01 0x1a1c34586070372)) (q (w 0xffc0cc405d8d26 0x102c01f803080bf 0x1141e98229007a 0xfc16f8d3a8063) (w 0xc4069804502a6 0x662018c03100b2 0x321c1a0819d01ce 0x15c23b403d8e7e))) (q (q (w 0xf601e86ce807f 0x82022c443092d 0x4c01480330012 0x8607d80228013) (w 0x20e4019c26f00d5 0x1a2201fc03f00af 0xfc35b86d9007a 0xf600985770062)) (q (w 0x4c01882ad0aed 0x108441c403d807a 0xf607d803c807f 0x319401980950d9d) (w 0x2bec379405989e2 0x13bc02c84131c56 0x44218801b10ba 0x63a01ec03d001e))))))) (q (q (q (q (w 0xec00880191072 0xf601882c1007a 0xb402840218042 0x8c00784310522) (w 0xf408b80208047 0xcc15b40218062 0x10c404684310022 0x860108011106e)) (q (w 0x82019c26b0085 0x232010c0310582 0x15a00bc01700d6 0x4401f403d8022) (w 0x10c4008805a807f 0x864029804e80a3 0x13e4888375009a 0x4bc1d8802d0189))) (q (q (w 0x6b4367404d809a 0x12402640538dea 0xdfc0298bdf0072 0x8401f8051009e) (w 0x63c00c4021801e 0x44010803f0086 0xe60188d210043 0xe401d80110b71)) (q (w 0x8c018802108be 0xbfc2ee4021804a 0x674011c40502ba 0x4b402281668073) (w 0xbbc3fc842901ba 0x5fc0d982ad0332 0x652002c031000a 0x12c3cc403f80be)))) (w 0x9fc01680438b72 0x22c0110042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1139505275134607495),(1,12885999680),(2,9335174021313132511401),(4,76473708756673473482219567),(5,1548467),(6,80274013601808),(7,157),(8,147),(9,2072827),(10,1548459),(11,9150242660330756792430),(12,1097818),(13,8188248174),(14,15168323698),(15,12013895848),(16,15033974899),(17,76168082668426719614328864),(18,193),(19,16644096120),(20,16980385965),(21,1097756),(23,16107225200),(24,46),(25,13892640883),(27,114),(28,76169152633669621610045472),(30,15503908979),(31,9298280541413661147251),(32,113259362435119),(33,138552290721926),(34,1121509569933222003),(35,16711590023),(36,16711516295),(42,864776900563828769),(46,1135020368681205824),(82,106663836270726),(84,106664641577094),(95,1139534414675984537),(112,1139543211977146562),(130,97867877523591),(147,1139534413803233425),(189,963883582840791104),(219,1013429226861772953),(260,113257617449007),(268,63229301317719),(276,123),(297,4243246591743059877926),(334,136904298914002),(336,1121528813870399654),(345,136904298741913),(367,1859699),(368,76473782579687363916177523),(410,1121528813467590809),(514,292764765259038737),(515,136353804116083),(520,136354877857907),(534,292764765258981393),(536,1007731),(538,9298280537012527595635),(558,72543851162083700652507251),(732,9798991978),(752,83572682702872),(972,138548264091772),(982,1761464),(1163,11946737721),(1331,127006613635218),(1456,4612231017210392879133),(1583,4612194984015327404061),(1586,9798991958),(1680,13825335343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577738 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x10b2025c29d02f5 0x2942f0800d122e 0xa400f80490006 0xc40088021000a) (w 0x299c01f4005808a 0x117402580390022 0x840188011001e 0xe60088042803f)) (q (w 0x35c150403f800a 0x1b5c12986d48087 0x1b9c12986e48093 0x30c20780490432) (w 0x6740cc87ad086a 0x1740238d210046 0x7c01f8043001e 0x3c0228055000a))) (q (q (w 0x1012002c03105be 0x2a4052800d122e 0x15400880310006 0xf4208400d801e) (w 0xc40028209080e 0x3e01082b3000b 0x8407082e1036d 0x41400040138026)) (q (w 0xa400580150082 0x49c00780130012 0x601080050062 0x102002c02d0071) (w 0x40078005002e 0x10c400880311a42 0xcc0064001804a 0x160128001006a)))) (q (q (q (w 0xbc0018c5f0b71 0x1e641c38335004a 0x6401580bf0022 0x401080050076) (w 0xe1c5b080028013 0xac05f80110f32 0xec00480270032 0x940008021000a)) (q (w 0xe11c8001806e 0x2002c0070001 0x13c400e4007846e 0x3192001c003000e) (w 0x1ab2002c011000a 0xc00d800108be 0x188229000a 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  intro h75 h79 h80 h91 h95 h109 h111 h117 h123 h128 h184
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1541,Z2636,Z3942⟩,⟨Z671,(R u98 Z1828 98),Z2891,Z4063⟩,⟨(R u18 Z1083 18),Z2088,Z3111,(R Z4144 u117 117)⟩,⟨(R u82 Z1322 82),Z2331,(R u63 Z3269 63),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1653 u80 80) u95 95),Z2680,Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,(R Z2933 u185 185),Z4081⟩,⟨(R (R Z1154 u7 7) u151 151),(R u98 Z2158 98),(R u63 Z3136 63),Z4163⟩,⟨Z1411,(R Z2380 u109 109),Z3641,Z1411⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R u98 Z1732 98),Z2779,Z4012⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1982 u7 7) u167 167),(R Z2961 u123 123),Z4108⟩,⟨Z1210,Z2223,Z3209,Z1210⟩,⟨Z1446,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3900,Z1446⟩⟩,⟨⟨(R Z510 u66 66),Z1779,(R u63 Z2823 63),Z4031⟩,⟨(R u82 Z999 82),Z2043,Z3013,(R Z4124 u109 109)⟩,⟨Z1231,Z2261,(R u63 Z3236 63),Z1231⟩,⟨Z1504,(R u98 (R u82 Z2587 82) 98),Z3921,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1547,(R Z2644 u123 123),Z3948⟩,⟨(R u77 Z707 77),(R u98 Z1838 98),Z2898,Z4068⟩,⟨(R u82 Z1113 82),(R Z2111 u109 109),(R (R Z3118 u123 123) u128 128),Z4150⟩,⟨(R u82 Z1329 82),Z2345,(R u63 Z3273 63),(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2691,Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2943,Z4090⟩,⟨Z1162,Z2166,(R u63 Z3140 63),Z4167⟩,⟨(R u91 Z1424 91),(R u63 Z2394 63),Z3774,(R u91 Z1424 91)⟩⟩,⟨⟨(R u71 Z385 71),(R u98 Z1739 98),Z2799,Z4019⟩,⟨(R u91 Z948 91),(R Z2005 u111 111),Z2965,Z4112⟩,⟨Z1215,Z2236,Z3220,Z1215⟩,⟨(R (R Z1470 u13 13) u157 157),Z2488,Z3906,(R (R Z1470 u13 13) u157 157)⟩⟩,⟨⟨Z572,Z1789,(R u127 Z2840 127),Z4051⟩,⟨(R u82 Z1009 82),Z2051,(R u63 Z3019 63),(R Z4129 u109 109)⟩,⟨(R u91 Z1262 91),Z2267,(R u63 Z3241 63),(R u91 Z1262 91)⟩,⟨Z1519,Z2614,Z3927,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1568 63),Z2652,Z3952⟩,⟨Z790,Z1850,(R Z2907 u128 128),Z4073⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4155⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),Z2370,Z3327,(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩⟩,⟨⟨(R u71 Z333 71),(R u34 (R u1 Z1669 1) 34),Z2703,Z3995⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z2947,Z4098⟩,⟨(R Z1177 u95 95),(R Z2193 u171 171),(R (R Z3175 u109 109) u117 117),(R Z1177 u95 95)⟩,⟨(R u91 Z1428 91),Z2446,Z3813,(R u91 Z1428 91)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1746,Z2806,Z4023⟩,⟨(R u91 Z960 91),Z2019,Z2992,Z4116⟩,⟨Z1222,Z2252,(R Z3225 u128 128),Z1222⟩,⟨Z1482,(R Z2539 u117 117),Z3911,Z1482⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z1794,(R u127 Z2852 127),(R Z4055 u109 109)⟩,⟨Z1023,Z2055,(R u63 Z3030 63),Z4134⟩,⟨(R u91 Z1273 91),Z2273,(R u63 Z3246 63),(R u91 Z1273 91)⟩,⟨Z1530,(R Z2620 u179 179),Z3931,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1629 u160 160),Z2665,Z3957⟩,⟨Z794,Z1860,Z2912,Z4077⟩,⟨Z1133,(R u98 Z2148 98),(R u63 Z3126 63),(R Z4159 u117 117)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R Z2376 u109 109),Z3496,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u98 (R u65 Z1695 65) 98),(R Z2724 u181 181),Z4004⟩,⟨(R u82 Z909 82),Z1955,Z2957,(R Z4104 u109 109)⟩,⟨Z1190,(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3200 u190 190),Z1190⟩,⟨Z1433,(R Z2459 u176 176),Z3866,Z1433⟩⟩,⟨⟨(R u65 Z452 65),Z1764,(R u63 Z2815 63),Z4027⟩,⟨Z966,Z2031,Z2998,Z4120⟩,⟨Z1226,Z2256,(R u63 Z3232 63),Z1226⟩,⟨(R Z1495 u95 95),(R u34 (R u18 Z2561 18) 34),Z3915,(R Z1495 u95 95)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u34 Z1810 34),Z2875,Z4059⟩,⟨Z1051,Z2060,(R Z3092 u188 188),Z4138⟩,⟨Z1286,(R (R Z2299 u13 13) u173 173),(R u63 Z3265 63),Z1286⟩,⟨Z1536,Z2627,Z3936,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1542,Z2639,Z3943⟩,⟨(R (R Z694 u13 13) u142 142),(R u98 Z1829 98),Z2892,Z4064⟩,⟨(R u82 Z1103 82),Z2093,Z3112,Z4146⟩,⟨(R u82 Z1323 82),Z2332,(R u63 Z3270 63),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1654 u95 95) u128 128),Z2681,Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1903 u69 69) u109 109) u117 117),(R Z2934 u185 185),Z4082⟩,⟨(R (R Z1155 u7 7) u151 151),(R u98 Z2160 98),(R u63 Z3137 63),Z4164⟩,⟨Z1413,(R u63 Z2385 63),Z3697,Z1413⟩⟩,⟨⟨Z353,(R u98 Z1735 98),Z2793,Z4014⟩,⟨Z917,(R (R Z1983 u7 7) u167 167),(R Z2962 u123 123),(R Z4109 u117 117)⟩,⟨Z1211,Z2229,Z3211,Z1211⟩,⟨Z1447,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3902,Z1447⟩⟩,⟨⟨Z516,Z1780,(R u63 Z2824 63),Z4032⟩,⟨(R u82 Z1000 82),Z2045,Z3015,(R Z4126 u109 109)⟩,⟨Z1235,Z2262,(R u63 Z3237 63),Z1235⟩,⟨Z1507,Z2594,Z3922,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1551,(R Z2645 u123 123),Z3949⟩,⟨(R Z723 u80 80),(R u98 Z1839 98),Z2901,(R Z4069 u109 109)⟩,⟨(R u82 Z1114 82),(R Z2112 u109 109),(R (R Z3119 u123 123) u128 128),Z4152⟩,⟨(R u82 Z1331 82),Z2367,(R u63 Z3274 63),(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u34 (R u1 Z1663 1) 34),Z2696,Z3992⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z2944,Z4092⟩,⟨(R u71 Z1165 71),Z2170,(R u127 Z3151 127),(R u71 Z1165 71)⟩,⟨(R u91 Z1425 91),(R u63 Z2396 63),Z3795,(R u91 Z1425 91)⟩⟩,⟨⟨(R u71 Z386 71),(R u98 Z1740 98),(R Z2800 u117 117),Z4020⟩,⟨Z950,Z2011,Z2966,Z4113⟩,⟨Z1216,Z2241,Z3221,Z1216⟩,⟨(R (R Z1471 u13 13) u157 157),Z2499,Z3907,(R (R Z1471 u13 13) u157 157)⟩⟩,⟨⟨Z607,Z1790,(R u127 Z2841 127),Z4052⟩,⟨(R u82 Z1010 82),Z2052,(R u63 Z3023 63),(R Z4130 u109 109)⟩,⟨(R u91 Z1264 91),Z2268,(R u63 Z3243 63),(R u91 Z1264 91)⟩,⟨Z1527,(R Z2615 u179 179),Z3928,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1606,Z2653,Z3954⟩,⟨Z791,Z1852,(R Z2909 u128 128),(R Z4074 u117 117)⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),(R Z3123 u128 128),Z4156⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2371,Z3328,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u98 (R u65 Z1689 65) 98),Z2710,Z3996⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z2948,Z4100⟩,⟨Z1182,Z2198,Z3177,Z1182⟩,⟨(R u91 Z1429 91),(R Z2456 u176 176),Z3817,(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z440 65),Z1751,(R u63 Z2808 63),(R Z4024 u109 109)⟩,⟨(R u91 Z961 91),Z2020,Z2994,Z4117⟩,⟨Z1223,Z2253,(R Z3226 u128 128),Z1223⟩,⟨(R u77 Z1483 77),(R u34 (R u18 Z2551 18) 34),Z3912,(R u77 Z1483 77)⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z1795,(R Z2855 u117 117),Z4056⟩,⟨Z1032,Z2056,(R u63 Z3035 63),Z4135⟩,⟨(R u91 Z1274 91),Z2275,(R (R u63 Z3247 63) u191 191),(R u91 Z1274 91)⟩,⟨Z1533,Z2621,Z3933,Z1533⟩⟩⟩,⟨⟨⟨Z176,(R Z1630 u160 160),Z2673,Z3958⟩,⟨Z795,Z1866,Z2914,Z4078⟩,⟨Z1140,(R u98 Z2151 98),(R u63 Z3127 63),(R Z4160 u117 117)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R Z2377 u109 109),Z3613,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u34 (R Z1729 u2 2) 34),(R Z2726 u181 181),Z4006⟩,⟨(R u82 Z910 82),Z1958,Z2958,Z4105⟩,⟨Z1191,(R (R Z2220 u75 75) u123 123),(R Z3201 u190 190),Z1191⟩,⟨Z1437,(R Z2460 u176 176),Z3895,Z1437⟩⟩,⟨⟨Z486,Z1765,(R u63 Z2817 63),Z4028⟩,⟨(R u18 Z974 18),Z2039,Z3003,Z4121⟩,⟨Z1227,Z2257,(R u63 Z3233 63),Z1227⟩,⟨Z1500,(R u98 (R u82 Z2577 82) 98),Z3916,Z1500⟩⟩,⟨⟨(R u77 Z650 77),(R u34 Z1811 34),Z2886,(R Z4060 u117 117)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2064,(R Z3093 u188 188),Z4139⟩,⟨(R u18 Z1306 18),(R (R Z2300 u13 13) u173 173),(R u63 Z3266 63),(R u18 Z1306 18)⟩,⟨Z1538,Z2630,Z3937,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1545,(R Z2641 u123 123),Z3945⟩,⟨(R u77 Z703 77),(R u98 Z1836 98),Z2895,Z4066⟩,⟨(R u82 Z1107 82),Z2094,Z3113,Z4148⟩,⟨(R u82 Z1325 82),Z2333,(R u63 Z3271 63),(R u82 Z1325 82)⟩⟩,⟨⟨Z289,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2682,Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R Z2935 u185 185),(R Z4084 u109 109)⟩,⟨(R u71 Z1158 71),(R u98 Z2161 98),(R u63 Z3138 63),Z4165⟩,⟨(R u91 Z1421 91),(R u63 Z2388 63),Z3756,(R u91 Z1421 91)⟩⟩,⟨⟨Z373,(R u98 Z1736 98),Z2794,Z4016⟩,⟨Z924,(R (R Z1984 u7 7) u167 167),Z2963,Z4110⟩,⟨Z1212,Z2230,Z3212,Z1212⟩,⟨Z1449,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3903,Z1449⟩⟩,⟨⟨Z521,Z1781,(R u63 Z2826 63),Z4033⟩,⟨(R u82 Z1007 82),Z2046,Z3016,(R Z4127 u109 109)⟩,⟨Z1242,Z2265,(R u63 Z3238 63),Z1242⟩,⟨Z1510,Z2609,Z3924,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u63 Z1557 63),(R Z2646 u123 123),Z3950⟩,⟨Z788,(R u98 Z1840 98),Z2904,Z4070⟩,⟨(R u82 Z1115 82),(R Z2115 u109 109),(R (R Z3120 u123 123) u128 128),(R Z4153 u117 117)⟩,⟨(R u82 Z1332 82),Z2368,Z3317,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u34 (R u1 Z1666 1) 34),Z2697,Z3993⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z2945,(R Z4094 u117 117)⟩,⟨Z1168,Z2173,(R u127 Z3154 127),Z1168⟩,⟨(R u91 Z1426 91),(R u63 Z2399 63),Z3800,(R u91 Z1426 91)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1742 98),(R Z2802 u117 117),Z4021⟩,⟨(R u91 Z951 91),Z2013,Z2978,(R Z4114 u109 109)⟩,⟨Z1217,Z2242,Z3222,Z1217⟩,⟨(R u77 Z1479 77),Z2512,(R Z3908 u109 109),(R u77 Z1479 77)⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z1791,(R u127 Z2849 127),Z4053⟩,⟨(R u82 Z1011 82),Z2053,(R u63 Z3024 63),(R Z4131 u109 109)⟩,⟨(R u91 Z1265 91),Z2270,(R u63 Z3244 63),(R u91 Z1265 91)⟩,⟨Z1528,(R Z2616 u179 179),Z3929,Z1528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1620,Z2654,Z3955⟩,⟨Z792,Z1854,(R Z2910 u128 128),Z4075⟩,⟨Z1126,(R u34 Z2131 34),Z3124,Z4157⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2374,Z3488,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u98 (R u65 Z1692 65) 98),(R Z2721 u181 181),(R Z3998 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z2955,Z4102⟩,⟨Z1184,(R (R Z2217 u111 111) u123 123),(R Z3198 u190 190),Z1184⟩,⟨(R u91 Z1430 91),(R Z2457 u176 176),Z3848,(R u91 Z1430 91)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1754,(R u63 Z2811 63),Z4025⟩,⟨Z962,Z2021,Z2995,Z4118⟩,⟨Z1224,Z2254,(R Z3227 u128 128),Z1224⟩,⟨(R u77 Z1490 77),(R u34 (R u18 Z2557 18) 34),(R Z3913 u117 117),(R u77 Z1490 77)⟩⟩,⟨⟨(R Z617 u80 80),Z1796,Z2859,Z4057⟩,⟨Z1038,Z2057,Z3071,(R Z4136 u117 117)⟩,⟨(R u91 Z1277 91),Z2281,(R u127 Z3254 127),(R u91 Z1277 91)⟩,⟨Z1534,Z2623,Z3934,Z1534⟩⟩⟩,⟨⟨⟨Z184,(R Z1631 u160 160),Z2678,Z3959⟩,⟨Z796,Z1867,Z2916,Z4079⟩,⟨(R Z1151 u151 151),(R u98 Z2154 98),(R u63 Z3128 63),(R Z4161 u117 117)⟩,⟨Z1394,(R Z2378 u109 109),Z3632,Z1394⟩⟩,⟨⟨(R u71 Z345 71),(R u98 Z1730 98),Z2753,(R Z4008 u117 117)⟩,⟨(R u82 Z912 82),Z1959,(R Z2959 u123 123),Z4106⟩,⟨Z1192,(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3202 u190 190),Z1192⟩,⟨Z1438,Z2472,Z3896,Z1438⟩⟩,⟨⟨Z497,Z1777,(R u63 Z2820 63),(R Z4029 u117 117)⟩,⟨(R u82 Z997 82),Z2040,Z3004,Z4122⟩,⟨Z1228,Z2258,(R u63 Z3234 63),Z1228⟩,⟨Z1501,(R u98 (R u82 Z2583 82) 98),Z3917,Z1501⟩⟩,⟨⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1826 98),Z2888,Z4061⟩,⟨(R (R Z1074 u69 69) u117 117),Z2076,(R Z3094 u188 188),Z4140⟩,⟨(R u82 Z1316 82),(R (R Z2302 u13 13) u173 173),(R u63 Z3267 63),(R u82 Z1316 82)⟩,⟨Z1539,Z2632,Z3938,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1546,(R Z2642 u123 123),Z3946⟩,⟨(R u77 Z704 77),(R u98 Z1837 98),Z2897,Z4067⟩,⟨(R u82 Z1109 82),Z2106,Z3117,Z4149⟩,⟨(R u82 Z1328 82),Z2339,(R u63 Z3272 63),(R u82 Z1328 82)⟩⟩,⟨⟨Z293,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2690,Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R Z2938 u185 185),Z4086⟩,⟨(R u71 Z1161 71),(R u98 Z2163 98),(R u63 Z3139 63),Z4166⟩,⟨(R u91 Z1423 91),(R u63 Z2390 63),Z3765,(R u91 Z1423 91)⟩⟩,⟨⟨(R u71 Z382 71),(R u98 Z1737 98),Z2795,Z4018⟩,⟨Z936,(R u71 Z1991 71),(R Z2964 u123 123),Z4111⟩,⟨Z1213,Z2233,Z3213,Z1213⟩,⟨(R Z1469 u157 157),(R (R Z2487 u80 80) u128 128),Z3905,(R Z1469 u157 157)⟩⟩,⟨⟨Z565,Z1782,(R u127 Z2837 127),Z4050⟩,⟨(R u82 Z1008 82),Z2047,Z3017,(R (R Z4128 u109 109) u117 117)⟩,⟨Z1254,Z2266,(R u63 Z3240 63),Z1254⟩,⟨Z1516,Z2610,Z3925,Z1516⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z1562 63),Z2647,(R Z3951 u109 109)⟩,⟨Z789,(R u98 Z1841 98),(R Z2906 u128 128),Z4072⟩,⟨(R u82 Z1119 82),Z2117,(R Z3121 u123 123),Z4154⟩,⟨(R u91 Z1369 91),Z2369,Z3318,(R u91 Z1369 91)⟩⟩,⟨⟨(R u71 Z332 71),(R u34 (R u1 Z1668 1) 34),Z2699,Z3994⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),Z2946,Z4096⟩,⟨(R u71 Z1174 71),(R Z2191 u171 171),(R u127 Z3163 127),(R u71 Z1174 71)⟩,⟨(R u91 Z1427 91),Z2435,Z3810,(R u91 Z1427 91)⟩⟩,⟨⟨(R u1 Z415 1),(R u98 (R Z1745 u66 66) 98),(R Z2804 u117 117),Z4022⟩,⟨(R u91 Z952 91),Z2016,Z2989,Z4115⟩,⟨Z1218,Z2250,(R Z3224 u128 128),Z1218⟩,⟨(R u77 Z1481 77),(R Z2537 u117 117),Z3909,(R u77 Z1481 77)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z1792,(R u127 Z2850 127),Z4054⟩,⟨(R u82 Z1012 82),Z2054,(R u63 Z3029 63),(R Z4132 u109 109)⟩,⟨Z1268,Z2271,(R u63 Z3245 63),Z1268⟩,⟨Z1529,(R Z2619 u179 179),(R Z3930 u109 109),Z1529⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1628 u160 160),Z2664,(R Z3956 u117 117)⟩,⟨Z793,Z1855,(R Z2911 u128 128),Z4076⟩,⟨Z1129,(R u98 Z2145 98),(R u63 Z3125 63),(R Z4158 u117 117)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2375,Z3495,(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u71 Z336 71),(R u98 (R u65 Z1694 65) 98),(R Z2722 u181 181),Z4000⟩,⟨(R u82 Z907 82),(R u98 Z1949 98),Z2956,Z4103⟩,⟨Z1187,(R (R Z2218 u75 75) u111 111),(R Z3199 u190 190),Z1187⟩,⟨Z1432,(R Z2458 u176 176),Z3854,Z1432⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1763,(R u63 Z2814 63),Z4026⟩,⟨(R u91 Z963 91),Z2025,Z2997,(R Z4119 u117 117)⟩,⟨Z1225,Z2255,(R Z3229 u128 128),Z1225⟩,⟨Z1491,(R u34 (R u18 Z2560 18) 34),Z3914,Z1491⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),(R u34 Z1802 34),Z2871,Z4058⟩,⟨Z1043,Z2059,Z3075,Z4137⟩,⟨Z1280,(R Z2297 u173 173),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1280⟩,⟨Z1535,Z2626,(R Z3935 u117 117),Z1535⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z1643,Z2679,Z3960⟩,⟨Z797,Z1868,Z2926,Z4080⟩,⟨(R (R Z1153 u7 7) u151 151),(R u98 Z2157 98),(R u63 Z3135 63),Z4162⟩,⟨Z1406,(R Z2379 u109 109),Z3639,Z1406⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u98 Z1731 98),Z2755,Z4010⟩,⟨(R u82 Z914 82),(R Z1979 u167 167),(R Z2960 u123 123),Z4107⟩,⟨Z1202,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3208,Z1202⟩,⟨Z1439,(R (R Z2482 u111 111) u128 128),Z3899,Z1439⟩⟩,⟨⟨(R Z509 u66 66),Z1778,(R u63 Z2821 63),Z4030⟩,⟨(R u82 Z998 82),Z2042,Z3007,Z4123⟩,⟨Z1229,Z2259,(R u63 Z3235 63),Z1229⟩,⟨Z1503,(R u98 (R u82 Z2586 82) 98),Z3918,Z1503⟩⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R u98 Z1827 98),Z2889,Z4062⟩,⟨Z1076,Z2083,(R Z3096 u188 188),Z4142⟩,⟨(R u82 Z1319 82),Z2329,(R u63 Z3268 63),(R u82 Z1319 82)⟩,⟨Z1540,Z2633,Z3939,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
