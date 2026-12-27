import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6912663591) (lf 63228026216531) (lf 1056881)) (node (lf 43432789794823) (lf 132504104607889) (lf 990912328639266970) (lf 10201186328)) (node (lf 87421443301511) (lf 33539064422427) (lf 136904835915977) (lf 639030)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 2007157) (lf 15435874400))) (node (node (lf 11208351879) (lf 8560118009301034123400) (lf 1744981) (lf 3178789)) (node (lf 97316510998665) (lf 1482805) (lf 121510666338460) (lf 117658213859356)) (node (lf 828750302635278484) (lf 35738222026781) (lf 130307900334251) (lf 126456320278586)) (node (lf 1318945) (lf 50033081278475) (lf 7986896999) (lf 136355548954736))) (node (node (lf 1812062219) (lf 11879686315) (lf 65426780905495) (lf 3342667)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 4722803383716721328160) (lf 119857371365406)) (node (lf 102814874558611) (lf 851282596235411612) (lf 131957301805228) (lf 14362001475)) (node (lf 35736342700049) (lf 15906480331) (lf 16712106168) (lf 35736342700049))) (node (node (lf 7453250302387237781643) (lf 60476361097254) (lf 66526426882121) (lf 9664315408)) (node (lf 954862087519248530) (lf 35737953542169) (lf 4353927054535982596166) (lf 14362632278)) (node (lf 8043618172539877081226) (lf 12953460897) (lf 132506990543024) (lf 119861129461846)) (node (lf 1368227) (lf 53331750412365) (lf 576527830298230876) (lf 1368227)))) (node (node (node (lf 1204363) (lf 126455045701766) (lf 133605092925651) (lf 8658034785)) (node (lf 87420906365063) (lf 1466419) (lf 1810525) (lf 126454038577176)) (node (lf 118208171532423) (lf 549472143847866410) (lf 136905372803241) (lf 827446)) (node (lf 423355959239458838) (lf 126457260597382) (lf 112434528969722038816768052) (lf 16643981408))) (node (node (lf 13356032135) (lf 3959775243) (lf 7852466261) (lf 3162411)) (node (lf 7674566190327676371080) (lf 7852236853) (lf 6510338135) (lf 128653330300956)) (node (lf 1269787) (lf 4094124061) (lf 129758144512170) (lf 136351925076026)) (node (lf 53328528793629) (lf 129206375243915) (lf 7986798647) (lf 53328528793629))) (node (node (lf 5033385995) (lf 12685025453) (lf 118211661586583) (lf 3342691)) (node (lf 14161207443) (lf 65424633159703) (lf 106993846205060452603936802) (lf 128653464518686)) (node (lf 120409073885339) (lf 12886425758) (lf 925807) (lf 15704342595)) (node (lf 88521357631641) (lf 14027432077) (lf 1007731) (lf 88521357631641))) (node (node (lf 112710479093899) (lf 1450033) (lf 53332287234073) (lf 9664503824)) (node (lf 30238650343447) (lf 106115288703129) (lf 128108608643271) (lf 1335392)) (node (lf 103914386186381) (lf 680003) (lf 4501537042520553046066) (lf 128657222615126)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 1056891) (lf 10773348927599370633250)))) (node (node (node (lf 1105927) (lf 11342766217) (lf 133604958691475) (lf 8657838145)) (node (lf 86871016292486) (lf 92487031319405306755432466) (lf 53332555816989) (lf 136349643374616)) (node (lf 3246879176145877778452) (lf 12685107379) (lf 1117020816129196200) (lf 16241279030)) (node (lf 10805829787) (lf 13490512009) (lf 136905641074869) (lf 128658296356966))) (node (node (lf 110511187370119) (lf 129205167038635) (lf 16443482325) (lf 3309875)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 6376087631) (lf 10603487262)) (node (lf 32437673615379) (lf 106115557187765) (lf 1941613) (lf 12885688384)) (node (lf 35736342749201) (lf 128656552321162) (lf 66528440164409) (lf 35736342749201))) (node (node (lf 11476770955) (lf 15906349229) (lf 118211594469526) (lf 83572547584016)) (node (lf 7748434236364146507923) (lf 531454995955236886) (lf 128658297348258) (lf 442403)) (node (lf 120407194820747) (lf 576496490458316848) (lf 7449927759) (lf 14630469710)) (node (lf 88521223381137) (lf 8707854109071898132620) (lf 8255332459) (lf 88521223381137))) (node (node (lf 918828891648401546) (lf 7583834161) (lf 4501428942933745877066) (lf 133050571571216)) (node (lf 47830836371475) (lf 136902151184553) (lf 127558852591782) (lf 16107044899)) (node (lf 121506572181645) (lf 1745097) (lf 134706483716275) (lf 14630518874)) (node (lf 1417385) (lf 132505178579089) (lf 1007735) (lf 1417385)))) (node (node (node (lf 10134560903) (lf 15637815465) (lf 133605361344659) (lf 3293443)) (node (lf 97316511015053) (lf 133603213598867) (lf 6510321693) (lf 102265050841116)) (node (lf 101715094462601) (lf 102816351084699) (lf 4501501009324950700074) (lf 12482887738)) (node (lf 10671579287) (lf 1044949476249747592) (lf 8121147507) (lf 131957099724906))) (node (node (lf 110512261243017) (lf 1053944578930204834) (lf 1761367) (lf 3227973)) (node (lf 5570224147) (lf 16443187381) (lf 6375989279) (lf 105563719991326)) (node (lf 50031738740763) (lf 103916399599773) (lf 130307900154029) (lf 131954281152576)) (node (lf 53328528777241) (lf 6241787981) (lf 4722911483302723125304) (lf 53328528777241))) (node (node (lf 13624270987) (lf 3288653839) (lf 66526426882133) (lf 10939924496)) (node (lf 99516339658901) (lf 35737953558553) (lf 860261) (lf 12886237248)) (node (lf 6862900449933387776138) (lf 12953559225) (lf 132506789224625) (lf 15704342606)) (node (lf 319523) (lf 4058707078566841499662) (lf 8255266875) (lf 319523))) (node (node (lf 5301739535) (lf 132503030833297) (lf 121510733439179) (lf 10939990040)) (node (lf 47832447049751) (lf 1116998273120764072) (lf 62129454243881) (lf 16644333688)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 134156727894194) (lf 131956025983066)) (node (lf 1368103) (lf 131955422757008) (lf 974943) (lf 1368103))))) (node (node (node (node (lf 1138823) (lf 127004935774343) (lf 63228026183699) (lf 1056865)) (node (lf 5301723143) (lf 864788446778294416) (lf 120960977617050) (lf 117657945423896)) (node (lf 118208171548823) (lf 32439015923739) (lf 136904835915945) (lf 14362001462)) (node (lf 1302559) (lf 127007083520135) (lf 8121131123) (lf 15704342624))) (node (node (lf 13355835527) (lf 1400875) (lf 5973385299) (lf 3260709)) (node (lf 114910844559501) (lf 3825639475) (lf 121510666272924) (lf 119857237147676)) (node (lf 828746454143238280) (lf 4362575931) (lf 130307900137643) (lf 128655343566906)) (node (lf 18144022470681) (lf 99740291233316286277107722) (lf 7986896983) (lf 136355683172466))) (node (node (lf 2885804043) (lf 12684992683) (lf 4353854988144777773126) (lf 3162451)) (node (lf 14161191059) (lf 65424767508519) (lf 4722803383716452892704) (lf 10603986974)) (node (lf 120407060603027) (lf 1581243) (lf 7584211051) (lf 14630469699)) (node (lf 53328528744465) (lf 13758980237) (lf 136905574121656) (lf 53328528744465))) (node (node (lf 86321394720907) (lf 60476361097230) (lf 66526426882073) (lf 117657408552976)) (node (lf 1237015) (lf 66524816023605) (lf 4353927054535982596134) (lf 14630469667)) (node (lf 3394471143134332141588) (lf 869298094524989600) (lf 132506722107568) (lf 14362083414)) (node (lf 1400995) (lf 53331750412361) (lf 576527830298230844) (lf 1400995)))) (node (node (node (lf 1335435) (lf 3825541159) (lf 118211795902611) (lf 8658034753)) (node (lf 79174434898054) (lf 32439284441139) (lf 53332555817045) (lf 128653061865496)) (node (lf 711652314142883974) (lf 549472143847866394) (lf 132506789159081) (lf 15435874358)) (node (lf 423355959239458830) (lf 5973286921) (lf 136905641320661) (lf 15704342629))) (node (node (lf 7305658333200028598407) (lf 7181131819) (lf 14832804051) (lf 3309867)) (node (lf 7674638247921714299016) (lf 4279914871868140961812) (lf 6510338127) (lf 131951865233436)) (node (lf 32437673631771) (lf 4362575925) (lf 1062978719843958954) (lf 12885540928)) (node (lf 18144022437905) (lf 129207314768011) (lf 7986667575) (lf 18144022437905))) (node (node (lf 5033517067) (lf 11879686285) (lf 14430126278) (lf 3309941)) (node (lf 12013756563) (lf 531455546046693414) (lf 106994141352965631956762658) (lf 131951999451166)) (node (lf 102815008776339) (lf 1581121) (lf 7449960551) (lf 16107044931)) (node (lf 88521357631633) (lf 15906611405) (lf 1007723) (lf 88521357631633))) (node (node (lf 95118293082253) (lf 4362477613) (lf 66526963769369) (lf 126453501706256)) (node (lf 47830836387863) (lf 136902151184565) (lf 127558852821190) (lf 15436374118)) (node (lf 103914654638221) (lf 811075) (lf 4501537042520552914994) (lf 131955757547606)) (node (lf 1384611) (lf 62128917192781) (lf 1056887) (lf 1384611)))) (node (node (node (lf 1543626759) (lf 15637749927) (lf 133605361377491) (lf 3162371)) (node (lf 2951695242168969052172) (lf 102816485367955) (lf 6241869853) (lf 86871887822876)) (node (lf 84122774184073) (lf 12685107371) (lf 1117024664621220008) (lf 16643981366)) (node (lf 10805829783) (lf 15638077641) (lf 136355885498580) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 129204227498123) (lf 14832803989) (lf 3326259)) (node (lf 1204243) (lf 16443154611) (lf 6376087583) (lf 10940039198)) (node (lf 50029859659795) (lf 106115557187757) (lf 7584194667) (lf 12885729344)) (node (lf 53328528793617) (lf 1679437) (lf 66528305946681) (lf 53328528793617))) (node (node (lf 13624254603) (lf 15906218125) (lf 14430027926) (lf 85771570872336)) (node (lf 1220629) (lf 1515577) (lf 133056343859362) (lf 1335350)) (node (lf 120409073901723) (lf 576496490458316832) (lf 909415) (lf 786510)) (node (lf 106113677893785) (lf 61028331806791) (lf 8255332443) (lf 106113677893785))) (node (node (lf 1171471) (lf 7583703057) (lf 4501428942933745877018) (lf 136349106503696)) (node (lf 47832446984211) (lf 136902151184537) (lf 127008761233574) (lf 16107462768)) (node (lf 121508719730837) (lf 1745101) (lf 134706483585203) (lf 14630559834)) (node (lf 1482921) (lf 132505178546321) (lf 1007727) (lf 1482921)))) (node (node (node (lf 11208302727) (lf 12416524425) (lf 981902380739747986) (lf 3326211)) (node (lf 97316511015049) (lf 837768498751226002) (lf 121510733455517) (lf 105563585773596)) (node (lf 101715094446217) (lf 846779546229620890) (lf 4501501009324950503466) (lf 117660227125306)) (node (lf 10671579279) (lf 1663051) (lf 8121147495) (lf 133056611369066))) (node (node (lf 900812294115631238) (lf 1053936882281627786) (lf 48934106587159) (lf 3293509)) (node (lf 3422773267) (lf 12685058197) (lf 53332555800609) (lf 10603749406)) (node (lf 87421711769747) (lf 106115557138589) (lf 132507057627309) (lf 133053792796736)) (node (lf 35736342732817) (lf 6241755149) (lf 136905641238713) (lf 35736342732817))) (node (node (lf 11476885643) (lf 7449485327) (lf 53332287348809) (lf 9664118800)) (node (lf 117108525703317) (lf 66524816023607) (lf 958565) (lf 639011)) (node (lf 8043618172539944263826) (lf 12953559217) (lf 132506990739664) (lf 16107044942)) (node (lf 352291) (lf 4058707078566841466894) (lf 8255135803) (lf 352291))) (node (node (lf 43432789794827) (lf 106114751733905) (lf 121510733439131) (lf 10200989720)) (node (lf 47832446984199) (lf 1116994424494424216) (lf 136905372803303) (lf 12482723894)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 134156727763122) (lf 133055537627226)) (node (lf 3691323431) (lf 131955422724240) (lf 909407) (lf 3691323431))))) (node (node (node (node (lf 1204359) (lf 92370185240710) (lf 102158438020455122562727954) (lf 1056833)) (node (lf 5301854223) (lf 1080969475564863656) (lf 120960977551514) (lf 119856968712216)) (node (lf 118207768879239) (lf 67623924949019) (lf 128108608430249) (lf 14630469686)) (node (lf 18144022454287) (lf 127008023044231) (lf 8121131093) (lf 16107044960))) (node (node (lf 11208417415) (lf 3959791659) (lf 6241820755) (lf 3309861)) (node (lf 114910844559497) (lf 4094074931) (lf 121510263619740) (lf 10469769244)) (node (lf 828750302635278472) (lf 4094124085) (lf 129207851638955) (lf 131953878499386)) (node (lf 18144022470673) (lf 129207314784459) (lf 7986896951) (lf 18144022470673))) (node (node (lf 5033287691) (lf 11611234445) (lf 4353854988144777773078) (lf 3318163)) (node (lf 10403111059) (lf 65424633258023) (lf 1859683) (lf 10604027934)) (node (lf 102814874558603) (lf 1581215) (lf 7584211047) (lf 786499)) (node (lf 53330676293657) (lf 14832771277) (lf 16712007864) (lf 53330676293657))) (node (node (lf 95117487743115) (lf 60476361064462) (lf 53332287332377) (lf 119856431841296)) (node (lf 17044108140563) (lf 66524816023593) (lf 4353927054535982366758) (lf 14631067738)) (node (lf 86322065875085) (lf 581699) (lf 1085497268139327664) (lf 14362124374)) (node (lf 1466531) (lf 62128917192783) (lf 576527830298099772) (lf 1466531)))) (node (node (node (lf 1335443) (lf 11879653543) (lf 133605361361107) (lf 8657969249)) (node (lf 86871083442314) (lf 32439284424723) (lf 53332555817037) (lf 131951596797976)) (node (lf 963857191810515078) (lf 549472143847800858) (lf 136904835670185) (lf 15704342582)) (node (lf 423355959239426062) (lf 14027399367) (lf 136905641320629) (lf 16107044965))) (node (node (lf 84122371432583) (lf 90068884532266470469812234) (lf 16443416787) (lf 3162419)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 6510338079) (lf 133051376877596)) (node (lf 50029859676187) (lf 4362575917) (lf 129758144315562) (lf 117660629778496)) (node (lf 35736342749209) (lf 128657491853515) (lf 2039929) (lf 35736342749209))) (node (node (lf 9597722763) (lf 15906250925) (lf 118211594469526) (lf 3252619)) (node (lf 14161240211) (lf 531455546046693398) (lf 106994141370980030466244642) (lf 133051511095326)) (node (lf 120407194820755) (lf 35738221944865) (lf 7449960527) (lf 16241279043)) (node (lf 88521357598865) (lf 14832738445) (lf 1007707) (lf 88521357598865))) (node (node (lf 112710479126669) (lf 4362477609) (lf 1794139) (lf 128652524994576)) (node (lf 47832447000599) (lf 136901614280857) (lf 127558852821158) (lf 15704342563)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 4501537041969656250418) (lf 133055269191766)) (node (lf 1417379) (lf 62128917192777) (lf 1056879) (lf 1417379)))) (node (node (node (lf 2617434119) (lf 12416589993) (lf 120410953375891) (lf 3187075)) (node (lf 2951695242168969052168) (lf 133603213615283) (lf 6510321749) (lf 10940022812)) (node (lf 101715094462613) (lf 12550824091) (lf 1925227) (lf 105565599039546)) (node (lf 10805829775) (lf 14027399305) (lf 134706416484532) (lf 133056342933606))) (node (node (lf 110511187435657) (lf 129205167022219) (lf 16443416725) (lf 3350935)) (node (lf 1812127763) (lf 12685090997) (lf 6376054863) (lf 10603642910)) (node (lf 32437673615371) (lf 106115557187741) (lf 132507057873101) (lf 126456722931776)) (node (lf 53330676293663) (lf 5436448843) (lf 4722911483303528562744) (lf 53330676293663))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 118211594469526) (lf 86871082516496)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 133056612294818) (lf 12483584058)) (node (lf 120409073868947) (lf 576496490458251296) (lf 909391) (lf 827470)) (node (lf 106113677893777) (lf 44535523106831) (lf 8255332411) (lf 106113677893777))) (node (node (lf 2080514063) (lf 106114751766673) (lf 4501428942933745811482) (lf 85772107743256)) (node (lf 30238650327047) (lf 136901614182553) (lf 1908841) (lf 16241279011)) (node (lf 121508719730829) (lf 14228750536) (lf 133605898215603) (lf 126458467762266)) (node (lf 1482925) (lf 131955422757064) (lf 1007711) (lf 1482925)))) (node (node (node (lf 13355786375) (lf 15637881001) (lf 1089988771796639890) (lf 3350935)) (node (lf 114908697059465) (lf 8929061900174174208146) (lf 121510733389981) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 1548349) (lf 4501501008774590709802) (lf 119859250413626)) (node (lf 10671546511) (lf 50033081294923) (lf 8121147479) (lf 136355146301546))) (node (node (lf 900812294652502150) (lf 1417261) (lf 48934106488855) (lf 3342661)) (node (lf 10134659219) (lf 16443220149) (lf 4722803383716721393744) (lf 10603839518)) (node (lf 87421711769739) (lf 106115557073053) (lf 131957302050988) (lf 136352327729216)) (node (lf 53328528777233) (lf 14027432139) (lf 16712106216) (lf 53328528777233))) (node (node (lf 13624369291) (lf 7449436199) (lf 66526963769431) (lf 102264245534736)) (node (lf 117110136348821) (lf 66524279136297) (lf 1892455) (lf 1335374)) (node (lf 8043618172539944263818) (lf 12953526449) (lf 132506990739632) (lf 16241279054)) (node (lf 417827) (lf 4058707078016750108686) (lf 8255348797) (lf 417827))) (node (node (lf 5301723147) (lf 132504104607913) (lf 120410684874907) (lf 102264782405656)) (node (lf 87421443301523) (lf 1531963) (lf 132506789404873) (lf 12885426230)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1099011914909499570) (lf 136354072559706)) (node (lf 56628540153895) (lf 1728595) (lf 576527830432464990) (lf 56628540153895))))) (node (node (node (node (lf 1335431) (lf 126455112851618) (lf 120410953392339) (lf 8658034801)) (node (lf 87420906365067) (lf 1080961228892078224) (lf 120410617757850) (lf 10201333784)) (node (lf 118208171532435) (lf 67623924883483) (lf 136905372803273) (lf 786486)) (node (lf 17044242358287) (lf 117661167575174) (lf 8121131061) (lf 16241279072))) (node (node (lf 13355901063) (lf 3020251147) (lf 6241853525) (lf 3326245)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 6510338139) (lf 126454307012636)) (node (lf 828750302635262088) (lf 4094124077) (lf 129758144512202) (lf 133053390143546)) (node (lf 35736342749213) (lf 120410282221707) (lf 7986798679) (lf 35736342749213))) (node (node (lf 2885902347) (lf 15906218155) (lf 4353854988144777674774) (lf 3309923)) (node (lf 12013723795) (lf 65424633258007) (lf 63229100089443) (lf 126454441230366)) (node (lf 120407060603019) (lf 1532063) (lf 7584211023) (lf 15435874371)) (node (lf 53330676293649) (lf 15906513101) (lf 136905574121656) (lf 53330676293649))) (node (node (lf 95118293049483) (lf 60475958411278) (lf 66526963769417) (lf 9664462864)) (node (lf 17044108140551) (lf 66524816023577) (lf 4353927053985891008550) (lf 786467)) (node (lf 103914386186389) (lf 614467) (lf 1990771) (lf 126458199326806)) (node (lf 1859747) (lf 53331750412305) (lf 576527829761228860) (lf 1859747)))) (node (node (node (lf 89070240874630) (lf 12416524455) (lf 120410819158163) (lf 8657969217)) (node (lf 86871083442310) (lf 63225878470707) (lf 6510321755) (lf 133051108442136)) (node (lf 31338296188951) (lf 549471593488007194) (lf 1080992019110232232) (lf 16107044918)) (node (lf 423355409148067854) (lf 15638012103) (lf 134706483601589) (lf 16241279077))) (node (node (lf 92919001325703) (lf 102815948431499) (lf 14295916693) (lf 3277107)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 6376087639) (lf 136349911810076)) (node (lf 50031738724379) (lf 4362575901) (lf 129207784521898) (lf 119859653066816)) (node (lf 53328528793625) (lf 119860459298954) (lf 66528440393785) (lf 53328528793625))) (node (node (lf 10403029131) (lf 12684992653) (lf 14430126230) (lf 3187075)) (node (lf 14161436819) (lf 531455546046595094) (lf 133606435250403) (lf 136350046027806)) (node (lf 102815008776331) (lf 35737953509409) (lf 909419) (lf 14362001486)) (node (lf 106113677910169) (lf 15906480269) (lf 1007675) (lf 106113677910169))) (node (node (lf 112711552966797) (lf 4362477585) (lf 51133398278171) (lf 131951059927056)) (node (lf 30238650327059) (lf 106115288604825) (lf 1044962122311188646) (lf 15704809578)) (node (lf 103914386137229) (lf 1679561) (lf 134706483716307) (lf 136353804124246)) (node (lf 1482915) (lf 62128917192721) (lf 1056863) (lf 1482915)))) (node (node (node (lf 4764917767) (lf 11879653513) (lf 133605092909203) (lf 3285391)) (node (lf 79724190736521) (lf 133602810945683) (lf 6510321741) (lf 10469425180)) (node (lf 101715631349911) (lf 12550758555) (lf 4501501009324950700106) (lf 12482797626)) (node (lf 87421577519247) (lf 15638012041) (lf 136355885252788) (lf 136354877866086))) (node (node (lf 110512261177481) (lf 837764100167843978) (lf 1098999269653364884) (lf 3178821)) (node (lf 3422740499) (lf 12416622741) (lf 6376054815) (lf 102265185058846)) (node (lf 50029859659787) (lf 103916399665309) (lf 132507057873069) (lf 128655746220096)) (node (lf 35736342732825) (lf 6241755211) (lf 4722911483303528431672) (lf 35736342732825))) (node (node (lf 11476787339) (lf 3288686631) (lf 53332287348821) (lf 9663963152)) (node (lf 86321931657363) (lf 66524279136309) (lf 827491) (lf 12885426211)) (node (lf 120409073868939) (lf 576496490189815840) (lf 1974385) (lf 15435874382)) (node (lf 106113677861009) (lf 4058707078566841499718) (lf 8255266907) (lf 106113677861009))) (node (node (lf 43432789811215) (lf 132504104607917) (lf 4501428942383386017818) (lf 86871619387416)) (node (lf 47830836371463) (lf 864792845361676440) (lf 66528037642343) (lf 16241680498)) (node (lf 6936696433977169445004) (lf 1630279) (lf 134156727894226) (lf 128657491050586)) (node (lf 98967590600866) (lf 114912656949392) (lf 974959) (lf 98967590600866)))) (node (node (node (lf 10134610055) (lf 15637749897) (lf 1089990970819895442) (lf 3178773)) (node (lf 114910844559503) (lf 1089973376418857106) (lf 121510666338508) (lf 10469621788)) (node (lf 720660063086346376) (lf 35738222026805) (lf 130307900334283) (lf 12483035194)) (node (lf 720663361889681550) (lf 58829979639883) (lf 8121147447) (lf 133057014022256))) (node (node (lf 1138699) (lf 4094009387) (lf 65426915254295) (lf 3244363)) (node (lf 10403094675) (lf 16443154581) (lf 4722803383716721393696) (lf 117658348077086)) (node (lf 120407194837147) (lf 864795044787683500) (lf 130307833036972) (lf 639043)) (node (lf 53330676293661) (lf 14832738507) (lf 136905574121656) (lf 53330676293661))) (node (node (lf 13624500363) (lf 7449403407) (lf 53332287348761) (lf 105562780467216)) (node (lf 954862087250813074) (lf 66524279136281) (lf 65427854647335) (lf 14362001443)) (node (lf 8043618171440365453450) (lf 12953526433) (lf 1085497268139327664) (lf 16643981390)) (node (lf 811043) (lf 1712209) (lf 8255152189) (lf 811043))) (node (node (lf 2080497671) (lf 132503030800529) (lf 120960977617098) (lf 105563317338136)) (node (lf 118207768879251) (lf 67624059232307) (lf 132506789404841) (lf 548918)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 133605831098546) (lf 827488)) (node (lf 3691307015) (lf 63228026200147) (lf 1056889) (lf 3691307015))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a3d2c4130895 0x9c432f47a784e6 0x12ac1eb47a984e6 0x1e4a3d5c3e50a8e) (w 0x98a3d6c5530a92 0x9bc1ab47af80ea 0x1ece10084e68f63 0x16d23dac1390311)) (q (w 0x4e438f47b785b6 0x1eee26784ea8f73 0x1ef60da84ad0985 0x144a3dfc2db0595) (w 0xf441ba47c18426 0x1f1610082608f87 0x9823e3c56f0a4d 0x9c41ab47c98446))) (q (q (w 0x1f3608284528f97 0x1f3e2eb85d90e39 0x1f462a1854b0f25 0x1c4a3e9c1390315) (w 0x1c0a3eac59d0b56 0x1f563ea876f0b3e 0x1f5e2cd859f0e15 0x1f5c38985a90f2d)) (q (w 0x1f6611582628faf 0x6c433347db8d6e 0xa6400747dd836a 0x193c31647df83ca) (w 0x1f8619183508c5b 0x114a3f1c2b90b2d 0xe341c447e5871a 0x6bc074818c8fcf)))) (q (q (q (w 0x1fae156829a8fd3 0x3a3f6c32306a5 0x51c00747ef8dc2 0x173438e47f18286) (w 0x1b543f8871c8fe7 0x1b96372800e8fe3 0x1fc40a48141028a 0x1b6636c800e8fe3)) (q (w 0x3a374c6e9001d 0x187431e46d58daa 0x1d8a3fac62706da 0x1cb23fbc4ab096a) (w 0x56a3fcc7310952 0x1d3a0adc15d0012 0x1afa0aec6bd096e 0x5760ae84b9096a))) (q (q (w 0x1c023fdc2890615 0x1ffe3af87fd8b3e 0x1cb4400c5ab0df9 0x1ad42d586be9007) (w 0x1b4e369800e900b 0x1cb438182db0edd 0x1c0c22e8712900f 0xb6c3c448098e0e)) (q (w 0x1792405c7070e62 0x185c317480d8b92 0x7da30bc6230522 0x18dc1b646238dc2) (w 0x1afc2ce86ce8c5f 0x1ad42cf86ce8dc3 0x1b2c2a386bc901f 0x7a430e86269023))))) (q (q (q (q (w 0x189e06484828c3b 0x1c6a409c3470df5 0x113a40ac71f0952 0x167c39e4817882a) (w 0x167c3c448198dfa 0x133c294481b8e0e 0x207e25484c0903b 0x208630285ff0e79)) (q (w 0x208e3b584fb0ecd 0x209630185ff0f11 0x209e38386090e25 0x1f3c39185db0eed) (w 0x1b1c2a886bc8f9f 0x1af42a686c89053 0x20b619786a89057 0x3a417c5550e55))) (q (q (w 0xac407046dd8dba 0x20ce24e81789063 0x158a41ac40b089d 0x144241bc20d0426) (w 0x20e62b0855d0726 0x20ee2a585450f31 0x20f62a4854f0f31 0x20fe02e852d09a9)) (q (w 0x1dc2420c54f0f05 0x14b2421c6a50926 0x1502422c24304a2 0xcbc1a94847878e) (w 0xca4115830c9093 0x7c40fa82fa9097 0x2136147830a85f7 0x213e0288057014d)))) (q (q (q (w 0x14fa428c5330a31 0x158c2ae8853878e 0x113242bc21d10ab 0x7d417c4859880e) (w 0x854141485b83e2 0x81e107820690bb 0x217e24c832f1019 0x218638282010ee9)) (q (w 0x16da42fc5ef10bd 0x14cc2f0486388d6 0x219e10e839890cb 0x804434c28f05a1) (w 0x1d4c258877090d7 0x21be327861290db 0x21c60f480010c42 0x1b3a439c4f50b69))) (q (q (w 0x3a416748758b06 0x21e6134826490ef 0x21ee39581cf0d01 0x21f63ce82db0e6d) (w 0x21fe2fd826f04c5 0x184e30a86130001 0x179a30ac2df10c5 0x16042f148638a66)) (q (w 0x220e2c1856a9103 0xb3a442c14d0dd1 0x201c1a9488785b2 0x222e21584a49113) (w 0xb3a446c26906a9 0x9a41ab488f83f2 0xb6416d86909123 0x225611587289127)))))) (q (q (q (q (q (w 0x12ac395885f0d3d 0x12ac3ae485f8b06 0x12ac38048978f0e 0x12ac3af48998e0e) (w 0x54c241489b8f12 0x129c255875082a7 0x804167486d90da 0x227e16f85b6913b)) (q (w 0x1a0a450c20104cd 0x134a3fcc7f905b2 0x17429744d383ce 0x73c34348a380b6) (w 0x73e3c4880b05be 0x15742b0839307ed 0x15c02c852e914b 0x1d4c254874e914f))) (q (q (w 0x22ae10082649153 0x1af2456c2db06ad 0x1b0a457c4ab095a 0x22be45787530972) (w 0x22c62f7832106a5 0x1ae2459c28f0595 0xa3c2b648b585b6 0x1fde3fb88a8916f)) (q (w 0xb7c454c0e90599 0x22ee07f844c9173 0x139a45ec28f0599 0x12ac36e48bf8bf6) (w 0x9ec05348c18dd2 0x231618e83549187 0x231e3c084ab0ead 0xb6c16f84ab10f5)))) (q (q (q (w 0x190a0e7c89b039e 0xe3c11046438c9e 0x9bc337487b8722 0x8ac13048c984e2) (w 0x233616f873c9197 0x1a6a467c413090d 0x31422748d18652 0x2356255872a91a7)) (q (w 0x156c2b082190a21 0x236623e844e91af 0x1cc246dc3bf0905 0x10ac1ba48d591aa) (w 0x171415c859491bb 0x33422748df8b7a 0x238e03c826291c3 0xbda472c20109c5))) (q (q (w 0x87428748e7855a 0x3a474c5bd0b82 0x21bc31b46798cf2 0x21c231bc36d0002) (w 0x2392146c28b051a 0xaf42cb486f89ee 0x19c19e817691d7 0x7ae0f5800e91db)) (q (w 0x15e2477c39306e9 0x9cc13248f1898a 0x1fd63fa81e891e7 0xb4247ac5810bc9) (w 0x17bc1ab48f78402 0xde01b837491f3 0x23ee3ac84ab0f05 0x128625083730945))))) (q (q (q (q (w 0x113a251c3ef0985 0x10c42bb48fd8826 0x2406206848311ff 0x1702481c32106a9) (w 0x196a482c5bd043a 0x185c0f4490780ea 0x236e46d84868c2f 0x17f230ac59f0c29)) (q (w 0x180c2fe49098b32 0xe8431b490b894e 0xe34278439d873a 0x133c2bb43a18726) (w 0x11fc02e83b08c6f 0x1814424490d8906 0x243e30583529093 0x10da488c3cb0a7d))) (q (q (w 0x9f42ae49138892 0x151c1f283d8922b 0x150c2998516922f 0xe4401e45178b96) (w 0x246e10d8919803a 0x63248ec4fb0ac5 0x4e423a491f920e 0xe7c09684749243)) (q (w 0x93448849238bae 0x62a488c5630ab6 0x4ac0c4492580ee 0xdd420383ae924f) (w 0x24ae2aa85fc9253 0x17f2496c21b0075 0xf9c1ec492f8b36 0x632499c0771263)))) (q (q (q (w 0x3e4223493580ee 0x24e607c8188926f 0x130a49dc4ff09d9 0x123c25f493d87c6) (w 0x250627a84e0927f 0xdb24a1c489097d 0x173c2fe463d8c7a 0x251e016811c928b)) (q (w 0x7dc2a082031275 0x24ee0e283528407 0x17f24a4c3df0981 0x8d43ef494b8b9a) (w 0x253e1c4844a929b 0x2546194812f0615 0x254e2258027089d 0x253a4aac463113d))) (q (q (w 0x18042fe494f92a6 0x25660d984c092af 0xc224adc5a90bf9 0x4e4239495d8646) (w 0x2586253847092bf 0x17124b1c4b30bf9 0x259628184ed041e 0xe1a31cc63906d9)) (q (w 0x13ac4b3c4ed0052 0x13ac3e084f292d3 0x25ae27d85bc8f83 0x17344b0c48f12c1) (w 0x25be094847292db 0xdb24b8c02d0151 0xe9423f436d8c76 0x258e2e689628c77))))))) (q (q (q (q (q (q (w 0x15dc2bf82b30b2d 0x25d624784c092e7 0x121a4bbc0f90599 0x25042de497982ae) (w 0x25ee1be87aa9283 0x11d2490c5db1241 0x10da4bec5db025e 0x17c1d7497f81b6)) (q (w 0x13024c0c5290a4e 0x6a40c449838912 0x261e27d855a930b 0x20c24c4c2d906ad) (w 0x79c26848318182 0xa760f2829c89a3 0x822102c1e10409 0x79c26a420983c2))) (q (q (w 0x8de0f1823689ab 0x8ea11cc1e30471 0x79414f423b83c6 0xa6e0f2829a853f) (w 0x81a3f5c1e50fd5 0x10c4475420783c2 0x1ef630887bc91d7 0x8b21d1c3670745)) (q (w 0x136c2c4422d83b6 0xa460ee829089b7 0x132a202c3690809 0x77c26444cb83be) (w 0x13360ef84cc8993 0x20d22c4c4ad0fd1 0x182430a47e981fe 0x262e25987b48c2b)))) (q (q (q (w 0x128a0e7c1cf115d 0x173c42544a38c1a 0x242e2e6890a9097 0x111a41fc1e7107d) (w 0xd9c1ce498d8952 0x263e2e68470873b 0x24924c8c611097d 0x129c49f49258972)) (q (w 0x264e2568188927f 0x17f249bc5ab126d 0x1c10149958b56 0x186630c80008407) (w 0x7a2000c61b0001 0x18940f4461b8c42 0x1886327862883d3 0x1862312c64d0c71))) (q (q (w 0x19141b646198c8a 0x18a631a863286db 0x3a000c6350001 0x7bc00741e183c2) (w 0x79e0f3800e83df 0x3a0f1c1e3001d 0x7b400741e583ca 0x18ce359800e83db)) (q (w 0x3a31ac6eb001d 0x1bcc00746398dee 0x193634a800e8c8b 0x3a327c6f9001d) (w 0x196400746958dde 0x1e00381f6801f 0x7da005c00b03ed 0xdac265400d801a))))) (q (q (q (q (w 0x13261b584c883ef 0x7da265c36b0999 0x135c26441f789ae 0x132e26b84ca8993) (w 0x1efa266c6050fc1 0x12dc49c46598b3e 0x1bae25589168d67 0x20fa377c4b31241)) (q (w 0x6cc49246f380b6 0x1be6301893e8def 0x258a3dfc4b7126d 0x9dc11b47e18c06) (w 0x7941c2841a907f 0x152c2fe4917819e 0x2c00381e49243 0x24e62eb85fc926f))) (q (q (w 0x15e249fc39f08e1 0x15824b1c41b019e 0xc0428d49978796 0x266619183548603) (w 0x18c24cdc39f08ed 0x4b435946318c32 0x23fe21588fe933b 0x267e2bc842d0afd)) (q (w 0x24e228bc39f0a2d 0x93429f49398a9a 0xa6a4d0c55b0ac6 0xcb430e49a3855e) (w 0x269e2c5896a934b 0x15ea4d4c4c50afd 0x167c2fe49ab87fa 0x57e002815e935b)))) (q (q (q (w 0x26a614483fd1351 0x2442478c28911e1 0x22342b149af89f6 0x3e40c6488d89f6) (w 0x26ce2a385fc9363 0x11ca4c7c39f131d 0x91c2a049b5825e 0x114a4dcc52f136f)) (q (w 0xb4c1ab49bb81c6 0x26fe2ea85fc937b 0x27062a6839f07ad 0x6324e1c0e30319) (w 0x2fc06f49c581d6 0x113a4e3c18102fa 0xff423849c98206 0x273610f81249397))) (q (q (w 0x112a4e7c5830bc1 0x1eac238837707fa 0x112c064841e93a3 0x27561bf89d388a6) (w 0xdfc4ebc4fd09d5 0x276e1bf84ea93b3 0x27624eec37f08a5 0xe342ad49df899e)) (q (w 0xe4c2ae49e1871e 0x40c22949e38ac2 0x279e204844e93cb 0x158a4f4c3850f99) (w 0x133c4b949eb8502 0x27be267852693db 0xf5a4f8c37f09e1 0x24f9c3b9076e)))))) (q (q (q (q (q (w 0xf6c1eb80450026 0x111c05c84048027 0xe9429340b98886 0xcec00544058a6a) (w 0xf5c02283a293eb 0xf0c05449f787b6 0x27ee140836293f3 0xd4a4fec3230bc9)) (q (w 0x83410249ff836a 0x280e12182369403 0xa6a502c147119d 0xe3c2764a078566) (w 0xf942614a0989e6 0x27bc1df89809417 0xe142294a0d899e 0x26160958984941f))) (q (q (w 0x1072508c0d701a1 0x106a20ec485019a 0x1792509c3af0012 0xdc44ea45b38b66) (w 0x28561cf83d893ab 0x237a50bc4990981 0x207a50cc3710a0e 0xb4c1a9481f87be)) (q (w 0x127424d83749437 0x14bc1e589b6943b 0x252444649b78a4e 0x28860848a0e943f) (w 0x1582511c3e50981 0xa41024a258502 0x237a513c4ed09d6 0x28a627d896b085a)))) (q (q (q (w 0x25945134a2b8906 0x28be1d28374945b 0x8da518c50706e9 0x14bc29c8a3380b6) (w 0x14044ed4a358a4e 0x25ac21888de93b7 0x107423f4a3789f6 0x28e617985c4883b)) (q (w 0x28b251dc1430905 0xe4c46f4a3d89f6 0x13ec46f4a3f86e2 0x290e15e85949483) (w 0xa0a522c0330249 0x12244b74a478482 0x2926269852692df 0x15fa525c4cf1459))) (q (q (w 0x7144c84a4d8832 0x29461918a1e949f 0xdd2529c0e31325 0xa542bd4a55878a) (w 0x1ac0534a578b1a 0x258e4b1857694b3 0xd5a4edc4cf13b5 0x14d41ba4a5b8342)) (q (w 0x297e123823694bb 0x2482530c5910b81 0x287424245d18ba2 0x273e2e489ce9243) (w 0x136a406c5831019 0xaa4214836d0c96 0x10a62c585768553 0xaa42f044db8812))))) (q (q (q (q (w 0xf042ad42a98bce 0x298e20b844e8c97 0x1faa525c4fb1495 0x8542b14a65818e) (w 0x192e32589a094cf 0x2372534c4ff1229 0x106451d4a6b877e 0x140c17a85c49477)) (q (w 0x29be200844494db 0x67a538c097023d 0xcec0bb4a738276 0x29de2b38a1894eb) (w 0x171253cc0e30599 0x13142714a7b85e2 0x9406481e094fb 0x2a062eb870c94ff))) (q (q (w 0x1b4a4a1c9430909 0x15ec3884a838276 0x264624c8990950b 0x19ea173c2e70e25) (w 0x11ac37c4a878206 0x20242358a869513 0x133c2974a878e26 0x2a0e09e8a829517)) (q (w 0x2a162c085831509 0x218a546c5cf0df5 0x21413148638b96 0x1c04042818a951f) (w 0x2a4e13883549523 0x2a5609881350001 0x2a5e171832b06a5 0x2a66135826d0c35)))) (q (q (q (w 0x2a6e09981370c31 0x2a76135826d03d1 0x17124dfc5a1137d 0x246e48c891b043e) (w 0x2a7e006800b0da5 0x2a7a550c0211401 0x4e437b4a9f800e 0x71c13789988def)) (q (w 0x2a9618e830c9547 0x2462553c5350ac1 0x2aa605480ad042e 0x2aae19e833b153d) (w 0x2fe0be80bf0301 0x26e64f784cf1371 0x293636987df1499 0x2ab614a858d0af1))) (q (q (w 0x11d2537c5a314dd 0xbbc54f4aaf873e 0x12cc0c54ab185d2 0x6f43494ab3825a) (w 0x2ade262851c956b 0x114a469c8d30905 0x13ca55cc44b14fe 0x8ac28e488f911e)) (q (w 0x2af61de83f69577 0x21b450e83290d49 0x2b0616c8352957f 0xb641664ac38bde) (w 0x2b1e08486e8958b 0x2952564c0c703c9 0x295624384850856 0x2b2e2bf8a070aed)))))))) (q (q (q (q (q (q (q (w 0x15fa560c3211581 0xa3c3c38acd8826 0xacc2bf4acf8512 0x21c2568c4130aee) (w 0xa6c2bf423f847e 0x2b12438c41315a2 0x5344604ac58bf2 0x2b4e43688af02a2)) (q (w 0x1b9256ac1f905a1 0x81256bc109020e 0x2b6627584f30426 0x1e0a56dc1c50d09) (w 0x240a56ec30d0456 0x35c09049038376 0x9bc0e088f895bf 0x5444424ae185b2))) (q (q (w 0x103e2078374910b 0x1ba2571c3930b89 0x1fdc0448087102e 0x2262572c8af033a) (w 0x2b86572866715c2 0x1fdc573c02308a5 0x202a574c8af033a 0x2794266838f11be)) (q (w 0x17bc48186a5143a 0xd1c38f87f70696 0x121c215826f115e 0x22c02c88cf090a) (w 0x199c570868715d2 0x240e3fb886d15ca 0x104c45ec8bd112d 0x38c1a3871f0bf2)))) (q (q (q (w 0x1fdc081868705b2 0x2b62570c8af1132 0x17e445e4ae586fe 0x22bc1a3871f1132) (w 0x22f455b8870917b 0xe6c1d588fb0456 0x230416c8ae1090e 0x42408181070d0e)) (q (w 0x17ec481819f01c6 0x22643fb886d0bea 0x22f645783470e3e 0x22fe10085f9117d) (w 0x22fc2628acf0615 0x11541bb8385118e 0x22fe44c87f70bea 0x8043c0838509e5))) (q (q (w 0x213444b490383f2 0x1a9419088bf0826 0x4a409f8ad30332 0xd1c44c871f117a) (w 0x1fdc43688af0bea 0x14bc52f8526917b 0x22f41a28730917f 0x66c45748bd915e)) (q (w 0x12a4573874e94bf 0xdd255bc8bd0956 0xf2c2698acf93ba 0x8ac47d852d0a5e) (w 0x15c330848510fe 0x105436e808700b2 0x1d3c039886d080e 0x1c641a288d50952))))) (q (q (q (q (w 0x12ac4578a5f068e 0x113c2098ab7117a 0x12a4255874f10da 0x676457819d117a) (w 0x21fe34181070cf1 0x2724090840701c1 0x297e16982d90cf2 0x7bc52f81bf1161)) (q (w 0x297e36986d50c9a 0x1a04229801d0249 0x6fc45882d305b2 0x297c44c87190d3e) (w 0x4fc1a388bd0956 0x2354436819f02a2 0x297e457819d068a 0x170421a82bf01c1))) (q (q (w 0xb4c40387f90242 0x21b40cf813f068a 0x22bc45e84a90e06 0x205435081bf1162) (w 0xd1c09f88d514be 0x21b4457819f068a 0x1fe60ce88bd0952 0xdd2458c44b0fed)) (q (w 0x13442188a5f86fe 0x120c46d88b10756 0x104c46788710af6 0x2b14144828f112e) (w 0xd141a388d50e32 0x1b7456988990d02 0x38c3fb81030212 0x12ac43688af0ff2)))) (q (q (q (w 0xc8c56147f9917a 0x20543818683038a 0xd1c08380fd11aa 0x1fe40a6819f068a) (w 0x12a443688af033a 0x1314273419d917a 0x2056139865c8ff3 0x186a440c8810b81)) (q (w 0x9c44c446218c42 0x64e0c9819c9163 0x295245ec20109c9 0x22345244a558fca) (w 0x18444d82410472 0xf2c1e6885f0ac2 0x17bc50e83750646 0x6740c8886d0342))) (q (q (w 0x1c6444b834511aa 0x217e45783470956 0x73a446c38f08a5 0x23e444dc2d30b8a) (w 0x217c446856304d2 0xd1446a88990342 0x121c2038485119e 0x21b40ce819114aa)) (q (w 0x9a44c4485f915e 0x22343e685630d02 0x9a44cc48f98702 0x26261ba83cb0ac2) (w 0x1d6c42f88c111f2 0x6842f784ab0e32 0xd1446a8899068e 0x29542438407090a)))))) (q (q (q (q (q (w 0x21b4457819d0322 0x6842f7898890bf 0x1c7c1a288d5033a 0x67247cc8af068e) (w 0x226e1ab88991136 0x23e4446856304d2 0x101c52a885f0f0a 0x6842f78485090e)) (q (w 0x23540ce819110da 0x226a42fc8af068a 0x23540ce81a10bde 0x232a44dc8af068a) (w 0x230426a88fb1206 0x22341ba83a7074a 0x1c7c20385fb1136 0x21b42278413068e))) (q (q (w 0x1a922fdc8af1132 0x7340e586871582 0x1c7c2fd826f0cce 0x22641a381a10bde) (w 0x22bc0ce834511aa 0xdd41d386dc8bf7 0x231c27989d9070a 0x230643681f90402)) (q (w 0xb2c16985c1039d 0x15ac26285811182 0x6742fa85f90ada 0x1a040e4869e839f) (w 0xa3c0e745f58642 0x17ec25587190eb6 0xff444c834710be 0x113c2098897080e)))) (q (q (q (w 0xd520e7c86d115e 0x9c40d088b10bea 0xd1c2f784ab0e32 0x23540e7819d1132) (w 0xd522fac8af068a 0x226c242888d157e 0x9c42fa871f0bf6 0xd1c0c888d5039e)) (q (w 0x68445785ef068a 0x21b440b886d033a 0xc220c8c8af0326 0x8c27941938456) (w 0x6540c841cf8042 0x6463fb819d115e 0x13b20cac2010f01 0x9bc1aa419d89f6))) (q (q (w 0x17d6283855a8bdf 0x17e629483c10a5d 0x19522fdc6011289 0x19823fbc079010a) (w 0x1fde3fb86bd00ea 0x63242fc60d1415 0x225e074886d810a 0x1c1a44cc6f90e5d)) (q (w 0xcbc5494195832a 0x1a9439886011137 0x9c413248af8f0a 0x3e42d584449183) (w 0x235619786a4918f 0x1cc435c81b30cbd 0x1af4095869e91f3 0x14dc29448fb8e32))))) (q (q (q (q (w 0x1c142d587609207 0xc1c38ad89313 0xdd426d840d075e 0x14bc2fc890311d2) (w 0xab449b87eb0462 0x15dc06789050b82 0x25ec3614a0b8af2 0x1afc36586c70d7a)) (q (w 0x2c43ee88f89493 0x270c0154a558342 0x270e0ae87f7011a 0x1dac3c985a712ed) (w 0x180c1ab82710e1e 0x270c05881d1115e 0x81e52a820705a6 0x1cac396897b0e61))) (q (q (w 0x292410387390e6a 0xd1c1a181e505ee 0x1fac14489630756 0x15e41568577019e) (w 0x29540c642078736 0x16a448548af8322 0x1ad436386c10d86 0x45c05887f7115e)) (q (w 0x22343d682f701c6 0xe4c1cb83470686 0xe5c1c982070826 0x282c1b88501071e) (w 0x14bc2948253049a 0x24dc3f582311206 0x16f448285c1055a 0x81e2bc8577019e)))) (q (q (q (w 0x1ae2457c5cf12b9 0x18aa4aec72b010a 0x1c31c462b8c32 0x1c36a49778016) (w 0x107a4e1c00d0016 0x18ca505c47b0856 0x292600680070016 0x1c005800d0db1)) (q (w 0x52c0a786d894ab 0x53e1f384c08297 0x13ca549ca09070d 0x133c2764ab7899e) (w 0x2b06215841a957f 0x1d6a561c031023d 0x1a12562c3e707de 0x1442569c77d08d6))) (q (q (w 0x19240fb4ae1911a 0x2b9e1bb83dc83ef 0x2ba624388db0761 0x2bae24784990d45) (w 0x1c02576c5830eb9 0xfbc4ba4aef86fa 0x26ae2c089aa92eb 0x1462421caeb1085)) (q (w 0x14cc3644aeb898a 0x113c4a9810a95e3 0x2bd61238a4895e7 0x121257bc5370a59) (w 0x2bee1d58af9828e 0xfe61fc836f07f5 0x15e21fdc37307ed 0x20da57ec2b9055a))))))) (q (q (q (q (q (q (w 0x142c27684eb071a 0x2c0601a811e95ff 0x14045164b0383ae 0x2c1e3088356960b) (w 0x1572584c99f06e9 0x12c450a4b0b89f6 0x56602e8158942b 0x17f24dac5db1369)) (q (w 0x6445274b0d8c22 0x24ee308893a949f 0x15b2587c5a50d69 0xbc42df44018802) (w 0x2c4e1f983749623 0xe2258ac1490905 0x2c5e20f89d3000a 0x22fa58cc48f0d81))) (q (q (w 0x2c6e4a6829b0012 0x133c2bb857f0b1a 0x2c7e4b28a48963b 0x2c6e2678b1b0a5d) (w 0xe1a590c513144d 0x17c11b4b23889e 0x289c1c78b22964b 0x33c0638b2503e2)) (q (w 0x25ca593c4cf000a 0x245e1d78373122e 0xa6a594c4cf00be 0xdd420685770b1e) (w 0x18cc1c18b29074a 0x2c9e02f84cf164e 0x133c1d2890106e9 0x1f7c18c8383122e)))) (q (q (q (w 0xc6602f84cf164e 0x245e1c380050835 0x2c9e1c284170c65 0x2ca61ba83a5122d) (w 0xe0c4c084190c65 0x267c5938b2906de 0x148c02f83190afe 0xeac3194319899e)) (q (w 0x25cc509ca130832 0x17e41b8837f0706 0x2c8a595c4cf0632 0x144a591c005018e) (w 0x80c4b481f11206 0x163c5918633070a 0x14a41d5840d0aee 0x17e45958375133e))) (q (q (w 0x24aa18cc4cf0632 0x12c42ff85cd101e 0x1b3c35e83190d82 0x15dc2c78b1a8633) (w 0x24ae267899f0812 0x15e258dc1f31641 0x14d458d85970536 0x8d41c3892b06ea)) (q (w 0x14bc4f780030012 0x25ca58dc4cf0632 0x133c1c28b271256 0x245c4b9492b8632) (w 0xa5411b4917899e 0x27bc12382031643 0x133c4cf83730a5e 0x2c6c4958387122e))))) (q (q (q (q (w 0x163c10149178632 0x2c6e1b9840d0aee 0x18fc22c84610c49 0x19541f489f70886) (w 0x25cc10c83fd0156 0xf1c36588110a26 0xdd41d98405079e 0xe1c0e7801d1636)) (q (w 0x1afc0ae86e112d2 0xddc28a86c50d76 0x27bc12386cf0d7a 0x11b426783190a5e) (w 0x16c495415d922e 0x14bc48b815d119e 0x2aa0aec4cf0632 0x99c13087f704d2))) (q (q (w 0x1af445380510aaa 0xe3418c852f0446 0x57450481f90722 0x10644b94319899e) (w 0x118c44f86b48767 0x29fc06181230cee 0x16044b987e30bfe 0xc6431983b312c6)) (q (w 0xe4450486bf0dc2 0x5741b8837f0706 0x2c7a0aec4cf0d9e 0x284c4f7852f048e) (w 0x162c267836f0706 0x2bd218cc15d0b1a 0x25a42fc89ef0a06 0x2c9c18c83751652)))) (q (q (q (w 0x5742c6858b099e 0x13b40148b1c8633 0x27bc1238a490a06 0x1b0a1c1c15d099e) (w 0x1b2c35e83770f56 0xe6c1de83c1130e 0x162c1ba85f90706 0xe0e267815d0b1a)) (q (w 0x2c7c26781f1144d 0x163418c83830a02 0xa6a18cc15d099e 0xc641034383819e) (w 0xdd218cc15d099e 0x25341d9c5f9160a 0x133c2c5858d0536 0x57418c80090006))) (q (q (w 0xf3e0ae84cf040e 0x17e41ba837f1425 0x15fc18c80030a5e 0x116626783cf133e) (w 0x163422c8233163d 0x57418c83cf0af2 0x13f41ba415d899e 0xdbc4dc43198a6a)) (q (w 0x2b621e7c3190a26 0x11660ae84cf0006 0x15e2230caad046d 0x163c1e746259642) (w 0x148c52484610c4a 0x133c2798213048e 0xf3e22c815d0f76 0x8dc1a187b70d71)))))) (q (q (q (q (q (w 0x17fc2c087bb09ea 0x189440786b50d9e 0x57422c81f508c2 0x1456c4461899e) (w 0x574216841b0a47 0xdd41d28ab9099e 0x15e44cf85970a02 0xf3c4f784590706)) (q (w 0x84c2308a490462 0x5743dd84cf09e6 0xf3e291829a8707 0x8c41e783830afd) (w 0x13cc10984611492 0xe0e0ae87bb099e 0xf3e267815d079d 0x8b416b82dd0c41))) (q (q (w 0x98413282cb0086 0x73c055865504e6 0xbf435a880f15b2 0x15e41448549079e) (w 0xdc41c983970b2e 0x1b1435886cf0a26 0x13cc10981f90a2a 0x7d4365815d0f76)) (q (w 0x1504129824d047a 0x133c1c185290bf2 0xdd42c58206847b 0x17e40ae87bb0a02) (w 0x8f611e84cf0706 0x19dc16f80ed111d 0x2b64012801b0246 0x102435f86b509e6)))) (q (q (q (w 0xab41588577101e 0x1b3c524899f0b1e 0x8f427d89030632 0x5743dd84f30426) (w 0x57626783830a52 0x582109c50106e9 0x173c35b423d80ba 0x180c302873085bb)) (q (w 0xf3e1c985128707 0x116622e84630d0d 0x1164348845f0f11 0x1d8c235868288b3) (w 0x15cc067829c88c3 0x11843b740cf8566 0x12444da429d88b2 0x1a0422f874e88b3))) (q (q (w 0x112c1c7894e88c3 0x1e0c22f868a88c7 0xcf419d8a488c43 0x9f413b8a488c4b) (w 0x15dc0638a068c7f 0x1b864cf8409089e 0x1ede17882eb1491 0x1b1c447c15d0d99)) (q (w 0x245e3018aa2913f 0x1712495c50910a9 0xea4a6c44b071e 0x71c36149638722) (w 0x49a3eec7dd0caa 0x15244a249b58142 0x9f413b8a9e93ef 0x284e0428700940f))))) (q (q (q (q (w 0x1ad2551c12b0315 0x2c161a28af59426 0x2c6e38783e50e01 0x6040d98aa30d2d) (w 0x9d412589070cb6 0x10c42c88435153e 0x4ac0be86969547 0x6cc125818b0252)) (q (w 0x2c76483865b050e 0x2a7c2c689bf0e21 0x18342a483430df6 0x260a58fc70b0e1e) (w 0x2c740d9898387de 0x2c7c590c2750cb6 0x183455183750a02 0xd1435a835b0e1e))) (q (q (w 0x8642e083430df6 0x1c1c0c8835d0b8a 0x16441ba4aa386c2 0x17045518a070a0e) (w 0x26fa551c35d0b8a 0x1c2c38885530c06 0x26fe50384fb0b1a 0x1c1434b8a1d02f5)) (q (w 0x62c3e981290256 0x2a8c1b7835b160a 0x17041b08191057e 0x1ad41a186fb06ba) (w 0x2140c74b05868a 0x5dc07187010252 0x19ec0368b1f8242 0x2c140d481af0d2e)))) (q (q (q (w 0xd6c0fa82bf050e 0x1c1c4df82191546 0x17042e283610322 0x1ad41a186fb06ba) (w 0x2c8454f4aa3868a 0x26fc387860d1546 0x171410c81910e0e 0xd6c1ae83610b82)) (q (w 0xd0c37d83450d6a 0x196c4c18b1c937f 0x281c3878a9f04ea 0xe2c213863c9307) (w 0x130400a8a950776 0x62c04980950946 0x196c1f78265123e 0x1bfc4c1827b120e))) (q (q (w 0x152413487090da2 0x2a7a049ca070e1e 0x24a04ac27504f6 0x1c1c503870f0c0e) (w 0xd0c37d835b06c2 0xd1435a89bf0e26 0xe2e1e3852c8127 0x24c1ddc1b30e0d)) (q (w 0x25432d83450d6a 0xfbe25c87008127 0xc2a213c0190075 0x128e2e783290256) (w 0x196a48fc0d9024d 0x288c1f3870f0502 0x160416049838982 0x17940698289140f))))))))) (q (q (q (q (q (q (q (q (w 0x173c19481630616 0xfbc4c1870082c7 0x1c1c24483450d6a 0x2c7a4c1c9bf104e) (w 0x19ec34b80d9136a 0x6cc0d781a90cb6 0xd6c1ae87071306 0xd1435a83ef0126)) (q (w 0x26d4213498386c2 0x36448f81810242 0x6bc548442783e6 0x1c1c33d81291523) (w 0x109c1a286b507de 0xd1435a83ef0126 0xd844c1835d06b6 0x1c1437b8700884f))) (q (q (w 0xf0c03684850cb6 0x5ec0be80dd06ea 0xd0c37d835b084e 0xd1435a83ef0126) (w 0x109e1b089830e0e 0xd740b1c49902c5 0x209c1f7809306b6 0xd0c37d812b137e)) (q (w 0x1c1c1a286b50352 0x6a409581629547 0xd6c1ae84270d2e 0xfbc04983430df6) (w 0x209c38383450d6a 0x2a4433d4163937e 0x13c03889b5084f 0x1a5c0bd81810252)))) (q (q (q (w 0x7d41ad835d1546 0xd1435a83ef0126 0xdbc1b089830e0e 0x364213482782c6) (w 0xfbc0498aa30d2e 0xd1435a8707104e 0x1c3c42f8700884f 0x121402980710502)) (q (w 0x4a409c817d0e0a 0x19ec23581af084e 0x209c551869701b2 0xd6c383816306de) (w 0x26fc38983430df6 0x1ad41f7809303ea 0x24e4c18361068a 0x58e1a283bb0d69))) (q (q (w 0xd521adc54f0fb1 0x247a1b0c321037e 0x6640bb43bb85da 0x36448f811f056a) (w 0x3f408086d287df 0x14441cb8126884f 0x209e2188a428fb3 0x23e24c1c0cd1415)) (q (w 0x18144cc47dd8fba 0x24de006893691f3 0x218a406c5ff1019 0x12dc46348638c02) (w 0x12be2578a6e918f 0x2542491c4b11245 0x12cc3e949518b9a 0x1f4e2ff8a968967))))) (q (q (q (q (w 0x217a4d8c4b71361 0x1834511485f8956 0x26460df8990936b 0x24aa4aac5ab12a9) (w 0x7241f7492b83e2 0x24262ff890887df 0x26ca4dfc6010bc1 0x18142f249b38c1a)) (q (w 0x288e25384c09417 0x285225bc4b71389 0x150c4ab49c58a9a 0x29be25a8442942b) (w 0x2202548c6090985 0x18044fb48818c02 0x234001808e93ef 0x23e25589b4811b))) (q (q (w 0x2422458c60f1161 0x12ac4d949098b92 0x24e625889389367 0x26624dac603142d) (w 0x172c50a49998c22 0x17462d085d0942b 0x294250bc60f0f95 0x184450f4a518c22)) (q (w 0x12a625489f6943f 0x27de4cf85970af1 0x259a54bc4890905 0x57a4b3c7bb099e) (w 0xdbc29f415f8006 0x2c16194880c9547 0x29ba58ec3bd075d 0x2a8c2884a6f86fa)))) (q (q (q (w 0x2a8e0dc869a8a23 0x2c7e2768a090a25 0x2c862948b250a4d 0xfa633383e90ea5) (w 0x2c8e29485f90a81 0x13de3ca84f70f45 0x1c005800d0c9d 0x2a4e54984f2964b)) (q (w 0x112a593c3970079 0x160c4bb447988f2 0x1c005800d0c9e 0x2c00681e69653) (w 0x340f04b2b800e 0x16562168594965b 0x218a597c581137d 0x123c4314b318926))) (q (q (w 0x2cd620985769667 0x23a59bc41312a5 0x39c0004b398932 0x2cee0a4848481cf) (w 0x25e259ec32f10c5 0x23d42e04b3f8756 0x2d0e02a86329683 0x2d0a5a2c53b0ac1)) (q (w 0x9cc32a4b43803e 0x14462888854968f 0x179254bc3fd152d 0x1b3a4d5c4731356) (w 0xdf435e4b49901a 0x1b340ae86c89697 0x2d3e2e485cb169b 0x2d4617885030b89)))))) (q (q (q (q (q (w 0x16fc58882eb1655 0x16c02f88ce9623 0x10e4084887e96a7 0x2c006867890ff) (w 0x4a41874b55800e 0x1c34a4b57890a 0x78a5acc00d0016 0x1b725adc00d000e)) (q (w 0x2d76006800b000e 0x2d7e3ab82010e01 0x23925b0c5090b89 0x23962a784c70b52) (w 0x2d8e2a9854f0f21 0x289a5b2c12b0d45 0x153c28d4b6789f6 0x1dc228dc5d90456))) (q (q (w 0x21325b4c753073e 0x4e45b2484d8baa 0x2dae1cf86ee96cb 0x1d7246ec8dd12a5) (w 0x16a43ca4b6d80f2 0x3e4074868296df 0xa3c2d282cc96e3 0x1bec115870c859b)) (q (w 0x3400386e896e7 0x13c0384b758016 0x22ca038c18102f6 0x4e434948b38b4a) (w 0x3ac3814b77825e 0x199a075cb710cf6 0x3a0d5c1ab035e 0x1c31a4b718016)))) (q (q (q (w 0x25da5bcc00b001a 0x1d41ad4977801a 0x2df61c787a496f7 0x118a5bfc38d0f49) (w 0xdd447f87a509d2 0x104c24188db16fa 0x2e0e25c83dc9703 0x154c1be808507b9)) (q (w 0x2e1e07c82ce970b 0x9941308043047d 0x2e26564844e8087 0x1964271858111e1) (w 0xbb408544e38b6a 0x1d4a2dac0090006 0x21413248f1810a 0x1b424f4b8b8aaa))) (q (q (w 0x22ba5c6c17b02ee 0x1d40c648af851e 0x2e4627d85c4971f 0x2e4e2d285ab0ed9) (w 0x1ce25cac1910bf9 0x1e423d4c8c90f52 0x9941ad870d0402 0x15542a78758972f)) (q (w 0x2e6e10a82849733 0xa125cec0090535 0x2e7e05680a9042e 0x2e8617682f516b9) (w 0xf6a5d1c0c7089d 0x11d25d2c37d0aa2 0x3540884ba78bb6 0x93405640d58c3e))))) (q (q (q (q (w 0x1d435f411184a6 0x2ea624a836c8c3f 0x18f24d2c32b1349 0x24f25d5c497092a) (w 0x125c5d4493d88ce 0x2eb605b82909753 0x5da5d7c1410fdd 0x133c3b34bb180c6)) (q (w 0x79a5d9c5a91726 0x73c5494bb5828a 0x16be2d78352976f 0x16be2d785f10bc9) (w 0x23e209ac1350c25 0x13ec2df4bb984d2 0xb4c2e088069777 0x2efe3028352977b))) (q (q (w 0x17dc4284bc18646 0x2f0e2448a0a90a3 0x2e525e2c6051289 0x2f263028bc78b9e) (w 0x2f2e29a83a50a59 0x106a5e6c1b50ec5 0x2f025e7c57f133e 0x173c1854bc185b6)) (q (w 0x163417585c097a3 0x25d6300897497a7 0x184a598c3291661 0x269c1ba4bd581ea) (w 0x2f663ea85fc97af 0x5da3dac4ad0f69 0x182c4564bdb8496 0x2f7e308835497bb)))) (q (q (q (w 0x171a1b0c61106c1 0x2d825f0c2f50a12 0x22243964be385ea 0x2f9e13888f897cb) (w 0x9845f4c2c50611 0xc8c3028a1a84c3 0x2fae1cf851a9437 0x15543a74bed8a66)) (q (w 0x1cb43ea8bc917df 0x16a45e24bc98e36 0x173c2f24bf18ece 0x17125f9c3230c0a) (w 0x12141d283750a02 0x12242478761027e 0x6fc16986a117e6 0x2fce5f888f9099a))) (q (q (w 0x2fcc13888231459 0x2ecc10385810b16 0x2f145c98bf109ba 0x9825f9c70317de) (w 0x2f5a130c3230b9e 0x2c2c2b183c707e6 0x9bc3b588230cc6 0x8ac130826904e2)) (q (w 0x2f145c98bf30ed2 0x2f245f78bf109ba 0x1c0c38d81910ec6 0x2f625e2c3490e5a) (w 0x6443b186030b9e 0x61c1684bc98e36 0x2fbc5e44bd784ce 0x180c4a2871a9793))))))) (q (q (q (q (q (q (w 0x173c5f4826697b3 0x2fc6042874e97d3 0x1c0c5ec871b17d2 0x4d6098813497d3) (w 0xb140fd861b061e 0x1d943a0826703fe 0xc9c38185cf0dbe 0x2f645f48bf1064a)) (q (w 0x180c5e342c58e36 0xeca193c71b0ec6 0x2ecc3b382070b16 0x8ac3b483270b52) (w 0x1c0c38d82c50446 0x186a162c7630322 0x2e4c4a24327826a 0x180c5f78bc9058a))) (q (q (w 0x1c6c38181910ec6 0x4ac42642c58d7e 0x25160778bd48767 0x8a40ff81fb0519) (w 0xd141624bb3844a 0x18444ff42c5978a 0x2f1607586be93ff 0x19625e4c31d1099)) (q (w 0x4e44d54bd585fe 0x2a4a5ecc5cf091e 0x1fec5ec4be9899e 0x14b23fdc5cf0272) (w 0x28c25ecc241049a 0x14ee2b085630a76 0x14ec589c3f11625 0x9fc13c862297df)))) (q (q (q (w 0x2fce03580ac97e3 0x2fd627e83f30ac5 0x2f7a5fbc1d102f9 0x2142594bdf84e2) (w 0x2fae2988bea97f3 0x1f463e8883b0f21 0x1dda41dc2db06a5 0x1dea5fdc5cb0b9a)) (q (w 0x18c41484bfd8b92 0x2ffe247877c8c63 0x300619b8339153d 0x22b2601c6f90e09) (w 0x17344d54c0584de 0x2a7c284870e9357 0x77405d8630980f 0x14e629c852c8c63))) (q (q (w 0x1e6a5fec5cd17f9 0x1a7a3cdc5cb0b92 0xdf43d94c09865e 0x20ac0ae88289817) (w 0x30362c08a0a82bb 0x303e2b98575040d 0x2c2a608c50d0b89 0x26c2609c2510492)) (q (w 0x116c4c64c15810a 0x8c429c437986f2 0x1ae44ae818c8a73 0x30662aa8752982f) (w 0x306e38584fb0e1d 0x19ba60ec3970075 0x2b16562866107ca 0x307e2aa85530ead))))) (q (q (q (q (w 0x1e12610c5cb0f05 0x169c3854c238c02 0x140c3d64c258b56 0x9fc2b14c278a12) (w 0x30ae03683749853 0xb9e44982e70cf5 0x224e44988cd0cfd 0x10e407580ed0ced)) (q (w 0x30b61188902919b 0x11ca5adc00b16b5 0x154c455443b8876 0x9e413f89369157) (w 0x1f2e16d87ca985f 0x10ee25f843b0311 0x238a618c9b10e1d 0x15243ad48e384de))) (q (q (w 0x24e43644c338aaa 0x288e2478a22986b 0x20c261bc48f0cc9 0xf141fb4831886a) (w 0x1aac09687789873 0x11461c484509877 0x1b3a61ec5c90ed9 0x10ea41dc6b51076)) (q (w 0x196a21dc1390bb6 0x18ac1164917922e 0x1a5c2cf86ae845b 0x30fe259872e8c57) (w 0x2fca620c1b50d65 0x6d45834bf384f2 0x177e2ef890e960f 0x5f25d7c145175d)))) (q (q (q (w 0x117437c4c4380d6 0x311e01980a6988b 0x2dc6003800d16e1 0x3126001800502c1) (w 0x312e3d684cf1079 0x1bea626c5cf0e49 0x1b40bc4c4f8272 0xf4405f823c98a3)) (q (w 0x314e218849e847b 0x315624d80db02f1 0x2e2a44ac8950f39 0x8045c542c38586) (w 0x315e27f85629717 0x1f2a62cc0d90241 0x50437447cb8c16 0x18c0544c5b828a))) (q (q (w 0x8c429b825498bb 0xf7c4e24c5f80d6 0x8f611e817c938b 0x1e0a559c1a71565) (w 0xcc08e4c6196d2 0x6fc0e3865298c7 0x16a42d2889e98cb 0x319e2c685c0913f)) (q (w 0x172c3cc4c6985da 0x31b65cc85fc98d7 0x184416d845d0b71 0x302e2d58c0a98df) (w 0x2922638c5cd0ef1 0x1d6a639c339066e 0x188a63ac7590a66 0xb6c3af4c77866e)))))) (q (q (q (q (q (w 0x16a43814c798e02 0x193263dcc250ece 0x31f60058007001a 0x31fe17682f51491) (w 0x2c003800d0c89 0x320e0df869e9903 0x1fd2200c28f0801 0x1bc6378878d0e96)) (q (w 0x1fd62ae825110a9 0x5e2642c48f0eed 0x2672127c33f049e 0x20642fe499d8352) (w 0x32262c685be990f 0x248a645c1a90d35 0x51436c49238922 0x323e1208b5a991b))) (q (q (w 0x169431c4c918432 0x2a7c003800b001a 0x325658786cc9927 0x325e2d285a10e15) (w 0x2dbe64b8b6f0e21 0x1efa64cc1a90d31 0x1a5a3dfc45d06fa 0x11744c649239246)) (q (w 0x9dc595498d86fa 0x2ac42cf8b249937 0x1c1264ec2e905de 0x1ada64fc77d0b3e) (w 0x194a650c6c90bb2 0x2c7a329c1a90366 0x2d1c3654ca3840a 0x2f3e49b8bce968f)))) (q (q (q (w 0x1972652c5cf0e45 0x17643864ca78366 0x8ac3cc4ca98df6 0xa6c2bd4cab8e4a) (w 0x32be5fd85fc995b 0x1952658c5cb0d91 0x1ada329c653156a 0x1c9255ac719010a)) (q (w 0x17543664815902a 0x1fce2e787f29967 0x270a44fc89f0d69 0x17243934cb58b9e) (w 0x167c3944cb78b9e 0x17343324cb98df6 0x2d407a822c9977 0x17343ba404b8096))) (q (q (w 0x6960d286a4845b 0x7aa65ec4d30809 0x6cc3da4cbf8756 0x1a340e287389983) (w 0x174c2ed87269987 0x6d40d7867e998b 0x1c742ea877a998f 0x71433b4cc5998a)) (q (w 0x176c33e4cc9836a 0x167c3d04ccb8d0a 0x16a43444ccd8e1e 0x176c37d4ccf8cf6) (w 0x2cac5e74cd18e0a 0x1c3724bcf801a 0x19d2669c00d0016 0x1a4a66ac1af0352))))) (q (q (q (q (w 0x335666a86770372 0x12da66bc8fb0311 0x11ac3af44b7810a 0x175c5574cd98d02) (w 0x1df409c8728955f 0x337624c869e99b7 0x337e13a82811901 0x33860d981c30ced)) (q (w 0x338432a81af0ca1 0x1d4403c866499c3 0x30cc3bc866511e6 0x338e63a85e691e7) (w 0x5dc0be843301bd 0x75413a836299cb 0x33a619d897699cf 0x334a652c5cb1949))) (q (q (w 0x1d42675c33d0676 0x21b438c8ced9316 0x335e4368cd699df 0xd6a678c1291325) (w 0x33d603a8cf384e6 0x18267bc48f011d 0xcf46734cf9877e 0x262e0d7898a99cf)) (q (w 0x197267dc3c5093d 0x62403a86650272 0xcf44fa4cfd831a 0xcd40ea836293eb) (w 0x340611a852e99ff 0x2cb600580071659 0x2152681c1d502f5 0x7c413e8d0589fe)))) (q (q (q (w 0x74c4fa83629a0f 0x342e04880ac9a13 0xd8a686c26906c5 0x1daa687c33503a6) (w 0x1de222fc68d08be 0x18843b44d1190c6 0x2b41ca803c8c43 0x2db43384395814e)) (q (w 0x2c9e10f8b2696db 0x21fa0cbc1971685 0xbcc64e487f8206 0x327613d8cde9687) (w 0x27025d2c4b51749 0x129c22c49c18962 0x12b6256898488b3 0x2e1a25ac4b51709))) (q (q (w 0x12ac49e49858b56 0x24f625389748957 0x317a4bac59f18dd 0x15446054b8584f2) (w 0x64e2ec8192970f 0x2eca130c5f704c1 0x15544714bb383ba 0x17be0d885ee91c7)) (q (w 0x10025c7c1b1171d 0x18242db44018ba6 0x302e2aa82628ba7 0x21b2146c1dd0519) (w 0x166c2dc44b98972 0x317e25883dc8b73 0x2d5a2d7c5eb0b5d 0x17244ab4b578baa)))))))) (q (q (q (q (q (q (q (w 0x129e25387fa92af 0x12aa0cbc0c5032d 0xce45c244ab8c12 0x12c62588aae8ff7) (w 0x1002557c60b1809 0x2d8c5cb44018b56 0x2e5e13c8bee970b 0xfea253c603094d)) (q (w 0x91c5ad43fb86e2 0x24c603c8930848f 0x1e0a5f7c65d0e32 0x2d2c3634c058a66) (w 0x1c841be87189697 0x1a2c2ec867c98df 0x19742ed866499bf 0x32ac139866c9a27))) (q (q (w 0xcec5ba4d158456 0x34660d189269a2f 0x1dd268dc33b06c5 0x1c7a68ec6a7025e) (w 0x17f238dc71b08ba 0x11742574d1f8f5a 0x144628888389a43 0x194c33381a50d85)) (q (w 0x194e03a866c834b 0x1a923d3c7a70f09 0xddc4dd41a38346 0x348e20984829377) (w 0x1eba692c41308fd 0x38c25c47af84e6 0x34a61fe894e9a4f 0x1b22695c8ff12e5)))) (q (q (q (w 0x176c3ba47db8fb6 0x32cc35b4d2d8e42 0x34be38d87289967 0x34c638f85d90f05) (w 0x34ce36389270d4d 0x2c8a69ac27b06c5 0xf945d24b2383c6 0x331c66486b89a6f)) (q (w 0x34ee0e1865e9a73 0x5ae057816b0155 0x34f638a81c50cf9 0x34fe32285450c69) (w 0x2fda6a0c4310af5 0x175c3974bf780c6 0x350e0e88bb08baf 0x6a434d81411919))) (q (q (w 0x285a0a5c14b0d72 0x19fa2d8c5fd0b62 0x176c3724c8d9a76 0x74408e4d3b8daa) (w 0x322c35c4d4581ae 0x351e0e881769917 0x352638a85db0e5d 0x322c0df81b50d25)) (q (w 0x1cac0da86bc9917 0x1cd40da86c69a97 0x1cbc4cd872a9a9b 0x6d4319499b8e6e) (w 0x322c0a581411a9f 0x353e6a786d88297 0x354639285db0ef1 0x2b2158c2b102fd))))) (q (q (q (q (w 0x7944fb4d5383a2 0x1c626aac1e703de 0x1f8a6abc7210aa2 0xdc1cc4d598862) (w 0x173c63740378a16 0x356e24c869a98df 0x357606580cd0afd 0x19426afc5cf1569)) (q (w 0x52a328c1c7038a 0x19320a5cc8b028a 0x23fc24f464d837e 0x1a6c0de865e9ac3) (w 0x21e42b241bd98ca 0x14b45ec82368acb 0x3196224848690f3 0x253a6b1c3a708fd))) (q (q (w 0x10bc08f4d65880e 0xe9c0ab84849acf 0xe3e1c783889ad3 0x11fa6b1cd631219) (w 0x13ca6b5c90d0756 0x35b65078385004a 0x2f126b7c28f1105 0x6c10248cd919a)) (q (w 0x13f42788399106e 0x2f1613b8b5a8037 0x17046b8ca650af5 0x1e46794d73889e) (w 0xdcc206890c99e7 0x35d60838a62921b 0xb12591c1ed1645 0x79c5914d77868e)))) (q (q (q (w 0x35e617383569647 0x16f26bdca5f0f49 0x239c2bc4c0d981a 0x24aa473c5c1120a) (w 0x2d9c27d84ed041a 0x35fe204894e9afb 0x2b2a6c0c38d0895 0x1fb26c1c94f099e)) (q (w 0xadc07047ed85b2 0x1c326c2c11f024a 0x224c37e4d878b3e 0x1c3442586969127) (w 0x362e1df83ac9b13 0x302a688cd110eed 0x22ac3904d8d8456 0x7c2294d8f8df6))) (q (q (w 0x2cc439b4d918046 0x2cc639c869b0e5e 0x1e826c9c2e706a5 0x1af26cac5ff0c02) (w 0x257a61ac6c1186a 0x167c49c495f8322 0x19fc54487309b2f 0xc8c6c94d998e7a)) (q (w 0x293a6c9c3831b32 0x1dc4397868515a6 0x16a439a4a4f9b26 0x64449f4d938dfa) (w 0x36661fd8cfa927f 0x2d8c3ac8b5f1195 0x1c1c4d687889197 0x2da437786c2935b)))))) (q (q (q (q (q (w 0x2dec3304b698f06 0x1b0a5bdc6bd0eb2 0x338667086870356 0x1b243868b8b0f21) (w 0x2dac3da87829717 0x352e6a587529b37 0x36763c181b50e6d 0x19826cfc1b50e5d)) (q (w 0x36863a9872b038e 0x368e33281c70e5d 0x1b2a6d2c1c70cd9 0x367c3604da796d6) (w 0x36a66ce86c89b3f 0x25f26d5c27106b5 0x327c2fe497d8322 0x17ea6d6c1911b2a))) (q (q (w 0x7146c945fb8322 0x2b6c3974daf999e 0x36c60c884be95b7 0x344639783231a21) (w 0x1de26c3cd870f39 0xc042584da79b4e 0x6444a54301873e 0x238a6d9c5a91297)) (q (w 0x17ba6dac6650456 0x9bc4cc45ef8c0a 0x7b26dbc1cb0cc2 0x14fc46e8111010e) (w 0x25246dcc5610796 0x23e4134826f0cc2 0x12843a98db71aea 0x127a4a4c1910912)))) (q (q (q (w 0x25246dbc36f06e2 0x13a457e8c589293 0x9fc13c88cb16ba 0x35d44888db904d2) (w 0x127c1e2810308a6 0x71434089c90856 0x12844a481a11b42 0x1cac3a983831b6e)) (q (w 0x134447a88e69197 0x1fcc2448a4f135e 0x72419182fd0706 0x239e25081cb1b32) (w 0x19b24a4cdb50eed 0x9a4137856117d6 0x25266cc894911f2 0x64c28e89a908e1))) (q (q (w 0x26a60c8839f0456 0x66414d82af1761 0x23fc227857b03ce 0x237421584330862) (w 0x12846dc83c5093e 0x2ee40cccd751b6e 0x239c17e88cb1292 0x26a46d2878291bb)) (q (w 0x2e6417e87f30912 0xbb45c848e78646 0x167c34587910f3a 0x1c345ac81c50b52) (w 0x9e42fe89a90f06 0x1224473819904fe 0x2e6446583830fe6 0x23740d0832305fa))))) (q (q (q (q (w 0x9842fe48e78322 0x6644a4c19104d2 0x1ddc6d1822b0e0a 0x23740d088e70ee2) (w 0xbf45cc83830fe6 0x53e0c8814e91bb 0x242a473c58d12d5 0x134457e4a4f9032)) (q (w 0x29542c688e70b82 0x72c0cc827f04f2 0x64449841998942 0x242c0cc88189263) (w 0x1cc41cf89310cbe 0x2e6446e872f0e6e 0x199a0ccc8cb05fa 0x70632886870382))) (q (q (w 0x360a328c8191271 0x2ee42b048cb9aea 0x10ac24f83c50796 0x6646db82fd1196) (w 0xbb46d785fc91bb 0x25242e08c070e0e 0x307c2b7822317b2 0x14b42b0855b11ae)) (q (w 0xf2c1df8a0d0a4e 0x232c215849f078a 0x36dc2ab82fd0fe6 0x64446e81990706) (w 0x88c13487c491bb 0x14b42b087351263 0x127c1e283cb141a 0x1bf4465842b14d6)))) (q (q (q (w 0x23746db82fd105e 0x2b2a0ccc3450332 0x112c22784e901fe 0x1cac2a687369197) (w 0x1ad42d48c3491bb 0x16cc4ff49498d8e 0x2a3a2d9c191097e 0xbf41a449ff8456)) (q (w 0x367c3b84a8f8332 0x133c1e58d6095fb 0x14dc5244a0d941a 0x2ec62b185610a12) (w 0x2ee63c085a90e0d 0x166c4a54beb9296 0x360e694895e9ac3 0x265a5a0c2d31681))) (q (q (w 0x272c2274997878a 0x30d64078c349397 0x33ea695c4c51a55 0x319a4d7c9af134e) (w 0x319e13b863f0f6e 0x134447f849f132e 0x2a3c0cc8c35135e 0x3666258878299f7)) (q (w 0x12c609c84b11b0d 0x1ff63af87fd1295 0x12243fe84b11295 0x9a41408b7a8963) (w 0x27fc33647fd932e 0x24944cb82690502 0x24a4ffc1390ffa 0x252c140866b0b52))))))) (q (q (q (q (q (q (w 0x134447f849f132e 0x27fc3fe8d990366 0x26bc26888ff093e 0x122467d81390962) (w 0x2da2258ca8f0332 0x66424484b10c06 0xf141e588d68963 0x27fe215894e8ffb)) (q (w 0x36dc3fe8b69893e 0x33ee2588b7b941a 0x33ec633899716d1 0x283454781991b6e) (w 0x35843c04c678962 0x1f5c3f04cfb8f12 0x319c2588a0d19f6 0xefc5ec899699f7))) (q (q (w 0x12c45068bea9ac3 0x1d5c6d9870097d7 0x17041e587c69b33 0x10ac53582f3093e) (w 0x2fe40d7894f199e 0x33ec5f58d990fc2 0x28345478db718ce 0x360c36147c78962)) (q (w 0x12c450687c70c06 0x36dc17e87f30912 0x31c22844b18332 0x283460f4451800a) (w 0x10ac46547c79732 0x19941408997093e 0xf7c1f38ad31222 0xbf424484c1097e)))) (q (q (q (w 0x32b2465c1910ee2 0xba421584310fd2 0xa044cb8363093e 0x6bc0d986850cca) (w 0x341c67588cb0342 0x1d443b884a105fa 0x23fc3fe849e9197 0x1b046db88cb09a2)) (q (w 0x244614089969197 0x2562535c5a90e09 0x127c488866507ce 0x232c4d784d111fe) (w 0x1d4436087710912 0x1dc43018b7b0322 0x2a3c3e384b10332 0x19942988a249197))) (q (q (w 0xf841f183e70552 0x1d0c26084bf07be 0x12fe0c886030ee6 0xbcc4888c530b81) (w 0x6bc0d986850cca 0x1d4446585ad097e 0x1f1c25887710d82 0x1fcc2b38489151e)) (q (w 0x1faa0ccc19905fa 0x10c42bd85c108a2 0x36544a544518856 0x12fe0c8898e8963) (w 0x361a258c83d0961 0x12243e3cccd10c6 0x12c440c84b10646 0x12c60cc84891a22))))) (q (q (q (q (w 0x6443ad8a150eb1 0x25662fd8da69197 0x25643c189b30f31 0xbf43f988cb068a) (w 0x14cc18048cb907a 0x1f1c6668d870603 0x1fcc24488cb0ffe 0x12c40cc883d05fa)) (q (w 0xbf43f9883d1b5a 0x64468f44b18332 0x1eb44a547c78fae 0x12c45068d1e9197) (w 0xbf43f981991b2a 0x12c450687d70322 0x66441e894a8963 0x232e0cc88cb141a))) (q (q (w 0x25661388b410999 0x9c426682d31101 0x220663a875b0e56 0x25664ac89a90f31) (w 0x256439c88630e6d 0xc0439b48819102 0x2204191872b0e72 0x283417e87f30bee)) (q (w 0x232c25881990912 0x1d5c2d487008603 0x1e442d4870c9103 0x263e1918d9292b3) (w 0x1fcc474848911e9 0x36dc258819905fa 0xc04465898f0602 0x180430287388603)))) (q (q (q (w 0xc060cc83011197 0x13a42bb48f5868a 0x3a44c5498f8b7a 0x1d4c35e86810e02) (w 0x1b2c5f686c89317 0x6bc0748d9a9353 0x2dac3c1868b0e1a 0x1704179898b1352)) (q (w 0xbcc6738660944b 0x1d645ae898b19ea 0x23a4c5c75b0d7a 0x6cc0474a8f835e) (w 0x1a2c1798ce70cda 0x1e643c18b59151e 0x16344c589a916d6 0x12845a88489144a))) (q (q (w 0x26a657886ca9317 0xc040cc8a0d1315 0x2522180c8f50962 0x23c361494992be) (w 0x1e4c2d4870e9317 0x15bc2938948944b 0x2526474894f07fa 0x2522569c5a90cb5)) (q (w 0x11441ba83cb077e 0x122447a83011b6e 0x12c40cc82fd0fe6 0x23d63018c228603) (w 0x112a180c1990602 0x28346884949931e 0x2bc618081990912 0x6443bc86010981)))))) (q (q (q (q (q (w 0x25c66c889709683 0x2b6c08184530712 0x2d040d08d9f1b46 0x10ac24f83c5079a) (w 0x36dc5788489129e 0x1de43a8877107ca 0x3432578c1990602 0x214342835b05e6)) (q (w 0x33ac1a286c1035e 0x1ddc04781a116a2 0x12c45788489141a 0x1de43a887710942) (w 0x1dda578c1990602 0x253c2b789b710ca 0x1de430087f30912 0x66447485810602))) (q (q (w 0x2bc4228849f077e 0x66617e84b11b6e 0xc061cf819113a1 0x31b2228c1910981) (w 0x30143c244b18ffe 0x1e1443187828983 0x219603c800e8c03 0x11ca4e8ca6b0ee9)) (q (w 0xe043e644738322 0x3334047881a94d7 0x2d061e2855a95e3 0x1cc435281a70d85) (w 0x31c2bf41a79916 0x2e525f5c44f1596 0x30163bb854d193e 0x47a0c4c1910311)))) (q (q (q (w 0x2c32611c0d701fe 0x2b941ba4b0d8322 0x1af41f286ca95cb 0x257e2ed895e98a7) (w 0x6fc3514c6787fa 0x32343984c6d8e5e 0x1fac48f4c8b8382 0x320c3954c8d8536)) (q (w 0x6444108c869907 0x1c8c28b8724995b 0x18143974cf58e32 0x31d44df875a99f7) (w 0x1cd445086fc937f 0x2e8c5794d0d92ba 0x34160f88d049747 0x24ca688c42b1a81))) (q (q (w 0x26bc39449338322 0x1c8c1c186fb1b2e 0x24e268fc1990e32 0x19526a0c7831036) (w 0x6444d64d83829e 0x62e0c8818a9b2b 0x1c643918d970df5 0x10ac2274d978e52)) (q (w 0x12c60c884b09b33 0x272e07181911395 0x2e546c3839f10da 0xd1c5cc84b1186a) (w 0x12245fd8d1f0706 0x3012436c9af0322 0x21b43a88cfb135e 0xe0c6cb486d97f6))))) (q (q (q (q (w 0x2e641c189ac980b 0x203c2fe49ad8322 0x321c61ac191036a 0xe0c5cc89ad068e) (w 0x21b40cc8bfb180a 0xd1c6cf49ad8322 0x26b438e8771180b 0x21b60cc886d135e)) (q (w 0x17f2258c8210961 0xe0c5b189ad9102 0x2d8c6574c878322 0x6442384caf8322) (w 0x2564238c39f1a52 0xe0c5fd8c87195e 0x321e4368db70912 0x33ec382819112b5))) (q (q (w 0x21b45b18c870eea 0x167c485486d97f6 0x1c8c2a6871f0df6 0x66439481990e32) (w 0x2fba643c86d0686 0xe7c38f849f1222 0x64438c87230a9a 0x2fbe30187529223)) (q (w 0x134447f83431221 0x21b46438199135e 0x26be1a1871c9223 0x21b643681991222) (w 0x12fc1fe8d2b0a2d 0x122438c87230e4a 0x321e0a081e69223 0x1cda0a5c14b18b5)))) (q (q (q (w 0x17f2328c8210ca2 0x35043288c3515e2 0x20f424483470962 0x2fec43689111042) (w 0x1e62258c1910332 0x145c3c245fd87ca 0x254c3ef45178f06 0x8ec18d46518afe)) (q (w 0x29b457980090282 0x2ed40bb48219656 0xbdc08b811501fe 0x127c1e6882103e2) (w 0x25242e284310ae2 0x254c22584e9068e 0x131467a8a57089e 0x12c40cc886d0942))) (q (q (w 0x20860a28c86822f 0xf741ed839f0bf9 0x16d422945fd8322 0x24142e084e91656) (w 0xc6c1a3822f0b7a 0x25ba2dac82103ce 0x7d417b49118322 0xc6c11d89050b82)) (q (w 0xc50781051222 0x105c2ba856f0b6a 0x33d45fd811707fa 0x21b425084b1098a) (w 0xe0c67141178332 0x1fdc0c68d828aeb 0x113c1e280e30162 0x15bc5cd821b093e)))))))))) (q (q (q (q (q (q (w 0x34e448285c50862 0x122426285170706 0x140c1a38a6d0322 0x2fec0cc8cf50aea) (w 0x5d418e8489098a 0xce419b8b2b02da 0x12842628cf5022e 0x45e258819910da)) (q (w 0x1c8c39283010e3d 0x50436e43018e32 0x16044df4517828a 0x1cac50b82d30b82) (w 0x12241a38d4b0eb6 0x2145738ad88aeb 0x20f43c186c3073e 0x23c32245b58322))) (q (q (w 0x52e0a281410296 0x1f7c20b81e30635 0x1cc2fe46518ca2 0x1944005822f00c2) (w 0x2b644b283770296 0xf3441e83470b6a 0x12241808575155a 0x2a3c33c414b9ada)) (q (w 0x320400685bb0242 0x11245ba8c730016 0x2b644b2857f0af2 0x2ab41a38a2d0622) (w 0x140c27745b58672 0xc1c280071572 0x5cc19c816d0b6a 0xc0455685750296)))) (q (q (q (w 0x225c346414b8912 0x5b60c8870f0d96 0x45c47f814b093d 0x2fec25081990962) (w 0x23a08bc86d1b16 0x1de43b8814b980a 0x122408b87510e3a 0x1baa08bc86d0332)) (q (w 0xe7c1a28719156a 0x1c6439187250e3e 0x13be094818a8963 0x45c4d783430961) (w 0x1e6208bc86d0332 0xc02258cb8b04e2 0x12c439b43018912 0x232c41e89ac8963))) (q (q (w 0x11c425845758322 0x12242ba8bfb068e 0x36dc0cc8bfb0602 0xc041a1886d022e) (w 0xc064368bfb0332 0xd1c45580850d81 0x1d4439782710e0a 0xd0c3ba81990e3a)) (q (w 0x45c180871d0ef2 0x22fa08bc19910da 0xb6c2714301898a 0x12c65bd811688e3) (w 0x28342e688250f8d 0x1f22258c4b1022e 0xf2c4cb852d04d2 0x256c37d44e3877e))))) (q (q (q (q (w 0x6643f98d570e42 0x6441c18117141a 0xadc52d8b8c8aeb 0xe0c60f8d0d05a6) (w 0x291c5ad858d0b82 0x14241118313062e 0x14e42968269068e 0xf2c1e289970ab6)) (q (w 0x1c3a189c49f077e 0x23a218bc7930402 0xc4c293894f0ade 0xefc1e584b10942) (w 0x28344ff849f0aea 0x14b2189c1171b6e 0xefc1e589971262 0x12844d987248943))) (q (q (w 0x1c8437d871f0b52 0x66438c87f31aae 0x36dc50689ff093e 0xc4e1898343022e) (w 0x8040a584e30ef1 0x2da42a8871d0912 0x36dc50687710eea 0x1c140cc8751022e)) (q (w 0xc4c38e83430626 0x4540bb41178332 0x666042818a8297 0x12e2189c1911269) (w 0x285c3ad44a181d2 0x138e64187528963 0x14e635581bf0f09 0x15d63c487cb0f09)))) (q (q (q (w 0x16d63c481b50d9d 0x16ee38381b50d69 0x2f122feca810e09 0x5140bb465184fa) (w 0x253c4ff8b168dd7 0x2bb43af47c7822e 0x167c2d287a28f93 0x1c442cc871290db)) (q (w 0x6440c6489790da 0x110e0c88442831b 0x63a261c1910985 0x64423a418f8322) (w 0x12f60c884bc88eb 0x1112223c191088d 0x64423b44458322 0xf660c883d888ef))) (q (q (w 0xf5a1edc19107b5 0x6441ee43d78322 0x232e0c8890887bb 0x2652474c191124d) (w 0x64400949058322 0x2e60c880b88027 0x2942484c19113e5 0x6444da49118322)) (q (w 0x24c60c88a1e924f 0x285249ac1911321 0x6442e849498322 0x256e0c88a908ba3) (w 0x26aa4b7c191174d 0x6444ab49918322 0x10ee0c8843a92af 0x2e3a4cac191182d)))))) (q (q (q (q (w 0x64449749ab8322 0x26b60c88cfc925f 0x335a4d7c1911a31 0x64467749b58322) (w 0x266e0c8899a937f 0x250a2d8c1910b61 0x64469949438322 0x27ce10a89768323)) (q (w 0x29ea4ffc3450d99 0xbac5304a0d8a12 0x287e095818a942b 0xea41e880510a59) (w 0x3ac46686b480a3 0x2336249897c81d7 0x23324bec3fd0889 0x9dc29d4a2d873e))) (q (q (w 0x14dc5ec8560948f 0x295e071818c94a3 0x296e35383290e41 0xf62530c99706e9) (w 0xdf42234a7b8736 0x187e30f86629503 0x285a548c37707b5 0x12e255ac2710586)) (q (w 0x9cc55cc2650592 0x1d7404285f70ce2 0x2142fb8ab884e7 0x1e1c59c86ac9573) (w 0xd8c15e8c9319ce 0x9cc0eb8ab904d2 0x1e7c2e08b510eba 0x21b45b782f31722)))) (q (q (w 0x63c112832684e7 0x7ec0ff82a104c6 0x9d41328c930592 0x1bd43a6878f04d2) (w 0xb263ae80850bee 0x339c3c381a90d59 0xb241b182bd1926 0x6842e083430e4e)) (w 0x2d441a28c9504e6 0xb264368b6f05e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,8295777898883607280199393268129810),(13,1085494517749588166),(27,596751179678757247349001887889),(33,149740858133950313615905911818421281112070),(37,144292186425721043604700185687782081126423),(40,8707921669663579807883),(56,544755279439118145865691332752),(70,10604380303),(71,508960090381475872),(73,12953460790),(74,869293696008462390),(92,836883134074858718549053702214),(95,8117414157133615882380),(103,134704335896755),(106,64469342855604394662855955021918552082),(115,1012654900665982928595003260938),(117,117658348617751),(136,8744693534779314937998),(139,133605495619799),(154,117570471193471488694116358),(165,465521373494125413362618785932),(167,4722803382616336891921),(169,990912328639144095),(172,7490215850328657715346),(173,981886983952629915),(174,133601266884638),(175,981886983818403975),(177,106106496229393),(181,62871116281940435107168392),(182,8855148807692109864992),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,69519064501586090686414870),(201,58827899101234),(202,15435825191),(203,85222285762590),(204,43432857034778),(206,1121528813870399654),(209,702614320642777113),(210,86871888756769),(211,105563720744993),(213,79167052046361),(222,864776900026572833),(224,83572547919905),(231,127008760782983),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,224308023312483),(257,71637378225854510466957447),(258,11275657350),(259,1121530463943221474),(260,15436406918),(265,1121524415823773900),(278,126458467934310),(283,102266125508746),(284,128655344107691),(285,128654404575370),(286,321263112565330333312722423503567937839244),(287,16616688737389691836617105506075492358),(291,130304208887976),(295,4462605538907061055616509398958228),(304,4390617855957936767018),(313,599221315330160136495489613855),(326,2028404386284037923462673126735878),(328,11289920815357093109778),(333,102266662445202),(334,136353804386393),(335,133053390676114),(340,174244845024627648672153992428910467940418),(344,66497856869826268782346380),(353,4390680905253208326175),(354,14362820694),(356,73147133219027982524235831),(358,517946396499173398),(366,102265185591326),(371,136349642924089),(381,136351858401432),(384,1058456975589851235),(393,355801964828868625),(395,131956831289383),(396,8892398125847945208020),(429,58827831902222),(432,436884901942657053),(438,14942313105852063088706),(444,4353868498393367126038),(449,1572993),(453,1058460825156141226),(455,128108541304966),(458,435805674616520401644369838214),(462,2028466290842674116885172300431366),(464,127007620407462),(465,12175328519691929477130),(473,4243021385370123362333),(477,9187293788211378331784),(487,1117024664621293736),(491,495439944778072134),(492,495439944778072078),(493,495439944778039310),(494,495439394686681102),(500,79172421288017),(503,6678437513345541177480),(508,16107839632),(509,14295900304),(512,4243192539750297198647),(514,1085496717980950733),(519,986404330562715795),(526,8929215044004330766538),(531,716156463526002742),(532,1121529913046376658),(541,316941969902793790093026131999),(545,531473140380483654),(546,531473140380483606),(547,531473140380385302),(552,576514084792041504),(556,436899197137412125),(559,8855401009271242760281),(560,963853889651286094),(561,128108541436114),(568,40377896820013243930760189996981215270),(569,549489738181656602),(570,549489738181591066),(571,549489187821797402),(572,995415928602190022),(592,355814609279770649),(593,32438948716573),(595,8965554519018503102495),(596,531486884946960443),(597,544988886527975456),(598,436881601528569878),(599,517963990832963606),(600,1080906795884937248),(601,409860003831472142),(602,463918595677175839),(603,391856600438267929),(604,43432857034774),(606,576514084792107088),(607,481935743771099215),(608,131957099700320),(609,576514084523606048),(612,194620672491619),(613,194621209395299),(614,35738087784496),(616,15705358563),(617,16242229475),(618,16242262243),(621,1121529913046393045),(625,105563585888289),(631,85214298890254),(635,9150675058121249792105),(648,74962293200719305290121384),(651,842259452384034894),(653,59380809154619),(657,127008761233555),(668,1080949679992610849),(669,9187564032779745624237),(690,72846488539933668825939982),(698,9150665977251427180576),(708,436879402505281550),(714,134706416476340),(727,4464648044775266025504),(728,316949526759176629638721445920),(729,2596450523210584573112059611578399),(730,1116979577060073505),(732,4722911475606074622008),(733,86865781112865),(744,70376462573671),(745,4464643554371925901368),(747,981890280138301504),(751,4538444028819114754080),(759,35738154688529),(762,1121528814205796553),(764,129207784546474),(765,64878770241595),(766,128657491189814),(768,1080992559872573500),(777,14351864145614343323654),(778,544999333096251417),(779,2312442300355490579888528234397714),(780,14942159955973048975366),(781,14315123789751604543522),(782,15089887040847405711394),(783,963857191340261391),(784,1053959970750283865),(785,963869287847886934),(786,7121294485151041167390),(787,990912324880752787),(788,3350835),(789,136349911801884),(790,3186995),(791,14315123807345938333762),(792,282270278373146871828672757766),(793,711649014735487006),(794,1035908187906162790),(795,1099011915513651410),(796,1089951383434608754),(797,1058466873409683661),(798,15052993570294320398402),(799,8892199937224012447774),(801,3187027),(802,1080944184179867760),(805,1085496168627699915),(806,47153494035810483368894497),(807,1116972981198831736),(808,1085473625149415595),(809,1053921484755689487),(812,544971292731129894),(828,684627416971264024),(842,1053922586415644778),(857,391843406298734618),(873,80273610948662),(874,837749804301860922),(876,864771402066083904),(878,80273610948686),(880,1094498968695120058),(882,981864992377716826),(884,80273610948704),(885,56826413324833400558813323),(887,414381198463688735),(888,594245071879327059109264850984),(889,1090000867430719627),(891,3579078221300412702737),(892,53332421574688),(909,963872582959571002),(973,16242262139),(978,133605361377478),(979,131951059796017),(980,131954281414705),(981,508960089509019718),(982,16108011631),(983,508967233851219985),(984,576496490189684753),(985,4353927053985891008567),(986,3579078210303484485654),(987,9187347845151808798750),(988,837722313356206107),(989,1094503917638443206),(990,436897547735801887),(991,36573806509518714615291935),(992,9150666051479267770566),(993,71334740879533037279838348),(994,495452587550965802),(995,1035949424961577160),(996,136355683147854),(997,544997681681326112),(998,118210788794503),(999,128657491705979),(1000,131957100691567),(1001,66524815990816),(1002,16644751479),(1003,16644882551),(1004,614088687900872197106937569428),(1005,70729023347880444159049742),(1006,105563720646689),(1007,1094477525801844870),(1008,531485235679551519),(1009,136355885252793),(1010,118211527385238),(1011,126457864577158),(1012,118211795427475),(1013,102266997989522),(1014,4722659249284708565017),(1015,963850593868234838),(1016,707150362641645626),(1017,14631256187),(1018,1085496168627544240),(1019,10604380175),(1020,8375353294700218466342),(1021,8892389092256384262289),(1022,9150670554528803823816),(1023,16643973198),(1024,105561102934080),(1025,117660630048832),(1026,117658348347422),(1027,1117010368217661497),(1028,136353803870262),(1029,136352327532601),(1030,66528171753532),(1031,136350046019614),(1032,131951999442974),(1033,10670784566),(1034,1080966174814453809),(1035,120410952876179),(1036,136352327721024),(1037,16643973216),(1038,1094504467595583658),(1039,7711315536895384674336),(1040,1022419930287661190),(1041,9187528005075795230806),(1042,2031745),(1043,134706416558269),(1044,126454441304094),(1045,128653464559646),(1046,1053928081825734717),(1047,12885811264),(1048,134702188167317),(1049,66196252509633430609363084),(1050,118211795402899),(1051,132505111175335),(1052,9150670557827942449320),(1053,74959230563730791508213790),(1054,16108044399),(1055,8892199940522547437706),(1056,15704383584),(1057,14631010397),(1058,129206173802669),(1059,131957301846188),(1060,35737886261277),(1061,58827831746586),(1062,517946946456313882),(1063,6494024117452704669832),(1064,4501541544470376103978),(1065,130307833077932),(1066,1085496168627437740),(1067,8892384587557446713513),(1068,986406530189934742),(1069,136352328261805),(1070,864792845160382608),(1071,508960090113040416),(1072,126458467663911),(1073,62129588371516),(1074,5387097863744825974799),(1075,7674750867052342616200),(1076,4353949547791886106646),(1077,4353949571981410492438),(1078,136355683164215),(1079,36574359983911165934452791),(1080,8966135553749580988562),(1081,8596759265629327753272),(1082,1116979576859156510),(1083,4353683833213707083801),(1084,8707921659766498533514),(1085,7416487435123968778406),(1086,9150639008432972570679),(1087,968361341193633816),(1088,15436013646),(1089,4501550554418946654258),(1090,986375739971518560),(1091,4353724365610353369110),(1092,614082944101024231350946201632),(1093,121510196510876),(1094,128107534688406),(1095,1058472916629209118),(1096,797207507151290400),(1097,1116998270905221177),(1098,1117021362931564587),(1099,16644980855),(1100,8043645160598039691296),(1101,576522879072731165),(1102,531481384637095958),(1103,129203220439070),(1104,495452587550916622),(1105,129207784136843),(1106,1085497266260017296),(1107,129207784038539),(1108,4353683833214512390169),(1109,56628540211214),(1110,4722911454162376327200),(1111,517949695235383338),(1112,508942495712018457),(1113,517946396499173414),(1114,7084261359569871495198),(1115,36876591447815424003498039),(1116,4464643520833666670617),(1117,968389381894381715),(1118,4353927054535982366775),(1119,1058470170803519626),(1120,508967235394781198),(1121,58336906516558436010918024),(1122,851250702679670816),(1123,396364601467789343),(1124,131951059542065),(1125,8121114734),(1126,50032745603101),(1127,1094495120404332698),(1128,864776894657568827),(1129,990912328974876819),(1130,85768349950013),(1131,9150670557827942711496),(1132,986406529518493846),(1133,120410617782426),(1134,128655746261056),(1135,136905439903956),(1136,118207903088787),(1137,43435071717393),(1138,517972787999858743),(1139,1121529914053157045),(1140,265729972281516054),(1141,136355885326525),(1142,58337054090517623562469515),(1143,128107333427404),(1144,6442704911),(1145,1080983767000760358),(1146,1966209),(1147,531481384569946134),(1148,35738087718944),(1149,837756402579128347),(1150,133605361377430),(1151,133605831188693),(1152,1094498968963555482),(1153,1085496717980573866),(1154,576527829895405623),(1155,79168461332495),(1156,495447091603677254),(1157,64878568808539),(1158,1094503367077224661),(1159,544971293066723360),(1160,616566985867583820107105132576),(1161,73752592532275843088703636),(1162,1085497268139204777),(1163,648571677017858102),(1164,109412682498185),(1165,136902553567369),(1166,1121528813870252208),(1167,6789217058629136621704),(1168,986399382491603098),(1169,47152055005101508593631263),(1170,355801964828901393),(1171,53331682918429),(1172,7933050323380293140618),(1173,1121528814071316649),(1174,900821639964467334),(1175,576527830633791591),(1176,616566985867583820107105140768),(1177,4058720588815631900689),(1178,53332220059677),(1179,98968060395688),(1180,576525630670856271),(1181,436884902009831449),(1182,508960090313981969),(1183,4501487489728901693519),(1184,75264634813603872468910150),(1185,66196141802131443843530784),(1186,117570471175457090184601610),(1187,55616491349509745386070151),(1188,7919771755),(1189,70376663924827),(1190,1121514518809747640),(1191,126458267320520),(1192,50031738896413),(1193,14430126215),(1194,4722911482202070376473),(1195,64878904483950),(1196,128658296463466),(1197,544988887132012576),(1198,105563719991311),(1199,414381199000559647),(1200,549492486960726090),(1201,896308694488260742),(1202,136904701657257),(1203,8966176093294126874824),(1204,1044962122311319752),(1205,136905574195431),(1206,53332421525578),(1207,414381198463688730),(1208,64987437370481044064665735),(1209,1117026313418997970),(1210,4464580493531110973495),(1211,1089970077414260850),(1212,986403780672577675),(1213,4169428084752130891850),(1214,950324398467506198),(1215,9003002017000365203609),(1216,1062978719844090060),(1217,133055739748507),(1218,391843957598109727),(1219,1121528814205984976),(1220,119861129699418),(1221,5829680084632947916830),(1222,36574359938868021761269782),(1223,9187577560622601748679),(1224,73448811158990298909474842),(1225,436866758121570326),(1226,864777994168958998),(1227,132505983885488),(1228,436884901942657056),(1229,70730204092630148252696602),(1230,3579078225698190778397),(1231,133605831123122),(1232,1085496168627699916),(1233,103916332540050),(1234,15089887047995372142626),(1235,1121529914053157077),(1236,1080992564033462302),(1237,35736208457745),(1238,8043618164835040354326),(1239,265729422391451670),(1240,391843406298734606),(1241,549504033309335631),(1242,6862900449925132443670),(1243,1080993118353596618),(1244,8966198612941531087050),(1245,14428987415),(1246,833236304170188832),(1247,981886975495888918),(1248,481935193277063238),(1249,837768498281513018),(1250,941311152100073486),(1251,544757697290793403921059741836),(1252,118211594150041),(1253,7932649441433288785943),(1254,8597011493599558443158),(1255,576527280475308124),(1256,126458467901530),(1257,1089990971021230278),(1258,1089998118048161993),(1259,1085494518957547718),(1260,1085494518957662409),(1261,9187573052624927908041),(1262,127008023060630),(1263,8966203116541158547657),(1264,132506990485703),(1265,132506990485680),(1266,118210788843673),(1267,133605092925590),(1268,127008022667399),(1269,1085495067505336465),(1270,9150679564477508780242),(1271,1094504467595583690),(1272,1044962121573015718),(1273,8929057396574412701810),(1274,869298643206905995),(1275,1117026313418735794),(1276,62871706699349633019265160),(1277,8892199941622528737425),(1278,4722915985802033373243),(1279,133053859905566),(1280,11879637126),(1281,103916332474506),(1282,8966104026352293486731),(1283,6936804533563976482933),(1284,127008761258150),(1285,549502932388159548),(1286,136905372475561),(1287,127008022642823),(1288,63475173277808086433841299),(1289,3624132623),(1290,136903493427381),(1291,62126769504288),(1292,136905439977673),(1293,101709188128800),(1294,121510733349021),(1295,265729972281516046),(1296,127008022716551),(1297,576514084724932640),(1298,131956831346800),(1299,127558852821160),(1300,1121529364297343187),(1301,75264561580636860103483546),(1302,481935193209790493),(1303,1058466323184050376),(1304,1121528814004502732),(1305,102266125508763),(1306,8670987640872774353051),(1307,1121529364297343197),(1308,136904768495769),(1309,1094495670428213395),(1310,136905372786914),(1311,136905439715529),(1312,1121529364297343188),(1313,134706416484541),(1314,6789163015433339715729),(1315,9187564032779745763501),(1316,810742502202261534),(1317,1121529914053189863),(1318,73450582456301171074187318),(1319,9150449812168042569792),(1320,1085496716772851885),(1321,680096872194629658),(1322,864790096045736000),(1323,83015275634702),(1324,53199119357155448965939336),(1325,1035930179346415677),(1326,1085497818096500936),(1327,1040449725651321031),(1328,1085489020459876528),(1329,133605092409491),(1330,102266997989527),(1331,1085495067505270953),(1332,1085497268072095913),(1333,118210990121095),(1334,136904701190297),(1335,4353895520541424107599),(1336,48362678163893039809028237),(1337,5903674262249538740366),(1338,58337349238422802915295372),(1339,136905372541043),(1340,680108418677530674),(1341,914291202865094670),(1342,8375353294700285845542),(1343,116009685147786),(1344,4353895520541424082966),(1345,716158662817660982),(1346,945853786403807286),(1347,9150301215920327696438),(1348,544988887332945945),(1349,1094503917571096746),(1350,12483256374),(1351,4169401060405050335257),(1352,896276804355612686),(1353,1040455773099180166),(1354,123615100291544634567647238),(1355,120406858768467),(1356,14315123796898967068706),(1357,122407096840658888262115334),(1358,14905419607257672720418),(1359,98967590600758),(1360,11879637135),(1361,7084252339176946802713),(1362,851247403742085146),(1363,1085496716772876464),(1364,62871485144761566481203340),(1365,869298643206905910),(1366,1121529913046163637),(1367,544971292730982417),(1368,869296444452053046),(1369,409863302299230222),(1370,35969712453515984687595551),(1371,1094503917571063974),(1373,4501501008774590709819),(1374,114912589840528),(1375,1094503917638443174),(1376,995415378779332754),(1377,7416311777694326096007),(1378,131951059804241),(1379,7932816107058786025568),(1380,98416425255046),(1381,1094498968359354514),(1382,1094498968963571890),(1383,1040449725651320982),(1384,1094498968963571893),(1385,79172823998480),(1386,752166012648308758),(1387,8043748777478558138458),(1388,127008761233542),(1389,8043645190835213647905),(1390,8633625718431194505242),(1391,6789122481387425939603),(1392,9150634525731381903510),(1393,136903225057464),(1394,8523413693781327315078),(1396,1053962723422060682),(1397,8375371309099063795754),(1399,56630687883318),(1401,968389379210018962),(1402,10603642895),(1403,1085496716369961130),(1404,990912328102027403),(1405,1058466873409249419),(1406,981890282486972449),(1407,1085494518957547689),(1408,7416311777694326096017),(1409,7416460396482029322385),(1410,544998783004925981),(1411,436884901741330463),(1412,1094498967956816050),(1413,1121528814205984944),(1414,549504033108009025),(1415,86869405491230),(1416,9187577554575019221164),(1417,132505379938449),(1418,990912328639144093),(1420,981871586695684126),(1421,131947905556534),(1422,119860794843274),(1423,9150666051479267508390),(1424,1062978719843827884),(1425,1080993112984207494),(1426,1116991675178483832),(1427,128103306305670),(1428,9150675030637351862389),(1429,124806650757288),(1430,98967590600871),(1431,1103448986499252316),(1432,72544183234994528905068603),(1433,508965588275257404),(1434,1099011914909573335),(1435,133605361377415),(1437,990912328102273181),(1438,508965587939500061),(1439,1058466323049701515),(1440,1085497268139434189),(1441,869296444452053111),(1442,1085481873164337325),(1443,1080950781651591198),(1444,9150296692529155244062),(1445,1035914781552861214),(1446,1040418382992457758),(1447,127004197216286),(1448,136904701386921),(1449,1094495120404078731),(1450,810742502202212376),(1451,66499000662499239999717418),(1452,1053941280395296874),(1453,98967590625448),(1454,98967590600782),(1455,15435677735),(1456,136905372401833),(1457,15705358447),(1458,981870484633411611),(1459,1121528813870399656),(1461,3948017612972643278879),(1462,133050571571215),(1463,16242229367),(1464,810742502202146832),(1465,128655343140907),(1466,98967590600800),(1467,711654509138894875),(1468,1035926881885814886),(1470,1094502817254269129),(1471,1094495120404390089),(1472,1094502817254269082),(1473,4058639521273291726862),(1474,1053968760601706510),(1475,463924643528040503),(1476,968389380619190406),(1478,539805937133561809179447034001),(1480,136905372786872),(1481,133055269232695),(1482,70376932425838),(1483,1121528812594897041),(1484,1917039),(1485,1080969476101775532),(1486,102266662445195),(1487,594274090083926924079702065292),(1488,1121498023584800846),(1489,968389380619354264),(1490,463918595744325646),(1492,14942313113000029519938),(1493,15052993577442286829634),(1494,11289920815357093109783),(1495,7896048723000072126550),(1496,616566986015657720641381187614),(1497,30225580726326077035995175),(1499,1040455773099180175),(1500,15436013664),(1501,1121530463808970936),(1502,1098995969708179513),(1503,35738154893344),(1504,544971292999606304),(1505,995362595643334716),(1507,70376663924795),(1508,851243555451494426),(1509,1085496717511073962),(1510,963817603619627039),(1511,8966099522201434030248),(1512,32989308665882),(1513,136905506693301),(1514,37178933357983199677308966),(1515,292187096760756198360211513371),(1516,129206173704365),(1517,56826044448500371395133588),(1518,544971292731113504),(1519,508960088569380896),(1520,1121530463808463001),(1521,136905372278937),(1522,74961296887332059491041312),(1523,62126769528864),(1524,8966176092743229816966),(1525,1094498968695095482),(1526,508965587872505915),(1527,1056846),(1528,8892294512816187121750),(1529,72845455256526777952116878),(1530,1085494517279621265),(1531,66497856761726133561598091),(1532,409871000759697439),(1533,15705260155),(1534,16242131067),(1535,1117012562409168989),(1536,851283145185796150),(1537,981838050986737696),(1539,9187527986388124172342),(1540,85767141990461),(1541,43433930866702),(1542,9187523450897290502204),(1543,1121529913650340019),(1544,136902688047273),(1545,1121528813870096557),(1546,391856601981779999),(1548,909408),(1549,1121524407836917814),(1550,1049431081818857606),(1551,1884271),(1552,15704481888),(1553,7932820613957418115208),(1554,15436013655),(1555,136904835407983),(1556,1085495067505139857),(1557,954873082702602381),(1558,1085496717980688557),(1559,1085466478256726161),(1560,8854941606369753817102),(1561,1966191),(1563,981863890114289680),(1564,121510062260368),(1565,8855419025868774957083),(1566,133055269265494),(1567,65893541006984408381775886),(1568,3579060199205053390874),(1569,66497856833787026402918545),(1570,544988887333396512),(1571,53198971783200660266270860),(1572,981886983952621703),(1573,133606770761839),(1574,131953878589552),(1575,837719562094108699),(1576,66498483964537087903039633),(1577,1080950778497736734),(1578,66196547657538609962229900),(1579,1085494517749383337),(1580,6789217058629136621718),(1582,62870046285209169762017416),(1583,4058693567217867997198),(1584,128657490968651),(1585,55616823422429918951276689),(1586,8080642289268698595479),(1587,950310105017442335),(1588,136905506594969),(1589,131957099815024),(1590,8043645193034236903457),(1591,1035930177131700295),(1592,131956026073200),(1594,131957099700302),(1595,64684505060910222651138134),(1596,136344676868153),(1597,15436791927),(1598,810742502202245148),(1599,9187311809207024689182),(1600,1080962878159519856),(1601,864776896872300577),(1602,1053962166686457949),(1604,1121529913448792245),(1605,105563317993505),(1606,56221655267120906954227848),(1607,98967926169768),(1608,128105185681579),(1609,1089970077414260855),(1610,133051511136286),(1611,15436013683),(1612,6862891410292029530143),(1613,8892353066758370107560),(1614,869293696008462448),(1615,136354072551514),(1616,1053944577990287390),(1617,9150666051479267508358),(1618,15704998011),(1619,6862837367096501084191),(1620,128655343706166),(1621,1080992565912535083),(1622,1116998268892332096),(1624,128653464657950),(1625,1089973375009251358),(1626,837768498281513083),(1627,16241868923),(1628,136351925067834),(1629,119856432111632),(1630,8929309628393672368333),(1631,8670956114573656211590),(1632,3579078210303417303057),(1633,8855301930079440609313),(1634,133055538217083),(1635,864774697848676383),(1636,711652310518341665),(1637,981886983549706264),(1638,136355548946544),(1639,126454038716440),(1640,119859250683958),(1641,981883686357368922),(1642,711654513232846881),(1644,1116976276981882958),(1645,9150566947541339070491),(1646,85768417288270),(1647,1053944577587634200),(1648,86871620321313),(1650,465519862336850895076083253388),(1651,869295894763380881),(1652,73147133381172415805235314),(1653,8043649714780571410522),(1654,8043131729346040160278),(1656,698111270704111638),(1657,508965587067035665),(1659,508960090314367008),(1660,66800715464475091397607563),(1663,7121285486749087408273),(1664,1058470170803527819),(1665,66498041368780108440174737),(1666,1085496168560328873),(1667,1085496168560468137),(1668,58337459990950886725853323),(1669,515036254982450990093893189766),(1671,7121285486749087408281),(1672,133605495578802),(1673,981886983012835344),(1674,72544183090852946040463403),(1675,7121294487350735511648),(1677,7121271974300937879709),(1678,8486484144393913065499),(1680,4464630033127280664598),(1681,1094495670428688538),(1682,1094495670428688586),(1683,83018429759519),(1686,1035947773545898086),(1687,1117010367815032890),(1688,128655343706208),(1690,7121289990348245041297),(1691,4169428084752130891790),(1692,864778000075071521),(1693,8043618165941666365563),(1694,7084387477404552478753),(1695,8855473063568490938479),(1697,56825306493165181198278795),(1698,55616380669045303061651592),(1699,56825306493165181198278796),(1700,981890284366291008),(1701,105563720106017),(1702,8486367051903113371681),(1703,58034269170230913495998497),(1704,1080983769819603056),(1705,62870636581023926715531404),(1706,1117026308049682566),(1707,126456320352314),(1708,136355885326521),(1709,864776896872423488),(1710,133605830647955),(1711,102265185591311),(1712,1085496717645291693),(1713,1053963273782313099),(1714,1035948325248606408),(1715,7859263322892843270280),(1716,990912328303599755),(1717,990912328639283339),(1719,36876702141800010991755319),(1720,9003105598140916899991),(1721,9187577560621528006842),(1722,133605092483219),(1723,14362599510),(1724,9150269678076404564000),(1725,8966158071747718054092),(1726,1121528814071767266),(1727,1094501167718375624),(1728,118211594559689),(1730,64078972100324597892792456),(1731,136355146293354),(1732,1053928078671527962),(1734,481928594797756430),(1735,1035930172769304590),(1736,14429577351),(1737,126456723071040),(1738,1116963084520243296),(1740,121510465020054),(1742,1053947873034772511),(1744,105562780581921),(1748,1053947876525031457),(1749,508965586127511566),(1751,8486367048605719339041),(1752,576514084792107040),(1755,14832845001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2433881b30f0d 0x9ce1a28c9504e6 0xf6a164ca9108a5 0x2db43c3837707ce) (w 0x40c0e684530ce2 0xc9e5c9875d0bee 0x324c29b88911615 0x2d9c15c82d309aa)) (q (w 0x2ad43cf896b1722 0x17ac5368327192a 0x1cec436875d16de 0xf6a193c1a104e6) (w 0xd1c39348919376 0x9c4139873b11f2 0x1e7a47cc2730e76 0x2dbc4e488f91452))) (q (q (w 0x114247cc86d1726 0x2ad439d4a918912 0x28a43cf875d04e6 0x23e464a886d16de) (w 0xd4a55ccb93089e 0x19c3754ae78bd6 0xcbc19186ad0e4e 0x4546498ae7063a)) (q (w 0x21b416982ed05ea 0x18e419382730e76 0x2e4c55c810501fe 0x2ae603181788dd7) (w 0x1bac5c88ab50f3d 0x1cec436875d16de 0x1bae47c8c9504e6 0x9c42e082d30999)))) (q (q (q (w 0xbb415f812091f3 0x28a43cf88f90b2a 0x40c4e483470e4e 0x1cec4368b9316de) (w 0x1e1a193c32704e6 0x1bac1938c95036a 0x1d72139c2730e76 0x11a431e43278972)) (q (w 0x17ac1ab46eb88ca 0x2bb615c82f695cf 0x1e1c04281af0319 0x9cc34780e90eba) (w 0x22c439d4af1992a 0x2bc4139868f068a 0x2ce60e28786962f 0x2ce45b4c3450e75))) (q (q (w 0x2bc4139868f162e 0x1ab409f8a2a962f 0x122424784990ef6 0x1cec39381c51222) (w 0x9cc3478345068e 0x21b458b879f15e2 0x622139c78716de 0x6cc0c6486d8252)) (q (w 0x2141ed4a2b80ea 0xf842468450962f 0x2ce61de83f4891b 0xf645d580490001) (w 0x9044f9404988a2 0x54105823e93e7 0x99413180b5008e 0x56153818d0316))))) (q (q (q (q (w 0xd52023c25102f9 0x2e4200ac357002a 0x93448e420b85a6 0x14dc585423f930e) (w 0x16c62d884c2854f 0x2db62f885f70bd6 0x1c425b7c0850029 0xc7c1a8427384e6)) (q (w 0x8a430c81e905aa 0x98c0fd81ff044a 0xd1c65b41e984ca 0x9cc3ae8555172a) (w 0xb560da86cd0c22 0x2e5218fcb130151 0x9cc5ca46198a92 0x44c06d831e96f7))) (q (q (w 0x2e2e2aa8b94863f 0x2e3e304845d0979 0xcec0b488c312ed 0x180c5ca4169867a) (w 0x9cc30686189187 0x2da616a8b688c1b 0x29c673827b12ed 0x2e9e089811501b2)) (q (w 0x1cec140860d0f3d 0xcc08c8d088c1b 0x51c662860d014e 0x1cec0318055028a) (w 0x25da306c6710d1e 0x9ec0938bb585d2 0x2e9c0538275178b 0x5940358bc4980b)))) (q (q (q (w 0xbbc5da4bc58d5a 0x1ac5e28363176b 0x7c00c8169180a 0x1cec062860d0c72) (w 0x6635686710d1e 0x25dc0b4c033024d 0x2ed41b1833b02de 0x247c4bb460d80d6)) (q (w 0x2ed4306827b0142 0x311a306c6ad00d6 0xcf419d897704f6 0x1ab43068ba702ee) (w 0x1e7c61985fa8c1b 0x2c409380db1626 0x4e40c74ba784e6 0x324241877b178b))) (q (q (w 0x2e9c02681750c72 0x1c9c19d89770066 0x1cc0718cff06c6 0x29d2064cbb5003e) (w 0x26413d897701b2 0x52c67340c98192 0x1834064806b067a 0x1a3c33886ad0032)) (q (w 0x1b340d781b30352 0xb5439d81a116d2 0x1f945c7876c8033 0x2c41ef83c506ea) (w 0x1224219811b0f46 0x339c0be817705e6 0x32613a806b067a 0x2ed406c8a4512ed)))))) (q (q (q (q (q (w 0xcc674414b8192 0x2ed40a5811d02ee 0x34d44bb414b8192 0x5d65da80d902de) (w 0xcc0508d1b12ed 0x2ed40a58175023a 0x6a433886ad0192 0x6841a286cd0366)) (q (w 0x32600c82d50e76 0x11743ca84f70b71 0x8c010876d09e2 0x1541e786391b22) (w 0x46c06b80a70162 0x863d1879f05a6 0x63a0a5c3df171d 0x52c09480ad00e6))) (q (q (w 0x260c227876d01f2 0x2c20a5c1810912 0x46c06d80211626 0xbcc3d186090296) (w 0x9d4035833d19ce 0x25da010c71103e2 0x2ed419d816718c6 0x9ec62c89768297)) (q (w 0x845da814b06c6 0x6cc0d486710d5a 0x6416a873b0342 0xb5439d89ff0192) (w 0x1a3c0d789fe8033 0x6616a873b0032 0x63a010c085031d 0x18145bd40c98252)))) (q (q (q (w 0x151c5ca414b8e76 0xb5607c818e82eb 0x5e21e7c60f0c31 0x1e1a27bc063027a) (w 0x7cc28940198032 0x18160428b828b73 0x17cc138801916dd 0x1e3c3a686f50bd2)) (q (w 0x183613880148c13 0xf72307c5490f5d 0xf7c1eb477b80e6 0x124e24989908f5f) (w 0x1b620a9c40d02a5 0x11da4ffc109020e 0xefc1d74a45873e 0x17142848a6694eb))) (q (q (w 0x171e17685c694cf 0xf72449c2e71125 0x213437e4b6986ee 0x2dee045819e96df) (w 0x2e525c1c4fb12d1 0x1d40c54ba78706 0x2e165c28d8e976b 0x301629383bd1301)) (q (w 0x13aa60bc5d51729 0x1caa4b4c969071a 0xd1c35f4c3598f2 0x1afc0da8450988f) (w 0x316e30883df068e 0x287435081bf08a1 0x318e30883710912 0x31ce35f861f0315))))) (q (q (q (q (w 0x2f365e68c470589 0x1cb4623c3430589 0x2e2c3a74bcd979a 0x1dac5f880b0990f) (w 0x3256138876a9927 0x2f3452989bd0249 0x1afc5d7802d0252 0xe0c3b182c51aee)) (q (w 0x2c4c64a49bd8e5a 0xb406d81650162 0x47a64ac269175e 0x1cb44de8c9514a6) (w 0x35dc09486bf179a 0x1d8c1628baf005a 0x24ca4dec2c50686 0x1daa2a6c39f0a9a))) (q (q (w 0xce463b49338f96 0x31de0e889bc975f 0x1afc5e68a57023d 0x2c4c4994c9580e6) (w 0x854058876f1267 0x7ac092806305ea 0x1cb43818bcd021a 0x35c06d82c50686)) (q (w 0x32be0e88033192a 0x24cc05883991855 0xbd410a821d0ede 0x32bc00f8023024a) (w 0x1c0c5e68c9501b6 0xd0c396803303a2 0xfc40584933858a 0x35c0bc4c2b80da)))) (q (q (q (w 0x285c2e28806992b 0x32be10c872d179a 0xd4c18e8a9102f5 0xb4c10a80af07be) (w 0x1d8c0e88bcd024e 0xd0c39683830066 0x2a464998c77058a 0x7ac1ba838d0055)) (q (w 0x83c053806300da 0xcc0e88115042a 0x23ba015c0d701b6 0x32bc053822100da) (w 0xac092810d004a 0xd0c0e88b130ed6 0x36c4998033058a 0xe62015ca9101ae))) (q (q (w 0x4940f58375004e 0x85410c806300da 0x35c01580af0152 0x7444998a9101b6) (w 0x1d3a013cd770066 0xae589876b011e 0xefc1ba80350152 0x12243f7822f00c2)) (q (w 0x5dc0be80db01ae 0x2ebc3b18bcd00d6 0x7444de82c5004e 0x9a462d80ae91df) (w 0x2f341dd880706ae 0xe0c0bd84890ec6 0x188c06c83430e5a 0x9c5d781d1137a))))))) (q (q (q (q (q (q (w 0x342499c8ef058a 0x10c421582c10232 0xa4c499803506ea 0x5dc1e680630fde) (w 0x23bc31180d902f6 0x26f41628027175e 0x12e43a7429383a2 0x38c6bb86bf179a)) (q (w 0x2a4244802a8fdf 0x364311806b02fa 0x47c0e88bcd01b6 0x1d8c149802d0fde) (w 0x26f41628027175e 0x2f3452b402b83a2 0xac0398d770d7e 0x74453881768527))) (q (q (w 0xac1628027175e 0xf9464942938526 0x2f3422847ef87be 0x26c01a8a6091df) (w 0x23bc1f287ef0ed6 0x12241a183830e9e 0x364311806b02fa 0xac63b829301b6)) (q (w 0x7443b18027175e 0x16ac3864027858a 0x13a42de402b8ed2 0x1fbe01386828527) (w 0x247433189a71625 0x2b9a477c26904de 0x1dac47789338586 0x1afc396874f156a)))) (q (q (q (w 0x2f3416283470686 0x1c0c5c987d518f6 0x7cc0fa828491df 0x26f61758c88850b) (w 0xcc619883330c45 0x29862de8aed0b89 0x2e52548c5cb1729 0x22c43414ae791de)) (q (w 0x17245ca4aed979a 0x1a8416c87ee9727 0x1cb457687028fdf 0x226c3504aed988e) (w 0xe0c5e68aed004e 0x5244dcc470e5a 0x1cb4138889b0c3e 0x35dc35f8c470706))) (q (q (w 0x2f343a086df0eca 0xd0c396489b8a92 0x185e152861695db 0x2f3439688071091) (w 0x4a46394c5b8b5a 0x243e16d890e98e7 0x9e0138aaf0cc5 0x1fba557c34718e5)) (q (w 0x2f341aa8357065e 0xae44b547ef8e06 0x321a639c4fb0b8a 0x288c3b04c7791de) (w 0x30f661e8c768ec3 0xe0a63bc54f1729 0xb1461e8c878686 0x15cc18a8482987b))))) (q (q (q (q (w 0x11ec066841a8ae7 0x1424444441b8856 0x226c3b58c87179a 0x31da23dc72d058a) (w 0x2f3442448898b96 0x2ef45d786a10e5a 0x311c18e82c508f6 0x2ef6444876888f7)) (q (w 0xcc45d78c5b0d41 0x1d9c41184ff0ede 0xcc644d876b058a 0xb146438bcd17c9) (w 0x14ea5d7c31d188e 0xdd41248845077a 0x1424283858b0c46 0x226c3b58769175e))) (q (q (w 0x2a4423d82bd187a 0x321c47783310aa6 0x9c3504331858a 0x1cb43818bcd18b6) (w 0x22a405d8290804f 0x35e454c862d0312 0x9c34180eb0fa6 0x1b7c3b283470d7e)) (q (w 0x23bc17e8703179a 0xb146438c3d0ace 0x9e403872d0ede 0x30b205dcc8715cd) (w 0x153c3b38769099e 0x311c01342918aa6 0x11ee53e8206804f 0x14dc29d83c904a9)))) (q (q (q (w 0x162c31183750462 0x30f4477847b0b1a 0x142419884f5058a 0x8042a9876b0a0e) (w 0x226c01388230e06 0xb1464388ef177a 0x154c53e8aac8663 0x8042a98a7c88f7)) (q (w 0x18b654887688a77 0x188c647853b1206 0x208c2a9820108f6 0x321c61e88ef0e06) (w 0xcc410c84f5058a 0x1f12198c89b0ed6 0xcc4013447b8aa6 0xb146438888804f))) (q (q (w 0x289a198c76911de 0x9c61e8767099e 0x1fbc141453b8662 0xb1464381f303ea) (w 0xa0e623872d04d2 0x188e5e68aaf0635 0x9a4311822308f5 0x13b2311c76b17e2)) (q (w 0x1d9c29d84cf041a 0xcc61988027187a 0x321c5e688c50c45 0x226c141872d04d2) (w 0x1c0c1988c47058a 0x14ee6bb861e8507 0xa0c14a8c2f1156 0x30f438182690662)))))) (q (q (q (q (q (w 0xa0e162889b0ed6 0x321c45587ef0a75 0x54a14ac703058a 0x2c4c3b1876118c6) (w 0x321c5e6856307be 0x1d3c04286bf02a7 0x2ee05d82c48663 0x634133804b07b1)) (q (w 0x1afc05d85cb0316 0xcc42b1815307be 0x9ac13786630e9e 0x2f343a086df052a) (w 0x226c3b582c505fa 0x154c1418027187a 0xb1457687030402 0x133c1c68b088097))) (q (q (w 0x14dc31640bb8f76 0xb1464388ef0522 0x226c3b5855d187a 0x25a20a9c283004e) (w 0x158c0a98855099e 0x9c141804b0ece 0x9e44d876b187a 0x2052025c7a904c9)) (q (w 0x54e13282671a2a 0xa0e22b845b0c79 0x1c4a148c34b174d 0xd141c14295901a) (w 0x11fc0ac84828663 0x5040a2864482b3 0x1b3400c89b08a77 0x331c398461f8e22)))) (q (q (q (w 0x18b62d28b948c47 0x36c2331c5f110a1 0xd140a546a188ba 0x1d7235fc347196e) (w 0x1afe35f86df8aaa 0x230a1ddc3bb12ed 0x1d743c3855504e6 0x1c0c2e787268e07)) (q (w 0x10544d8876c8e4f 0x1d061de89f88e5b 0xf62313c0c50c4d 0xd0c393474f8a8e) (w 0x1d8622e885e8e4f 0x2c023b1c6bf0d99 0x13d44ba476583a2 0x1dbe03a80148ecf))) (q (q (w 0xe623e2c5e908a1 0x3a444345058a0a 0x17a43d847d38be2 0x1fbe22e84c28f63) (w 0x121a403c1d70161 0x1a22411c4851116 0x1a263638781035e 0x1a1c36181ad0c45)) (q (w 0x2a5c22246239a72 0x168c13948519b62 0xe2e1de838a9117 0x10b62e0842d083d) (w 0x2c64365898b0d79 0x2c64361489b8d86 0x1f740a28ab89187 0x1cc2462c1a1034e))))) (q (q (q (q (w 0xfa43c248d591aa 0xe4c59c43e9958a 0x68405387dc91df 0xc032839492eb) (w 0x262e2e7872080cb 0x10ea4fcc5db0ee1 0x33dc380443b891e 0x207c11f4a7d8e0e)) (q (w 0x207e247893d0e1e 0x1c02548c9a7172d 0x196c548870f011e 0x1674389888b103e) (w 0x123c1c1843918f6 0x5240fc5ab0e0e 0x17dc27d885504d2 0x1bfc2ce87130d6a))) (q (q (w 0x222c26787090da2 0x2a5e2d5843918f6 0x17dc54b860d0e1d 0x1c2436886ff0d6a) (w 0x25945e7460d8b56 0x222c236860d155a 0x10e463d859d0e26 0x16ac35a8a130b56)) (q (w 0x1bec4008383103e 0x22b43ce44398b56 0x200622e85d28c1b 0x207e38a85d90e6d) (w 0x222e13d82ef06c5 0x1a52456c3431949 0x172c6ce4a978b96 0x2abe2d28af09533)))) (q (q (q (w 0x2c5a445c1d71115 0x72c27b4ac58aaa 0x18162aa860489ef 0x1ec2441c5991105) (w 0x7c403247b18362 0x26d60c189b480cb 0x1ff2450c5531141 0x16a447b47fd86de)) (q (w 0x2a062d38a8095cf 0xda303c607125d 0xdc41fa403786e2 0xc7e0e8831e925f) (w 0x2e522d9c6110b65 0x182c2384aed9a7e 0x126301804888e3 0x182e1a5838306a9))) (q (q (w 0x273a441c5c91105 0x152430345ff8bfe 0xde1f980368c0f 0x11c2497c373125d) (w 0x2a6465844718b52 0x273e4568ca5068e 0x2b3422a838509a1 0x62401380e30826)) (q (w 0x1c344e7879b0d66 0x55c0aa8a970252 0x2bc62e58bfb194a 0x2c0617782e9000d) (w 0x1d62584c5cb0e19 0x3e44e7818d010a 0x214a4e7c5cb1612 0x214e585891d1522)))))))) (q (q (q (q (q (q (q (w 0x236c24184311af5 0x15ec56684d115e2 0x273c0138bfb0826 0x172c3ce49cf8f36) (w 0x273c1a38cb09523 0x175c39b49cf994a 0x1d242ec87168baf 0x22d645a86b495e3)) (q (w 0x2c5e387885f0e0d 0x175e3e783430bad 0x112a59ccd9103d9 0x4bc3524ba78ade) (w 0x2ef64a58770975f 0xeb25e7c5cf0e3d 0x31bc5ca43ad877a 0x1c7a2d3c5a709c2))) (q (q (w 0x162c4c74be59a7a 0x33540d18686931f 0x2fc62a089808347 0x30142b08c910ab5) (w 0x1c1261ec5f90a6a 0x602623c68501d2 0x56e0b0815b009e 0xea127c24f02f5)) (q (w 0x48e091812103ae 0x316e102820d1a09 0x1c62631c59f1729 0x321e35e87510272) (w 0x19aa522c1391489 0x17343974ad395a6 0x2e765ce82369913 0x324620b82990afd)))) (q (q (q (w 0x5823e1c3990f85 0x23c3954c9380aa 0x32be39c872f091e 0x1b0a630c60318c1) (w 0x1f843a84cc58c06 0x5f40d347e18d7a 0x16d439e4cc78342 0x22d645a86ce8b6b)) (q (w 0x1c3c39c82db0f41 0x264e074899299af 0x338e37d85a90e41 0x33a609481d11885) (w 0x3512677c8ab0d8d 0x23c43614cf581fe 0x1b2c042875a91e3 0x33f62e6877099f7))) (q (q (w 0x1a62068c0ff01a1 0x2182682c323065e 0x17343604d0d8b9a 0x56e0ad817a9a2b) (w 0x15ea68cc48f0ea1 0x228268dc4190532 0x91c2974d1f80e6 0x70c26142478a4e)) (q (w 0x1ce42a287348a4f 0x1c2c07c86c68a8b 0x1bec2ea87109a53 0x280e501852c9a57) (w 0x32d225bc1af096d 0xf5c6d04d338a6e 0xb146378bcf0f8a 0x156c1cd83df16fe))))) (q (q (q (q (w 0x9e41268bd9103a 0x17cc10a8cb5191e 0x32943f98507196e 0x34d62e78be48f8b) (w 0x2e5c1f98c291969 0x1c62614c50706e2 0x17a42e7865d029e 0xbd469989e29a73)) (q (w 0x34e469a85c50f8a 0x30a45e78ca50a0e 0x28e46708d388f8b 0x2f3c61487c5068a) (w 0x16f23e2c5070912 0x141c3e28d338b1a 0xf2c5a047c5996e 0x16f450e858b094a))) (q (q (w 0x32d25a0c7f3196e 0x162c2c683751ac2 0x2d042848ca5196e 0x169e2d382c49a73) (w 0x2f2c262823716a6 0x17cc2f48d61080a 0x2d0427d898b09ea 0x1f143f98cb7194a)) (q (w 0x299422785a696a7 0x1034214857b098a 0x17a42e08b5306ea 0x13ec4c584f50be6) (w 0x32dc69c87f31682 0x6ec33345a78f8a 0x6ee0de86a50e62 0x22f20dec5cf0cf9)))) (q (q (q (w 0x31bc54685f10be6 0x14045be898b058a 0x1f163f98cb709ea 0x131426784e11315) (w 0x22f665285f10be6 0x2d0639c83e50e55 0x2d4e63787a50589 0x1fcc65b83770f76)) (q (w 0xeac5024b7d994a 0x34e62e78718940b 0x31323e2c7c50b89 0x34f669c8bcf011e) (w 0x6a438a834505b9 0x287434c8d3d037e 0x169c2448bcf0b9e 0x6f23e2c7c50fe6))) (q (q (w 0x21c5914d3d85e6 0x45406b819f0112 0xddc5a94d3f827e 0x23c69c4b538fe6) (w 0x2f3c2d38c4d0912 0x34f669e87149a83 0x29620dcc1bf0372 0x3f412486d5010e)) (q (w 0x1ac08f81770202 0x197465a80351a7e 0x34d40e382f505da 0x287409f83450e2a) (w 0x35040d081b90d32 0x173c65287f30b4e 0x34f20dcc7c5179e 0x1c6269ec1b5035e)))))) (q (q (q (q (q (w 0x6e416e8d3d011e 0x31342448bcf0f8a 0x30a20dcc5cf0b4e 0x169e65b85071a66) (w 0x91a3e2c3e50e49 0x22f2614c4cf12ca 0x163410348bd89ea 0x34f61f28c4c9a67)) (q (w 0x15fa69fc5cf0cb9 0x120c56480c503ce 0x104c4a983ab089e 0x25ec5e74d419a4a) (w 0x34e41cd8d41058a 0x1fcc652898b0372 0x329465b84cf196e 0x31343d785f492f7))) (q (q (w 0x15ec2c5837512f6 0x34e41d2839b0be6 0x32942678b530a3e 0x16f23d7ccb70fe6) (w 0x2d4c3d78571117a 0x1ebe6528cb7099e 0x34fc5e785a71a79 0x17cc1eb83dd00f2)) (q (w 0x2df21ebcd390736 0x35041628c6f0a02 0x32dc0dc87f3194a 0x10a41ebc37507ae) (w 0x32941d28cb70f5e 0x10341eb45a78fe6 0x32941d28cb70b4e 0x173c34c43d78fe6)))) (q (q (q (w 0x1ebe2c583748b4f 0x22fa45ec1b31769 0x329465b84cf1146 0x6e41eb87f3090a) (w 0xb746af82d492f7 0xf5c45f8ca485ab 0x13145c38a8c96a7 0x32946a082c516a6)) (q (w 0x34e43f981b9196e 0x47a4bdc97b1316 0x2a325a9c02d039a 0x32946a082c505aa) (w 0x25ec0a88129196e 0xf5c3f981b9090a 0x91e69982468373 0x332c0e289f917c9))) (q (q (w 0x2bbc69442d59a92 0x2d2c2228443118e 0x176c3be43d78886 0x2eaa221c1b90e52) (w 0x11166d884c307c6 0x3032463cd4109a1 0x1b224bdc3230b9e 0x25243654aef9292)) (q (w 0x2df60168a589697 0x158a5d5c2691155 0x1564287487390e6 0x150c39143938726) (w 0x18343864c0d8e4a 0xadc08f460d8e6e 0x8540064c6f824a 0x4b45bb86989a73))))) (q (q (q (q (w 0x25be1cf896e96ef 0x2d965b28b770e39 0x1c125bbc05907a1 0x2145594c4f989e) (w 0x1d3e1cf874e9567 0x247269ec8cf022d 0x287a6a2cb0b078e 0x133c6ae4d6180ea)) (q (w 0x6c60d88bb49adb 0x2e262048b89133d 0x30f25dac3230e79 0x341c64d4c3d880a) (w 0x8ac1308b949937 0x178630185e09aef 0x19d434381bf0cfd 0x6de0db86a48ceb))) (q (q (w 0x1c526bcc5551195 0x31447e4d838b9e 0x8042a984e69b17 0x2c2c1068b669b1f) (w 0x2ecc1864d97833a 0x87c60e4d9b8616 0x2af41e2847e983b 0x36765bf841307ee)) (q (w 0x367e0448101033d 0x18c06f82bb02f9 0xf9c2934da38012 0x256e22e895a8a4f) (w 0xdd23b7c26f0edd 0x2b8e57185c1086a 0x1bc12a83cb02f9 0x27e64fc871e9b4b)))) (q (q (q (w 0x255a6d3c5cd0d09 0x87458f45998b32 0x87c289495789da 0x176c3514397872e) (w 0x16642a3869e8a27 0x41c32745998d5e 0xd1c5654dad8212 0x23ac2bd4db38826)) (q (w 0x2ed41a948eb9346 0xd4e2cf873d0bd6 0x13141a388950a39 0xe6c1d5879d1b66) (w 0x41c6d68151090e 0x17c42fb841311fa 0x169413985ab004e 0x71440d451d8b3e))) (q (q (w 0x4f4043819e912b 0x36b66ba864e976b 0x36ce0818bb51b3e 0x36d609d8a210c9d) (w 0x71c3398bb51b66 0x1f5c40d81bf0d5e 0x1cf444a86910206 0x9c0d0859f068a)) (q (w 0x22562d282730b56 0x167c04480871b59 0x169413985ab004e 0x1ca44b7879c9b5b) (w 0x133c451864e92df 0x57c248896f1ada 0x1f5c2d282730c56 0x57e094859f193e))))))) (q (q (q (q (q (q (w 0x67c0af8bb51b69 0x167c1a3875f1b5a 0x16ac01381031036 0x36d24b7c7d70a3a) (w 0x9c3af815f027a 0xd1c28e87d70b56 0xd6c3ce415f8b3e 0x1476137859f0e52)) (q (w 0x133c45381cf0115 0x57c0cf80730a3a 0x1f5c40d896f0ce6 0x167c1a2873d068e) (w 0x9c08185a504e6 0x9bc1b0408b8b56 0x72440d86730c56 0xd1c394808b039a))) (q (q (w 0x22e2cf83450e7a 0x57e56c84491595 0x2254045889306a5 0x167c1a383450e52) (w 0x7362cf86cf0117 0x28845258c5b0741 0x28020e7c3c706ea 0xd4e3dd8abf070a)) (q (w 0x73e58581cf1239 0xdd41c68ba713b1 0x272453043619342 0x239c4b58c9b0ade) (w 0x2e4410a84fb06a6 0x73c27d83531afa 0x16ac013808b134e 0xd820e7c5a504e6)))) (q (q (q (w 0x269c4b5837513b6 0x6721a9c4fb1a8a 0xd221b0cb2d1656 0x239c10a836104ee) (w 0x16ac01383531722 0x73c17e85a504e6 0x17e437083748a3b 0x11cc5ff881a912b)) (q (w 0xff464f859f0be2 0x16ac01386e112e6 0x4e417e85a504e6 0x167c0e786cf193e) (w 0x3574241496f8a3a 0x9c4b7841310e2 0xbf42d282730b56 0x104c6c5848292df))) (q (q (w 0x276459b864e93b3 0x16ac01384131ac6 0x169413984cf0b3e 0x206c5ff8b6a93b3) (w 0x133c3ce875f0d9e 0x327c2cf85a504e6 0x14740e7896f13b2 0x18ac256881a92df)) (q (w 0x1e94071837f143a 0x45c0e786cf11fa 0x9c2cf851d12de 0x73e2d282730b56) (w 0x158c31a824d1a71 0x2fac2688a050bea 0x25342de82b9166e 0x12b62098a1d0a0e))))) (q (q (q (q (w 0x253c1b783710949 0x16a417e84ad0826 0x16ac01381cf0fae 0x253a256c5a504e6) (w 0x9c20984ad16fe 0x73c2d282730b56 0x14764af86c6895b 0x16ac01384ad022d)) (q (w 0x35ca256c5a504e6 0xdd42dec4090b16 0x14262848a668beb 0xbb4191893b199d) (w 0x2f4c2e0873505a6 0x1e042848b790b1a 0x16a43eb85a504e6 0xd146d7493b839e))) (q (q (w 0x2ed46c88634929b 0x6fc33586a717e6 0x40c1a28735038e 0x9c2d48d75129a) (w 0x6842d282730b56 0x1a9c673866a929b 0x35340d481b305e6 0x1e044a686c70d12)) (q (w 0x24ec2d481cf0fae 0x118c2048a46929b 0x1f5c2d282731472 0x6424b7c5ab004e) (w 0x1b1c35384a3058e 0x1ac6a941918b52 0x62c335807304f2 0x6443638757124a)))) (q (q (q (w 0x73c2d4893b129a 0x4e469189d08323 0x16a436381910252 0x169413985ab004e) (w 0xe3a0c8c4ad039e 0x7244bd819f1b22 0x40c22981291a3a 0xff44e8848f08e6)) (q (w 0x64408189c911fa 0x1e042f8896f0e6a 0x1f5c49d85ab004e 0x73c2d485a504e6) (w 0x25342f587ec8323 0x6460e78191199e 0x6440e4c3450e69 0x2faa0c8c1cf0b52))) (q (q (w 0x16ac0138413118e 0x73c17e85a504e6 0xe6c52842c7895a 0x1b1c5b586ef12b2) (w 0xb1c4e8848f0322 0x73c3ab87811276 0xdc46bf41918b52 0x1e0437b8756858f)) (q (w 0x9cc1638b1315a6 0x6442d580270b4a 0x253a256c1cf0b52 0x71c0e446f79b02) (w 0x17ac24784510b52 0x2c4c569878107be 0x9c2d28273058e 0x12b436381910b56)))))) (q (q (q (q (q (w 0x27420e4c1cf0b52 0xb1c58981c91b3a 0x16ac01381cf0322 0x23a0c8c5a504e6) (w 0x18d46ba80ff0d12 0x12241b784a5140a 0x23f459b8d41129e 0xbf43ab8beb09a2)) (q (w 0x9c2098191144a 0x1e042d282730b56 0x16ac01382c70b52 0x14720e4c5a504e6) (w 0x1cd20e7c781091e 0x16a42f885eb13fa 0x16040e489d1091e 0x7244e881cf068a))) (q (q (w 0x23a0e7c5a90f02 0x37c27b8ad30386 0x35d44e48635199e 0xb1c3ab8191144a) (w 0x45c4e88781091e 0x1f5c2c685a90392 0x9c0e783fd12a6 0x37e2d282730b56)) (q (w 0x1ed43448a391a99 0x118c07180df0d8e 0x27440e783fd089e 0x1f5c2d580270392) (w 0x179206fc5a90f02 0x17ac2c080df14b6 0x1e0424782fd0be2 0x37e2d481c913a2)))) (q (q (q (w 0x170417983450d11 0x70c47c87348387 0x1f5c06f8191144a 0x1e04247808f0b52) (w 0x1d5c4e88191144a 0x79a06fc1c90b52 0x236c084810702a2 0xac20e1c41311fa)) (q (w 0x2ed20e4c29b1346 0xa4c22541cf8396 0xac66b885c28527 0x118e19d833d0019) (w 0x12b61ba898f0895 0x147622584e917d5 0x112c28e84e91921 0x170e3018a228a3b))) (q (q (w 0xd5a344c2a112ed 0xb642c487d304b2 0xe0c35f87110d9a 0x1a3c393873b038a) (w 0x1c9c0a5468f8e06 0x122c1f1863c8297 0x12343758db10986 0x123634787868917)) (q (w 0x1d7439386090e75 0xe0c1398549172a 0xdc4bb42738e4e 0x2c41ba802300d6) (w 0x7440168c2b015e 0x121c39687108047 0x52c5fe801902aa 0x27cc01140378dbe))))) (q (q (q (q (w 0x10ac0e8812518de 0xb42438823090a 0xdc31c84ef091a 0x21400c8d010a5e) (w 0x1e6c26984050eba 0x32dc139879f17fa 0x18e2011c6df0296 0x253a01bc48d0f9a)) (q (w 0x18e401b83811252 0x2da42264037882a 0xeac25a876d006e 0x1d7404280230736) (w 0x1e6c26984050f2a 0x1e7c36f814b17fa 0x1d7400c8d2704e6 0xde00c83268047))) (q (q (w 0x8d45e5432781c6 0x101c1bf863906ea 0x113c2298a0f082a 0x1db45fe879b196e) (w 0x52c193871101f2 0xdc139879f0dbe 0x1fbc3b640238046 0x643c38383080e)) (q (w 0x1b7c0a58bfd0e4e 0x1e7c0118b1307be 0x29ec243403784e6 0xdc226c4ef064f) (w 0x8c1ef875d010a 0x1b7c0a58bfd0032 0xde00c84ee8047 0xdb45f086891539)))) (q (q (q (w 0xcbc210843106aa 0x1d3437a86ad094a 0x1cec00c83830f1e 0xeea1aac48d0e4e) (w 0x74450e8be3006a 0x28dc2698c2d06aa 0xf8c01b848311b6 0x1e1c042844d07c2)) (q (w 0x1e6c0dc8bfd0032 0x1e8c24686df0296 0x1d74139879f0046 0x28a465e8374806f) (w 0x1e8c3b684071432 0x1e6c5fe81830c3e 0x1e7c01186df0296 0x1d74042803704e6))) (q (q (w 0x1bd436f876e8047 0x641c1878f0e9a 0x8c33887270e76 0x13ec4b440198ec6) (w 0x304c19f4023847e 0x52e1b88d64806f 0x257a139c1bd1729 0x224418943558912)) (q (w 0x11bc2b5407780ee 0x160c147880d109a 0x1a021ddc5cf0b3e 0x2adc00c43e38aaa) (w 0x1236308890488df 0xb5225acda309ed 0xd2c3438cc9068e 0x276c267889489df))))))))) (q (q (q (q (q (q (q (q (w 0x2ccc130868b0446 0x1694346801904e2 0x242c667808b0322 0x2f94191848d0d06) (w 0xd2c33d83e3068e 0x11b427786871992 0x22cc12b830884c3 0x2c343434309851e)) (q (w 0x6f433d86830b56 0x1a1c66483e3068e 0x10540448678837b 0x123643f844f033e) (w 0x18400c8223115d 0x2152277ca050756 0x194053868d164e 0xc6bb826904e2))) (q (q (w 0x18c2778cdf0d16 0xd1c5f2848d010e 0x984342813f037a 0x332433a83e30cf6) (w 0x6841a581c10c22 0x153c5e341bd8d0e 0x2abc1a182728383 0x12361a2867b0c06)) (q (w 0x9ca277c3010ad9 0x133c5f542738c06 0x12342098273199e 0x35ea139c3e30686) (w 0x2bca246c49d0936 0x2abc209848d1476 0x1a2a297cccf0cf6 0x19f413986030382)))) (q (q (q (w 0x9ce1a2852f0686 0x68a297cacd0031 0x1a1c1a2867704e6 0x62139c1bd0cfe) (w 0x180c34344a7894e 0x19cc0d987888ad7 0x4e4010456d8d9e 0x184630187828c13)) (q (w 0x8ac30fc6030e3d 0x18e61c183430c22 0x1e02338c60316e9 0x180c33346758c06) (w 0x1a0e30187068cf3 0x22a2344c53115d5 0xbcc2b586830bd6 0x3314412828905a6))) (q (q (w 0x1352347c383068a 0x1ab66be8bbb0ae2 0x9c2e080cf089d 0x19d457380e301f2) (w 0xd0c144868f0d5a 0x3314341882511ea 0x1352067c383068a 0x1a3e27d8d7d137a)) (q (w 0x17ac2f48bd7061d 0xd0c30f828f0bda 0x331431c83830032 0xc3e34182010662) (w 0xf640138acd18c1 0xf7c03a8bef174a 0x19c45cb8a470cf2 0x15e44cf892b0b1a))))) (q (q (q (q (w 0x209406783830bda 0x13742688331198a 0x180c35240cf861e 0x33c134847a861f) (w 0x1572067c6830c72 0x35f43478c9b0d12 0xe0c2f685e909f6 0xcc406786748663)) (q (w 0x33e31c8611104a 0x620fbc1f70a31 0xd1452443318afe 0x15fe1a286b48a33) (w 0x23da067c0cf11e9 0x133c59045e98bd6 0xd0c59045eb8686 0x180e07c80268bdb))) (q (q (w 0x7d45e984d30bd9 0xef43d784d28c23 0xd8c12188451206 0x184433882770ac2) (w 0xe0c50680cf0b82 0x28541ba46399722 0x18e429b85350ce2 0x33c1c18a0d0a0e)) (q (w 0xe0c1798a3911ea 0x19e46b0830e8c73 0x75c0e98cc50c3e 0xd0c1a286390342) (w 0x26bc18741d78706 0x331407483430c3e 0x15ac1c18683068a 0x28641ba430f83ae)))) (q (q (q (w 0x2fba31ccbd3142a 0xd7c0ad4679810a 0x1704208842f081a 0x64688858b0af6) (w 0x19d42f48289051e 0x278c585833d06ea 0x19c413b8537061e 0x187c50680cf0c72)) (q (w 0xd1466280e90686 0x75c2b583830d06 0x19e40d5818c861f 0x13743088671172e) (w 0xd1466280e9141a 0x75c2b583830d06 0x33c187853506e6 0x75e5258a408357))) (q (q (w 0xc3c1b981ab0cea 0x3382067c8f5019e 0x20920d5c1a113f6 0xc3e5ca80cf819e) (w 0x144e787df0f35 0x33c49c435f8012 0x104653180188707 0xd822b5c0cf178d)) (q (w 0x1b2a2f4c23f11ce 0x33c4a5461f95de 0x19c62e5868a8c73 0x12e433ac5cb0eb1) (w 0x172e2e587908cf3 0x1c92341c1bd0cfd 0x582344c7231292 0x2fc12a817d0466)))))) (q (q (q (q (q (w 0x1ad416686b68d5b 0x33c0ba46bf8972 0x6041e4807082eb 0x2132366c2b7056a) (w 0x345418746df8646 0x27b42c786368deb 0x18b6067862c8c6f 0x62381c8650db9)) (q (w 0x33c60b4711903a 0x1cb61a287f68e4f 0x133c699473b84ea 0x2d445e98b5c8e9b) (w 0x1d7639d88810ffe 0x2145e981cd0125 0x9ec28c47638eba 0x1d7404287630e5a))) (q (q (w 0x169404945198e76 0x2e4a28cc5190032 0x33c5c5472d819e 0x1d763e485d28e77) (w 0x623b1c0cf18c5 0xa5c00c44138826 0x16362c68018852f 0x622c7c58f0031)) (q (w 0x15dc00c45798af2 0x15ee2bd80188aef 0x622bec57d0031 0x159c2c944cf899e) (w 0x1db63ef80188b27 0x6226ac56709a9 0x15bc00c45718ae2 0xd5e06783568adf)))) (q (q (q (w 0x107a1a8c0cf06a1 0x33c261441f8ace 0x1e1e0678db08987 0x622dbc0cf0b6d) (w 0x103400c44098812 0x106620c8018881b 0x179a20bc4170031 0x33c2f145e7819e)) (q (w 0x114606784508bc7 0x179225ec0cf0979 0x159c14f45e5819e 0x162e2c58018853f) (w 0x1bca14cc2990031 0x233c00c46f38ace 0x134e2b384d28f1f 0x623cac56711bd))) (q (q (w 0x25cc00c479f9202 0x1ebe06789048f47 0x274a3e6c9ed0031 0x269c00c47d38ace) (w 0x1fb64ef80188fbf 0x25523ddc7bb0031 0x23fc00c47ef819e 0x208e4cf8018903b)) (q (w 0x28da26dc4db0031 0x276c00c48258ace 0x2196525801890ab 0x2752448c9ef0031) (w 0x33c15448958ace 0x1e963d280188553 0x28fa20ec5670839 0x28ec00c48a98ace))))) (q (q (q (q (w 0x21c64388018915f 0x62463cad10031 0x26e400c4207840e 0x237e5568018919f) (w 0x6247ac5671485 0x159c41348f7949a 0x23e62b38982904f 0x622e8c0cf0ba1)) (q (w 0x259c00c48ff93ee 0x240e59b80189203 0x2ca2482cb350031 0x1b8400c49398ace) (w 0x24ee56580188dc3 0x624a5cb810031 0x23f400c494d96fe 0x33c4c8801891fb))) (q (q (w 0x259e545801892ab 0x20ea0aec15d0031 0x312c00c483b819e 0x25be0678aec92d3) (w 0x250a4b9c567196d 0x355400c4943819e 0x260e2b38cb292ef 0x53a44bc567112d)) (q (w 0x45c00c414f819e 0x263e5f58018822f 0x62486c90d0031 0x239c00c49919a4a) (w 0x267e6bd801891cf 0x62238c4710031 0x303c00c49a79aea 0x1f262b387c8935f)))) (q (q (q (w 0x524dcc5671451 0x33c0f44015819e 0x274e5e9801883d3 0x622cac5670b29) (w 0x2afc00c40bb8176 0x26f64de801893ab 0x22222b9c5730031 0x33c3504889819e)) (q (w 0x214606788508d43 0x6221dc0cf0875 0x159c216485390a6 0x640678492885b) (w 0x27662b38bfc8927 0x2ef23cdc5670f35 0x10a400c49db819e 0x277e6a080188853))) (q (q (w 0x624f6cd3d0031 0x34cc00c49ef9852 0x27de2b38d2a93e7 0x31da439c0cf10e5) (w 0x33c6ca49fb819e 0x1116067844493fb 0x62500ca050031 0x346c00c4a059922)) (q (w 0x1836067860c942b 0x1dba123c2470031 0x35b400c476f819e 0x23ae47580189433) (w 0x6230cc0cf0c31 0x33c2d844ad895a 0x122e067848a8b63 0x620afc15f0031))))))) (q (q (q (q (q (q (w 0x16f400c42b18562 0x288e5c480188b7b 0x624f3c9e70031 0x33c6bb435386a6) (w 0x149e06785269453 0x62163c2c70031 0x147400c41c38386 0x28de5f480188a3b)) (q (w 0x6251dcd110031 0x33c0e045f58bea 0x7062468018819f 0x62246c5eb0031) (w 0x31a400c45e98bd2 0x18de31b80188bd7 0x1d7200cc74d0031 0xb6c22145678ace))) (q (q (w 0x30cc187444399a2 0x54e3fb81528e9b 0x215a2d0c5a1061d 0x104c574475d83e2) (w 0x28fe29885e690af 0xc3a520c3df08a1 0x27641874a43912e 0x29361c187009497)) (q (w 0x1c32528cb99061d 0x17443904a4d949a 0x5840be45d18e46 0x168c1874a5b817e) (w 0x9860e2826094c7 0x1b22533c62d0e1d 0x63a545c6a90352 0x325c1874aad8102)))) (q (q (q (w 0x2ade24c8b04955f 0x2afe35a83450df9 0xd8a565c1a90afd 0x1bf41798acd8126) (w 0x2b460d781b50cf6 0x242c3a7852d12b1 0x24843698705109e 0xef4509801f0e02)) (q (w 0x29c1ba83df078e 0x59c0b780db100e 0x14346038c27017a 0x1714092812716a2) (w 0x339c19d8aab0066 0xd1435a81a90d2e 0x2f60d082f306c6 0x284e0d781c5157d))) (q (q (w 0x109a55fccd1061d 0x2bae0cf80a900c6 0x2b2e34b8acb0e0d 0x2b2c37e81bf0e0d) (w 0x12a437d4acb8d2e 0x16ec04986fc8953 0x2bb60d0811d084e 0x2bac577c5bb0df9)) (q (w 0x2bb406c8165012a 0x68405480af00c6 0x367c2dd4aeb9596 0x35c1b186d30dfa) (w 0x18c0d0816f02ca 0x6840938aed9596 0x68409340a38146 0x9241a3833e960b))))) (q (q (q (q (w 0x9c5c787129653 0xf140818ae3166b 0x6840be819f0912 0x49259bc3df1596) (w 0x2ca459b813d084e 0x36404a86fd0b76 0x28c0538707160a 0x28e56581a115d6)) (q (w 0x2bae04380890da5 0x2ca60d0801f0249 0x18e438689670fad 0x1c142478863101a) (w 0x1b4c02b8059090a 0x5cc0b387131652 0x1bf41b180bd063a 0x1c3c2a38aeb0b76))) (q (q (w 0x36c06b8b130e02 0x2b2c38380a3013e 0x7c369409f8342 0x49a594c055018a) (w 0x2bba04fc1a1013e 0x2bb40584aef812a 0x27e582809f0342 0x27c56580d915dd)) (q (w 0x28c58280d715d6 0x2c4c5cd409f9596 0xc3a051c0a70152 0x367c3694aed951a) (w 0x109c08f80d702ca 0x16ec56580630342 0x2b2c0358ab10dfa 0x92419f4aef813e)))) (q (q (q (w 0xd1c1f78d47160b 0x109c043813d014e 0x2b2c0d0834b0b76 0xfbe04f811515de) (w 0x2aac0538b2902ed 0x68417482ef012a 0x1bf2594c1151596 0x2bbc04f8b2907de)) (q (w 0xd1c26686fa87df 0xb4c05382690b76 0x2ca60d08aef013e 0x35c5948aeb0b75) (w 0x2b2c0d083ef023e 0x1f541a184a89653 0x27c1798d91004e 0x2c4c3878707014e))) (q (q (w 0x2ca437e80950162 0x47c06d8aef18de 0x12a656581a107de 0x12243f28b8f004d) (w 0x1546d2817d06ea 0x1c1c25486d300ae 0x2aac05880a707be 0xbbc55880950e26)) (q (w 0x35c59486fd05e6 0xfbc08f8c6f01b6 0x2b2c0d0809f15de 0x1b4c02b8da4813f) (w 0x5dc06d80d706ea 0x2b7a1f7cacb0342 0xbe42dd8aeb01fa 0x7d41f78aab0dfa)))))) (q (q (q (q (q (w 0x4821f7cacb0342 0x1bf42dd8aeb01fa 0x3646a382b50676 0x2b2c0d083ef153e) (w 0x20243ea85b687df 0xd8c169844f150a 0x31406680cb1556 0x1542dd86d30dfa)) (q (w 0x68438983ef1506 0xcc01680351596 0xfbe04f80970136 0x15843868dab0e1d) (w 0x482254c251108a 0x29d42548a9f05da 0x204c6a38179143a 0x21c54180fd01ae))) (q (q (w 0x2f437e85bb15d6 0x2b2c0d0870707de 0x1cc019802d006a 0x27c04b809b013a) (w 0x27615a82f88137 0xdd412483c50159 0x23ac15e858b153e 0xa5205ec9a30af6)) (q (w 0x2b0405e88270b82 0x13dc0318489143a 0x44c081842701fa 0x16ec541819f0232) (w 0xc745558c010dfa 0xb401a8acb0342 0x2f604d809f0066 0x67c0898d43084d)))) (q (q (q (w 0xb456581a11506 0xa5605e809b013e 0x16ec37e81191599 0x27c05e81a1052a) (w 0x113c1ef8b3485f3 0x4845588275015a 0x16ec37e809b11f2 0x1c1c14a86b515a2)) (q (w 0x2b2c0bb82f90912 0x1faa1f7c1a1017a 0x20742bd88210196 0x2b41e283750862) (w 0x2b2c0d08ab104ea 0x2b2c0bb841b0246 0xb41f781170342 0x1bf405e809b0066))) (q (q (w 0x2b2c50e82950b76 0x26e17c809f006a 0x26c0358ab10241 0x16ec37e8acb0342) (w 0xd8a04dc2f9052a 0x68406c811b012a 0x2ac41b142f99596 0x26c0c0806b0142)) (q (w 0xa542dd86fd05f2 0x2b2c0d0809f017a 0x26c0b1865a8137 0x1bf40e387068143) (w 0x26e04d865b0142 0x26c33d8a130e0d 0x28663d830e8137 0x2f63ea8897022d))))) (q (q (q (q (w 0x6320b1c551061d 0x2cea14ac6b50136 0x64465c42f9874a 0x109e0dc830e87df) (w 0x9a254c1291099 0x71c68945bb9362 0x1c7a409cd4913f2 0x208638a8699037e)) (q (w 0x18b247cc9e113ad 0x2ebc3b849d793b2 0x284e134835693c3 0x2a16580802d024d) (w 0x2ac617482ef0015 0x2b2e37481b3001d 0x2b92568c1050dd1 0x15243164adf8006))) (q (q (w 0x2bae554844a95cb 0xc22563c107158d 0x7140db434d869a 0x6dc5518730836f) (w 0x335436141b78d06 0x1a8c0d487709547 0x2bbe2a387528d47 0xcc2594c5d515c9)) (q (w 0xafc41880e10186 0x31c47e40e1886a 0x2aa063c8710a5e 0xf9c387865b185e) (w 0x1c1c04d845107ca 0xe44380805900a6 0x253448187a50da6 0x1e3c46d83750912)))) (q (q (q (w 0x231c209879f0906 0x1344063852f0532 0x14bc2b989048157 0x2cfc05542bf818e) (w 0x236c481899f0da6 0x31c29782990826 0x55c48188f68157 0x20740554299818e)) (q (w 0x23f2055c2bf0532 0x17448186d3018a 0xa6620989910906 0x1bec35a88e90d2d) (w 0x1b4c59f81511402 0x38c481809b018a 0x12e215fc41311fa 0x1ad438080e30136))) (q (q (w 0xeac05581e7020e 0x240c47e82bf0f1e 0x2c2424485e4857f 0xdfc50e86970652) (w 0xa643d280ab09a2 0x1ad454387868ae7 0x15ec15882890946 0x26c37d85730b02)) (q (w 0x13a447e84890826 0xdfc3838a1d0d2e 0xa643d280ab09a2 0x12e435a40ab857e) (w 0x38c04d80ab068e 0x23a055c70111fa 0x11432083a3076e 0x1b443d583db0026)))))))) (q (q (q (q (q (q (q (w 0x1454236809b0dfe 0x2a7a14cc3e50a8e 0x6740118b91041e 0x190c05c402391ce) (w 0xee424a80b98c5e 0x1c2435084ab0986 0x9c236809b0dfe 0x1c4c3ea88090156)) (q (w 0x8e05584cf0046 0x256c25583e10171 0x1bfc38487131012 0x2ac013846d0136) (w 0xafe26289408173 0x103405c84290b16 0xf6a1d1c5510842 0x156c1ef83f1120e))) (q (q (w 0x14d426284e109ea 0x29ba1dcc551080a 0x202405c86a1084a 0x2ac013809b0e26) (w 0x171450d86fc8173 0x2e4283809b1472 0x3ac1d183b906ea 0x8c3858c7b0306)) (q (w 0x9c07882990e1e 0x8e38386fb0156 0x1c3c2a385fb0df5 0x8c05580270882) (w 0x1034291893a8173 0x2e420284fd06ea 0xdf438584cf0f76 0x2ac013802306ee)))) (q (q (q (w 0x1d4c622875e8047 0x2c5c38040b98ea2 0x232c3be42998136 0x1a421d1c0ed095e) (w 0x1fba1dcc6811af2 0xe8c2aa875f0f92 0xa6640482988747 0x1b62212c64d0db1)) (q (w 0x3e00786e9038e 0x1d4a017c02f0239 0xae41b0444188c2 0x2e0a230cb9112d6) (w 0x3414468449594ee 0x148e65a830e89c3 0x65a2b9c1391099 0x32603980e30192))) (q (q (w 0xc3a0cbcd4f0dd1 0x1740bc45e58aa6 0x153c329464180a6 0x19360e88ab88c87) (w 0x196c33588e50cd9 0x1fbe658830e8ca7 0x1c52418cca5061d 0x2052270c4e11a0a)) (q (w 0xc3a40acb47178a 0x74c0bc48c78fe6 0x210c5b2847291a3 0x18ce565863288e7) (w 0x239635b81af0cf9 0x23a63358a2b0f01 0x19060d08641034d 0x18d436a84c7116d))))) (q (q (q (q (w 0x257c33244c78d2a 0x37c67146358cba 0x1a6c49387308ccb 0x20645b687128d37) (w 0x20ee41d86b891ef 0x2344475c8eb02ed 0x3304335490783a6 0x1b1c3c087750e42)) (q (w 0xa3c653871e924f 0x26b404d820105a2 0x1ada474cc9711d2 0x23a436386b510d6) (w 0x32342bd486b992e 0x10cc08980d90b2e 0x241a219c17d02ee 0x15ec19d859701b6))) (q (q (w 0x1ed437d48e99346 0x1ad404d87070e0a 0x21340c786b6920f 0xf6c64349418fee) (w 0xddc61987f71282 0x241c4c8c44b1283 0x107c093803307d2 0xcf408b8ab10016)) (q (w 0x234418e833b066a 0xdcc034883302ee 0x13c4435483383a6 0x38c4c880e30892) (w 0x327c2b687b491a3 0x203c2cf8cb91036 0x10244c78969118e 0x20cc1ba890711a2)))) (q (q (q (w 0x42c51c80e3021a 0x28746b547b58006 0xc741f487b5080e 0x85c1ba8d0f06c6) (w 0xe4019821f0422 0x38c086883303a6 0x1ed6001810b0232 0x1e9414f85930581)) (q (w 0x20ce20f81168b27 0x5dc0338063050d 0x4643da8d0913ea 0x1ed6001810b03a6) (w 0x1ed409388ed1561 0x1ed6001810b03a6 0xd0c468c89510d5 0x2b7c5c248ed822e))) (q (q (w 0x267c268498f89aa 0xd0c4c788711323 0xefc1ba88ed0756 0x2340be87f700c2) (w 0x9a4033824119ce 0x10ca438c1d306c6 0x1e3c1a180531472 0x263a029c1d30826)) (q (w 0x10ce00183a7197e 0xe620b8c1710909 0x5f450e83f918ca 0x14c1a1843302e2) (w 0x222c13480db0226 0xd8c06c800b0432 0x5f2029c1d3022a 0xdd20b8c06919f2)))))) (q (q (q (q (q (w 0x88c1a1817111a2 0x5c60e980e304c6 0x10ce1ed8b5f04c9 0xdd41cc837706fe) (w 0x5f403483f907d2 0x1fdc0298171022e 0x222c10c808d1866 0xd8c13488710016)) (q (w 0x4540e9810d01c6 0x1ed406d80d90226 0x10ca029c0030216 0x9a410c839906ee) (w 0x273c57d87f282e3 0xc5c12b860e8733 0x54c5c2861f0ca6 0x30cc3fb8afb0f4a))) (q (q (w 0x80440a88f282a7 0x241c12bc9271156 0x13d428687d702a6 0x8240b8887b0442) (w 0x30cc4fa800301c6 0xfa41fc83350fee 0x54c1bf850482a7 0x1820a9c3f913ea)) (q (w 0x5c657d83a70472 0x1ffc64f854d0ce5 0x203c2cf8d871036 0xf643f08752862f) (w 0x8e4030839b062e 0xfa43fb8c33011a 0x23fc4a087c08a0b 0xea403083d10a42)))) (q (q (q (w 0xfe40468b510a0a 0x241c12b83e9120e 0x1fdc0a9837502e2 0xcf418e80e3011a) (w 0x454086833513ea 0x42c06d80d90226 0x5cc19a89a30006 0x54e3da805302de)) (q (w 0x1ffc64f8bff097d 0x1d342cf8d871036 0xcd448388e907fa 0xc3a12bcc331486) (w 0x95c53685058cca 0x12144838c330a5a 0x201c1cc8059108e 0x54c13d884f014e))) (q (q (w 0x268c4fa817302de 0x44c0298335067a 0x42c0e980e30f6a 0x2d1c3ed40538006) (w 0x54e41e87f7031e 0x1fdc619818f0de9 0x16944ea866482df 0x844483815302de)) (q (w 0x2ac40938033043e 0x74c19e89f502ce 0x54e0a281470252 0x1af20b3c18f19dd) (w 0x13c41bb818f07b6 0x1fdc1f4829502ce 0x59e1b182691866 0x222c1b18219041a))))) (q (q (q (q (w 0x5be09481d305de 0x4540ad8a4b022d 0x5143f9874c841b 0x17d212bc053028e) (w 0x59c18b83d10a02 0x2c1268ce707f2 0x259c102815b01b2 0x2b342d28665022e)) (q (w 0x59e0e9800306c6 0x45417980bd02b5 0x54c0a2814703a6 0x38c001810b00a6) (w 0x5bc12b816704ae 0x51402d804f02a6 0x14c094805d028e 0xc085810d01c6))) (q (q (w 0x2c27d89bc80a7 0x9dc2d2866507de 0x74c1b18343159a 0x2ac08b415393ea) (w 0xd0c03383ef0302 0x4541798ab1112e 0x54e0e989f502a6 0x225c47f84cf1a0d)) (q (w 0xa6c5b081f30fae 0x54c0f982ef0686 0x102401c837482a7 0x2ec10486f70442) (w 0xe401983f68177 0xdd457d88948073 0x88406d81730412 0x14d405d8039024e)))) (q (q (q (w 0xc48a87f50ac6 0x74c177827d06c6 0x253c21781268073 0x228449340bb86ea) (w 0x2bec2968223052a 0x59e3fe85350752 0x23fc435814702e1 0x1fdc0b3899709a2)) (q (w 0x2ec0348c2b011a 0xe427f850b043e 0x9f41a1829b16c2 0x74c0f981f105de) (w 0xc60e891e8073 0xc01d891e80d3 0x112c2c98832811b 0xdc403881270722))) (q (q (w 0x1a42e2808d06de 0xa0413b800b01b2 0x27d40e98d090686 0x2bdc5cc820c80d3) (w 0x5dc02e814700b6 0x454558834300ce 0x54c01c89f500d2 0x43408581d300a6)) (q (w 0xc4a01cc0e30006 0xc3a029cb711596 0x45c0ad406792e6 0xd0c3f580670a5e) (w 0xcf4291406983ce 0x74c2aa8069066a 0x193c2cf86dd05d2 0xe408286d305e6))))))) (q (q (q (q (w 0x106c0bb4069822a 0x22943f182530af6 0x2292038c9970936 0x15b2046c06f04a6) (w 0x62205dc6bf0bfe 0x1d4c33086bd0366 0x1c445285310176 0x4a40b08489132e)) (q (w 0x299404681770302 0x2c0419e834314b2 0x38c034810d003e 0x4540e982d30072) (w 0x2d7200fc2f30232 0x9dc31f800700a6 0xe4071801f0502 0x4140f6401f85d2))) (q (q (w 0x7541408c2a80a7 0xdcc24e883280d3 0x14c424785e080e3 0x2ee13b8b44811b) (w 0xe8c04d8c030e0d 0xe9420e410d8772 0xa74086411986e6 0x14b43088650821b)) (q (w 0x14d41df89970ffa 0xd8c17989c682a7 0x19445ad833d00de 0x58629a83730c22) (w 0x2de400387031155 0x296a0b7ca9f001a 0xa040b7833b068a 0xef42b08a4704d2)))) (q (q (q (w 0x2f2c29683c30752 0x14d41b98a0d02c2 0x28cc0be416182a6 0x14b41e481f50676) (w 0x14d41b788d7077a 0x114c09280ea82df 0x2401c8167071e 0xd1411b87f70006)) (q (w 0x15740f8821f043a 0x14b40b786511072 0x58446b83f1077a 0xd0c29a836f02a6) (w 0x1c0c2aa8c5e82a7 0xef45ae85610502 0x13cc29583770736 0x2cac0038bcb0dca))) (w 0x2d6c0058b2d001a 0xb0c53514d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,7084207329024163233825),(9,8295777898883607280199393268129810),(10,2231312664359215139251617049862158),(12,1121525515335147634),(13,1085494517749588166),(15,4888538615254234703797827417596050),(16,43432789884950),(17,581898014015454879361710415895),(19,1753174),(21,128657222721642),(23,55616823422429918951276679),(27,75264524642091273853288628),(28,7121154867514808877195),(33,149740858133950313615905911818421281112070),(35,71636972158769917806723212),(36,10048938925952736341578024996026068552183353294854),(37,8855301925681259397134),(40,8707921669663579807883),(41,7932879158553416450186),(50,53199119357152700186869899),(51,102262501171310),(52,8892253987565024190600),(56,8154429270511741804690),(59,64983821448313937288486929),(69,136350113128503),(70,1067420189681524827),(71,508960090381475872),(73,12953460790),(74,869293696008462390),(77,442401),(78,1116998273389240488),(79,689130466707947553),(80,126458199490670),(81,4300346260868405273695998455152776),(85,120410952581174),(92,1117012560194420768),(93,1085481873164476589),(94,136354274689143),(95,8117414157133615882380),(99,1017933926738903154),(100,10403111055),(103,7919722555),(104,64987511238522682488291475),(106,64469342855604394662855955021918552082),(111,126451823632439),(112,1103506163989913714),(115,1012654900665982928595003260938),(117,117658348617751),(134,9150566962936650031191),(136,8744693534779314937998),(139,121510666362994),(140,8670960626972396986483),(145,495234353174107023802549567622),(154,117570471193471488694116358),(165,126458535796949),(167,436899746691678225),(169,72846451637436678455689373),(172,66499000698567076326113426),(173,4462669911486872350414054800654482),(174,86869069914142),(175,571996610391591617800491286642),(176,72846451641940278083223724),(177,67078128984143),(180,6789163015433339699345),(181,62871116281940435107168392),(182,8855148807692109864992),(186,67078129066063),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,132499137585207),(201,58827899101234),(202,15435825191),(203,7084261373319203307553),(204,43432857034778),(206,1121528813870399654),(209,711654513232322591),(210,86871888756769),(211,105563720744993),(213,72844901921771755282825249),(216,35736208490513),(219,105563586494497),(220,16711630971),(221,105563586428961),(222,83567246057496),(224,8523391177982414659698),(225,8375808215993789177970),(228,66497783073830679860101260),(230,136347428249630),(231,716158662482206859),(235,1121528814138876116),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,18278913346430690826672200882550095886),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,1010195948500721654653111812138),(257,71637378225854510466957447),(258,11275657350),(259,1121530463406276722),(261,136905372786745),(265,1121524415823773900),(278,126458467934310),(283,102266125508746),(284,128655344107691),(285,128654404575370),(286,321263112565330333312722423503567937839244),(287,1121528813870252205),(291,9187537018878160076914),(295,544751652587908354480348020884),(304,684600475781701665),(313,986406526094942232),(321,123314123386405015691821122),(322,131954281717937),(326,2028404386284037923462673126735878),(328,67078129041473),(329,9187577554025263587538),(331,99517816004722),(332,136355549724726),(333,102266662445202),(334,136353804386393),(335,102266595065971),(339,9187564045425672847533),(340,20273161107155378906193423845143674946),(344,75264635327069211141005426),(351,75264635304500630368608326),(353,4390680905253208326175),(354,14362820694),(355,126458267345010),(356,7932775552117721653262),(358,517946396499173398),(362,8043645209530602577953),(366,102265185591326),(371,136349642924089),(380,8670960626971792859293),(381,136351858401432),(384,1058456975589851235),(388,36876480519631560019206193),(391,8188248174),(393,355801964828868625),(396,8892398125847945208020),(399,596734554919356978718689050764),(403,66196436950026726450782222),(408,124258908258418),(422,302092128601289180414432649249),(424,35738154893360),(425,9187564043225575850098),(426,995345550931353631),(427,35737886392352),(429,58827831902222),(431,128655411011707),(432,9187564043223227007144),(438,14942313105852063088706),(444,4353868498393367126038),(449,64878367432783),(453,129206643695786),(457,1049465171041722536),(458,435805674616520401644369838214),(459,136355549880457),(462,2028466290842674116885172300431366),(464,127007620407462),(470,128657491894475),(473,4243021385370123362333),(477,4464630029826665177143),(487,67078129066049),(491,8486213907524610613330),(492,495439944778072078),(493,495439944778039310),(494,495439394686681102),(497,10201456664),(500,16107307089),(503,1117025211222253623),(508,16107839632),(509,14295900304),(512,4243192539750297198647),(514,1085496717980950733),(516,118211795902578),(518,120410819158130),(519,986404330562715795),(520,118207567519858),(521,120410953375858),(523,118211661160562),(524,120410684416114),(527,981901281160478835),(530,58034195383254618657792033),(531,136901680873582),(532,1121520566325100658),(534,9187460449436949430387),(537,8485997713850567622670),(540,58034269048607881879306272),(541,3579078225698459222047),(544,117657945448526),(545,981886981603074105),(546,123314123386404465399054368),(547,531473140380385302),(550,542281209871170356056636514318),(552,53332488618016),(556,436899197137412125),(559,8855401009271242760281),(560,1121528813869957288),(561,869298643206906003),(567,1058472919313989746),(568,299615947951673170663626432550),(569,539798078008911636023046979615),(570,549489738181591066),(571,549489187821797402),(572,995415928602190022),(573,56628540211242),(581,1010189298781438891347935494169),(582,8707921675709886857330),(585,6567554350629926445082),(586,9187564043226314358899),(592,355814609279770649),(593,32438948716573),(595,4206294548001438785567),(596,698121168188039223),(597,544988886527975456),(598,75264155635162102235725938),(599,517963990832963606),(600,1080906795884937248),(601,409860003831472142),(602,4462655047742924050855373231497355),(603,436896997912600601),(604,43432857034774),(606,53332488683600),(607,481935743771099215),(608,131957099700320),(609,53332220182560),(611,318542514515766924616631700524071519928375),(612,194620672491619),(613,194621209395299),(614,35738087784496),(615,129208120270962),(616,15705358563),(617,15436898419),(618,15705333875),(621,1121520566459342962),(624,105565599793213),(625,105563585888289),(631,4766866440854156306207297201913906),(635,8117283551094550700171),(642,1035930177064779831),(644,136905372598441),(648,74962293200719305290121384),(649,981870488928608284),(651,842259452384034894),(652,106114751324175),(653,59380809154619),(654,8597223188074167689330),(659,436897547668365329),(663,1017933926738837618),(668,1080949679992610849),(669,8855279414832968810608),(674,1080990367291924544),(678,3948040130970779901969),(690,72846488539933668825939982),(691,614054833845541527567322431544),(693,7919747131),(694,1116979578671136801),(695,134705409843314),(696,134705409581170),(697,4243160997508596293663),(698,9150665977251427180576),(699,134155586912370),(700,134155586650226),(701,134154512908402),(702,1099002567986659442),(703,12952453150),(708,436879402505281550),(709,136905641074802),(710,136905640812658),(711,134704470073458),(714,134704335847539),(716,1116978477213294620),(720,67077927714919),(723,102265051373596),(727,4464648044775266025504),(728,302093943761135739556973781024),(729,302093943170758846811446968351),(730,1116998271308333089),(731,545000433883217976),(732,1117024664621220021),(733,963800558974787598),(734,1121514519010951282),(737,53332421509152),(739,1121530463204581529),(741,128658296496230),(744,1053968769125081146),(745,4464643554371925901368),(747,128657491189824),(751,4538444028819114754080),(752,549502933462163548),(753,67077994807356),(754,8188248167),(755,67077457805372),(756,9187564043225106022514),(757,136901345615986),(758,1062978719843885228),(759,35738154688529),(762,9187446934790850691186),(764,129207784546474),(765,64878770241595),(766,128657491189814),(767,66528171884636),(768,1080992559872573500),(769,117651435413527),(770,43435675926559),(771,67078330392679),(772,409871000759689238),(773,35738154827808),(774,9150639008432972496928),(777,14351864145614343323654),(778,544999333096251417),(779,2312442301262406305528384630046738),(780,8188248177),(781,14315123789751604543522),(782,15089887040847405711394),(784,1053959970750283865),(785,105563720712225),(786,7121294485151041167390),(787,120960977133715),(788,3350835),(789,136349911801884),(790,67077927714871),(791,14315123807345938333762),(792,282270278373146871828672757766),(793,5829828732011913723937),(794,65893320006361639354097680),(795,9150643533480057020530),(796,7919747163),(797,1058466873409683661),(798,15052993570294320398402),(799,8892199937224012447774),(800,66498410321676530493775905),(801,1053921485091233807),(802,1080944184179867760),(805,1085496168627699915),(806,66496713050082214595928203),(812,544971292731129894),(817,535990485245509674),(818,126456320417847),(824,128653062004760),(826,15704481870),(828,1053909934917541910),(833,105563317084184),(836,1080992565912584250),(839,9187564044875917172917),(842,1053922586415644778),(845,864776895731335200),(848,544988887400505376),(849,981870486713802783),(854,2631807835409711127757329213258795449840803980),(857,391843406298734618),(870,544756790485752738703819907216),(873,80273610948662),(874,837749804301860922),(876,864771402066083904),(878,80273610948686),(879,517949695235383322),(880,1017931727581429874),(882,981864992377716826),(884,80273610948704),(885,123314123386405014953541657),(887,414381198463688735),(888,594245071879327059109264850984),(889,1062974317032202355),(890,981871588105109534),(891,126458267320529),(892,53332421574688),(904,1062978720179241074),(909,963872582959571002),(915,64878904459323),(918,7919788142),(925,8188248143),(928,7564079388915934544008),(934,16107126902),(935,4169446095851635728398),(942,1085496165473321129),(944,4464621025927757422624),(945,67078330368055),(946,7416298266895443984529),(947,8596727727235715833911),(950,842271545871089778),(951,272377034223536996606460289041),(957,644075225155715142),(963,53332488683552),(967,986406529451376754),(970,136904768651379),(973,15704481907),(975,1017933926604423282),(977,1117016966630621298),(978,120410953269362),(979,131951059796017),(980,131954281414705),(981,508960089509019718),(982,16108011631),(983,67077591982135),(984,553978492052824081),(985,4353927053985891008567),(987,9187347845151808798750),(988,837722313356206107),(989,1058473471284658290),(990,436897547735801887),(991,36573806509518714615291935),(993,4787223137138765071650748412035208),(994,8855274878243026100282),(995,1035949424961577160),(996,136347294523470),(997,544997681681326112),(998,9150643533480191475826),(999,128657491705979),(1000,131957100691567),(1001,981902930495455347),(1002,16644751479),(1003,16644882551),(1004,614088687900872197106937569428),(1006,105563720646689),(1007,1121528813870293106),(1008,8043492049757057851470),(1010,118211527385238),(1011,126457864577158),(1012,118211795427475),(1013,102266997989522),(1014,8892389116448459006066),(1015,1053929182143037470),(1016,707150362641645626),(1017,14631256187),(1019,10604380175),(1020,8375353294700218466342),(1021,8892389092256384262289),(1023,16643973198),(1024,4464643554371925893176),(1025,117660630048832),(1026,117658348347422),(1028,136353803870262),(1029,136352327532601),(1030,66528171753532),(1031,136350046019614),(1032,131951999442974),(1033,8043645209530065707041),(1035,120410952876179),(1036,136352327721024),(1037,16643973216),(1038,124259646742642),(1039,1053947878404218944),(1040,864793393505976353),(1041,124259109585010),(1042,1121528813870358643),(1043,134705007009907),(1044,126454441304094),(1045,128653464559646),(1046,1053928081825734717),(1047,12885811264),(1048,128655343665262),(1049,8154442783510117376146),(1050,118211795402899),(1051,132505111175335),(1053,9150449838553838125086),(1054,16108044399),(1055,8892199940522547437706),(1056,15704383584),(1057,14631010397),(1058,129206173802669),(1060,35737886261277),(1061,58827831746586),(1062,517946946456313882),(1063,6494024117452704669832),(1064,542264285204920222572702072854),(1065,75264524655623512339390578),(1066,9187537021627811831922),(1067,8634062633022300176498),(1068,986406530189934742),(1069,136352328261805),(1070,864792845160382608),(1071,508960090113040416),(1072,126458467663911),(1073,62129588371516),(1074,1121528814138876018),(1075,7674750867052342616200),(1076,4353949547791886106646),(1078,85214298890262),(1079,36574359983911165934452791),(1081,72845455270016133740003384),(1082,1116979576859156510),(1083,4353683833213707083801),(1084,8707921659766498533514),(1086,9150639008432972570679),(1087,968361341193633816),(1088,15436013646),(1089,66528171671602),(1090,986375739971518560),(1091,4353724365610353369110),(1092,966763),(1093,869298093518168209),(1094,128107534688406),(1095,1058472916629209118),(1096,1062978720179503218),(1097,136352327991353),(1098,1040451375120064627),(1099,16643973235),(1100,8043645160598039691296),(1101,1080983767939809310),(1102,531481384637095958),(1103,129203220439070),(1105,129207784136843),(1107,129207784038539),(1108,136903225057395),(1109,56628540211214),(1110,15705055355),(1111,990912325082046578),(1112,508942495712018457),(1113,517946396499173414),(1114,1116998271307816990),(1115,36876591447815424003498039),(1116,4464643520833666670617),(1117,968389381894381715),(1118,53328394534929),(1119,1058470170803519626),(1120,508967235394781198),(1121,119857371389982),(1122,66498004470788910746787873),(1123,119859250643054),(1124,131951059542065),(1125,8121114734),(1126,50032745603101),(1127,8855495628300301713522),(1129,990912328974876819),(1130,105563586035773),(1132,986406529518493846),(1133,120410617782426),(1134,128655746261056),(1135,1121520564580032626),(1136,118207903088787),(1137,43435071717393),(1138,6862900447730471485473),(1139,1121528813870030962),(1141,337596832168721092880947284593567616565362),(1143,131957033410763),(1144,10603986959),(1146,134704403030131),(1147,614076292315724168182800760864),(1148,1085497268072366281),(1149,837756402579128347),(1150,120410952876146),(1151,1117016964482875506),(1152,8671014676764995158130),(1153,120410952753266),(1154,1099002568590942322),(1156,495447091603677254),(1157,64878568808539),(1158,1053963273782337650),(1159,544971293066715168),(1160,616566985867583820107105132576),(1161,73752592532275843088703636),(1163,648571677017858102),(1164,109412682498185),(1165,136902553567369),(1166,1121528813870252208),(1167,6789217058629136621704),(1168,986399382491603098),(1169,47152055005101508593631263),(1170,355801964828901393),(1172,7933050323380293140618),(1173,1121528814071316649),(1174,900821639964467334),(1175,16107872465),(1176,616566985867583820107105140768),(1177,35968458011863079626997791),(1178,53332220059677),(1179,98968060395688),(1180,9150395803062139527283),(1181,1017928976990093426),(1182,508960090313981969),(1183,4501487489728901693519),(1185,8080583716078418067488),(1186,117570471175457090184601610),(1187,55616491349509745386070151),(1188,7919771755),(1189,1049459124130234482),(1190,986406529921523826),(1191,126458267320520),(1192,50031738896413),(1193,14430126215),(1194,6567554351181762887706),(1195,9150666051479267647654),(1196,128658296463466),(1197,544988887064903712),(1198,105563719991311),(1199,414381199000559647),(1200,549492486960726090),(1201,896308694488260742),(1202,136904701657257),(1203,1058472919582457970),(1204,131956629979247),(1205,136905574195431),(1206,53332421525578),(1207,72544035336753077768110198),(1208,64987437370481044064665735),(1209,12483256435),(1210,58034933307062961994530849),(1211,1116972981198831730),(1212,986403780672577675),(1213,1121523856738623547),(1214,950324398467506198),(1215,9003002017000365203609),(1216,1062978719844090060),(1217,837756400364838942),(1218,391843957598109727),(1219,1121528814205984976),(1220,119861129699418),(1221,126456320450662),(1222,36574359938868021761269782),(1224,70730536255671800979619954),(1225,3578916065873425023001),(1226,864777994168958998),(1227,132505983885488),(1228,436884901942657056),(1229,70730204092630148252696602),(1230,3579078225698190778397),(1231,8523382168583935721586),(1232,1085496168627699916),(1233,103916332540050),(1234,15089887047995372142626),(1235,118208171499634),(1236,1080992564033462302),(1237,35736208457745),(1239,1121525513992953970),(1240,391843406298734606),(1241,549504033309335631),(1242,837755294745616406),(1243,1080993118353596618),(1244,1121528813870276723),(1245,14428987415),(1246,1121523863517569138),(1247,981886975495888918),(1248,481935193277063238),(1249,837768498281513018),(1250,941311152100073486),(1251,544757697290793403921059741836),(1252,118211594150041),(1253,7932649441433288785943),(1254,8597011493599558443158),(1255,15704932475),(1256,126458467901530),(1257,136902151151730),(1258,1058473471284396146),(1259,119854485848119),(1260,14630740083),(1261,119854687174752),(1262,127008023060630),(1263,1058466873409724530),(1264,981870487116668955),(1265,132506990485680),(1266,118210788843673),(1267,118211795402866),(1268,127008022667399),(1269,1085495067505336465),(1270,995413728706117746),(1271,9187537021626939244658),(1272,1044962121573015718),(1273,1121525514999603314),(1274,869298643206905995),(1275,102262836715574),(1276,119859250684000),(1277,8188248171),(1278,136347630026848),(1279,7932964730244871307328),(1280,8670956121169920614514),(1281,8707921659766699933834),(1282,1017931725836279922),(1283,6936804533563976482933),(1284,127008761258150),(1285,549502932388159548),(1286,136905372475561),(1287,127008022642823),(1288,63475173277808086433841299),(1289,97311141593120),(1290,1098998718152204402),(1291,62126769504288),(1292,1058472916428152946),(1294,121510733349021),(1295,265729972281516046),(1296,127008022716551),(1297,8338896712343852466290),(1298,131956831346800),(1299,127558852821160),(1300,36876296263863304146313264),(1302,481935193209790493),(1303,1058466323184050376),(1304,1121528814004502732),(1305,102266125508763),(1306,8670987640872774353051),(1307,8671010163816297185394),(1308,136904768495769),(1309,121510330515570),(1310,136905372786914),(1311,130300315926588),(1312,114905475416096),(1313,136347630067822),(1314,36876185511350615042121759),(1316,810742502202261534),(1318,128650780041270),(1319,9150449812168042569792),(1320,15704473718),(1321,680096872194629658),(1322,864790096045736000),(1323,83015275634702),(1324,53199119357155448965939336),(1325,4462669911486872350414054800588938),(1326,1085497818096500936),(1327,1040449725651321031),(1328,1121523863450353816),(1329,67077927714903),(1331,1080930988496650350),(1332,1085497268072095913),(1333,118210990121095),(1334,136904701190297),(1336,48362678163893039809028237),(1337,5903674262249538740366),(1338,121510666264714),(1339,136905372541043),(1340,680108418677530674),(1341,914291202865094670),(1342,62128514318368),(1343,116009685147786),(1344,463919145969901590),(1345,716158662817660982),(1346,58337017197027276717432967),(1348,544988887332945945),(1349,8633787881006215995425),(1350,12483256374),(1351,4169401060405050335257),(1352,136355146326136),(1353,1040455773099180166),(1354,123615100291544634567647238),(1355,1053922586415644795),(1356,1053947874175623199),(1357,122407096840658888262115334),(1358,14905419607257672720418),(1359,98967590600758),(1360,11879637135),(1361,711654513232322590),(1362,851247403742085146),(1363,1085496716772876464),(1364,62871485144761566481203340),(1365,869298643206905910),(1366,355801414737510407),(1367,126452025417838),(1368,869296444452053131),(1369,409871001162342429),(1370,35969712453515984687595551),(1371,544998783340470301),(1373,4501501008774590709819),(1374,114912589840528),(1375,981886981267898422),(1376,995415378779332754),(1377,7416311777694326096007),(1378,43985767284767),(1379,968361341193633888),(1380,98416425255046),(1382,869298094524858422),(1383,1040449725651320982),(1384,7932789085461021802592),(1385,126453501845520),(1386,752166012648308758),(1387,8043748777478558138458),(1388,127008761233542),(1389,8043645190835213647905),(1390,8633625718431194505242),(1392,9150634525731381903510),(1393,1121511219872071829),(1394,67077927739447),(1395,56628540227606),(1396,1053962723422060682),(1397,532377693172809480414463901836),(1398,102262501130294),(1399,7584211040),(1400,128655343706179),(1401,968389379210018962),(1402,10603642895),(1404,990912328102027403),(1405,1058466873409249419),(1406,981890282486972449),(1407,1085494518957547689),(1408,869296444452053127),(1409,7416460396482029322385),(1410,864795044787683505),(1411,436884901741330463),(1412,15704481846),(1413,1121528814205984944),(1414,549504033108009025),(1415,86869405491230),(1416,9187577554575019221164),(1417,132505379938449),(1418,990912328639144093),(1420,981871586695684126),(1421,131947905556534),(1422,119860794843274),(1423,9150666051479267508390),(1424,1062978719843827884),(1425,1080993112984207494),(1426,1116991675178483832),(1427,128103306305670),(1428,63229502382135),(1429,124806650757288),(1430,98967590600871),(1431,1103448986499252316),(1432,72544183234994528905068603),(1433,508965588275257404),(1436,968369037439525002),(1438,508965587939500061),(1439,1058466323049701515),(1440,1080969470195408960),(1441,869296444452053111),(1444,9150296692529155244062),(1445,1080950779907235870),(1446,1040418382992457758),(1447,127004197216286),(1448,136904701386921),(1449,5866753748655930482823),(1450,810742502202212376),(1451,66499000662499239999717418),(1452,1053941280395296874),(1453,98967590625448),(1454,98967590600782),(1455,15435677735),(1456,136905372401833),(1457,15705358447),(1459,1121528813870399656),(1462,36574396877392164984201248),(1463,7084067673450014531610),(1464,810742502202146832),(1465,128655343140907),(1466,98967590600800),(1467,71334740861516985543000203),(1468,1035926881885814886),(1469,48362899542837422277607558),(1470,435807185773817442327222927495),(1473,9187564043226314358984),(1474,1053968769124532238),(1475,463924643528040503),(1478,539805937133561809179447034001),(1480,136905372786872),(1483,1121528812594897041),(1484,1917039),(1486,837768498751307947),(1487,594274090083926924079702065292),(1488,1121498023584800846),(1489,968389380619354264),(1490,463918595744325646),(1492,14942313113000029519938),(1493,97313691721742),(1494,11289920815357093109783),(1496,616566986015657720641381187614),(1497,30225580726326077035995175),(1499,1040455773099180175),(1500,15436013664),(1501,1121530463808970936),(1503,35738154893344),(1504,544971292999606304),(1505,995362595643334716),(1508,851243555451494426),(1509,1085496717511073962),(1510,14362001441),(1511,12483256416),(1512,32989308665882),(1514,37178933357983199677308966),(1516,129206173704365),(1517,56826044448500371395133588),(1518,544971292731113504),(1519,508960088569380896),(1521,136905372278937),(1522,864793393237540897),(1523,62126769528864),(1526,508965587872505915),(1528,8855495625552462184620),(1529,72845455256526777952116878),(1530,1085494517279621265),(1531,66497856761726133561598091),(1532,409871000759697439),(1533,15705260155),(1538,1062978719844090065),(1539,9187527986388124172342),(1540,85767141990461),(1541,43433930866702),(1542,1080992565912526906),(1544,136902688047273),(1545,1121528813870096557),(1546,391856601981779999),(1548,909408),(1549,1121524407836917814),(1550,128102769434758),(1551,1884271),(1552,15704481888),(1553,7932820613957418115208),(1554,15436013655),(1558,1085496717980688557),(1560,8854941606369753817102),(1561,1966191),(1562,136352327385145),(1563,981863890114289680),(1564,121510062260368),(1565,8855419025868774957083),(1566,1085496717980836020),(1567,65893541006984408381775886),(1568,3579060199205053390874),(1569,66497856833787026402918545),(1570,544988887333396512),(1571,981868287690530839),(1572,981886983952621703),(1574,131953878589552),(1575,981886976972283931),(1576,66498483964537087903039633),(1577,1080950778497736734),(1578,66196547657538609962229900),(1579,1085494517749383337),(1580,6789217058629136621718),(1582,62870046285209169762017416),(1587,950310105017442335),(1589,131957099815024),(1590,8043645193034236903457),(1591,815239503753166984),(1592,131956026073200),(1593,136905372786869),(1594,131957099700302),(1596,136344676868153),(1597,15436791927),(1598,810742502202245148),(1599,9187311809207024689182),(1600,1080962878159519856),(1601,864776896872300577),(1602,1053962166686457949),(1603,981886983951990811),(1604,119859653337152),(1605,105563317993505),(1607,98967926169768),(1609,8043618172539877081231),(1610,66496823744058005826723980),(1611,15436013683),(1612,6862891410292029530143),(1614,869293696008462448),(1615,136354072551514),(1616,1053944577990287390),(1617,9150666051479267508358),(1618,15704998011),(1620,128655343706166),(1621,1080992565912535083),(1622,1116998268892332096),(1623,8855419045658977894432),(1624,128653464657950),(1629,119856432111632),(1633,8855301930079440609313),(1635,66498004475292510776819745),(1637,981886983549706264),(1638,136355548946544),(1639,126454038716440),(1640,119859250683958),(1641,981883686357368922),(1642,711654513232846881),(1643,1117024661869035577),(1644,1116976276981882958),(1645,9150566947541339070491),(1646,85768417288270),(1648,86871620321313),(1649,126456320417850),(1650,465519862336850895076083253388),(1651,869295894763380881),(1652,66497856833785376866967579),(1653,8043649714780571410522),(1654,8043131729346040160278),(1656,698111270704111638),(1657,508965587067035665),(1658,64986551913254707258335368),(1659,508960090314367008),(1661,131951999451151),(1662,14630740064),(1663,7121285486749087408273),(1664,1058470170803527819),(1665,66498041368780108440174737),(1669,515036254982450990093893189766),(1670,126458467934247),(1674,119857371635742),(1675,7121294487350735511648),(1676,119853277749326),(1679,78621994049578),(1680,4464630033127280664598),(1683,83018429759519),(1684,1035914782559625239),(1686,1035947773545898086),(1687,1117010367815032890),(1688,128655343706208),(1690,864793393238073377),(1691,4169428084752130891790),(1693,8043618165941666365563),(1695,102264246067216),(1698,1121528813870227632),(1699,56825306493165181198278796),(1700,981890284366291008),(1701,105563720106017),(1702,8486367051903113371681),(1704,1080983769819603056),(1707,126456320352314),(1708,136355885326521),(1709,864776896872423488),(1711,102265185591311),(1713,1053963273782313099),(1715,7859263322892843270280),(1716,990912328303599755),(1717,990912328639283339),(1719,36876702141800010991755319),(1726,1121528814071767266),(1729,105565599522880),(1730,64078972100324597892792456),(1731,136355146293354),(1732,1053928078671527962),(1734,481928594797756430),(1735,531481387455791159),(1736,14429577351),(1737,126456723071040),(1739,1121528814205984994),(1740,121510465020054),(1741,302087595166363618951341334554),(1743,5903674260600472608903),(1744,105562780581921),(1747,119856968982552),(1748,1053947876525031457),(1755,14832845001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c4488a0f0231 0xef4356823303da 0xd1412a80bf138e 0x1bc05d899706c6) (w 0xdcc0b08277067a 0x14d40a98a690686 0xd8c1f886cc8177 0xcec0fa89970ac2)) (q (w 0x14b4379823682c3 0xf142ac817d144e 0x14d453483bd0792 0x296a0b3c33b03ea) (w 0x8dc5e5852d0786 0x14d41a280510a6a 0x9a028c33b03ea 0x142086c7d3021a))) (q (q (w 0x5840fa848d02ce 0x14d41a181530176 0x4361b9810c80a3 0x4342748a330a55) (w 0x7d417482b702ee 0xe462c416f8676 0x13a411b810d0012 0x5bc1a285ed0a5a)) (q (w 0x14424e83cd077e 0x58424681670ab6 0x54c1a180bb03ea 0xdcc0a981d70a6a) (w 0x2ee0c8830e80a3 0x9a086c75d0a21 0x153c55d41538f5e 0x1454578836b06ce)))) (q (q (q (w 0xd1c35d41618e2e 0xd940b0860502cf 0x5ea0b0c73f06ce 0x257a0b7ca1d0286) (w 0x175445b4171891e 0x18120b9c36906d6 0x75e39f836706ca 0x7d4590416782ce)) (q (w 0x1b841ba8535187a 0x5843a484cf0fda 0x233434e420982ce 0x20743cf817f0e86) (w 0xdd414d80c10196 0x90c1228c3d11fe 0x23e46cb8b2103ea 0x1c5c26783670e22))) (q (q (w 0x3060b0874902ce 0x24dc56c8aff070d 0x14d426788ff0406 0x25b43a141678a6e) (w 0x289c18c840d0e8a 0x21940b381f30c6e 0x133c1b483670182 0x30610481610e92)) (q (w 0x30606085a502e5 0x1aec06083470e2d 0x294c22740c183ae 0xdac1b28d8e82c3) (w 0x30606087470b52 0xd9c1b287ab0e89 0x306060874b0e7e 0x59e1d289290905))))) (q (q (q (q (w 0x289a060c0c10dfd 0x5ce14d84cf03e6 0x1ee03d81370315 0x39606080e501cd) (w 0xe0a073cb130ac1 0x4de39a86fd0b52 0x290a0bfc1ad0941 0x366424f41ad93b2)) (q (w 0x1cc422e889883af 0x82640486f88407 0x2fea106c4cf11fd 0x288c3e6421f91fa) (w 0x8862678009082e 0x5ce14d85b902e5 0x5cc47f81f31945 0x24ec2048acf06de))) (q (q (w 0x5ce5078221099e 0x5ca119c9e7159d 0x14d459183c11a02 0x283c1108233099e) (w 0x8840f1805f1122 0x133c11985f9141e 0xea44f989ee80bf 0x17e02f84cf0466)) (q (w 0xa5c10281f11739 0x281428e833113aa 0x283c02f81e3082e 0x17e26782330bf2) (w 0x1b2a0b9c1cb14e5 0x52c47a4221868e 0x8ce1cd877a8297 0x27c2122c3fb0f29)))) (q (q (q (w 0x11241984253911a 0x95602f84cf0f76 0x283c012838508dd 0xd0c311816c804b) (w 0x283c08281090eb6 0x95e359876a82db 0x1aac36581a90f09 0x1b2c67d8a1e852b)) (q (w 0xa5435581550e4a 0xec20a6c14d0286 0x31c3c788db099e 0x16ac2d2876b0832) (w 0x5560a680090e1e 0x289218bc5a50e1d 0x215c3b5415582aa 0xcc4267870f0b56))) (q (q (w 0x1418b876d0832 0x554512814d0012 0xc5e62681558e9a 0xcd636581b50f09) (w 0xf7c0b543658e72 0x232401a84a5089a 0x1a341b2860b04d2 0xd0c18e873902fe)) (q (w 0x1b2c18d8cfb06ea 0x25a43ad80910862 0x236c50a83470a4a 0x1db4198870f0906) (w 0x10642438317000a 0x8820b5c009029a 0x5ac574417f836a 0x53620c814d0012)))))) (q (q (q (q (q (w 0x5ae3658cfb1361 0x532110ccfb1861 0x3fc227414d8b92 0x5360a68154862f) (w 0x28742418119081d 0x130c1e9844682ab 0xba4640436781f2 0xd3c1a6436985de)) (q (w 0x6840cf807303d2 0xd1c6a841e98182 0xd360a68c33061e 0xd3e387876b0b56) (w 0xd3c1a685a5134d 0x41c02f434d8e1e 0xdae512830e869f 0x10421c7cc71061d))) (q (q (w 0x38c208439981fe 0x274c0198c808747 0x339c06b82f3024e 0x1a3433786ab05e6) (w 0x6bc0d981a90e72 0x1e1412b81a1036a 0x49e1a686cb0e1e 0x5a60e980d702d1)) (q (w 0x95e33781b30d65 0x163c5c680c50241 0x118c64082970582 0x74c06b825702d2) (w 0x1de43c2899d0d56 0x1b2c3b5870f029a 0x3145ed4169869a 0x5a419e812106c6)))) (q (q (q (w 0x267435581d301ae 0x1c3c0a687790f0a 0x3161a686cb0ed6 0x3342bd84310b2d) (w 0x1ac0c081770196 0x118c35981b30cde 0x31417782e906d2 0x267435580d703a6)) (q (w 0x5343bc8785024e 0xd34365876b0e1e 0x1c3c6208738818b 0x1a340d786b28197) (w 0x1b2c3b580cb018a 0x3163878785069a 0xd3436583a30311 0xe6406240cb818a))) (q (q (w 0xd3436581af0d1a 0x342062c0cb0f0a 0x30400040cb882e 0x49e060836c8003) (w 0x18f20a6c0c10c5d 0x30430941698182 0x4e060801284af 0x2a6a14bc0c10551)) (q (w 0x30454a42a98182 0xda60608ba88583 0x2512021c0c10085 0x304146436d8182) (w 0x4d60608134851b 0x18c21d1c0c11765 0x30400a43b18182 0xee606086ea802b))))) (q (q (q (q (w 0xa0a024c0c10091 0x30422242838182 0xf0e060876e8783 0x122a1e6c0c11b35) (w 0x2eb416740c18182 0x7f637881fd0596 0x8c453084e909a1 0x133c1b543d383e2)) (q (w 0xc6c4b483d30476 0x16042478a0b063a 0x2bcc198857b0012 0x31c41a187391746) (w 0x254c29d844b08da 0xf4e25c86ca8477 0xf84196832b03f9 0x3042e18bbf0c52))) (q (q (w 0xb643c68793144a 0x24fc3cc41fd8e1e 0x42a196c48f00be 0x105c1fe832d068e) (w 0x11b422f8c7103fa 0x330c346846508d2 0x5b417e83430e72 0x330c39c82fd03fa)) (q (w 0x1a3423484650686 0xdaa0fec75b08be 0xcd425c432d8f5a 0x38c3ad83470d96) (w 0xcd61a1873911fa 0xcb619a8c710659 0x5fe3c2817f0e71 0xe7c3c28c7112c1)))) (q (q (q (w 0x1d6c1c4805f0f32 0x1de4229844f07fa 0x2894485436b866a 0x1de41b5837f0f5a) (w 0xdae19a84530f0a 0xcb61b5816d0659 0x1d6c2aa8335071d 0xf4a1c7cccd06d7)) (q (w 0x3121e9c0e30206 0x1b2c085823b1876 0x1be43ad83d303fa 0x28940b6878502fe) (w 0xd0c196838f06d6 0x3161a383350ef2 0xe20b6c1830345 0x5b455140398012))) (q (q (w 0x68e0d9831282db 0x16820fec8331581 0x1674400423b8a96 0xcb62d582d08627) (w 0x27ea19ac59b1319 0x30941eb436b8b4a 0xf4e33284c6871f 0x11fa1ebcb6f0e29)) (q (w 0x4821fdc8251372 0x103e2178d67125a 0x26a20dc0f910d1 0x6cc5e7441d8c5a) (w 0x1b22222cd3f05ba 0x1196402845f9112 0x11a664b80c718f5 0x18b2243cca1061d))))))) (q (q (q (q (q (q (w 0xf54223448b92e6 0x104c24143d5831a 0x53612b814c891b 0x131e1f88281154d) (w 0xf6a279c9d90b41 0xc3a26fc26509be 0x307c187450b9022 0x1476414830e8a23)) (q (w 0x1af2290cd57061d 0x14961a285238aaa 0x14ee0e2882f035e 0x152e36e85470c89) (w 0x156e33781b30d95 0x155429281b30cc1 0x131420084ce8a4b 0x163e2aa86608803))) (q (q (w 0x14942c781c7105d 0xad401b809c8b1f 0x35c5388d470242 0xdc019811e806f) (w 0x1a7c09d80d702e6 0xde07e8555068e 0xb3204ec5550db9 0x304c5d04593986a)) (q (w 0x164e41385931776 0x20741028b13106d 0x1c642c984cf146e 0x5e41a380e30206) (w 0x18c0e7831f02ee 0x26c2aa869f027a 0xdc04e80870342 0x1a01bc6830342)))) (q (q (q (w 0xb413f827918de 0x8dc36f8966863f 0xc7c0578a59163a 0x155438c869f027e) (w 0x367c04f83470252 0xc0448101005a 0x1a0c41781bf006e 0xde0d0858f0a76)) (q (w 0x30ca04fc4cf1275 0x15546a54037806e 0x1ada2c9c037063f 0xd822cec715036a) (w 0x16864b58be30b22 0x11322dcc73b0db9 0x181604285ed87ca 0x13ca307c0f91a41))) (q (q (w 0x155414844f38aa2 0x1cac61a83568c23 0x187e14788b88c27 0x1141ff84670299) (w 0x11643c38451076a 0x116248818b0dde 0x62404081330001 0x1c2406080e5031a)) (q (w 0x114203dc07b0da2 0x2061f083d9076e 0x2c2a060c27f18ad 0x29842c08215011a) (w 0x1c3c60d896b1722 0x3961388014811b 0x4ce39781390e29 0x31ba0a6c0ff15a1))))) (q (q (q (q (w 0x26a1dac105005a 0x326435b43b7909a 0xc3c1a182dc87ff 0x6bc0e6853b08b3) (w 0xb42248c3450136 0xa3c2d288b3021e 0x162c2868374821f 0x274c2e085c51492)) (q (w 0x18a617e848a8a1b 0x18645a6851906b5 0x14344de836f0a1e 0x1b2c1348a490f6e) (w 0xd8c0d586cb15ca 0x23940dc809b0c4a 0x1edc0d08cd50686 0x14361a28491035e))) (q (q (w 0x16fc287c5810bc5 0x6444d485198a06 0xc74187889f0cca 0x1edc286827b06c6) (w 0x23940dc853b0136 0x12441a28ce10686 0x342a286c1af0342 0x13444a68a011206)) (q (w 0x45c06381c1143a 0x18a40e0c5bd138e 0x7d419e806b04ea 0x33541a188e50a1a) (w 0x14ec248834519c2 0x26a248c09b0342 0x30142b0450d9652 0x1a34153853709a6)))) (q (q (q (w 0x19f41b5868b0a1a 0x276404d834304ea 0xbac19d81aa8b7f 0xd8a0d5ca0d16aa) (w 0x19f22f1c27b05e2 0x6ac34683430a1a 0x274c0d5cce10b7e 0x16fe248827319aa)) (q (w 0xd0c18e84a70cf9 0x6842df8b550bc6 0x6ac33b8ce10d0a 0x16fe248827319aa) (w 0xcf403582750381 0x6ac2df81f50686 0x335467082730342 0xbec67341ab8922))) (q (q (w 0x9cc1a18cca85f7 0xf8c18742738922 0xae4156857a87c7 0x18be262886e8b7f) (w 0x6ac348859f07c5 0xd1424882730136 0x9ce46587288357 0xc3a1f1c62d022d)) (q (w 0x8a41464491839a 0xa36185830d044a 0x56a185c195059d 0x105c209877106aa) (w 0x210431485bf07fa 0xade15b871f0d86 0x18a42bc84cf0615 0xae415682b71832)))))) (q (q (q (q (q (w 0xb7c5ba833b06c6 0x3a440d878905f6 0xd0c38f86870d86 0x70603581c0855b) (w 0xbac1ac862916ea 0x306415683430e3e 0xd8c6738d16855b 0xd140d082ad056f)) (q (w 0x27f2156c09b0356 0xbc442083431a62 0x27ec28c8bb885f7 0xd8c18e892b0982) (w 0x34c44fe87830342 0x6ac42082fb19fe 0x140c12a42fb855a 0xa24147830f1772))) (q (q (w 0x2ee40ca82d084ab 0x130601c8ac886ab 0x27f412a8b5106a9 0x1a1c1a286c301d2) (w 0x2f3c60c809b0356 0xab40d58cff0e3e 0x2754185425585f6 0x1c7a1aacc190c52)) (q (w 0xbc440d83550686 0x954169821d041e 0x1b0c07482ad05f6 0xd140d586870136) (w 0x95640d830a843b 0xab63c18d3113f5 0x18a440d8255004a 0x274c3c285490e3e)))) (q (q (q (w 0xa043c285490c52 0x1c7c13a827b16ea 0x1e2428689d285e3 0x1e1417882fb85be) (w 0x1c7c5ba86c301d2 0xa0413d82750686 0x6ac3438345043a 0xbec04d42f18136)) (q (w 0x6ac38f87850d0e 0x17c224846e85f7 0x206c12a82ad0c6e 0x81417d862913a6) (w 0x15241a1871f05e2 0x1b0c3c28b7501d2 0x874140827b04ea 0xd140d586870136))) (q (q (w 0x8762678a268357 0x5b212acbfb061d 0xd1467083450356 0x6ae2cc86aa82db) (w 0x9ee082803903d5 0x492156c36d031d 0xcc1778cf504f6 0xdd2178c1a102da)) (q (w 0x29c057806d0fca 0x56c06d811b022a 0x2fc02a82fb86c6 0x156035817d14b6) (w 0x33ac1b182e919a6 0x2dd419e80548617 0xc2c24782b705d2 0x122417881a102da))))) (q (q (q (q (w 0x2c4c4ab896e80ab 0x60406d811b0162 0x594064811e856f 0x31c4b982b7012e) (w 0x2cac5808b43165a 0xd8c17482f31672 0x22fa064c1470286 0x191434a801f11b2)) (q (w 0x31c4b9850d06d6 0x26c5958b011386 0x51c0a1816d05d2 0xadc5be81ec856f) (w 0xbc40a181470192 0x6841b180550912 0x24405740c982da 0x2c041ba8453071a))) (q (q (w 0x18c06d811b022a 0x5f4681806d00d6 0x6840b683630192 0x24e42db40918912) (w 0x32616982f3164a 0x170414788831649 0x120a08ac3fd0b2a 0x169406481150952)) (q (w 0x270c5ba80c70976 0xc7419d833d1656 0x26c24480550122 0x52a02ac2f102da) (w 0x33c34a8b2306c2 0x169400382f30b82 0x2444068b248123 0x118c59589c3018e)))) (q (q (q (w 0xc7419d833d13ea 0x154178809b02da 0x25cc39d8b5c8123 0xbc45958b43018e) (w 0x684048836305d2 0x2ce452c40c982da 0x2c208ac1ed005a 0x5dc50e811b0fca)) (q (w 0x45401c814702fa 0xd8c0b680c900d6 0x5ba064c1a10122 0x32407f80d71606) (w 0x2460d0816d0122 0x3403588e11a8d 0x7f2064c0ff01ae 0x4560ad844f0856))) (q (q (w 0x23fc6498c431655 0x113c20f81fd05f6 0x1fac179811501b6 0x4561b182e90192) (w 0x34ec6408b430c31 0x41401c801f03da 0xd8c17480c9022a 0x24417881a102da)) (q (w 0x4e42b98954803f 0x118c67589a31386 0xc7419d833d0c4a 0x26c02a8091003e) (w 0x251a00fc34305e2 0x3fc0904055820a 0xe4090409181b2 0x36402a809103de)))))))) (q (q (q (q (q (q (q (w 0x2ca4063405585d2 0x24659589c30136 0x2cac2478c670661 0x244669850d126e) (w 0x270c64e8a4916ea 0x6840b6834300aa 0x7e00f827505e2 0x31f452481a916e9)) (q (w 0x36146b3844e80ab 0xa3c20b857a8123 0xca42cb8bd10512 0xbcc04d87e90256) (w 0x5b40d0827506c6 0x3260d483430e3e 0x104c0ac8d590af5 0xa3c60c86390ee2))) (q (q (w 0x3243f5832917a2 0x206c1a1871f0256 0xd8c179809b0352 0x7c445805504ea) (w 0x1a8a064c16d0342 0x15aa08ac41308e6 0x9d41b182f30c56 0x1540d083430d32)) (q (w 0x32400f816d1116 0x46c2aa869e8237 0x1162064c01f0192 0xbcc06481cd0a46) (w 0x222c02a827506c6 0x7c0b6809b0342 0x112a064c35900ab 0x28e42e084e90b2a)))) (q (q (q (w 0x1b2429484d31692 0x170208dc28f0326 0x64436589a9165e 0x57418781cd113e) (w 0xb741ff84990236 0x26c199824304a2 0x1b0c02a831d02da 0x326064801f0d26)) (q (w 0x32408dc3430681 0x152064c055003e 0x1e0a08dc01f0236 0x33c1ff414b9516) (w 0x1c7a067c09b0b4a 0x33c0acc6a50766 0x2112067c09b0296 0x1554426818514f6))) (q (q (w 0x5640d483ff0d3e 0xc74067856107be 0xccc13a809b0192 0x15408d801f04a2) (w 0xffc28686aa82df 0xccc064801f0352 0x5640b780550236 0x7c04d811b0666)) (q (w 0x46e0648055063a 0x56602a801f0681 0x5be352884b0295 0x5bc3888bb90bf5) (w 0x15240ac824304a2 0x1a943c2871f0256 0x46c0648055003e 0x19943d685fa82b3))))) (q (q (q (q (w 0x6a4355809b0e22 0xbcc28785c082df 0x52c29989490c56 0x90c12885a702de) (w 0x1aac1ff831d02da 0x7c0ac83410352 0xd0c08d80c900aa 0x112c274894e8193)) (q (w 0x158458984090dc2 0x154128855d13c6 0x3241a182810236 0x7c02a83430682) (w 0x2c4c51f856080ab 0x104c20488430fe6 0x12642ff40c98af6 0x33c36186930d9e))) (q (q (w 0x158c29887d90632 0x17040648b130ac2 0xc7415e82bb055e 0xa041b1801f03e6) (w 0x1540d0816d05d2 0x210c2038436819f 0x6a4357411b8912 0x46c40687890d9e)) (q (w 0xabc2e080c9019e 0xd8c18e82bd0576 0xba400f81a10502 0x1a8a064c16d00aa) (w 0x6ac2bd8413094e 0x1dc2067c1a907fe 0x2134249857b0826 0x33c352871f0256)))) (q (q (q (w 0x33e18e809b0922 0x306436581a90d55 0xabc2e080cf0a92 0x7c0d08363057a) (w 0x3240b6805505d2 0x4561fe8114819f 0x15dc08dc62f0d4d 0x27ec54581150c6e)) (q (w 0x17040d586af0c56 0x32414a85490136 0x5b402a82e90352 0x46c198414b803e) (w 0x27ec54581150c6e 0x26c0d586af0c56 0x4560d482950a92 0xacc08a850d0b19))) (q (q (w 0xffc06482950296 0x99208ac055003e 0xca41e6811b91e2 0x1dfc352871f0256) (w 0x1524134809b022a 0x33c00f80c9052a 0x4562a48490819f 0x26c08a86290bd5)) (q (w 0x33c35b854902da 0x7c064829500aa 0x2f3c0d482dc80ab 0xd0c00f80550b4e) (w 0x186c09a82ac803f 0x8a411281fb03fe 0x306402ac26304ca 0x1b0c38f866700ea)))))) (q (q (q (q (q (w 0xa8404d86e70efe 0xcec1b1834304d2 0x7c0d281a105d2 0x15432e40c982da) (w 0x33e0d986690cae 0x2cc2b4829f140d 0x186c32482570992 0x7ec0ff83a30c3a)) (q (w 0x9941148225169a 0x1b1c0c8826306b6 0x33c36286b10d6e 0x33e150809b1156) (w 0x33c69f81b305b9 0xd0c06485250fee 0x3640fa81f3050e 0x69419d836304d2))) (q (q (w 0x6840b682e9003e 0x2c0401780068193 0xe4319402f820a 0x7c0d2816d01fe) (w 0x4561a18c48819f 0xbbc08e821706c5 0x308c4b188ba823b 0x33c31980cd023a)) (q (w 0x5ec0c0804f022a 0x7c0d2816d0342 0x4ae1778120823b 0xcf401780cf08c6) (w 0x32400f81a5023a 0x4820a5c1a102da 0x33c0a586331562 0x69408e833d005e)))) (q (q (q (w 0x6840b680c9003e 0x51c0a18632823b 0xd64090414b834a 0x68419e802f019e) (w 0x32400f81a502da 0x7442c837482b3 0xbc037811f0062 0x5ec0c0814b020a)) (q (w 0x5b40d0811d02b2 0xc6064801f034a 0x114a037c1051585 0x33c08f811d8722) (w 0x5b40d08a1d00de 0x52e018801f034a 0x68408e812b0075 0x47c067801f02da))) (q (q (w 0xee0b680cf0342 0x52c125811502ed 0x684064802f067a 0x5b401d801f034a) (w 0x45c57788ca819f 0x26cc3f041158f0a 0x167c08a85250ab6 0x52c08b89d90136)) (q (w 0xd8c179856d0062 0xec017833d019e 0x5b40d081a50192 0x30e44394115803e) (w 0x167c08b8583022a 0xd8c16982f30ada 0xbc037833d019e 0x684018814b0076))))) (q (q (q (q (w 0x7c0d2816d0136 0x6cc5ba402f8192 0x9f413b863f16e2 0x1c00586328063) (w 0x1be292830e8077 0x45604d80cf8b3e 0x45460c87630135 0x7c1a18445003e)) (q (w 0xd8c19e803a822b 0x4542b682f316c2 0x35c06481a10062 0x7c0d2816d005e) (w 0xbcc13d89cc8063 0x7460e41159472 0x14a08ec12508a6 0x45401d811d0072))) (q (q (w 0x3240d082f31472 0x6940b6802f01ae 0x30dc31a4039803e 0x14e1d389208077) (w 0xa2c2c383250555 0x1c7c2a4805505ae 0x1b9c3bf86c30f0a 0x1bc361866700ea)) (q (w 0x156222809b0b3e 0x15b404d8445019d 0x1e9c00f83430072 0xe41a1856d00aa) (w 0x7c01780d30062 0x1cec6d0401f868a 0xe14332802f803e 0xc600f88130136)))) (q (q (q (w 0x1cd433581c70f01 0x156045830e8073 0x6ec09f803108a5 0x36440cf8347003e) (w 0x10a018c1a10212 0x32ac27c82a5016e 0xb2c16781df09ae 0x804273847b09ca)) (q (w 0x1dd44e087908087 0x266c1a880430eae 0xf7c1348bd90372 0x29c3a0885b172e) (w 0x4fc1ba80a30152 0x359c1bb816505a6 0x2d4c092809107fa 0x1400f89c908a6))) (q (q (w 0x29ac0cf81290022 0x199460f8031005a 0x4246c8809b068e 0xf2405340058342) (w 0x21e46524011815e 0x87a021c003078e 0x2884002406f80be 0x4fc16a8504800b)) (q (w 0x67c04d8c1f036e 0x7c0d08089068e 0xc451080050212 0x1c1c08866800b) (w 0xc6036806b06ea 0x7c3ee81a112e1 0x1400f8623000a 0x1400f862280eb))))))) (q (q (q (q (q (q (w 0x47c06d80308123 0x1f7401683b5024a 0x68403a8091020a 0x7c0d38005003e) (w 0x35343c04031800a 0x2462ce871e80eb 0x2de002801f0fb9 0x7c05b802d0c45)) (q (w 0x20f418740b7800a 0x25242d4809a8193 0x34e2968da8819f 0x1d045078075019e) (w 0x49410a8c8f078e 0x29ac1ba8011076a 0x36c58983651b22 0x188c05b8105023e))) (q (q (w 0x7c3ee8031034e 0x1202002c0050342 0x65a018c4150286 0x69c002803115f2) (w 0x15543934031803e 0x7c6a58091016f 0x65c0a3803113da 0x33e00f81a7000a)) (q (w 0x27b406785a50135 0x69c0028197028e 0x2872067c031003e 0x33c07f80d70eca) (w 0x1f740d386230062 0x3645824031803e 0x33e031864d02fa 0x2a4053838d08f2)))) (q (q (q (w 0xe9c62a8375006a 0x188c0d0806300b2 0x41600f87dd034e 0x45650e80351845) (w 0x4540bd82af049d 0x65c06b841501a2 0x188c00281a1020a 0x34600f87dd034e)) (q (w 0x3440a38143032d 0x1400f81a70062 0x34608388168063 0x15541ee837713c9) (w 0x22fc50483d2820b 0x784082839b1242 0x113c36e807307fa 0x26c341887f033e))) (q (q (w 0x1b640f381c5018e 0x344002801f0dd2 0x432082c0310342 0xfa4453885b10ba) (w 0xe441ed84d3024a 0x27943ca837706fe 0x36844908555111a 0x73c0398059080e)) (q (w 0x40c47e819f089e 0x3062086c1a1003e 0x1a0c31481158a76 0x126c24e8990823b) (w 0x47424680c71402 0x4140868be50136 0x1ba2082c031003e 0x40c0cf8087084a))))) (q (q (q (q (w 0x7c08281b70376 0xc40d080d1000a 0x4fc2128884820b 0xc4068810502a2) (w 0x1042018c005003e 0x1a944f08321109a 0x40c00287310dd2 0x269a082c01f036e)) (q (w 0x155408284250c5a 0xc4002809b09c6 0x320a082c01f1042 0x2e7a086c01f0aaa) (w 0xdd41e881110176 0x1aa2088c0a9006a 0x2cc40df85391666 0xdd41e3852d09c2))) (q (q (w 0x45c08887e51626 0x31b4086862d13ce 0x17404d88210062 0x21c0cf805b009e) (w 0x6dc08181bb020a 0x2b72086c1a1003e 0x1f941ba83c70a5a 0x155442681170222)) (q (w 0x4a404d803109c6 0x67c02d804f00ba 0x40c0dd8105010e 0x1a9419081a1036e) (w 0x7c410810d0e62 0x13c42689e6809f 0x43439886a50642 0x21c0cf809b0252)))) (q (q (q (w 0x20840dd8103020a 0x13e00f81a1036e 0x1b8420484cf129d 0x1c7c1b8809b0c52) (w 0x16f402a405d9832 0x210438f809b0c52 0x904032405580ba 0x18c08180610472)) (q (w 0x17609e81cf010e 0x40c56b826113fd 0x102c2dc4105803e 0x144f385a51392) (w 0x1b62086c1050136 0x43456d8261106a 0xc4002801f020a 0x24bc554410d80aa))) (q (q (w 0x1cd45c8842d0896 0xb341008cad05a6 0x26c00f81a1021e 0x72421a857a821f) (w 0x43c08b840909ee 0x1a0c5f282610a76 0x18c071810315b6 0x2409e81cf010e)) (q (w 0x13c018801f021a 0x85c01e405580aa 0x12d201ec0a9015a 0xf1401e410d827a) (w 0x18c086849f1b6e 0x6840818105010e 0x14ec1f14105800a 0xcfa087c01f0d06)))))) (q (q (q (q (q (w 0x8cc1e8811184a2 0xaec061845506ee 0x66c087817d02f2 0xf429d86d90e56) (w 0x68456d868304c2 0x73c04d8005003e 0xdbc0188055020a 0x325201ec04f00da)) (q (w 0x8ac34a410f8276 0xe24191830d00be 0x1400f86d908a6 0x684036810f06de) (w 0x107c4e4411d839e 0x43c36a8031023a 0x140e781a100da 0x4a419f817c823b))) (q (q (w 0x43c0f781ed023a 0x73c002801f0342 0x64c34a411d80da 0x1b54295828f0646) (w 0x47e36c81e703c6 0x1cdc376878b03d1 0x4ae14781931732 0x1c6438e83830e45)) (q (w 0x351c18e8a030256 0x47c059813b01ae 0x29d408b83cb0b4a 0x1400f803d023a) (w 0x15408281cf0136 0xf6027806d0062 0x68436a810f17c9 0xc74501812a821f)))) (q (q (q (w 0x684059813b017e 0x272413040bf803e 0x2fc37286d9083e 0x26c0188005003e) (w 0x9c451440bf839e 0x19142a5852b16b2 0x78c0f781ed03d6 0x1400f86d903ce)) (q (w 0x2fc4d381cf0136 0xef458983c7021e 0x7c036803d078a 0x15408281cf000a) (w 0x4aa01ec04f0062 0xa3c0bd831d09de 0xff420b80c30b4a 0x684059813b089e))) (q (q (w 0xc41d7809b003e 0xdfc28240bf839e 0x9842aa89e506ea 0x2fc37286d90dba) (w 0x26c0188005003e 0x25c61140bf839e 0x1b545f2810f02e6 0x1400f81a1017e)) (q (w 0xc402a8105039e 0xf424f803d009e 0x269a01ec0550062 0x2cc09d855503d2) (w 0x140e786e90ea6 0x1c7c3bf86e70136 0x13c01e801f0e62 0x4543148116812f))))) (q (q (q (q (w 0x40c5638683021a 0x15401e871f012e 0xc400f81a10136 0x4ec5bd403d809e) (w 0x1400780050342 0x3e00f8c8b0206 0x45c6d085550839 0xaec0884055803e)) (q (w 0x67c026817902fa 0x15400f8c8b0206 0xf4007813d0062 0x199204bc04f0342) (w 0x2c14017808b1616 0x5e40be82bb0136 0x16404b83d107f2 0x68409e819f009a))) (q (q (w 0x3c00f8c8b0206 0xf4018804f00aa 0x9a42b187a8805f 0x22341bf80391156) (w 0xbc1ba89e50fca 0x1cc026817901b6 0x3c09e819f0136 0x7c64581030342)) (q (w 0xc4027803d00aa 0xbe19183ba801f 0xf141e48c95083d 0x27046d4403986e6) (w 0x17c1fe8d6e807b 0x27a026c59f089e 0x13407f8449005e 0xc457e80910c46)))) (q (q (q (w 0xbe00f800f0136 0xdd41fa85370b41 0x36c326404d878e 0x25d2027cb13104a) (w 0x193406780570226 0x13c1fa83c50716 0x188c0d08c050de6 0x27c3ee81a700c6)) (q (w 0x13407f8449032e 0xe24018802f0b6a 0x7c311838d000a 0x33420f404d801e) (w 0x26e41fa83730072 0x16d4026844f00be 0x69c31181a1005e 0xc41c680050712))) (q (q (w 0xf7c01e800f003e 0x7c6a5803115fa 0xc7a017c377001e 0x112a01cc01f001e) (w 0x13e314804d8812 0x2d3202ac039061d 0x199430488c3097e 0xc457e87d300aa)) (q (w 0x38c048809b1a96 0x3c22583fd08a6 0xe4027802f003e 0x3c017809b0122) (w 0x224401e402f803e 0x1ce42a3841c8073 0xef41e38039003e 0xddc1c6838906ea))))))))) (q (q (q (q (q (q (q (q (w 0xc46a58afd07be 0x3c3ee8b13005e 0x24201cc01f000a 0x1ae43988afd02e2) (w 0xc400f800f005e 0xe601c844b07fa 0x68400487c702b5 0x3c00f8031034e)) (q (w 0x65c20588ba807b 0xe241eb831d007a 0x1ae40188133000a 0x69c31180db06e2) (w 0xe7201ec00f003e 0x38c2018467155a 0x257c23a84bd0b6a 0x2bf4244882503ae))) (q (q (w 0x7c1eb404f803e 0x4cc0d0815b063a 0x3c0d386b90062 0x1cc4048804f003e) (w 0xc409987330dae 0x13e007801f0d72 0x13a02ac59311b9 0xdcc6a5803d0fd2)) (q (w 0x69c31180db0842 0x293a01ec00f003e 0x25fc4a780550b16 0xfd401e81170812) (w 0x1cc401c837106e6 0x188c0d38afd005e 0xf7c0078031003e 0x352c2798074805f)))) (q (q (q (w 0xe6018800f003e 0x1d42da859b02c5 0x7c0078d4b003e 0x9a403988aa807b) (w 0x18c08980b10152 0x25e314809a809f 0x1d408b8d4b0aa2 0x33462840b3803e)) (q (w 0x35c3f4844f06ea 0x324c05640bf81fe 0x18c0ad864d160a 0x684027809a820b) (w 0x2a464980ce821f 0x114c1c483910162 0x65c0318105021e 0x2cc01c85eb0732))) (q (q (w 0x1f740d38031000a 0xbc31180750122 0xf400f800f0342 0x16941c180d28073) (w 0xad400682430136 0x48401980cd02ee 0x3fc0d08c23089e 0x352c0188afd01ae)) (q (w 0xefc08b800f003e 0xc41ba806d0796 0x6843b280bf0fd2 0x7c3ee80d701fe) (w 0x3c00f81a7001e 0x2bf409c83b6801b 0xc408b80910646 0x20aa01ec01f001e))))) (q (q (q (q (w 0x2c3c48540b38b26 0x2bf401e86c30166 0x3c01c8031022e 0x15420e403d803e) (w 0xc408b803d0e62 0x352a01ec039003e 0x1694007801f02ea 0x3c00f83650136)) (q (w 0x1584649804680ab 0x2f22023c27917e6 0x2ce0bc815b0252 0x2cc06c80c10015) (w 0xbc0d08055008e 0x340cb80630122 0x3c3ee81a7000a 0xe4018803d003e))) (q (q (w 0x244c02640478136 0xf44298851a809b 0xad4090804d06ea 0x36a4005839f057a) (w 0x259c01980350492 0x324c02d80a9015a 0x6840bc864102b6 0xc457e8091005e)) (q (w 0x65c03180391a96 0x1f740d38005001a 0x11c01e801f001e 0x259c6c68da8809b) (w 0x9a4039805900ae 0x68408980b10152 0xe46a58091005e 0x14006819700c6)))) (q (q (q (w 0x69c02680470fba 0x492023c00f003e 0x15601980b1042a 0x2c141288b770159) (w 0xdfc1ba80550016 0xbc0d0804708a6 0x340cb80630072 0x36401e87dd000a)) (q (w 0x7c0d3804d01b6 0x93411e4039801e 0xcc01a800b06ea 0x331c64980a9015a) (w 0x13406c80db0072 0x1f740cb8063007a 0x1400f81a1034e 0x34017800f0062))) (q (q (w 0x3600f800f0c46 0x3e006801f1a69 0x34ec0e785131041 0x27e40df88130732) (w 0x1400f88fd1a92 0x25cc0078103001a 0x173c048400f801a 0x3600f800d001e)) (q (w 0xd44a6805918b9 0x1e3c18b8a1d032e 0x6840a48413091a 0x1f740d38623000a) (w 0x5f2007c00d003e 0x514031802f822e 0x32a018c00d0342 0x65c3b6814101ae)))))) (q (q (q (q (q (w 0x69c311800d000a 0x181c03a4005803e 0x2c4c2da820d06ca 0x68405480a315c6) (w 0x13c02a40398fba 0x259c2a080751626 0x68401c80590a5a 0x45c462809b00c6)) (q (w 0x2c0198afd0b9a 0x3c0188339066e 0x7c0d387dd0c46 0xe60068005046a) (w 0x1cc03a8bab0161 0x14b40308967078e 0x18c0d080390752 0xcc0a2809b046a))) (q (q (w 0xc419c83370016 0x340d3800f000a 0xc4400f87dd0c46 0x143ee800f0062) (w 0xc6006801f034e 0xc406d81171189 0x14006800f0c46 0x1d2018c01f034e)) (q (w 0xdd445587c306fe 0x2c41e882690432 0x36c039809b0342 0xcdc0058033118a) (w 0x18408b8cc70672 0x140318145001e 0x1f74311800d034e 0x2bf429e89c5003e)))) (q (q (q (w 0x352c03980311b52 0x18408b8cc70672 0x140318145001e 0x7c0d3800d0fba) (w 0x2c4c13f80b08073 0x36c00580330072 0x331c4628339066e 0x3c31181a1022e)) (q (w 0x14031800d028a 0xe600f87dd034e 0xf606c833702ed 0x21418e88c310c5) (w 0x352c08b8c0b198e 0x213c134827f02fe 0x88c117800b0066 0xf40188da9001e))) (q (q (w 0x140a287dd00c6 0x3400f8623034e 0xeb405440478342 0xce4017404d8066) (w 0xe402c804d0016 0x18c018803d008e 0x6840078005028a 0x1f740d38623001a)) (q (w 0x1cec6a54005803e 0x142e4809b0b4a 0x160068347003e 0x79c4b980c71a75) (w 0x3e1388998801b 0x1b4c00281910c8a 0x1b6404e830f0daa 0xd1c374800d068a))))) (q (q (q (q (w 0x179417f8bbe801b 0x7e10080050596 0xd1c00f8443061d 0x72c084819f027e) (w 0x2afc2a9800d0112 0x4240cf813f068e 0x154c00680890396 0x139c1cd8300803f)) (q (w 0x114c1fe837708ee 0xbe2a9810912a6 0x1cbc10081370e6e 0x7c37e872b1a92) (w 0x4a41a2834709ba 0x72c084819f027e 0x307a00fc00d0112 0xc3c018c109141e))) (q (q (w 0x1bc6964039801a 0xd1c00f803912e6 0x72c084819f027e 0xe4a00fc00d0112) (w 0x444bd80a90432 0xe042fa848f00da 0xd1437e8453003a 0x1f5c04481cb0212)) (q (w 0x37c5dc89d1192e 0x4240cf813f068e 0x7c51080890396 0x2884671401f801a) (w 0xfc401786888073 0x1d0400880a90086 0x1c74204837500da 0x67c094813f0072)))) (q (q (q (w 0x80408480890396 0xe0400e86fb0e42 0x443fc893a8023 0x1c84100845306ee) (w 0x42401880391442 0x1d041d740118df6 0x134c00e85d1117e 0x7c510801108a6)) (q (w 0x224084819f027e 0x361a381cb001a 0x461d78a7518a1 0xdd403683cb02f1) (w 0x2c4c0738563111a 0x1cbc09b8736803b 0x741a682710e56 0x4445f8b8504d2))) (q (q (w 0x113c269840b0186 0x4ec0e580d10822 0x7e083817300e6 0x1cc43958b410591) (w 0xd14619834d079e 0x25cc083817300e6 0x6b2017c347082e 0xf2c412852d1732)) (q (w 0x94c0bc823706ea 0x74550809904f2 0x102c0618011005e 0x4ec0e580d1082e) (w 0x3400f810702e6 0x41c2278347068a 0x3c3834011801a 0x105c2d286fd0df6))))))) (q (q (q (q (q (q (w 0xd141a38005089e 0x3e008800d020e 0x105c64b89b9112d 0x44007834d089e) (w 0x14fa006c00d020e 0x7c444b855d013e 0x246448d8b27014a 0x3e22586f707e2)) (q (w 0x37444b88eb09ed 0x156413c800b14c2 0x2400780a704fe 0x40c5758b13027a) (w 0xc0438063039e 0x1d0402e400f8396 0x333404f85f51236 0x17dc0048a67144a))) (q (q (w 0x2bac225838d0be2 0x21c03181cf0206 0x2c1467240118396 0x240e58285003b) (w 0x73c0818063027a 0x206c04588f6803f 0x4400f80a71236 0x2bac1ef844b001e)) (q (w 0xd141a381cb000a 0x73c0818063010e 0xf945b6400f801a 0x333440c87130ffe) (w 0x2982008c81b0116 0xbe59385c50436 0x44017801f014d 0xd141a381cb000a)))) (q (q (q (w 0x40c03180870006 0x2982008c00d039e 0x29c054827f0ab2 0x2f4086401f805e) (w 0x22c44b80ab0812 0x72c0078011003e 0x18c0438003068a 0x3e00681cf0206)) (q (w 0xdd400d8c1f00cd 0x24038842b1626 0x340e78449001e 0x10bc0864011868e) (w 0x7f200dc1cb09ee 0x6c21580110826 0x340e781030012 0xeb450e848c8023))) (q (q (w 0x4f4004809f00ba 0x18c0e7810315d6 0x159a00dc1cb010e 0x155460c875f19b2) (w 0x40c449800f061e 0x25cc1a2800d039e 0x19419f400f868e 0x253c007801a805f)) (q (w 0x72c0088aeb07e6 0x40c0318087068e 0x72c00f800d039e 0x18c0438003068a) (w 0x3e00681cf0206 0x40c004813d0039 0xbc03181cb039e 0x21c09e806319ca))))) (q (q (q (q (w 0x73c08181cb0012 0x7cc14283948013 0x18c081800f0012 0x340018087039e) (w 0xe0e58347068a 0x3292004c54901c9 0x364568da9068e 0x345cc87af0e19)) (q (w 0x2e42006c005179a 0x104c226400f85e6 0x3404284b30eee 0x1e641f283430e46) (w 0x361c1798b910eb2 0x17dc2d289590056 0x461a286c90e1a 0xc3a00dc3430e45))) (q (q (w 0x21422640118022 0x32945cc8010803b 0xd0c3e740118686 0xae0948850803f) (w 0x2472017c3430371 0x1e641ef868f193a 0x217c26187910cda 0x18840768a810a4e)) (q (w 0x1a2c386800d0ed2 0x267a018c7590022 0xbc528403986e2 0x16940e1899e805f) (w 0xf400e86c8807b 0x104c3cc85bd07ca 0x16944ac8191018e 0xc41a18723005e)))) (q (q (q (w 0x2e643ac870d001a 0x1c340c8801a803b 0xf946428450805f 0x1d64006802f0f32) (w 0x7c5cc830f003a 0x18543ce401d803a 0x44345870d003a 0x1fc09a80d4803f)) (q (w 0x11ac16f800d0dda 0x1c34074801d0f3a 0x161409880110d16 0x264c0c6801f0b0e) (w 0x1b24074801d0f3a 0x34008868b0e1a 0x1e1c24c83450036 0x1a2c00e879d08d6))) (q (q (w 0x4a008c00d0022 0xc3a009c0f1087a 0x1774189401b900a 0xbe3e7830e803f) (w 0xc3a018c3d50985 0x177c3c340438bae 0x1362068428808f 0x1e0a027c7df172d)) (q (w 0x1ee43b8401d803a 0x1c7469786f880ab 0x1664c1830e80af 0x764133405b9052) (w 0x15c38f405d83b6 0x3e4011870080af 0x196009828280c3 0x19e26580010c91)))))) (q (q (q (q (q (w 0x2f32036c5cd0ea1 0x123c2d740718f5e 0x206438983231036 0x3e402f82c4810f) (w 0x60c6a5408981c6 0xf8424b84508117 0x2661dc83c08123 0x27604882e10c3a)) (q (w 0x1ac5f98c551625 0x25cc52140a383a2 0x2482052c7190aaa 0x2da053cafb02ce) (w 0x2f9c3d040a9912e 0x2c66788942815b 0x1e7c2068a19013d 0x60c1a440b3899e))) (q (q (w 0x1de1f38076816f 0x113205ec8f10011 0x79c29740bf87ce 0x60c05e40c383ca) (w 0xb1205ec77f0dce 0xac0c440cb91fa 0xfbc05587d48057 0x1f542cf80aa819b)) (q (w 0x34622e802a819f 0x3e406540d381f2 0x358c0f240cb81c6 0x177448740d58662) (w 0x173c39440d98ba6 0x8fc060846081bb 0x259429b8b2c8183 0x133c4ea8c3d1302)))) (q (q (q (w 0x17a206fc4fb0032 0x16342e340e58a12 0x3fe509835281db 0x196c3808c4f1249) (w 0x5602e8014820b 0x17d202ec7c50e31 0x15842b185350a0e 0x4360dc8aae820f)) (q (w 0x120a087cce3061d 0x113a088c8251372 0x1212089c96b0b2a 0xdbc01c411d936e) (w 0x14e0a380528073 0x63463980e30225 0x47e234830e8227 0x10c43138d6b03cd))) (q (q (w 0x101c149844f12a6 0x4ac10987948257 0x1bec5f3870e8257 0x267c67888da8263) (w 0x38c27482b10b16 0x31c20988fd0f4a 0x1c045fc86fa8267 0x12e467641358e0a)) (q (w 0xd4c02e8450826f 0x274c5a889c304ea 0x1c640d1805d8cba 0x4e638f871d091e) (w 0x22400e854d00b9 0x1c7438c848f0272 0x13a4070405d8e3e 0x28e409185c119ce))))) (q (q (q (q (w 0x334c03b803b05e6 0xff45228771188e 0x2d442278a0f08a6 0x38c4ee81b913a6) (w 0x1d440b887528077 0x74227803b07fa 0x17409b80e30112 0xec3d782c48077)) (q (w 0x2141ec403b8372 0x624044879d073e 0x327c6668cdb07ca 0x206c1f7859f0ffe) (w 0x275c09a88c70076 0x13ec4f5865a8077 0x1c041ef8b1b07ce 0xee01d813480bb))) (q (q (w 0x113c229840714bd 0xec24580ca80ef 0x34c2091c4b901c3 0x126c4cf41358022) (w 0x4de209848d11b6 0x4a447d80d1058a 0x1d4c3ff81830312 0x122c07081230ebe)) (q (w 0x21b446d40d18076 0x3862098039095a 0x29b41798ce716b9 0x26d422087f713a6) (w 0xb142d5802b031a 0x48c3a980cb01c2 0xec0c180d10916 0xac4fb8a428057)))) (q (q (q (w 0x114c1bb8ac481a3 0x5a2070c05d0e02 0x116c21e80131212 0xb1422884c308ae) (w 0x1c2438080e301c2 0x1c1c068805d0da2 0x12e438040138056 0x4e009802b01a3)) (q (w 0x2dcc29882c103ed 0xf7c04985610332 0x32a4386829912b6 0x1c1c26e802301ee) (w 0xb1436886fb0e02 0xac00980ab0e26 0x1f5440480310076 0x2ac16287010e0e))) (q (q (w 0x8e01d802b0026 0x130c25c808100c9 0xb14011805d15ea 0x1c2436880130156) (w 0xec01587070e02 0x74c56640138306 0x1702011c2f31556 0x10ec37d402b8b16)) (q (w 0x97c16840318e0a 0x3e414789b10077 0x4c2fb85550e02 0x34bc1b3405d858a) (w 0x17dc02e87190df6 0x1c0202ec2c50026 0x155438c40658aaa 0x4c02e8c188103)))))))) (q (q (q (q (q (w 0x13f457f821c80bb 0x48e202837501c3 0x30cc5cc84cf0166 0x4ee61980128273) (w 0x2d5a09ec36f00a5 0x2e645e583a50446 0x1dc55b869f093a 0x1c04147875f01c6)) (q (w 0x17dc01d818c8283 0x4ec0a08701051e 0x1c64009813900ba 0x15543a980130aaa) (w 0x28640bd403b8026 0x36c09083590fd6 0x133c40e882303a6 0x116022869e80bb))) (q (q (w 0x1b740ad803313e9 0x36c2078d670856 0x74c02883750fd2 0x22545078045089e) (w 0x26fc07180ef01ea 0x183c30f82c50d02 0x1c043af8751190e 0x2e643aa87190db6)) (q (w 0x17dc0c185551866 0x26fa019c03b0026 0x15545cc87010112 0xce01d80130066) (w 0xce0198c190025 0x2c2c45482811579 0x2c401dc51f130e 0x1c0407c87530882)))) (q (q (q (w 0x13ec51382c51472 0xcc09d8b99141a 0x2f2a022c0130aaa 0x2bec1ba8d45107e) (w 0x128c23f869f080e 0x1c64380828f0076 0x2e640228a77104a 0x13ec0098a270aaa)) (q (w 0xee019813b141a 0x26fc0748a390d01 0x13ec01d85550e02 0xee01980130276) (w 0x4c2a788650039 0x4e019813b0076 0x4c04d800500e1 0x63c12f832c803b))) (q (q (w 0x23bc057403381f2 0x2c7c490802d0432 0x28245498bb709da 0x1162d589b28077) (w 0x1464b98c330039 0x2a12038c54f0019 0x5540bd86dd067a 0x36c57d80050342)) (q (w 0x97455283628113 0x2be166841b05a6 0x4641ba80890252 0xa0434f8bf5143a) (w 0x1d4c34085250352 0x3e42d581a1022a 0x26c2ea8005179a 0x14404b80710aaa))))) (q (q (q (q (w 0x68405740898026 0x145e680f90b56 0xca057c09b0baa 0x145e6858f00aa) (w 0x4c04b809b051e 0x321c05740338112 0x155404480330502 0x4c02880970306)) (q (w 0x13545c182728067 0x6cc32e828117ea 0x144019871f000a 0x1ac54240558026) (w 0xdd436a842f18aa 0x2bec08c81550906 0x1c64010812900aa 0x239407c81a1143a))) (q (q (w 0x6cc32e828117ea 0xcc38f83ff00a2 0x26c0028bcd0306 0x3c69740558026) (w 0x154257871c801f 0x3c5e6809b01f2 0xcc38f818311ca 0x204009800500a2)) (q (w 0x176409a400f8066 0x1462d589fa8067 0x3200ec7f30039 0xcc0028bcd00a2) (w 0x99a028c0130136 0x28240fc82d10606 0x61408e83a506ea 0x2f342d580f90252)))) (q (w 0x29fc0924055800a 0xb3c14482d30662 0x282401a81f905a2 0x133c1d583a506ea) (w 0xd7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,118208171581585),(2,1761313),(3,98967590600839),(4,34155844045680685720264718),(5,98967590600843),(6,15704342561),(7,1040437629277855775),(8,128655813328993),(9,1040437629277175839),(10,33249149680977410420629518),(12,1121525515335147634),(13,963857189864063006),(14,8523377652887934844959),(15,4538444031019614445624),(16,43432789884950),(17,9187347835804953288758),(18,1058472920454586482),(19,1753174),(21,136903493353586),(23,1053962172055339118),(24,65893319794689706209574943),(25,1053948428160032827),(27,71032915162900064906256417),(28,1040451924875878514),(29,2765619114076084115617645876430410069222563985),(30,571996912770751111972632059959),(33,1053962167491870784),(34,4501514514075176525879),(35,37178933502113231562801184),(36,1226677114984464885446535073797082780262318086),(37,8855301925681259397134),(38,1121520566727778418),(39,9187564043222757023858),(40,8634116664125347553311),(41,986401031759044747),(42,2676409327634623204281627206447604772198670363),(43,9150566962938931265568),(44,6862900429039982198814),(45,8486340030306423037982),(46,4766938249538713570761915510210674),(47,1058472920454709362),(48,71032472413995957490016279),(50,909366),(51,34458297014635613919461382),(52,8892253987565024190600),(53,2620652018126299924370751858050794679188250646),(54,14630740046),(55,1040449721489907826),(56,15704383521),(58,1035933478015516705),(59,1040451924875903126),(61,29319808788890232148975641),(67,74960484901809700695621664),(69,105558351028255),(70,41376907080838868848240321261174743094),(71,508960090381475872),(72,53331616178208),(73,12953460790),(74,869293696008462390),(76,123314123386399517395124249),(77,442401),(78,16617317536657175978114537074037358617),(79,8671010161618616205426),(80,126458199490670),(81,596753294007457792766359249038),(82,136351925035066),(83,71032509456158425533882522),(84,136347160010811),(85,120410952581174),(86,9150665990445566746656),(89,8671010166568230797426),(91,12886425631),(92,1117012560194420768),(93,1085434587788042295),(94,508959538813337631),(95,4442367671265254746114472450072590),(96,1121528813870252177),(97,8080642258478279213170),(98,1080982120619196528),(99,1017933926738903154),(100,131957099806838),(101,8080511636491328544791),(102,9150670548479140356210),(103,1117013112232271986),(104,29688961687574),(105,542254311566908401330107449375),(106,579424250811919991410277793906),(108,2495035998405553267506402898141216),(110,136351925100664),(111,9187564045425673191538),(112,8892389116449197203570),(114,1121528813870252146),(115,1085497266796888209),(117,117658348617751),(118,1121523862712033394),(127,616566985868115256957762732064),(130,8043618164836516757535),(131,616566986015689261232606806130),(134,1121522763535638638),(135,1035930177064779834),(136,9187564043225844105331),(137,616566985868115257505303748622),(138,7449354265),(139,121510666362994),(141,711629220706910246),(142,8855495625552529277082),(143,8486520207831185965166),(145,72846451641951824700407922),(147,1824012830304206920),(149,75264155689210246304727155),(152,1080966169512820768),(153,5050891985804037342834720751484959),(155,8523382168580244324466),(158,120410281844875),(166,968358042658750560),(167,436899746691678225),(169,117655932354615),(174,86869069914142),(175,571996610391591617800491286642),(176,7933045760945316683802),(181,8855148785700199391264),(196,17594266632214),(197,17594266632206),(198,17594266599438),(199,17044175241230),(200,132499137585207),(202,15435825191),(204,43432857034778),(206,1121528813870399654),(211,105563720744993),(216,35736208490513),(220,16711630971),(222,83567246057496),(224,22747016816994266833249819960438680753730130944114),(230,136347428249630),(231,716158662482206859),(240,91819019944070),(243,124804368777350),(257,8043645173792112115744),(258,11275657350),(259,1121530463406276722),(260,9150548884212616183840),(261,136905372786745),(262,9150643533478043730034),(265,1121524415823773900),(270,1058473471284412530),(272,8855148785700199202847),(278,126458467934310),(285,67077927690343),(287,1121528813870252205),(290,1121523864591007859),(291,9187537018878160076914),(298,128657491148910),(326,302087594944998184267169349638),(328,67078129041473),(331,2474751111713303089134939434221640),(333,102266662445202),(334,136353804386393),(339,9187564045425672847533),(340,14942272545964605792262),(344,75264635327069211141005426),(351,75264635304500630368608326),(353,4390680905253208326175),(354,14362820694),(355,126458267345010),(366,102265185591326),(371,136349642924089),(380,8670960626971792859293),(388,36876480519631560019206193),(391,8188248174),(395,118211594100883),(403,66196436950026726450782222),(406,391843407506751510),(408,124258908258418),(410,4464575989931483717654),(423,8671010164365583343730),(424,35738154893360),(425,9187564043225575850098),(427,35737886392352),(431,128655411011707),(432,9187564043223227007144),(434,1080969474289303585),(436,1824012831176761416),(437,67077927690295),(444,4353868498393367126038),(455,1035914781620101202),(459,136355549880457),(460,118207768846450),(464,127007620407462),(472,34456525915544701768908806),(480,15052993577441951342624),(481,33249149680969713839235089),(487,67078129066049),(509,9187564043225844498547),(511,6862900449929494741025),(512,71032915320488666857955383),(514,1085496717980950733),(518,120410819158130),(521,120410953375858),(524,120410684416114),(531,136901680873582),(537,8485997713850567622670),(540,58034269048607881879306272),(541,3579078225698459222047),(547,531473140380385302),(552,53332488618016),(559,128653464616990),(562,128657223041054),(564,1035952173807517815),(568,299615947951673170663626432550),(579,8633913982896099409950),(581,102262299803703),(582,990912328974418034),(584,1116959785179602974),(585,6567554350629926445082),(586,9187564043226314358899),(592,355814609279770649),(597,544988886527975456),(598,75264155635162102235725938),(600,1080906795884937248),(601,409860003831472142),(603,436896997912600601),(604,43432857034774),(608,7121249443657142165638),(611,1085496716571451537),(612,194620672491619),(613,194621209395299),(614,35738087784496),(615,129208120270962),(616,15705358563),(618,15705333875),(621,1121520566459342962),(623,35969601881146181435129870),(624,105565599793213),(642,1035930177064779831),(644,136905372598441),(645,1080950780175761438),(648,15436038262),(651,842259452384034894),(654,1035914783902056478),(656,1035930177064845370),(657,10604109854),(658,869273900369584161),(663,1017933926738837618),(674,1080990367291924544),(678,3948040130970779901969),(690,72846488539933668825939982),(695,134705409843314),(696,134705409581170),(698,9150665977251427180576),(702,1099002567986659442),(703,12952453150),(708,436879402505281550),(709,136905641074802),(713,8671010151717977989153),(723,102265051373596),(728,302093943761135739556973781024),(729,302093943170758846811446968351),(730,1116998271308333089),(731,545000433883217976),(733,963800558974787598),(734,1121514519010951282),(737,53332421509152),(741,128658296496230),(752,549502933462163548),(753,9187347846800874930321),(754,8188248167),(755,67077457805372),(757,136901345615986),(758,4442367672172428807261992662589454),(759,35738154688529),(764,129207784546474),(765,64878770241595),(766,128657491189814),(768,1080992559872573500),(769,117651435413527),(770,542281209981985938386473713695),(773,35738154827808),(774,9150639008432972496928),(776,67078128787521),(777,1116998265939034144),(779,2312442301262406305528384630046738),(780,8188248177),(782,15089887040847405711394),(785,105563720712225),(788,63229301055543),(795,9150643533480057020530),(796,7919747163),(797,1058466873409683661),(801,1053921485091233807),(805,1085496168627699915),(812,544971292731129894),(817,535990485245509674),(818,126456320417847),(824,128653062004760),(826,15704481870),(828,1053909934917541910),(833,105563317084184),(845,864776895731335200),(848,544988887400505376),(873,80273610948662),(874,837749804301860922),(878,80273610948686),(890,981871588105109534),(909,963872582959571002),(915,64878904459323),(918,7919788142),(925,8188248143),(935,4169446095851635728398),(944,4464621025927757422624),(945,67078330368055),(947,8596727727235715833911),(950,842271545871089778),(963,53332488683552),(973,15704481907),(975,1017933926604423282),(977,1117016966630621298),(978,120410953269362),(982,16108011631),(983,67077591982135),(984,553978492052824081),(985,4353927053985891008567),(989,1058473471284658290),(990,436897547735801887),(991,36573806509518714615291935),(996,136347294523470),(997,544997681681326112),(998,9150643533480191475826),(1000,131957100691567),(1002,16644751479),(1003,16644882551),(1006,105563720646689),(1007,1121528813870293106),(1011,126457864577158),(1015,1053929182143037470),(1016,707150362641645626),(1017,14631256187),(1019,10604380175),(1021,8892389092256384262289),(1023,16643973198),(1025,117660630048832),(1026,117658348347422),(1028,136353803870262),(1029,136352327532601),(1031,136350046019614),(1036,136352327721024),(1037,16643973216),(1039,1053947878404218944),(1041,124259109585010),(1042,1121528813870358643),(1046,1053928081825734717),(1047,12885811264),(1048,128655343665262),(1053,9150449838553838125086),(1054,16108044399),(1056,15704383584),(1057,14631010397),(1060,35737886261277),(1065,75264524655623512339390578),(1066,9187537021627811831922),(1069,136352328261805),(1072,126458467663911),(1073,62129588371516),(1074,1121528814138876018),(1082,1116979576859156510),(1083,4353683833213707083801),(1086,9150639008432972570679),(1088,15436013646),(1089,66528171671602),(1091,4353724365610353369110),(1092,966763),(1095,1058472916629209118),(1097,136352327991353),(1099,16643973235),(1101,1080983767939809310),(1102,531481384637095958),(1103,129203220439070),(1105,129207784136843),(1108,136903225057395),(1111,990912325082046578),(1112,508942495712018457),(1114,1116998271307816990),(1118,53328394534929),(1119,1058470170803519626),(1120,508967235394781198),(1123,119859250643054),(1124,131951059542065),(1127,8855495628300301713522),(1129,990912328974876819),(1130,105563586035773),(1133,120410617782426),(1135,1121520564580032626),(1137,43435071717393),(1138,6862900447730471485473),(1139,1121528813870030962),(1144,10603986959),(1150,120410952876146),(1152,8671014676764995158130),(1153,120410952753266),(1154,1099002568590942322),(1158,1053963273782337650),(1159,544971293066715168),(1160,616566985867583820107105132576),(1163,648571677017858102),(1167,6789217058629136621704),(1168,986399382491603098),(1169,47152055005101508593631263),(1173,1121528814071316649),(1176,616566985867583820107105140768),(1177,35968458011863079626997791),(1178,53332220059677),(1182,508960090313981969),(1188,7919771755),(1189,1049459124130234482),(1192,50031738896413),(1196,128658296463466),(1198,105563719991311),(1202,136904701657257),(1205,136905574195431),(1209,12483256435),(1211,1116972981198831730),(1212,986403780672577675),(1214,950324398467506198),(1215,9003002017000365203609),(1216,1062978719844090060),(1217,837756400364838942),(1218,391843957598109727),(1219,1121528814205984976),(1220,119861129699418),(1221,126456320450662),(1226,864777994168958998),(1232,1085496168627699916),(1234,15089887047995372142626),(1237,35736208457745),(1239,1121525513992953970),(1240,391843406298734606),(1244,1121528813870276723),(1245,14428987415),(1252,118211594150041),(1253,7932649441433288785943),(1255,15704932475),(1256,126458467901530),(1258,1058473471284396146),(1261,119854687174752),(1263,1058466873409724530),(1267,118211795402866),(1268,127008022667399),(1277,8188248171),(1282,1017931725836279922),(1284,127008761258150),(1285,549502932388159548),(1287,127008022642823),(1288,63475173277808086433841299),(1291,62126769504288),(1292,1058472916428152946),(1294,121510733349021),(1296,127008022716551),(1299,127558852821160),(1300,36876296263863304146313264),(1302,481935193209790493),(1303,1058466323184050376),(1304,1121528814004502732),(1306,8670987640872774353051),(1309,121510330515570),(1310,136905372786914),(1312,114905475416096),(1316,810742502202261534),(1318,128650780041270),(1320,15704473718),(1322,864790096045736000),(1323,83015275634702),(1326,1085497818096500936),(1328,1121523863450353816),(1329,67077927714903),(1333,118210990121095),(1334,136904701190297),(1339,136905372541043),(1340,680108418677530674),(1342,62128514318368),(1343,116009685147786),(1345,716158662817660982),(1346,58337017197027276717432967),(1348,544988887332945945),(1350,12483256374),(1351,4169401060405050335257),(1352,136355146326136),(1355,1053922586415644795),(1356,1053947874175623199),(1358,14905419607257672720418),(1359,98967590600758),(1367,126452025417838),(1369,409871001162342429),(1370,35969712453515984687595551),(1378,43985767284767),(1382,869298094524858422),(1385,126453501845520),(1386,752166012648308758),(1388,127008761233542),(1392,9150634525731381903510),(1395,56628540227606),(1398,102262501130294),(1402,10603642895),(1411,436884901741330463),(1412,15704481846),(1413,1121528814205984944),(1414,549504033108009025),(1416,9187577554575019221164),(1417,132505379938449),(1418,990912328639144093),(1420,981871586695684126),(1421,131947905556534),(1424,1062978719843827884),(1425,1080993112984207494),(1429,124806650757288),(1430,98967590600871),(1438,508965587939500061),(1439,1058466323049701515),(1440,1080969470195408960),(1445,1080950779907235870),(1446,1040418382992457758),(1447,127004197216286),(1448,136904701386921),(1453,98967590625448),(1455,15435677735),(1457,15705358447),(1459,1121528813870399656),(1465,128655343140907),(1466,98967590600800),(1468,1035926881885814886),(1475,463924643528040503),(1480,136905372786872),(1483,1121528812594897041),(1484,1917039),(1488,1121498023584800846),(1490,463918595744325646),(1496,616566986015657720641381187614),(1500,15436013664),(1501,1121530463808970936),(1503,35738154893344),(1504,544971292999606304),(1505,995362595643334716),(1509,1085496717511073962),(1510,14362001441),(1511,12483256416),(1514,37178933357983199677308966),(1518,544971292731113504),(1519,508960088569380896),(1521,136905372278937),(1522,864793393237540897),(1523,62126769528864),(1526,508965587872505915),(1528,8855495625552462184620),(1530,1085494517279621265),(1531,66497856761726133561598091),(1533,15705260155),(1539,9187527986388124172342),(1540,85767141990461),(1542,1080992565912526906),(1544,136902688047273),(1546,391856601981779999),(1548,909408),(1551,1884271),(1552,15704481888),(1558,1085496717980688557),(1561,1966191),(1562,136352327385145),(1566,1085496717980836020),(1567,65893541006984408381775886),(1570,544988887333396512),(1571,981868287690530839),(1574,131953878589552),(1575,981886976972283931),(1577,1080950778497736734),(1589,131957099815024),(1591,815239503753166984),(1594,131957099700302),(1596,136344676868153),(1597,15436791927),(1599,9187311809207024689182),(1604,119859653337152),(1607,98967926169768),(1611,15436013683),(1615,136354072551514),(1616,1053944577990287390),(1618,15704998011),(1623,8855419045658977894432),(1624,128653464657950),(1629,119856432111632),(1638,136355548946544),(1639,126454038716440),(1640,119859250683958),(1641,981883686357368922),(1643,1117024661869035577),(1646,85768417288270),(1652,66497856833785376866967579),(1657,508965587067035665),(1659,508960090314367008),(1662,14630740064),(1664,1058470170803527819),(1670,126458467934247),(1674,119857371635742),(1676,119853277749326),(1679,78621994049578),(1683,83018429759519),(1684,1035914782559625239),(1691,4169428084752130891790),(1695,102264246067216),(1701,105563720106017),(1709,864776896872423488),(1711,102265185591311),(1716,990912328303599755),(1726,1121528814071767266),(1729,105565599522880),(1731,136355146293354),(1732,1053928078671527962),(1737,126456723071040),(1743,5903674260600472608903),(1747,119856968982552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac467813d117d 0x6a40d7869f0d02 0x63c01088f10fee 0x3e40d0818300aa) (w 0x145e685ab099e 0x14400980b30136 0x86619801d001e 0xdd202ac4cf01c1)) (q (w 0x20626780b3080a 0x840078055118e 0x145e685ab00a2 0x1302028c0130136) (w 0x36c02e8537150a 0x131c1ba89811046 0x6a429286810d3e 0x1540408c19022a))) (q (q (w 0x60c0388555099e 0x8400780130342 0x1145e6402180a2 0x8438f809b000a) (w 0x8438c8ca50026 0x1b52022c0210e4a 0xdd40298069005a 0x2fd450e890d115e)) (q (w 0x1c4022802f0502 0x145e6809b0b56 0x60c47283ff001e 0x4c38f81b30cba) (w 0x1ac08e402d8042 0xbe26780f90b56 0x286445f847d013d 0x684059802f1146)))) (q (q (q (w 0x197404d8005179a 0x60c38f88e50366 0x3c01684cf0026 0x152400e402f8042) (w 0x76010802f0e4a 0x1fcc38c85550f5d 0x741408bf50102 0x26c0028bcd005a)) (q (w 0x1c7c0d9865d001e 0x1e0a007c0210026 0x325c39340118022 0x3c11d870a8027) (w 0x76008803306d6 0x1f4401984d1023d 0x70454f4021801e 0x2b3401182eb012a))) (q (q (w 0xc743eb81d50bc6 0x22f42f3830f0cb6 0x123c29982c51b12 0x3c3e881830876) (w 0x1c1c00e80110066 0x1c3c0108c4f0e0a 0xcc00787d10a0a 0x1463d89fa803b)) (q (w 0x44019800f003a 0x8600280a0803b 0x8e00787ad0a09 0x4a016c1df00cd) (w 0x282017c00f0f5a 0x12ca019c00f0156 0x1c140c1804595ea 0x3c3d6802f0066))))) (q (q (q (q (w 0x218413340238046 0x632017c1870196 0xc1c01781831abe 0x1d42017c5d50bb6) (w 0x176c2ea80cb0332 0x3c3d68023005e 0x3c3d6802f0312 0x18425c402f8046)) (q (w 0x334405582c50e02 0x7401185d5005e 0x8e0078021003b 0x8a010c00f0041) (w 0x262a011c00f0f5a 0x3e4017c00f15ce 0x7404d8005179a 0x63a028c023060a))) (q (q (w 0x2f3407c81831abe 0x144029c09b000a 0x27ea00ec01d0046 0x1412011c00f0cca) (w 0x1143824051801e 0x4401189fb08d2 0x8e007818309a2 0x1160078c1f00a1)) (q (w 0x4a028c41302c1 0x412009c70b0aa6 0x24c2de81071626 0x154c055830f0fae) (w 0x7402280130e16 0xc200ec023001e 0x4c00e82c50066 0x3c022870b0aa6)))) (q (q (q (w 0x3c5dc85108027 0x141c52e40138026 0x307c0108012803b 0x23f43f94013801e) (w 0xb1407c8a8c8043 0x8607180210047 0x3c4c58ae71519 0x862ea83050042)) (q (w 0x175401180510fe5 0x8600980210312 0xba011cbcf0025 0x2f3407c8013060a) (w 0x8c010809b000a 0x8c0298020805f 0xec2009c02f0026 0x1fc16882cf0546))) (q (q (w 0x43a010c0410402 0x1c842a98013001e 0x25cc011c013001e 0xbc06586fa805f) (w 0xbe01187f30026 0x860c480210319 0x4c01784b90e31 0x1c8419a8718805f)) (q (w 0x3e40dc8729001e 0xbc37d8005179a 0x3e01180130e3e 0x392009c4d108d1) (w 0x1144404802387be 0x170a017c7070f0e 0xd1402d403187ce 0xc5a019c5a5001e)))))) (q (q (q (q (q (w 0x16942854041882a 0x234a022c00f1306 0xd140224051882a 0x49c2118786808b) (w 0x15a4264864706d2 0x1b3c25588751106 0xa9a029c0910d8a 0x16045dd8b1106ba)) (q (w 0x13ec5b384c50ad2 0xa3c022805316a2 0x1adc36189830d7a 0x145401984dd068a) (w 0x27ea019c5a5001e 0xcc00885a50f36 0x11658c808e8067 0x14e0ae80bb0d6d))) (q (q (w 0x57402ac89f061d 0xd1416e800f068a 0x1314331405b801e 0x8ac5a58805018e) (w 0x17600786cb0d6e 0x1b2c02e8bed0d81 0x3c35b80110d7a 0x3c65080528023)) (q (w 0xd1402d8011068a 0x170c38240118066 0x3c008857e8067 0x14e65285048023) (w 0x147202dcbcf061d 0x1994007805d85ba 0x145e64061868a 0x1a62a487ae80cf)))) (q (q (q (w 0x3c0308059111d 0x148c00880670b56 0x1c42434059801e 0x19c2d5800f00b2) (w 0x42007c3450022 0x172007c00f0136 0x4600780b70cca 0x115202cc02d170d)) (q (w 0x17ea02ec37701c6 0x3c38a87390a8a 0x285c62640618cca 0x1c542e7850480d7) (w 0x3c39a8553001e 0x22638d80d880ff 0x1fc5e086650a41 0x22616d80888127))) (q (q (w 0x804167805d0f65 0x2240638413098a 0x17cc03f82db0cca 0x24c3f9898b12e6) (w 0x8045ea890e80bb 0x1fc049898b00ba 0x1745e0871e80bb 0x347c0cf405d80fe)) (q (w 0x3ec14681290606 0x80432c82cf01c6 0x22616d835104da 0x2842049c6650a21) (w 0x173c0e786d50832 0x1964167828901c6 0x34fc100813f1b3e 0x25cc4c587f30b4e))))) (q (q (q (q (w 0x71c0e281bd0126 0x199403f82db037e 0x1fe02e81a10022 0x1e045e783230111) (w 0x1fc38f87310efe 0x3c02e81a100ce 0x1e5a008c0110cca 0x199400880dd0bca)) (q (w 0x1760078d828023 0x38c07c88fd004d 0x22615f820680ff 0x24e0158a310b89) (w 0x199400881b90a21 0x256001865e8023 0x24c015853501cd 0x28ec4bf402b8cc2))) (q (q (w 0x158a04bc58b081a 0x7658980e7003a 0x27e00780b70921 0x1d8439540af8baa) (w 0x2c639e87310e72 0x2ee19183090999 0x32e35c80370e61 0x29206cc4010ee1)) (q (w 0xb6c05d40af815e 0x15543af85d5105e 0x29600780a5015e 0x9402f834f02bd) (w 0xddc56c40af899e 0x38c08080bb888e 0x2c600780b081b7 0x2c416d806b061d)))) (q (q (q (w 0x223c61980af004e 0x4405b81cd014a 0x2b439e406b801e 0x1ae007806b0e52) (w 0x7cc056c29b0419 0x1f3427e8419144e 0x20626780b30102 0x223c0578203004d)) (q (w 0x2c6040800f016e 0x2dc44780af00ad 0x2c45e08081001e 0x15e00880a500d6) (w 0x15c18785550ebd 0x73403580810fe6 0x44052800f016e 0x27541088a2680af))) (q (q (w 0x2cb2035c4cf072e 0x494637885b041e 0x2752059c0db0163 0x117434180b30ece) (w 0x19c0d084cf038a 0x32c18740b380d6 0x3c05b81cd00ba 0x16a02ec01100ae)) (q (w 0x17402b81cd0166 0x3c05b888f1866 0x2b202dc011014a 0xb4c092891f01fa) (w 0xc8c34186af06a2 0x1e2413881c5037e 0x1ac02d87290f42 0x3c05b888f0342))))))) (q (q (q (q (q (q (w 0x174052801100ae 0xde01b830e80b7 0xdc02ecc19061d 0x3c05b888f039a) (w 0x16c04087f300ae 0x109c01bc011014a 0x150459040578b4a 0x14445181e080b7)) (q (w 0x125401488250222 0x16c27d819d09d6 0x472014c011006e 0xa420283a5146a) (w 0x14661980568053 0x25aa02bc51f07f5 0x9fc1ba8b2b0b22 0x261c58588a907ee))) (q (q (w 0x4401b802900a2 0x4401b805100ae 0xfec02840298052 0x4401b8029074a) (w 0x15e65787308053 0xd8202dc48f1221 0x2065c88a6d05da 0x29608189b9089d)) (q (w 0x2e441b082ed14c1 0x1cbc2e183df0a12 0x1c62056c4fb0e62 0x2442059c1b90c22) (w 0xc3c2aa87531a32 0x4400780ad0166 0xa42d280370372 0x2045f240ad80a2)))) (q (q (q (w 0x164c31440b3801e 0x19c24a80b301b2 0xa402880ad000a 0xa601b8011001e) (w 0x8fc15382790489 0xdc02884fb015b 0xa42014c0290022 0x3c05b40518b56)) (q (w 0x32e55a87528167 0x145400780b71699 0x54a06cc0110052 0x6e406c80af1866) (w 0x2be00880370052 0x162c1ba838d01c9 0x6410387bb187a 0xa426780af09f6))) (q (q (w 0x1cda00cc011006e 0x122a014c7390a86 0x183201bc019107a 0x1232057c79904e2) (w 0x1224247871d027e 0x1c645ef808f09c2 0x1adc4a485ab004e 0x1c8c01b871f0166)) (q (w 0x1c9400787150032 0x19c2d5883081b3 0x36600c8c0d01b2 0x2dc0e680190191) (w 0x3405740db801e 0x3c06d881f0bb2 0xc3a006c0d90032 0x30fa057c0051006))))) (q (q (q (q (w 0x200c0c1895d0266 0xa43988061061e 0x36400c8ca5001a 0x1a6a030c00f006e) (w 0x1cac5a08cf3012a 0xc3c40180610d72 0x1cdc39c8ca501b2 0x3c39880190052)) (q (w 0x32940078029015e 0x6441840298032 0x6441e805280c3 0xa45f380d880a7) (w 0x13a42c582b0812b 0x104c47e87a5007a 0x1aac5168779018e 0x1d6c05986cb0006))) (q (q (w 0x232418785ab004e 0x14c04a87991452 0x3465280d9006e 0x3600c883d0052) (w 0x16ac00c8ca50191 0x27a006c00d00ce 0xbda014c019194a 0x239c10a856f1392)) (q (w 0x1adc1a98b9112d6 0x16ac0c88027016e 0x35f426a800f00c2 0x640148011001a) (w 0x4624c8930801b 0x2442014c20b177d 0x7840ce40378932 0x645cc403d83ce)))) (q (q (q (w 0x2dc35a800d801a 0x3404d4019801e 0x186444873680a7 0x1e1a04ac841061d) (w 0x11441f683eb052e 0x1bf204fc533091e 0x26c006800f0262 0x1cec35e40af801a)) (q (w 0x24604880988167 0x3437d80a90e01 0x19600680648133 0x1c042aa810d0131) (w 0x2941c340a9801a 0x81411f84f10742 0xae427d8a6d06c2 0x2960578b9112d6))) (q (q (w 0x24ac27880a7070d 0x8541078a77104a 0x2940468a610e0a 0x2a426e84fb1722) (w 0x6e42ab800f1506 0x2bc04c80190e0e 0xf9c21940a5801a 0x196c1bb807904de)) (q (w 0xc510810908a6 0x1c1c00786fd058a 0x298c00687010aaa 0x343808555014a) (w 0x1e604c80190372 0x1bec34b83210051 0x2bc006800f0dfa 0x14c05480790132)))))) (q (q (q (q (q (w 0x1940068aec8053 0x334043870480a7 0x3400786fb00a6 0x3404d80af0052) (w 0x6e443280a080f3 0x1e400680ab00ca 0x192a043c0af0052 0x2434242865b1626)) (q (w 0x13ec488848911c6 0x21c5b9830f18f6 0x6e400c80ab027e 0x1bf40148079015e) (w 0x1c0404d86fb001e 0x266006870700ca 0x1bf400c8003122d 0x3438386fb001e))) (q (q (w 0x37c63d80528007 0x6603c8029015e 0x31ea029c00d1499 0xc00c805300b6) (w 0x1e405780990e0a 0x26c37d800f0dfa 0x4a001c00d0e0e 0x6e40438b0d006e)) (q (w 0x3c37e8079015e 0x1c1c032809b0df6 0x4e00680030d2e 0xa44a882890925) (w 0x4bc00786fd0642 0x1a5c37d80130e0a 0xbf4001c00d0006 0x3e1a18002801b)))) (q (q (q (w 0xa009c2310005 0x55c00140198eda 0xde0a480028053 0xa029c31b0005) (w 0xc54001405b868e 0x1e619c800280cb 0xa043c00d0fe1 0x237c001409992f2)) (q (w 0x29e58a8002814b 0xa054cb3f0005 0x35a400140af8ff6 0x31e28b8002816f) (w 0x10e2064cd010005 0x30b400140cd801a 0x36e502800281b3 0xa06ec35f0005))) (q (q (w 0x31400140df85f2 0x31600686168007 0xca006c00d0041 0x1efc39a40219636) (w 0xce39e86fd0e56 0x1c1a070c5cd0ef9 0x29f438240e799ee 0x3344c440fd8e1e)) (q (w 0x307c55740cd804e 0xdec00b80488203 0x158c1ef8ac50e0e 0x62c05a801504d2) (w 0x1b4438486fd031a 0x172408040178aa6 0x2d638480148093 0xb3a080c00f0df9))))) (q (q (q (q (w 0x24080410384b2 0x40638787090da2 0x30cc082c5a50e59 0x4265a7830e820f) (w 0x29c16988490d3d 0x29e41289b91722 0x20ba086c1130b75 0x2f0a087c105001e)) (q (w 0xe9449084851812 0xd5a088c07706de 0x123c505832b153a 0x4443a882a90ea6) (w 0x4a43e486db0eaa 0x38c07a86030316 0x17cc2aa8c79031a 0x124086810f020a))) (q (q (w 0x16940844105820e 0x41435e85550092 0x23c42e18750820b 0x1cac06083df014e) (w 0x41c3fb8049001e 0x1d8a053c105010a 0x214053875f0b92 0x3c30940c1820a)) (q (w 0x21405380c104b6 0x2d3c39d40a7820a 0x169402480a70d7a 0x1e6c2d28a50814f) (w 0x311439e40a7814e 0x2c1a060c72f0e62 0x1554396410590fa 0x18ec09541078e02)))) (q (q (q (w 0x9c4128a3d1372 0x41e08385a3112e 0x202084c3c30cb5 0x3c27d808d015a) (w 0x1374383872d112e 0x41c38285570b92 0x20638085550202 0x1b4c2288489016d)) (q (w 0x9c20a8a0f00ee 0x12e4071873b0b46 0x15542e48b1b0bda 0x1de383870f0e02) (w 0x1c3c03b80e70e09 0x225c39d40778e02 0x172438084d51afa 0x12457a808100ee))) (q (q (w 0x1cc2024c0a70d6a 0x26ec5624077817a 0x2efa040c3e50972 0x9ac136809d134a) (w 0x168c396408d8122 0x20bc396409180ce 0x3c02480670b46 0x22c2aa8090813b)) (q (w 0x22e024809d0696 0x14e009807900a5 0x172403385a30165 0x2cf2024c08b0092) (w 0x221c340408b8932 0x23c36e409196be 0x12602d8048813b 0x133c02f80db0215)))))))) (q (q (q (q (q (q (q (w 0x12426780ba814f 0x29a056c7d5004e 0x128439540a7804a 0x2de33f86b90dfa) (w 0x19fa05dca170441 0x2f6398872b096e 0x1c0205dc0bb004d 0x12e4073c68105b2)) (q (w 0x9c44780bd0176 0x188c02480a701d6 0x2f2080c04910ca 0x2ee31180270176) (w 0xdc400384ff1201 0x133c06c87a30c6e 0xa7405680bb12fa 0x223c08088930faa))) (q (q (w 0x12405380eb004e 0x91c2808a2e800f 0x133c0268965043a 0x265425c84b0814f) (w 0x2da056c049111e 0x1240018623142e 0x15c01b848c8177 0x19fc54784891ab6)) (q (w 0x188c35c87310e56 0x311a05ec0490006 0x12e407188fd0b9a 0x2c6c26f41018092) (w 0xc3c1618bb90e16 0x9c460f80850202 0x40607380490006 0x41e33b82d90d69)))) (q (q (q (w 0x1c05d80bd0202 0x188c05b40bb8c46 0xc3c47e8da6816f 0x2f6071804901d2) (w 0x19ec055807b188d 0x12e402480bd0e0e 0x9bc00e865a817b 0x3a41ab801d84d2)) (q (w 0x2f43eb8ccf058e 0x2f660f80490972 0x1c045af888110ed 0x23205ec0bd0d02) (w 0x1b0c1ab86c50d62 0x23605e86770d7a 0x2f616c8da7061d 0x2f4383807b0cf5))) (q (q (w 0x12e407188fd188e 0x7400a40bd8092 0x2f466782d90e12 0xb1c08382e7010a) (w 0x12405d808d01ce 0x1c05b8623183e 0x2360068756802b 0x2ee02484b90e02)) (q (w 0x2ec35a889d0d8d 0x39c25c81068177 0x540758c7b0176 0x1e0038623016e) (w 0xb200aca170005 0x29e405540bb80fa 0x273c5fd806f0512 0x16ac57a818c80df))))) (q (q (q (q (w 0x19c416c806e817b 0x2e64024830f1612 0x40633a830e80df 0x2ac58d874f0e09) (w 0xc55a870d0e0e 0x2d2083c0850092 0x1241a982691266 0x162434840b5810a)) (q (w 0x1c12085c0850b3e 0x19ec05587131512 0x41c05a881b0216 0x2d60378b990092) (w 0x188c02488b10005 0x3fc3808681016e 0x1bc05a87ff01ce 0x12405b8623000e))) (q (q (w 0x12e433a829080df 0x3ac05e8b99016b 0x188c003806f004e 0x19c4187406f816e) (w 0x1c1205ec4b901d2 0x19ec38380ab00f6 0x12e203dc049017a 0x2f6247839f1396)) (q (w 0x333c25080ab13a2 0x1ec2f889591772 0x2204080407b8092 0x188c0038b9900f6) (w 0x3ac25c407b80de 0x39c048870081cf 0x1bc03d80eb18f6 0x117a037c0b70c46)))) (q (q (q (w 0x5203dc06f000e 0x16a436380ff0092 0x188c024807b101e 0x19dc05b86b505b2) (w 0x1c037846500de 0x140c480400780b6 0x4c5f88b5b06de 0xc3a009c4cf014a)) (q (w 0x15c44b540159612 0x1c142e6861880df 0x1e007800680f7 0x23602484b90119) (w 0x232048c4b900d9 0x12400640b798f6 0x104c46d84ac81cf 0x29a01cc0490072))) (q (q (w 0x2a400c40a78092 0x133c209852f004a 0x12e461a40e98092 0x3ae024888f015a) (w 0x1963cf80651045 0x1a5c38388091269 0x223c07580f90dfa 0x3a607480270092)) (q (w 0x12426780650245 0x7443fb804a81d7 0x28240fc8a7f0162 0x4741d583a506ea) (w 0x3a43e680371866 0x29c03280eb00d6 0x12e0038049099e 0x2a40a684890139)))))) (q (q (q (q (q (w 0x23f4020800313be 0x12400389030826 0x23c44608784813b 0x3a63d68731032a) (w 0x3fe3958d5b011d 0x1bf43878af50011 0x2635a86d10e12 0x23a05bc04b016d)) (q (w 0x2e1c265864706d2 0x1b1436386bd06f2 0x12428a80e9016e 0x12c04e8c7b004e) (w 0x2e9405d8b86811f 0x3ec36186bd18a6 0x23c07c8d2901e6 0x9c02585150092))) (q (q (w 0x127406f408f813a 0x9c047816a816f 0x30a004c009013a 0x240c20980410152) (w 0x26c2047c049000e 0x323c5e5409d92ba 0xb4c015809304fe 0x30242f78bbf0cc2)) (q (w 0x23c0138049182a 0x198403980a28057 0x26ac25c89b11742 0x12401b80b70126) (w 0x23c01380f9000e 0x23c013809d0056 0x9a45208bb08057 0x17ac19784990c16)))) (q (q (q (w 0xc9a039c049000e 0x26bc3fb865507ce 0xbd45248053015e 0x1a4c01b80b70126) (w 0x1ae436186bd00e6 0x1c02485eb0056 0xae0258009183e 0x1ce024858b0111)) (q (w 0x2e5c5898509153d 0x1cc00e860a8113 0x2fc32d401d865e 0x2a7c02980af135e) (w 0xdc05b809305ea 0x2bd41be801d0d2e 0x1bf438387010e16 0x31ec2f5802b0d6a))) (q (q (w 0x2460f808f004e 0x2602580070092 0xe64054890312ed 0x7600380490826) (w 0xae01380f90119 0x12c00487d7003a 0xc3c00f883a80e7 0x1cc45a86c30d9e)) (q (w 0x740138c1f0fae 0x98a00fc04b0012 0x430e8a9d044e 0x12ac35083c106d2) (w 0xc3c02382e505c6 0x2bd425c80f101ee 0x1c1c38988090e02 0x1ad436887090dfa))))) (q (q (q (q (w 0x307c00e8027003e 0x6004804b0fae 0x322004cc7b0055 0xea4123401d8756) (w 0x36c53683751646 0x133c0038855004a 0x84c10e401f8092 0x7c00989650bf2)) (q (w 0x12426782070b16 0x1b418740138002 0x2ad4440401f8102 0xc3d68caf003e) (w 0xc03b80210092 0x3f200fc89b0092 0x444d801f0012 0x3e407340138026))) (q (q (w 0x11e37e8735003f 0x9a025cd1500a9 0x223c3958081182a 0x1cc439c86fd0092) (w 0x38c048861880ab 0x1ce024805f0006 0x15430c87cb01c1 0x1c1202ac0010026)) (q (w 0x1cc02a87070412 0x40098049111e 0x335c07c80ac80ab 0x1cc01380550e1e) (w 0x12444780130002 0x327c67b87fe80ab 0x402a881b199a 0x3e400640558026)))) (q (q (q (w 0x7c0134073804e 0x1b2c001870f0f26 0x1cba00fc7d70092 0xc3a03bc7ad0c72) (w 0x1f5c3e5808f81c2 0x1ec3eb80770f5a 0x4c02a801f0fae 0x12443240138002)) (q (w 0x1cbc6c98638803f 0xf0c65d4055983e 0x1b8c3b98cd3172e 0xb1c5f18c1f0b9a) (w 0x12400385eb003e 0x4c00f80550a22 0x4c00f802b0002 0x1a5c0578c0680ef))) (q (q (w 0x2acc00b85eb0cb6 0x1c2c3808af50786 0x1dc36887090e0a 0x307c2ab80070092) (w 0x4009801f00aa 0x1de5cb8ad2802f 0x24cc2d4826f16f2 0x12400385eb17c6)) (q (w 0x2240188ad280f7 0x220416385eb00f6 0x5c63d8bb913a2 0x7c003804900aa) (w 0x12a00bc0010026 0x4024801702ba 0x13fc56a89d4802f 0x18dc198800b0512))))))) (q (q (q (q (q (q (w 0x38c56c89770892 0x36402f802501b6 0x2e2005c049099e 0x2c01380f90972) (w 0x2e00b80130002 0x1c1438085550c71 0x2e000800b004b 0x1f543ff8d2700bd)) (q (w 0x2e02480170016 0x25dc01f802d09cd 0xdd42298a6b06ee 0x1c4f3802d8a2a) (w 0x13d423840318092 0x12401885350abe 0x279c3eb802c8063 0xc2016c049000e))) (q (q (w 0x3d4077822d04fe 0x12e407189e71626 0x1ec465d80490fae 0x1592018cd0d05b6) (w 0xc4570802d0a6a 0x3bc07a89e71626 0x21425c8cbb01c6 0x3434116806d0f62)) (q (w 0xb6c00380490732 0xb63eb8c1f011e 0x312018c73b0ead 0x11c432c84d903ba) (w 0x9ac13680310402 0x2345ee8bbf01de 0x1f5c04782db005a 0x940158049183e)))) (q (q (q (w 0x1f5c009800100aa 0x2ca005c0170016 0x40058d15113e 0x2e49988808003) (w 0x4e0248399000d 0x29c00bcc8900d1 0x4033809b06ca 0x29fc0584025803e)) (q (w 0x74032803b0f9a 0x1ac2678007006e 0xd9400b801d8092 0x1f740d380050342) (w 0x403380250136 0x19c41787ae802f 0x26c00b80eb1912 0x257469b40178002))) (q (q (w 0x1d439880671a96 0x2952012c001002e 0x1c0248be30bd6 0x69c0128365015e) (w 0x19a012c0010fba 0x5c01280010066 0x15244ed40178e62 0x16ac1b280a7004b)) (q (w 0x5c0da809b00ce 0x9200fc01f0002 0x69c0d08365003a 0x26c03385ab0fba) (w 0x5c0da801f000a 0x33f402e40058002 0x19c2d5800501d6 0x400b81b50136))))) (q (q (q (q (w 0x9c42a9811a800b 0x1d400b81b5032a 0x2dd200ec001000a 0x1c0248be30bd6) (w 0x69c00e8365015e 0x400b81b50fba 0x744058984803b 0x5c0da8005032a)) (q (w 0x1600080670136 0xd448f8c111491 0xdc04b805306ea 0x31fc0248007016e) (w 0x1c196828900a6 0x223c01b86c70402 0x3cc02c40178092 0x2e9403e8083002e))) (q (q (w 0x19c0d0851518a6 0x69c04d888f0d8e 0x292200bc0490002 0x5c0578be30bd6) (w 0x1240d380071a96 0x1436180010fba 0x19c04d85ab0dea 0x124002815d0002)) (q (w 0xff4262857c802f 0x16dc1c78b870b02 0x196414485ab0092 0x1b1c10086b91a96) (w 0x22d404d8049111e 0x19c00b85b508ba 0x600286c30002 0xf2002c0ff0e71)))) (q (q (q (w 0x240c02080390052 0x114200bc049000e 0x1240028d5b0046 0xdc0248136800b) (w 0x200c0008060803b 0x163988005003a 0x364c024807f01cd 0x218a002c0050e6a)) (q (w 0x7e3ac8c0919ba 0x12420980030c0a 0x3e433c4023907a 0x8c01385ab061e) (w 0x32c30c4023907a 0x8c61080258f0a 0xa6024806e8047 0x153c354882d0021))) (q (q (w 0x273c00b802700a2 0x273c04a8d7d0052 0x5c01385ab0052 0x2d2008c0231afa) (w 0x12403f883d0b56 0x5e008801d004e 0xa44e78b9900a1 0x7401380171afa)) (q (w 0xefc25240118022 0x2a5c00bc0d50132 0x12402689030826 0x17c42e5807301ba) (w 0x8e00884d10092 0x10429780170031 0x13400389030826 0x8c05080178092)))))) (q (q (q (q (q (w 0x660088b6309a2 0x1d4c63a86750bc1 0x12342c084890972 0x8e02484d1120a) (w 0x36024800d0b95 0xa607386190f25 0x1fc0118c7b001a 0x440248019006e)) (q (w 0x1f9c4a589a0801b 0x1e9400b808711b6 0x134423689030826 0x4400680090092) (w 0x1ef2002c001000a 0xc3c068843f1636 0x9c386854f1612 0x24c2004c0490156))) (q (q (w 0x2caa006c499065e 0x35f4429804f04fe 0x1c02484fb01da 0x2400bc1090023) (w 0x153c37e87090da2 0x31ec00a40098e1a 0x1c34055854f0012 0x402480050e0e)) (q (w 0x7a004c057000b 0xc13883cf1266 0xa4200acbfb0092 0x20f400a8019819a) (w 0x180200ac00117f6 0x24421801511aa 0x2fda00ac001000a 0x24f44318661063a)))) (q (q (q (w 0x31c3a887590dba 0x9c418789331a32 0x4c00189e9022e 0x2fec41e8049000e) (w 0x45fd883d0032 0x2fec0048015004a 0x295a004c0050002 0x15bc589844f0fee)) (q (w 0x1243ef896b01ca 0x954321818c8027 0x9c06680f90022 0x40048d7d0026) (w 0x364c0304009800a 0x9c400586188027 0x4c5fd80490006 0x33407c80288017))) (q (q (w 0x245fd800b004e 0x952005c001000a 0x14004800116c6 0x4b40d880768027) (w 0x33a456940158d4e 0x2204042854d0316 0x27440038049022e 0x2de400a801980f2)) (q (w 0x25645dc89d10b52 0x2f8c26d80550026 0x2c02480a5000e 0x14000800909a2) (w 0x33414880468017 0x2d8c5fd800b004e 0x2600280010012 0x1c2436880170041))))) (q (q (q (q (w 0x4386854f0dfa 0x12404f870e8017 0x4e38287090b5a 0x1c342a785fd061d) (w 0x1c0400c8922802b 0x2f8c54f8c7b0e0a 0x13440528013002a 0x1c1c38685fd0016)) (q (w 0x400380050012 0x11435e40058092 0x22c4028693003a 0x1b0c35c86cb1292) (w 0x2600080050d92 0x32c40ae801d0035 0x53c35e400b8092 0x4432a800b1632))) (q (q (w 0x1ae4004800d0d26 0x2600080050d86 0x2436385a90fdd 0x124002815d0d6a) (w 0x20439540058002 0x2406980268013 0x1cc440c873d0e72 0x333455a87fe8013)) (q (w 0x18143af400b8522 0xc20985750f96 0xe004883d0092 0xa4454887cb18d5) (w 0x20f400480030faa 0x2fec00580568007 0x16c2001c83d0006 0x1c4c3878b091636)))) (q (q (q (w 0x20f400186fd0e0e 0x2f72001c0050002 0x6343af8c350206 0x96c08240098972) (w 0x634148854f1082 0x1fc4ca400b81f2 0x1fc004400d8092 0x260028049001a)) (q (w 0x243ff807f0971 0xc3a004c049000a 0x1c4c584854f019e 0x402480090e1a) (w 0x2fec5284009800a 0x1ffa006c0010012 0x206c6c38c9f017a 0x245fd8005001a))) (q (q (w 0x2c060400d8002 0x1400680270faa 0x2e000800917f6 0x18c06b89e90da5) (w 0x4a40e8817d02f6 0x1c042a6818b0cb6 0x12408b800715ea 0xcbc34b802f0e0a)) (q (w 0x1c1424785b3063a 0x1bf4383870d0e26 0xc0048bfb0016 0xe00280010092) (w 0x1f5c0008b630085 0x1e00480050006 0x2d8c0038bfb0521 0x1400187d70002))))))))) (q (w 0x73422f40038012 0x1400180010d6a 0xc0008a988007 0x16ac0008071061e) (w 0x1fbc00180670136 0x1c4033809b0b56 0x3c02d80010006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h62 h91 h95 h97 h103 h108 h112 h114 h126 h184
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u23 Z935 23),Z2076,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z318,Z1228,(R Z2324 u111 111),(R Z3928 u103 103)⟩,⟨Z543,Z1455,Z2681,(R (R Z4038 u91 91) u103 103)⟩,⟨Z723,Z1781,Z2965,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1021,Z2117,Z3488⟩,⟨Z391,Z1288,(R (R Z2378 u112 112) u126 126),Z3950⟩,⟨(R Z614 u108 108),Z1503,Z2733,Z4059⟩,⟨Z777,Z1867,(R u63 Z3029 63),Z4163⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1103 82),Z2190,Z3670⟩,⟨(R u65 Z440 65),Z1337,(R Z2459 u176 176),Z3971⟩,⟨Z650,(R Z1551 u126 126),(R (R Z2805 u114 114) u126 126),Z4081⟩,⟨Z794,(R u98 Z1937 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z794⟩⟩,⟨⟨Z244,(R (R (R u23 Z1151 23) u31 31) u151 151),Z2231,(R Z3906 u103 103)⟩,⟨(R Z510 u66 66),Z1406,(R Z2615 u179 179),Z3996⟩,⟨Z670,(R u95 Z1640 95),(R (R Z2909 u119 119) u128 128),Z4114⟩,⟨(R u82 (R u65 Z859 65) 82),Z2013,(R (R u62 Z3198 62) u190 190),(R u82 (R u65 Z859 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z969 u87 87) u91 91),Z2093,(R u63 Z3270 63)⟩,⟨Z331,Z1235,Z2329,Z3934⟩,⟨Z556,(R (R Z1469 u31 31) u157 157),Z2691,(R Z4042 u91 91)⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z1795 u97 97) u103 103),Z2989,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1037 23),(R u34 Z2131 34),Z3517⟩,⟨Z401,(R u18 Z1306 18),(R u63 Z2388 63),Z3956⟩,⟨Z618,(R u62 Z1510 62),(R (R Z2748 u119 119) u125 125),Z4063⟩,⟨Z781,Z1888,(R u63 Z3036 63),Z781⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1113 82),Z2211,Z3774⟩,⟨(R u65 Z447 65),Z1361,Z2511,Z3976⟩,⟨Z654,(R u95 (R (R Z1600 u87 87) u91 91) 95),(R u63 (R u23 Z2815 23) 63),Z4093⟩,⟨Z804,(R u98 Z1944 98),(R u63 (R u62 Z3125 62) 63),Z804⟩⟩,⟨⟨Z282,Z1182,Z2241,Z3910⟩,⟨Z518,Z1432,Z2623,(R Z4000 u112 112)⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),(R Z2934 u185 185),Z4119⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,(R u63 Z3232 63),(R u18 (R Z900 u2 2) 18)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z999 82),Z2100,(R u63 Z3274 63)⟩,⟨(R (R Z352 u87 87) u103 103),Z1260,Z2333,Z3938⟩,⟨(R Z588 u140 140),(R u95 Z1474 95),(R Z2697 u114 114),(R Z4047 u91 91)⟩,⟨(R u95 Z753 95),(R u98 Z1829 98),Z3007,Z4153⟩⟩,⟨⟨Z176,Z1058,(R u98 Z2160 98),Z3560⟩,⟨Z405,(R u82 Z1322 82),(R u63 Z2396 63),Z3961⟩,⟨Z630,Z1527,Z2753,(R Z4070 u112 112)⟩,⟨Z785,(R (R Z1901 u97 97) u103 103),Z3081,Z785⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),(R (R Z2220 u108 108) u123 123),Z3895⟩,⟨Z455,(R (R Z1367 u31 31) u155 155),(R (R Z2537 u97 97) u114 114),(R Z3983 u91 91)⟩,⟨Z659,(R (R Z1628 u31 31) u160 160),(R u63 Z2823 63),(R Z4104 u103 103)⟩,⟨Z814,Z1955,(R u63 Z3135 63),Z814⟩⟩,⟨⟨(R Z296 u66 66),(R u23 Z1191 23),(R Z2297 u173 173),Z3915⟩,⟨Z525,Z1438,(R (R Z2645 u119 119) u123 123),Z4009⟩,⟨Z715,(R u98 Z1736 98),Z2947,(R Z4124 u112 112)⟩,⟨(R u82 Z906 82),Z2053,(R u63 Z3237 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1009 82),Z2109,Z3325⟩,⟨Z382,Z1280,(R u62 Z2345 62),Z3945⟩,⟨Z599,Z1490,(R Z2722 u181 181),(R Z4053 u103 103)⟩,⟨(R u95 Z762 95),(R Z1850 u108 108),(R u63 Z3019 63),Z4158⟩⟩,⟨⟨Z187,(R Z1071 u87 87),Z2170,Z3635⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),(R u63 Z2402 63),Z3966⟩,⟨Z634,Z1534,Z2789,Z4075⟩,⟨Z790,(R u34 Z1916 34),(R Z3096 u188 188),Z790⟩⟩,⟨⟨(R u65 Z233 65),(R u23 Z1135 23),Z2226,Z3899⟩,⟨Z497,Z1400,(R u34 (R u18 Z2557 18) 34),Z3988⟩,⟨Z665,(R u95 Z1633 95),Z2904,(R Z4109 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u167 167),(R u63 Z3139 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u23 Z310 23),Z1224,Z2307,Z3921⟩,⟨Z531,(R Z1442 u91 91),Z2654,Z4014⟩,⟨Z719,Z1751,(R (R Z2960 u123 123) u125 125),Z4129⟩,⟨Z917,(R (R Z2061 u103 103) u112 112),(R u63 Z3242 63),Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z953,Z2083,(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u23 Z319 23),(R Z1229 u87 87),(R (R Z2325 u111 111) u125 125),Z3929⟩,⟨Z545,Z1464,Z2682,(R Z4039 u91 91)⟩,⟨Z724,Z1782,(R u62 Z2966 62),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1023,(R u34 Z2119 34),Z3493⟩,⟨Z395,(R u18 Z1290 18),(R (R Z2379 u112 112) u126 126),Z3951⟩,⟨(R Z615 u108 108),(R u62 Z1504 62),Z2736,Z4060⟩,⟨Z778,Z1877,(R u63 Z3030 63),Z4165⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1107 82),(R Z2191 u171 171),Z3697⟩,⟨(R u65 Z441 65),Z1350,(R Z2460 u176 176),(R Z3972 u112 112)⟩,⟨Z651,(R u127 (R u95 Z1583 95) 127),(R u63 Z2808 63),Z4083⟩,⟨Z795,(R u98 Z1938 98),(R (R Z3121 u108 108) u123 123),Z795⟩⟩,⟨⟨Z275,(R (R (R u23 Z1153 23) u31 31) u151 151),Z2233,Z3907⟩,⟨Z512,Z1407,(R Z2616 u179 179),Z3997⟩,⟨(R Z694 u142 142),(R Z1658 u128 128),(R (R Z2910 u119 119) u128 128),(R Z4115 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,(R (R u62 Z3199 62) u190 190),(R u82 (R u65 Z862 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z972 18),Z2094,(R u63 Z3271 63)⟩,⟨(R (R Z349 u87 87) u103 103),Z1236,Z2330,Z3935⟩,⟨(R Z559 u91 91),(R (R Z1470 u31 31) u157 157),Z2692,(R Z4044 u91 91)⟩,⟨(R (R Z748 u31 31) u143 143),(R u34 Z1814 34),Z2994,Z4143⟩⟩,⟨⟨Z139,(R u23 Z1038 23),(R u98 Z2148 98),Z3524⟩,⟨Z402,(R Z1311 u154 154),(R u63 Z2390 63),Z3957⟩,⟨Z621,(R u62 Z1513 62),(R Z2749 u119 119),(R Z4067 u103 103)⟩,⟨Z782,Z1898,(R u63 Z3037 63),Z782⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1114 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3848⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u155 155),Z2512,Z3977⟩,⟨Z656,Z1606,(R u63 Z2817 63),Z4095⟩,⟨Z805,(R u98 Z1948 98),(R u63 (R u62 Z3126 62) 63),Z805⟩⟩,⟨⟨Z287,(R u23 Z1184 23),Z2242,Z3912⟩,⟨Z519,Z1433,(R (R Z2641 u119 119) u123 123),Z4006⟩,⟨Z711,(R u34 (R u1 Z1669 1) 34),(R Z2935 u185 185),Z4120⟩,⟨(R u82 Z901 82),Z2025,(R u63 Z3233 63),(R u82 Z901 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1000 82),Z2102,Z3317⟩,⟨(R Z377 u136 136),Z1267,(R u62 Z2339 62),Z3940⟩,⟨Z593,(R u95 Z1475 95),(R Z2699 u114 114),(R Z4048 u91 91)⟩,⟨(R u95 Z756 95),(R u98 Z1837 98),(R (R Z3012 u114 114) u126 126),Z4154⟩⟩,⟨⟨Z184,Z1059,(R u98 Z2161 98),Z3561⟩,⟨Z406,(R u82 Z1323 82),(R u63 Z2398 63),Z3962⟩,⟨Z631,Z1528,(R u62 Z2755 62),Z4071⟩,⟨Z786,Z1905,Z3087,Z786⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3896⟩,⟨Z459,Z1394,(R (R Z2538 u97 97) u114 114),(R Z3984 u91 91)⟩,⟨Z660,(R (R Z1629 u31 31) u160 160),(R u63 (R u23 Z2824 23) 63),(R (R Z4105 u103 103) u112 112)⟩,⟨Z815,Z1964,(R u63 Z3136 63),Z815⟩⟩,⟨⟨Z300,(R u23 Z1192 23),(R Z2299 u173 173),Z3916⟩,⟨Z528,Z1439,(R (R Z2646 u119 119) u123 123),Z4010⟩,⟨Z716,(R u98 Z1739 98),Z2948,Z4125⟩,⟨(R u82 Z907 82),Z2056,(R u63 Z3238 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1010 82),(R Z2112 u97 97),Z3327⟩,⟨Z385,(R Z1282 u91 91),Z2362,Z3946⟩,⟨Z605,(R Z1498 u125 125),(R Z2724 u181 181),Z4054⟩,⟨(R u95 Z764 95),Z1852,(R u63 Z3023 63),Z4159⟩⟩,⟨⟨(R Z190 u66 66),(R Z1072 u87 87),Z2174,Z3639⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2448,Z3967⟩,⟨Z645,Z1538,Z2795,Z4076⟩,⟨Z791,(R u34 Z1923 34),Z3112,Z791⟩⟩,⟨⟨(R u65 Z237 65),(R u23 Z1139 23),Z2228,(R Z3901 u91 91)⟩,⟨Z498,Z1401,(R u34 (R u18 Z2561 18) 34),(R Z3993 u103 103)⟩,⟨Z667,(R u95 Z1634 95),(R (R Z2906 u119 119) u128 128),(R Z4110 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u167 167),(R u63 Z3140 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z315,Z1225,Z2309,(R Z3923 u91 91)⟩,⟨Z532,(R Z1444 u91 91),Z2678,(R Z4034 u91 91)⟩,⟨Z720,Z1752,(R (R Z2961 u123 123) u125 125),Z4130⟩,⟨(R u23 Z922 23),(R (R Z2062 u103 103) u112 112),(R u63 Z3244 63),(R u23 Z922 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z964 u87 87) u91 91),Z2089,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u23 Z320 23),(R Z1230 u87 87),(R (R Z2326 u111 111) u125 125),Z3930⟩,⟨Z547,Z1466,Z2683,(R Z4040 u91 91)⟩,⟨Z726,Z1792,(R u62 Z2977 62),(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u23 Z1025 23),(R u34 Z2122 34),Z3495⟩,⟨Z398,(R u18 Z1293 18),(R (R Z2381 u112 112) u126 126),(R Z3952 u112 112)⟩,⟨(R Z616 u108 108),(R u62 Z1507 62),Z2745,Z4061⟩,⟨Z779,Z1886,(R u63 Z3031 63),Z779⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1108 82),(R Z2193 u171 171),Z3756⟩,⟨(R u65 Z443 65),Z1356,Z2488,Z3973⟩,⟨Z652,(R u127 (R u95 Z1589 95) 127),(R u63 Z2811 63),(R Z4085 u112 112)⟩,⟨Z796,(R u98 Z1942 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z796⟩⟩,⟨⟨Z276,(R (R (R u23 Z1154 23) u31 31) u151 151),Z2236,Z3908⟩,⟨Z513,Z1412,(R Z2619 u179 179),Z3998⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),Z4116⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,(R (R u62 Z3200 62) u190 190),(R u82 (R u65 Z864 65) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z997 82),Z2096,(R u63 Z3272 63)⟩,⟨(R (R Z350 u87 87) u103 103),Z1247,Z2331,Z3936⟩,⟨(R Z564 u91 91),(R (R Z1471 u31 31) u157 157),Z2693,(R Z4045 u91 91)⟩,⟨(R (R Z749 u31 31) u143 143),(R u98 Z1826 98),Z2995,Z4145⟩⟩,⟨⟨Z172,Z1048,(R u98 Z2151 98),Z3553⟩,⟨Z403,(R u82 Z1316 82),(R u63 Z2392 63),Z3958⟩,⟨Z622,(R u62 Z1515 62),(R (R Z2750 u119 119) u125 125),Z4068⟩,⟨Z783,(R (R Z1899 u97 97) u103 103),Z3071,Z783⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1115 82),(R (R Z2218 u108 108) u111 111),Z3854⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u155 155),Z2513,Z3978⟩,⟨Z657,Z1620,(R u63 Z2820 63),Z4097⟩,⟨Z808,(R u98 Z1949 98),(R u63 (R u62 Z3127 62) 63),Z808⟩⟩,⟨⟨Z288,(R u23 Z1187 23),Z2276,Z3913⟩,⟨Z522,Z1436,(R (R Z2642 u119 119) u123 123),Z4007⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),(R Z2938 u185 185),Z4121⟩,⟨(R u82 Z902 82),Z2028,(R u63 Z3234 63),(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1007 82),Z2103,Z3318⟩,⟨(R Z378 u136 136),Z1268,(R u62 Z2341 62),Z3942⟩,⟨Z594,(R u95 Z1485 95),Z2700,Z4050⟩,⟨(R u95 Z758 95),(R u98 Z1838 98),(R (R Z3016 u114 114) u126 126),Z4155⟩⟩,⟨⟨Z185,Z1069,(R u98 Z2163 98),Z3613⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),(R u63 Z2399 63),(R Z3964 u91 91)⟩,⟨Z632,Z1529,Z2782,Z4073⟩,⟨Z787,(R u34 Z1906 34),(R Z3093 u188 188),Z787⟩⟩,⟨⟨(R u65 Z231 65),Z1126,(R (R Z2222 u111 111) u123 123),Z3897⟩,⟨(R Z484 u2 2),Z1395,(R (R Z2539 u97 97) u114 114),Z3986⟩,⟨Z663,(R (R Z1630 u31 31) u160 160),(R u63 (R u23 Z2826 23) 63),(R Z4106 u103 103)⟩,⟨Z817,Z1965,(R u63 Z3137 63),Z817⟩⟩,⟨⟨(R u23 Z308 23),Z1222,(R Z2300 u173 173),Z3918⟩,⟨Z529,Z1440,Z2647,Z4011⟩,⟨Z717,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,Z4127⟩,⟨(R u82 Z910 82),(R (R Z2058 u103 103) u112 112),(R u63 Z3239 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1011 82),(R Z2114 u97 97),Z3328⟩,⟨Z386,Z1286,Z2364,Z3947⟩,⟨Z612,Z1500,(R Z2726 u181 181),Z4055⟩,⟨(R u95 Z767 95),Z1854,(R u63 Z3024 63),Z4160⟩⟩,⟨⟨(R Z191 u66 66),Z1076,Z2179,Z3641⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),(R Z2456 u176 176),(R Z3969 u103 103)⟩,⟨Z646,Z1540,(R (R Z2801 u114 114) u126 126),Z4077⟩,⟨Z792,(R u98 Z1932 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z792⟩⟩,⟨⟨(R u65 Z238 65),(R u23 Z1142 23),Z2229,Z3902⟩,⟨Z504,Z1403,Z2594,(R Z3994 u103 103)⟩,⟨Z668,(R u95 Z1637 95),(R (R Z2907 u119 119) u128 128),(R Z4111 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u167 167),(R u62 Z3184 62),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u23 Z316 23),Z1226,Z2320,Z3924⟩,⟨Z539,Z1447,Z2679,(R Z4035 u91 91)⟩,⟨Z721,Z1763,(R Z2963 u125 125),Z4131⟩,⟨Z926,Z2064,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z965 u87 87) u91 91),Z2091,(R u63 Z3269 63)⟩,⟨Z328,(R Z1231 u87 87),(R (R Z2328 u111 111) u125 125),(R Z3931 u112 112)⟩,⟨Z551,Z1467,Z2690,(R (R Z4041 u91 91) u112 112)⟩,⟨Z735,(R (R Z1794 u97 97) u103 103),(R u62 Z2978 62),(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u23 Z1026 23),(R u34 Z2128 34),Z3496⟩,⟨Z400,(R u18 Z1299 18),(R u63 Z2385 63),Z3955⟩,⟨(R Z617 u108 108),(R u62 Z1509 62),(R (R Z2747 u119 119) u125 125),Z4062⟩,⟨Z780,Z1887,(R u63 Z3035 63),Z780⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1109 82),(R Z2195 u171 171),Z3773⟩,⟨(R u65 Z446 65),Z1357,Z2499,Z3975⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),(R u63 Z2814 63),Z4091⟩,⟨Z797,(R u98 Z1943 98),(R (R Z3123 u108 108) u128 128),Z797⟩⟩,⟨⟨Z281,(R (R (R u23 Z1155 23) u31 31) u151 151),Z2240,(R Z3909 u112 112)⟩,⟨Z517,Z1413,(R Z2620 u179 179),(R Z3999 u112 112)⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),Z2912,Z4118⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,(R (R u62 Z3201 62) u190 190),(R u82 (R u65 Z866 65) 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z998 82),Z2097,(R u63 Z3273 63)⟩,⟨(R (R Z351 u87 87) u103 103),Z1248,(R u62 Z2332 62),Z3937⟩,⟨Z571,(R (R Z1473 u31 31) u157 157),(R Z2696 u114 114),(R Z4046 u91 91)⟩,⟨(R (R Z750 u31 31) u143 143),(R u98 Z1828 98),Z3001,Z4147⟩⟩,⟨⟨Z175,Z1057,(R u98 Z2152 98),Z3559⟩,⟨Z404,(R u82 Z1319 82),(R u63 Z2394 63),Z3959⟩,⟨Z628,(R u62 Z1516 62),(R (R Z2752 u119 119) u125 125),Z4069⟩,⟨Z784,(R (R Z1900 u97 97) u103 103),Z3075,Z784⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1119 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3866⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u155 155),Z2525,Z3979⟩,⟨Z658,Z1623,(R u63 (R u23 Z2821 23) 63),(R Z4103 u103 103)⟩,⟨Z809,(R u98 Z1950 98),(R u63 (R u62 Z3128 62) 63),Z809⟩⟩,⟨⟨Z293,(R u23 Z1190 23),Z2283,Z3914⟩,⟨Z524,Z1437,(R Z2644 u123 123),Z4008⟩,⟨Z714,(R u98 Z1735 98),Z2946,Z4122⟩,⟨(R u82 Z903 82),Z2031,(R u63 Z3235 63),(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1008 82),Z2106,Z3324⟩,⟨Z380,Z1271,(R u62 Z2343 62),(R Z3944 u91 91)⟩,⟨Z597,(R u95 Z1487 95),(R Z2721 u181 181),Z4051⟩,⟨Z761,(R u98 Z1841 98),(R (R Z3017 u114 114) u126 126),Z4156⟩⟩,⟨⟨Z186,(R Z1070 u87 87),(R Z2166 u108 108),Z3632⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),(R u63 Z2401 63),Z3965⟩,⟨Z633,Z1532,Z2783,Z4074⟩,⟨Z789,(R u34 Z1910 34),(R Z3094 u188 188),Z789⟩⟩,⟨⟨(R u65 Z232 65),(R u23 Z1130 23),Z2224,Z3898⟩,⟨Z486,Z1398,(R u34 (R u18 Z2551 18) 34),Z3987⟩,⟨Z664,(R (R Z1631 u31 31) u160 160),Z2859,(R Z4108 u103 103)⟩,⟨Z820,(R Z1979 u167 167),(R u63 Z3138 63),Z820⟩⟩,⟨⟨Z309,Z1223,(R Z2302 u173 173),Z3919⟩,⟨Z530,(R Z1441 u91 91),Z2652,Z4012⟩,⟨Z718,Z1746,(R (R Z2959 u123 123) u125 125),Z4128⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2059 u103 103) u112 112),(R u63 Z3241 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1012 82),(R Z2115 u97 97),Z3412⟩,⟨Z389,(R Z1287 u91 91),(R (R Z2376 u112 112) u126 126),(R Z3949 u103 103)⟩,⟨(R Z613 u108 108),Z1501,Z2732,(R Z4056 u112 112)⟩,⟨(R Z772 u111 111),Z1866,(R u63 Z3025 63),Z4162⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2180,Z3665⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),(R Z2458 u176 176),Z3970⟩,⟨Z648,(R Z1548 u126 126),(R (R Z2804 u114 114) u126 126),(R Z4079 u103 103)⟩,⟨Z793,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z793⟩⟩,⟨⟨(R u65 Z239 65),(R u23 Z1148 23),Z2230,Z3903⟩,⟨(R Z509 u66 66),Z1404,Z2614,Z3995⟩,⟨Z669,(R u95 Z1638 95),(R Z2908 u119 119),(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,(R u62 Z3187 62),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u23 Z317 23),Z1227,(R (R Z2323 u111 111) u125 125),Z3925⟩,⟨Z542,Z1454,Z2680,(R Z4036 u91 91)⟩,⟨Z722,Z1780,(R (R Z2964 u123 123) u125 125),(R Z4133 u112 112)⟩,⟨(R u23 Z934 23),Z2070,(R u63 (R u62 Z3265 62) 63),(R u23 Z934 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
