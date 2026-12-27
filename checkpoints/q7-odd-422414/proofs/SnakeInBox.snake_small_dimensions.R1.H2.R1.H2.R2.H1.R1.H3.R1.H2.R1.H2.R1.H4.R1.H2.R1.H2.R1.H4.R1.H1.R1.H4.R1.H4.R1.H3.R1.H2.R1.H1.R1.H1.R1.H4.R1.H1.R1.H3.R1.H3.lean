import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 62125695688721) (lf 129207851638955) (lf 15369683030)) (node (lf 7674638256168252833928) (lf 8120639529) (lf 1892535) (lf 7674638256168252833928)) (node (lf 87971601760398) (lf 1646665) (lf 86871082516496) (lf 87971601760398)) (node (lf 11879653543) (lf 66526963769417) (lf 1335374) (lf 11879653543))) (node (node (lf 11208417415) (lf 63225610018867) (lf 7584210991) (lf 16107044965)) (node (lf 47830836371475) (lf 67624059232283) (lf 8255332411) (lf 47830836371475)) (node (lf 6509830169) (lf 58829174300683) (lf 10939990040) (lf 6509830169)) (node (lf 129204361732267) (lf 6376054815) (lf 117659421818926) (lf 129204361732267))) (node (node (lf 10403045515) (lf 12416622771) (lf 132507057660081) (lf 10403045515)) (node (lf 118208171532435) (lf 4094009373) (lf 576527829895462974) (lf 118208171532435)) (node (lf 1417379) (lf 62127843434513) (lf 12482723868) (lf 1417379)) (node (lf 11879686315) (lf 1908965) (lf 128655075131446) (lf 11879686315))) (node (node (lf 87420906365063) (lf 101717107957927) (lf 16309182643) (lf 87420906365063)) (node (lf 102815008776339) (lf 576494840922374176) (lf 3162407) (lf 102815008776339)) (node (lf 96218610196615) (lf 423386749323493398) (lf 10603839518) (lf 96218610196615)) (node (lf 4058562945234340462606) (lf 108807751488355205353373736) (lf 14362001475) (lf 4058562945234340462606)))) (node (node (node (lf 1335431) (lf 7583703057) (lf 1062978719843958954) (lf 133055269191766)) (node (lf 12013723795) (lf 101717107875993) (lf 66527500640313) (lf 12013723795)) (node (lf 53328528793629) (lf 14027399367) (lf 102264245534736) (lf 53328528793629)) (node (lf 12416589993) (lf 136903762043033) (lf 15704342563) (lf 12416589993))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 7449927759) (lf 16644874360)) (node (lf 47832447049751) (lf 103916399648923) (lf 1941693) (lf 47832447049751)) (node (lf 10805821584) (lf 5436448781) (lf 10201186328) (lf 10805821584)) (node (lf 129205167055019) (lf 576514084926259232) (lf 128654538260526) (lf 129205167055019))) (node (node (lf 13624369291) (lf 12685090997) (lf 132506990543024) (lf 13624369291)) (node (lf 7896026202252887867526) (lf 516155) (lf 8657969249) (lf 7896026202252887867526)) (node (lf 1876137) (lf 16107839632) (lf 1875996) (lf 1876137)) (node (lf 12685025453) (lf 495453140528414790) (lf 12482797626) (lf 12685025453))) (node (node (lf 96217938911367) (lf 100617327796375) (lf 16712114419) (lf 96217938911367)) (node (lf 12550660251) (lf 680003) (lf 3342661) (lf 12550660251)) (node (lf 100617059360903) (lf 14564384919) (lf 15369224222) (lf 100617059360903)) (node (lf 96218744414351) (lf 136905372803273) (lf 16107044931) (lf 96218744414351)))) (node (node (node (lf 89070240874630) (lf 132503030849705) (lf 16175177963) (lf 15435874400)) (node (lf 14161436819) (lf 136901614182553) (lf 16712114409) (lf 14161436819)) (node (lf 53328528793617) (lf 14564335817) (lf 15369109520) (lf 53328528793617)) (node (lf 8560118009301034123400) (lf 1728667) (lf 16241279011) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 62129856716849) (lf 136354877866086)) (node (lf 118207768879251) (lf 103366643826842) (lf 1056863) (lf 118207768879251)) (node (lf 417827) (lf 4058707078566841499662) (lf 128653061865496) (lf 417827)) (node (lf 8633913991695816810658) (lf 63229100089443) (lf 102266795671606) (lf 8633913991695816810658))) (node (node (lf 25840603766799) (lf 16443220149) (lf 67627817787443) (lf 25840603766799)) (node (lf 101715631349911) (lf 4228341815) (lf 3187075) (lf 101715631349911)) (node (lf 1026919682631073954) (lf 16309215443) (lf 16241279004) (lf 1026919682631073954)) (node (lf 15906218125) (lf 128108608643239) (lf 12483076154) (lf 15906218125))) (node (node (lf 88520417992841) (lf 828762948696850582) (lf 2040051) (lf 88520417992841)) (node (lf 270233571774644236) (lf 1867976) (lf 3309929) (lf 270233571774644236)) (node (lf 8486285992611741450374) (lf 972895731106496662) (lf 133051511095326) (lf 8486285992611741450374)) (node (lf 96768768688270) (lf 9150666052579048063144) (lf 827470) (lf 96768768688270)))) (node (node (node (lf 11208302727) (lf 797232803100295312) (lf 1080994218402152620) (lf 16643981408)) (node (lf 30238650343447) (lf 1116994424494424216) (lf 136905641238745) (lf 30238650343447)) (node (lf 2214830097) (lf 15638012041) (lf 133050571571216) (lf 2214830097)) (node (lf 58827026554891) (lf 6510338135) (lf 100067235512366) (lf 58827026554891))) (node (node (lf 900812294115631238) (lf 4094074931) (lf 4722875450107657584688) (lf 133057014022256)) (node (lf 100615582834823) (lf 1548349) (lf 1007679) (lf 100615582834823)) (node (lf 1466531) (lf 53331750412365) (lf 10603446300) (lf 1466531)) (node (lf 4094009387) (lf 1089999767986790562) (lf 12214599734) (lf 4094009387))) (node (node (lf 25840603750407) (lf 279253966913945638) (lf 549502383035138098) (lf 25840603750407)) (node (lf 7969822186296669536392) (lf 4094107697) (lf 3195173) (lf 7969822186296669536392)) (node (lf 56628003266567) (lf 5973385237) (lf 95668115193886) (lf 56628003266567)) (node (lf 61026184060967) (lf 1908841) (lf 131953878499386) (lf 61026184060967))) (node (node (lf 7674566190327676371080) (lf 3825655833) (lf 1990887) (lf 7674566190327676371080)) (node (lf 88521357582479) (lf 118210990497927) (lf 3187075) (lf 88521357582479)) (node (lf 7046766631) (lf 66526963769431) (lf 12215148598) (lf 7046766631)) (node (lf 3288719405) (lf 67627146567755) (lf 16107044942) (lf 3288719405))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703085) (lf 129758144512202) (lf 126458199326806)) (node (lf 10403094675) (lf 8120639513) (lf 1761463) (lf 10403094675)) (node (lf 87421510402190) (lf 5973352521) (lf 10939924496) (lf 87421510402190)) (node (lf 12416524455) (lf 66526963769369) (lf 14362632278) (lf 12416524455))) (node (node (lf 13356032135) (lf 63225878470707) (lf 7449960551) (lf 16108003440)) (node (lf 47832446984211) (lf 4501284810151336230954) (lf 8255266875) (lf 47832446984211)) (node (lf 6509830161) (lf 15772246155) (lf 95667712540696) (lf 6509830161)) (node (lf 102815948431499) (lf 6375989279) (lf 11677728814) (lf 102815948431499))) (node (node (lf 11476787339) (lf 12685058227) (lf 132506789224625) (lf 11476787339)) (node (lf 100615985488007) (lf 12685107381) (lf 8658034801) (lf 100615985488007)) (node (lf 1482915) (lf 62128917192721) (lf 639004) (lf 1482915)) (node (lf 12684992683) (lf 1941733) (lf 131953610063926) (lf 12684992683))) (node (node (lf 96216999387271) (lf 12416639155) (lf 133605898215603) (lf 96216999387271)) (node (lf 10671579283) (lf 576493741410746400) (lf 3162411) (lf 10671579283)) (node (lf 127005338443943) (lf 423386199232135190) (lf 117658348077086) (lf 127005338443943)) (node (lf 97318524510375) (lf 132506789404873) (lf 786499) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 129207784521898) (lf 136353804124246)) (node (lf 14161207443) (lf 136901614297257) (lf 576527280542384184) (lf 14161207443)) (node (lf 2214846489) (lf 14564270279) (lf 9664315408) (lf 2214846489)) (node (lf 11879653513) (lf 136903761928345) (lf 15704809578) (lf 11879653513))) (node (node (lf 110510650499207) (lf 133603213615283) (lf 7449927727) (lf 128658296356966)) (node (lf 47832446984199) (lf 103916399583387) (lf 16376496316) (lf 47832446984199)) (node (lf 10805772432) (lf 61028331806791) (lf 117657945423896) (lf 10805772432)) (node (lf 129204361715851) (lf 4722803383716452892704) (lf 131953073193006) (lf 129204361715851))) (node (node (lf 13624500363) (lf 12416622741) (lf 132506722107568) (lf 13624500363)) (node (lf 1253401) (lf 516151) (lf 1056881) (lf 1253401)) (node (lf 1482925) (lf 1728595) (lf 15435874332) (lf 1482925)) (node (lf 11879686285) (lf 495453140528414758) (lf 12482887738) (lf 11879686285))) (node (node (lf 711647915559436422) (lf 12282388647) (lf 16443662517) (lf 711647915559436422)) (node (lf 12550627475) (lf 811075) (lf 3318163) (lf 12550627475)) (node (lf 127005875364007) (lf 14430134471) (lf 126454441230366) (lf 127005875364007)) (node (lf 792729753094504590) (lf 136905372803241) (lf 16643981379) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 132507057873069) (lf 15704342624)) (node (lf 1220629) (lf 1116994424628740264) (lf 16712114393) (lf 1220629)) (node (lf 6509830175) (lf 15638077641) (lf 126453501706256) (lf 6509830175)) (node (lf 1400875) (lf 1663131) (lf 16241680498) (lf 1400875))) (node (node (lf 110511187435657) (lf 8929061901273753084066) (lf 4722875450107926216784) (lf 131957099724906)) (node (lf 87421443301511) (lf 103366643761306) (lf 1056831) (lf 87421443301511)) (node (lf 811043) (lf 4058707078566841466894) (lf 131951596797976) (lf 811043)) (node (lf 8633859947400709554314) (lf 106994141370980030466244642) (lf 12214362166) (lf 8633859947400709554314))) (node (node (lf 43432789811215) (lf 16443154581) (lf 67627683307571) (lf 43432789811215)) (node (lf 6789122479188201341064) (lf 4228309039) (lf 3293443) (lf 6789122479188201341064)) (node (lf 1368103) (lf 14430134419) (lf 16643981340) (lf 1368103)) (node (lf 8707709976289488486540) (lf 15504007335) (lf 15369453626) (lf 8707709976289488486540))) (node (node (lf 97317584773263) (lf 1515577) (lf 2040039) (lf 97317584773263)) (node (lf 1302559) (lf 1630279) (lf 3342697) (lf 1302559)) (node (lf 8486322021408760414342) (lf 1777753) (lf 136350046027806) (lf 8486322021408760414342)) (node (lf 96768768655502) (lf 9150634525732254580904) (lf 1876046) (lf 96768768655502)))) (node (node (node (lf 10134610055) (lf 1080961229026328744) (lf 7584211051) (lf 15436914790)) (node (lf 47830836387863) (lf 1531963) (lf 136905641238713) (lf 47830836387863)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 136349106503696) (lf 53328528777233)) (node (lf 90068884532266470469812234) (lf 6510338127) (lf 102266258800686) (lf 90068884532266470469812234))) (node (node (lf 1138699) (lf 4094107701) (lf 4722875449008145956912) (lf 136355548954736)) (node (lf 118207768879239) (lf 4094124085) (lf 909407) (lf 118207768879239)) (node (lf 1859747) (lf 53331750412361) (lf 1335324) (lf 1859747)) (node (lf 4094042157) (lf 827491) (lf 12214640694) (lf 4094042157))) (node (node (lf 43433863667727) (lf 279253966913945622) (lf 16443662563) (lf 43433863667727)) (node (lf 7969822190145161576584) (lf 576494841190875184) (lf 3227941) (lf 7969822190145161576584)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 100066161770526) (lf 88859811084653856798556166)) (node (lf 4058562945784431853606) (lf 66528037642343) (lf 133053390143546) (lf 4058562945784431853606))) (node (node (lf 7674638247921714299016) (lf 8120639543) (lf 1990871) (lf 7674638247921714299016)) (node (lf 720663361889681550) (lf 127007083520135) (lf 3219847) (lf 720663361889681550)) (node (lf 3825606697) (lf 53332287348761) (lf 12482723875) (lf 3825606697)) (node (lf 3288719401) (lf 4501501009324950700106) (lf 16241279054) (lf 3288719401))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 129758144512170) (lf 128657222615126)) (node (lf 12013707411) (lf 101717107974297) (lf 1117025763931635894) (lf 12013707411)) (node (lf 1318945) (lf 7047094345) (lf 95667175669776) (lf 1318945)) (node (lf 11342766217) (lf 136903762043081) (lf 1335392) (lf 11342766217))) (node (node (lf 7305658333200028598407) (lf 63225610002451) (lf 7449960527) (lf 16242221170)) (node (lf 30238650327047) (lf 4501284810151336230938) (lf 2007277) (lf 30238650327047)) (node (lf 88521357598865) (lf 15705137290) (lf 100065759117336) (lf 88521357598865)) (node (lf 129205167038635) (lf 576514084926324816) (lf 15369355310) (lf 129205167038635))) (node (node (lf 13624270987) (lf 12148170901) (lf 132506990739664) (lf 13624270987)) (node (lf 118208171532423) (lf 12685107373) (lf 8658034785) (lf 118208171532423)) (node (lf 1417385) (lf 132505178546321) (lf 14362001436) (lf 1417385)) (node (lf 11611234445) (lf 2007269) (lf 133053121708086) (lf 11611234445))) (node (node (lf 96217938927759) (lf 101717107859607) (lf 1099011914909499570) (lf 96217938927759)) (node (lf 102815008776331) (lf 581699) (lf 3178821) (lf 102815008776331)) (node (lf 100616656707719) (lf 14564384979) (lf 10603986974) (lf 100616656707719)) (node (lf 97318524510351) (lf 132506789404841) (lf 15435874371) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 1941613) (lf 827488)) (node (lf 12013756563) (lf 136901614297241) (lf 576527280542253112) (lf 12013756563)) (node (lf 53328528793625) (lf 15638012103) (lf 117657408552976) (lf 53328528793625)) (node (lf 15637815465) (lf 136354006221000) (lf 16107044899) (lf 15637815465))) (node (node (lf 92919001325703) (lf 102816619585683) (lf 7449731119) (lf 131956831289446)) (node (lf 87421443301523) (lf 102816351084699) (lf 1056891) (lf 87421443301523)) (node (lf 319523) (lf 4058707078566841499718) (lf 10201333784) (lf 319523)) (node (lf 129205167022219) (lf 576514084523606048) (lf 133052584837166) (lf 129205167022219))) (node (node (lf 11543879818) (lf 16443187381) (lf 1085497268139327664) (lf 11543879818)) (node (lf 3246879176145877778452) (lf 516143) (lf 1056865) (lf 3246879176145877778452)) (node (lf 1876141) (lf 63227757764691) (lf 15704342556) (lf 1876141)) (node (lf 15906250925) (lf 495453140528185382) (lf 117660227125306) (lf 15906250925))) (node (node (lf 783705509597364358) (lf 12282388631) (lf 16712114357) (lf 783705509597364358)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 3162467) (lf 12550627467)) (node (lf 127005338427527) (lf 14430134423) (lf 128653464518686) (lf 127005338427527)) (node (lf 96768768688294) (lf 132506789159081) (lf 14362001486) (lf 96768768688294)))) (node (node (node (lf 9597689991) (lf 132503030833297) (lf 15906726061) (lf 16107044960)) (node (lf 12080816274) (lf 1116994424628740248) (lf 16712114361) (lf 12080816274)) (node (lf 2214830105) (lf 15638143177) (lf 128652524994576) (lf 2214830105)) (node (lf 58827026571307) (lf 14161633435) (lf 16643981347) (lf 58827026571307))) (node (node (lf 110512261177481) (lf 8929043885775664726162) (lf 4722875450107926216752) (lf 133056611369066)) (node (lf 100615985504407) (lf 846779546229620890) (lf 1007727) (lf 100615985504407)) (node (lf 1368227) (lf 4058707078016750108686) (lf 133051108442136) (lf 1368227)) (node (lf 8633913990596238000266) (lf 1053968771944571042) (lf 12214452278) (lf 8633913990596238000266))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 63228563054643) (lf 43433863553039)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 3350935) (lf 7969714099905612644488)) (node (lf 56628003282983) (lf 16309182611) (lf 10603487262) (lf 56628003282983)) (node (lf 1433647) (lf 15503777959) (lf 126456320278586) (lf 1433647))) (node (node (lf 114909770817679) (lf 3825655861) (lf 2040023) (lf 114909770817679)) (node (lf 88521357615255) (lf 47834058006599) (lf 3244397) (lf 88521357615255)) (node (lf 8486322024707295297670) (lf 53332287348821) (lf 11678277678) (lf 8486322024707295297670)) (node (lf 96218677297294) (lf 1925227) (lf 15435874382) (lf 96218677297294)))) (node (node (node (lf 11208351879) (lf 1080961228892078224) (lf 7584211047) (lf 15704342629)) (node (lf 47832447000599) (lf 67624059232307) (lf 1121530463204868280) (lf 47832447000599)) (node (lf 6509830173) (lf 1663051) (lf 10200776728) (lf 6509830173)) (node (lf 102816082665643) (lf 6510338079) (lf 11677491246) (lf 102816082665643))) (node (node (lf 2885804043) (lf 3825639445) (lf 132507057856721) (lf 136355683172466)) (node (lf 118209782161559) (lf 4094124061) (lf 909375) (lf 118209782161559)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 11677319196) (lf 10773348927599370633250)) (node (lf 3288702989) (lf 860261) (lf 15369420854) (lf 3288702989))) (node (node (lf 87420906365067) (lf 279253966913847318) (lf 16443662515) (lf 87420906365067)) (node (lf 1269787) (lf 576494841190875168) (lf 3309861) (lf 1269787)) (node (lf 88859811120682653817520134) (lf 423386749323591750) (lf 102265185058846) (lf 88859811120682653817520134)) (node (lf 4058562945784431853582) (lf 108807456308923179341512744) (lf 136351925076026) (lf 4058562945784431853582))) (node (node (lf 7674638256168252850316) (lf 66524279136281) (lf 1990839) (lf 7674638256168252850316)) (node (lf 87971601793174) (lf 117661167575174) (lf 83572547584016) (lf 87971601793174)) (node (lf 7046832169) (lf 66526426882121) (lf 12483584058) (lf 7046832169)) (node (lf 3288719377) (lf 4501501009324950700074) (lf 16643981390) (lf 3288719377))))) (node (node (node (node (lf 1204359) (lf 7583703081) (lf 129758144315562) (lf 131955757547606)) (node (lf 10403111059) (lf 136901614297269) (lf 2039929) (lf 10403111059)) (node (lf 2214846493) (lf 7047159881) (lf 100065222246416) (lf 2214846493)) (node (lf 15637749927) (lf 119311441666201) (lf 15436374118) (lf 15637749927))) (node (node (lf 1122313) (lf 102816619602099) (lf 7449960495) (lf 16643981413)) (node (lf 47830836371463) (lf 103916399648939) (lf 2007229) (lf 47830836371463)) (node (lf 10805821592) (lf 7315529805) (lf 102264782405656) (lf 10805821592)) (node (lf 102816082649227) (lf 576514084926324768) (lf 126455514972206) (lf 102816082649227))) (node (node (lf 11476885643) (lf 16443154611) (lf 132506990739632) (lf 11476885643)) (node (lf 118209782210711) (lf 103916332548268) (lf 1056889) (lf 118209782210711)) (node (lf 1482921) (lf 14027391120) (lf 786460) (lf 1482921)) (node (lf 15906218155) (lf 1892455) (lf 136351656640566) (lf 15906218155))) (node (node (lf 96217938911371) (lf 12416639143) (lf 2007157) (lf 96217938911371)) (node (lf 10671579275) (lf 614467) (lf 3293509) (lf 10671579275)) (node (lf 127004935774343) (lf 14564384967) (lf 10604027934) (lf 127004935774343)) (node (lf 97318524477583) (lf 136904835915977) (lf 15704342595) (lf 97318524477583)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 13429720636300764741676) (lf 1876064)) (node (lf 14161240211) (lf 136901614280857) (lf 576527279736946744) (lf 14161240211)) (node (lf 2214846481) (lf 13490512009) (lf 9664462864) (lf 2214846481)) (node (lf 15637881001) (lf 1728715) (lf 16107462768) (lf 15637881001))) (node (node (lf 110511187370119) (lf 133603213631667) (lf 1974385) (lf 133056342933606)) (node (lf 100615582834835) (lf 103366643826858) (lf 1056879) (lf 100615582834835)) (node (lf 352291) (lf 4058644027621966921742) (lf 126454038577176) (lf 352291)) (node (lf 6862972516324592599178) (lf 1859683) (lf 136351119769646) (lf 6862972516324592599178))) (node (node (lf 1171471) (lf 12685058197) (lf 1990771) (lf 1171471)) (node (lf 3246879176145877778440) (lf 516127) (lf 3162371) (lf 3246879176145877778440)) (node (lf 1876149) (lf 63227757748243) (lf 16107044892) (lf 1876149)) (node (lf 15906349229) (lf 495452590436827174) (lf 12483035194) (lf 15906349229))) (node (node (lf 783713206178758790) (lf 12282290327) (lf 1117027414004498612) (lf 783713206178758790)) (node (lf 270233571774644244) (lf 1876169) (lf 3211625) (lf 270233571774644244)) (node (lf 8486322024707362447522) (lf 14430036119) (lf 131951999451166) (lf 8486322024707362447522)) (node (lf 792729753094504590) (lf 136904835670185) (lf 786510) (lf 792729753094504590)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 16175177901) (lf 16241279072)) (node (lf 1237015) (lf 1116994424628641944) (lf 16712016089) (lf 1237015)) (node (lf 53328528777241) (lf 14564270217) (lf 131951059927056) (lf 53328528777241)) (node (lf 58827831894059) (lf 14094516378) (lf 16644333688) (lf 58827831894059))) (node (node (lf 756688309946753158) (lf 1482805) (lf 4722875450107926020144) (lf 136355146301546)) (node (lf 118208171548823) (lf 102816283967642) (lf 1007711) (lf 118208171548823)) (node (lf 1400995) (lf 1712209) (lf 136349643374616) (lf 1400995)) (node (lf 8633913991695749628042) (lf 1089997568963535010) (lf 117659958689846) (lf 8633913991695749628042))) (node (node (lf 25840603750411) (lf 1499191) (lf 549502933931933746) (lf 25840603750411)) (node (lf 7969822190145161576596) (lf 4228243487) (lf 3178789) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 133055269986450) (lf 10940039198) (lf 56628540203047)) (node (lf 26941189316623) (lf 1044962122311188646) (lf 128655343566906) (lf 26941189316623))) (node (node (lf 6493974569610265067656) (lf 3825655849) (lf 2039991) (lf 6493974569610265067656)) (node (lf 88521357615247) (lf 56630687948871) (lf 3252619) (lf 88521357615247)) (node (lf 3825541159) (lf 53332287348809) (lf 12214255651) (lf 3825541159)) (node (lf 1450033) (lf 67627280851019) (lf 15704342606) (lf 1450033)))) (node (node (node (lf 13355835527) (lf 1466419) (lf 7584211023) (lf 15705350250)) (node (lf 30238650327059) (lf 67624059232299) (lf 8255332459) (lf 30238650327059)) (node (lf 2214797329) (lf 58829174317131) (lf 86871619387416) (lf 2214797329)) (node (lf 96218878664843) (lf 6376054863) (lf 11677581358) (lf 96218878664843))) (node (node (lf 9597722763) (lf 7852236853) (lf 132507057856689) (lf 9597722763)) (node (lf 100615985488019) (lf 4094074909) (lf 778303) (lf 100615985488019)) (node (lf 1384611) (lf 53331750412305) (lf 12214255644) (lf 1384611)) (node (lf 7315365933) (lf 1876195) (lf 126456051843126) (lf 7315365933))) (node (node (lf 96216999387275) (lf 279253416822489110) (lf 16309313747) (lf 96216999387275)) (node (lf 32437673631771) (lf 576494841190809632) (lf 3326245) (lf 32437673631771)) (node (lf 100617059377319) (lf 423386749323591702) (lf 10603749406) (lf 100617059377319)) (node (lf 4058562945784431820814) (lf 108807751456828358694338600) (lf 639043) (lf 4058562945784431820814))) (node (node (lf 7674638256168252850312) (lf 8120639541) (lf 1892567) (lf 7674638256168252850312)) (node (lf 87971601793166) (lf 126458200121478) (lf 9663905808) (lf 87971601793166)) (node (lf 7046897705) (lf 66526426882073) (lf 639011) (lf 7046897705)) (node (lf 7583703087) (lf 130307900137643) (lf 14362083414) (lf 7583703087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcf420f839b0659 0x107420f85f48c7f 0x190e18882f08c83 0x191631684210b4d) (w 0x191420e842b0b55 0x191e0fe82e08c8b 0x1862324c157079d 0x14ca325c61107b6)) (q (w 0x193631d86150706 0xbc2327c27b0915 0xb2c2cc4651870e 0xe741d54653859a) (w 0x107426046558226 0xb2c13d82588caf 0xf2e0a983ca8cb3 0x103c26d84f709e9))) (q (q (w 0x136e0d481f4881f 0xaba27ac15703b5 0x7fc17044f7845e 0x197615e854e8cb7) (w 0x197e16482cb0b61 0x198620d84230c59 0x166a331c19703b9 0xeaa332c2cd0592)) (q (w 0x122421c466786f2 0x19ae17083ab0cd3 0x19b609c82310021 0x76a337c0c70205) (w 0xf6c247467183fe 0x70c0e384aa8ce7 0x19de20884448ceb 0xb7a33cc4110805)))) (q (q (q (w 0x2dc07e467b859e 0x16da33ec5590b42 0x19fe07e80b5016e 0x42340c5830021) (w 0x1a0e2cc857900ce 0x1592342c2c905bd 0xe741d44687899a 0xb46168855c8d13)) (q (w 0x42345c4cd0b9d 0x15f4008468d8b0a 0xe6c1cf85fe8d1f 0x17bc1cc85ec8d23) (w 0x1a5607380108d27 0x15e4008469781c6 0x16dc13d860a8af3 0x16dc1bc85c68d33))) (q (q (w 0x9ec30c469b8b72 0x4234fc5b90d3b 0x160c0a846a181ca 0xf1425546a38c02) (w 0x107c2b046a58786 0x135426f46a78ade 0x8f427484d5827a 0xb2c2ad423d85da)) (q (w 0x13a603380fe89bf 0x384354c0ad01f9 0x160e2c186a08d57 0x167a350c0e90205) (w 0x6a40f646ad80ce 0x39403381028d5f 0x1ace16585b48d63 0x4f235ac1a9080d))))) (q (q (q (q (w 0x38c07e440f881e 0x1ae607180108d6f 0x15ca35dc3990751 0x131c30c46bd898e) (w 0x10a42b046bf899a 0x10942b646c18ad6 0xaf42a546c38ac2 0xb342ac46c58baa)) (q (w 0xb3c17046c7859e 0x15d62ba80108d93 0x1b2e2f684290c05 0x15b2366c5810021) (w 0x252367c5710762 0x69c0f846d1848a 0x1b5616b81de8da7 0xfca0b8c13502e1))) (q (q (w 0xfce22484470626 0x1b5e211841d0c65 0x1b6618883150895 0x1b6e2d083790b5d) (w 0x1b762d184270c25 0x97236fc64b0865 0x51c14a46e1813a 0x12c43234295852e)) (q (w 0xdfc2464297897e 0x1b9611182a48dc7 0xe5a373c4470c29 0x8b415846e9864a) (w 0x1bb608e82dc8dd7 0x5ba377c1890431 0x88c22b46f18306 0x1bd610f84568de7)))) (q (q (q (w 0x1bde06280c10021 0x1be6303847b0c71 0x1bee23f847b0c5d 0x1bec30184790c11) (w 0x21c06286948df7 0xac234ac10101fe 0x78237ec2410492 0x65c0f046ff8326)) (q (w 0x6ca380c4bf0976 0xac415b87038386 0xadc02187028e0b 0x13e426747038562) (w 0x4f400184d70e0f 0x6660ca81990e13 0x38c385c3530dd1 0x19c034868d0e1b))) (q (q (w 0x1c3e2f785a30d22 0x167c034870d0d99 0xe2356c5610d5a 0x11fc3054039862e) (w 0x11d4301470d8c62 0x18da386c70d08e6 0x11d4304471184f6 0x11ec305471388e2)) (q (w 0x1c5e389863d0e2b 0x1c662db847d0c11 0x1c64241847b0b89 0x134426780028e33) (w 0x134610f825e899f 0x97c13e82230e2d 0x38c346471b84ba 0x1c7e13c86e08e3b)))))) (q (q (q (q (q (w 0x7d40f981c10369 0xac415c82dc8e43 0x1c960fb82e08e47 0x1c9e09a813703e9) (w 0x9ec29b47218e42 0x4d40b7472984f2 0x1cae13d859882df 0x1cb630b839b0bf5)) (q (w 0x1cbe2dc839b0b69 0x1cc630c839b0bf9 0x782399c15704b9 0xeda39ac59f02ae) (w 0x101239bc13b077e 0xadc2e746ff8dfe 0x102a39cc21f0446 0x16e239dc0470092))) (q (q (w 0x11ec30b84830e72 0xd1a39ec2590e73 0x1cfe22384490626 0x1d0602180450815) (w 0x10ea348c6910d25 0x142c2cf82010686 0xe6c258806100d2 0x494394865a8403)) (q (w 0x12fc258859f00da 0x9ec170443b820a 0x10ce1a184328d27 0x80421d80650a16) (w 0x103420885f907b6 0x11d425d84b1080a 0x80623f839b0bea 0xd0c21dc2090871)))) (q (q (q (w 0x142c39f85f907b6 0x12ec258806503ca 0x12fc25d87350736 0x11d439884830e5e) (w 0x13c23f839b0bea 0x3f410083ff0326 0xe6c2c086f70206 0x1cbc191847f0e6e)) (q (w 0x11ec23a87310906 0x104420242018d22 0x1d0e0ab82588e6b 0x1b7a3a2c4bf0b46) (w 0x103420886150682 0xcba36fc4bb0962 0x1b7c22286150682 0xdc4179830d0612))) (q (q (w 0xd4c178812b070e 0xa5c2d180690d1a 0x183c18e84bb0a1e 0x40c027847f0bde) (w 0x1bdc07e869d020a 0x1cbc23a83230b0a 0xa5e10086910906 0xcbe25f84bb0dfd)) (q (w 0x55c19783ff0e79 0x1a7414b80650b46 0x184437b8103009e 0xc8c39782010b0a) (w 0x1cdc23a8483097e 0x806348847f08f6 0xa5e1cd839d0ac1 0xa5c2f783a30ac9))))) (q (q (q (q (w 0x9f4328852c852f 0x1a400f874506e2 0x184423a86190c1e 0xe542c286f708fe) (w 0x88c02480e30d1a 0xa5c10080e90b9e 0x11ec30b84830b72 0x64c0fa432f8d22)) (q (w 0x1cf615e82dc8dff 0x1a743a2c4bf0962 0x151c1978695020a 0x16e423a80e90b9e) (w 0x1a4410085850906 0x54c12c432f852e 0x1d260d481f08e8f 0x14a400a865101b5))) (q (q (w 0x17cc071827d0022 0x1bdc080872f0e62 0x12434884750906 0xcbc1cd82970402) (w 0x88c12c474b84e6 0x1a43a1859e8e9b 0x38c2e580110446 0x1cbc39685f501d2)) (q (w 0x120c25f874b0202 0x160437b847f08f6 0x804024832f0736 0x150a3a1c2970d22) (w 0xe6c07485cb0e8a 0x8043a18105065e 0xd0c21c4201852e 0x9ec398432f87b6)))) (q (q (q (w 0x120c23a82010e5e 0xf6c21942018d22 0x11dc23a85b68867 0x6bc03480108e87) (w 0x1bdc07e80e901c6 0x4dc20a86950086 0x11fc39b840b0806 0x88c22c469588f6)) (q (w 0x11cc23883b68def 0x11f424083b68e8b 0xbe434b83968e97 0x10cc285469786d6) (w 0x12c42f785f50bf2 0x1b7c28744338976 0x78c03d84330736 0xdc41888317004a))) (q (q (w 0x3d402681af0022 0xe5c07380e901c6 0x105420684750e62 0xf0c17886970822) (w 0x1cdc20581370806 0x3d6100847b08fe 0x3d41c8836d0205 0xfc40a3823481eb)) (q (w 0xd240d7831b0562 0xbc40308069002a 0xd941a984a90022 0xf0c20a841106d6) (w 0x100c1cb81370086 0x3d439b80f70816 0x120c23a847f08f6 0xe5a07ac2010d22))))))) (q (q (q (q (q (q (w 0xa5a1b5c0eb06a6 0x1a5434840f581ea 0x3d607a8201052e 0x77a100c08b01f9) (w 0x2c41b8443382ae 0x88c12d44b18ca2 0x1a560ab87008977 0x1c0c15982c30469)) (q (w 0x70c0e481f08dbf 0x1d3e0c081f08e03 0x7d40c0802102e5 0x11c0fa475183e2) (w 0x55c2d187538e42 0x1a5c178475582a6 0x16162c2860f0d2f 0xe6c2c085f30d2d))) (q (q (w 0xc922c0c2970b0a 0x1a5e024858581ea 0xa5c1b781030b02 0x4439385748b03) (w 0x1d66241872e8eaf 0x14a42cf827d0e65 0x12fc1cd87310bea 0x1d6405b809708ea)) (q (w 0x304008804b0ea2 0xa5c34b8103018a 0x96a399c48308fe 0x12c39987390d3a) (w 0x25c23a84bf0022 0xa5c08180c50182 0x1c6a399c6970eb2 0xadc2ba857d02ae)))) (q (q (q (w 0x4e42c387270a42 0x1d64399800d026e 0x25c06080b7018a 0xa5c25f86970206) (w 0xe5a34bc47f06b6 0x1b3238dc10306da 0x92399c68d0736 0x14a418b827d0e8e)) (q (w 0x12fc1b8865105e2 0x1ce6111839b0be6 0x88c39c834b08b1 0x17dc2fa85cb0762) (w 0x11fc07a84b70736 0x11d439884830e5e 0x314074847b0e5a 0x1c6c07380e30e66))) (q (q (w 0x11662c08697052e 0x173c111875504b1 0x3a422c86110d3a 0x1a5c397872d0e36) (w 0x120c14b80f5097e 0x1a4423d847f08ea 0x16061f1844488b3 0xb7a1d6c3430759)) (q (w 0xe6c2fa46978572 0x244374469d8c22 0x11ec24186de8e5b 0x172c1cd85ce8dbf) (w 0x1cce07482b68e63 0x15f614b81390afa 0x3d439880e90dbd 0x15f62be8459052e))))) (q (q (q (q (w 0x1b7e309839b0bed 0x1612398c40d0889 0x1a441a983970016 0x8d22c2c29701c6) (w 0x6cc07487030296 0x120c09b8043036e 0x1a5434e41b788f6 0x1cbc23f804f0dbe)) (q (w 0x11640db857d0906 0x16140ea80f5052e 0xe6c35641b78d22 0x3d434881b70e1e) (w 0x3d622c829701e6 0x1a3a0dbc3d90791 0x4dc382429781c6 0x7f428b4459856e))) (q (q (w 0x15f60ea81ff0b56 0x40a2c2c4670915 0x52c10e469181c6 0x1a761ec81908d2b) (w 0x7d2356c3db0869 0xc8c1cb46df8356 0x148629080108e07 0xbb4001870709c9)) (q (w 0x4fe09f801089cb 0xada382c05d01fd 0xd0421b4707845e 0xed61df83b48e1f) (w 0x1cbe0a4803505e1 0x1a1239cc3430755 0x1c0c2d44747857a 0x12b416e4703893e)))) (q (q (q (w 0xdec1d347558972 0xd7a3acc4b7095a 0x11fc1db44b7896e 0x131c16e43b788f6) (w 0x1d7607482b08eb7 0xada3afc4cb0981 0xf6422547618802 0xa0c170848f03ee)) (q (w 0x91c12882ae8ec7 0x1d9619f83aa84a3 0x1d9e1ed8383091d 0x1da604d837b06c1) (w 0x13023a7c74f03e9 0xa0c247476b885a 0x1dbe32284c08edb 0xd823b8c1250201))) (q (q (w 0xcfc1984773813a 0x2a41b0477580a6 0x1de619d83aa8eef 0xd823bdc18102e1) (w 0x10a4260477d85ee 0x2f4291477f8b4e 0x1e0e13e825a8f03 0xe923c2c121074d)) (q (w 0xcf421b4787866e 0x1e2e04d83608f13 0xea23c6c2f706b9 0xdec3c2478f8212) (w 0x1e4e19e83a48f23 0xbb23cac1210755 0x45416e42ed89ce 0xf3c0bc83e089cf)))))) (q (q (q (q (q (w 0x14c19847978792 0x1e6e02983328f33 0x18fa3cec0ed072d 0xbdc1e4479f85ee) (w 0x1cac14187808f43 0x1b1c07486648e57 0x1e3e3c7853c8f03 0x1e8e15381c3035d)) (q (w 0xb823d2c2830eb5 0x21436847a784f2 0xed609d83b48da3 0x11ba0bac13502e9) (w 0x4ec1dc446f878a 0x8d609c82348773 0x6c20d7c137035d 0x4dc0da41b1826e))) (q (q (w 0x6ce09b81b2836b 0x8ca0b9c13502e5 0xf0c20c42338272 0xfc61e083f08833) (w 0x1d12378c1350de1 0x4ec3a547458276 0xede09d83b68e97 0xf723d1c1390f45)) (q (w 0x133432a43dd877a 0x66e097819a8cab 0xf821efc3bd07bd 0x4b40ae43e1877a) (w 0x56e096815a82bb 0x1b7a099c1330765 0x1c9c3a843b380ce 0x1ae62cb86b88dbf)))) (q (q (q (w 0x662393c4c90e71 0xb5412d4199825e 0x1d461cc83608e73 0xeaa3d4c4cd074d) (w 0xe8c3b247ab8736 0xe761ce87688f5b 0x1d9a3b4c3a30f35 0xdec3b94767898a)) (q (w 0x19ae263866a8ee7 0xa1d6c4c90759 0x135c09e400389a6 0x135e26c813c89a7) (w 0x13b209ec4dd0279 0x13e427044d989f2 0x138627c84e289bb 0xa26bc4fb09ad))) (q (q (w 0x13ac176400389d6 0x4d609a801085db 0x420a1c1430021 0x4dc008413b8276) (w 0x4e609c8010826f 0x420a0c1410021 0x161c00844e38aae 0x13b62c9801089d7)) (q (w 0x4227cc58f0021 0x165c00844fb8a76 0x155e2c580108a77 0x542008c5030021) (w 0x340a840098012 0x3e0078150801b 0x4ce1dd82eb0265 0x1eb20a8c3bf0771))))) (q (q (q (q (w 0xe843bb43b98222 0x3400481388777 0x161e21184c08a07 0x11622c5c0470365) (w 0x1ce22c7c00b011e 0x109426045938152 0x1dde14182dc8b2f 0x6ca3ccc3410f31)) (q (w 0x1c94224479b8086 0x3c00485748f5b 0x2fc2ba47af801a 0x103420147b18186) (w 0x1ed600e81348f67 0x13c23dbc41f0981 0x11fc2d342ed85da 0xf72278c4c10852))) (q (q (w 0x4021eec4d709de 0x127c26047b980c2 0x12c405d85748f77 0x1ef606181008963) (w 0x1eba3dfc413088d 0x4743d447af8b4a 0x1e4e3c985aa8f83 0x1112398c3d90e61)) (q (w 0x111a3e1c30d0612 0x362189c4490626 0x7dc34247c584a6 0x1f2636d83aa8f8f) (w 0xbc41f187870ced 0x10a421285a70b52 0x13043db85ab0b4a 0x135626a84f28f0f)))) (q (q (q (w 0x13c63c384f10db5 0x1f0c258c4b106e1 0xc8c1c785a505e2 0x104423f87370806) (w 0x1e1e01d84ce89e7 0x12842cd80ed0e05 0x1f2e123846e8e07 0x14f23e6c33d0755)) (q (w 0x8d23e7c6db0f82 0x1f4e15987d18486 0x11ec2d647d5856e 0x4743d647d78942) (w 0x19dc18a83710e56 0x1cae20887c3066e 0x1f6618883150ced 0x127c2d4872b0749))) (q (q (w 0x11fc39b472b8b5a 0x16bc395838f0806 0x169417884110a7a 0x13c42d6849f0b52) (w 0x13cc29183830f9e 0x16a43e785af0fb2 0x13c42d682f1093e 0x169425844f38b4a)) (q (w 0xe5c18e863e8963 0xbcc17c857501d6 0xdcc1c185230962 0x12c62d587030f26) (w 0xea408281090cf9 0xe443c983830a46 0x13cc2d5833d0962 0x16942d682f10a7a)))))))) (q (q (q (q (q (q (q (w 0x1f3c3eb859b06b6 0x1d9a258c5af09e2 0x11ec25844f184fa 0x2442c744b18f9e) (w 0x168a2c7c35709e7 0x11cc3bf44b18962 0xcf41d4467d8962 0x16ac1f486768e07)) (q (w 0x148a395c337067a 0x30405685a106f6 0x3fc00d805d0aea 0x41408d850501fa) (w 0x1cac29e83a9074a 0x166c2d480e905e2 0x156433e84a1093e 0x168c2d684b10b4a))) (q (q (w 0xd3c0508362874b 0x14f61c282f0869f 0x1e3a2acc38b05e1 0x1e7a2cdc2f10e56) (w 0x23411a472b863a 0x166a3bfc2af0566 0x16a41d285a30b4a 0x12c42d6867d093e)) (q (w 0x166e18e87b2874b 0x1ea22d2c1c10431 0xdec3ca45a98242 0x1e3e20b84aa8cfb) (w 0xe9625884710749 0xe5a258c7d90719 0xbc23c9c35501d6 0x8c415b47958fb2)))) (q (q (q (w 0x1f3e39385048f67 0x167a3ebc0bf01f9 0x11ac25543a5874a 0x168c26683a48fb3) (w 0x1f6e05a8100874b 0x1f762e084250b69 0x8f23efc1a70565 0x5ec0de832906b2)) (q (w 0x772077c0f101de 0xa0c2e340f18326 0x6f60d482b682f7 0xada11ec047026d) (w 0x7fc16f4329835a 0x7e40fd84d286b3 0x7e40fd813c8fc3 0x1f8e0748396827b))) (q (q (w 0xacc3f2c243056d 0x3c00685788fcf 0xcfc28347e98b7a 0x107c33b85c28fd7) (w 0xc5421285c10622 0x243f443158b6a 0x16fc21485b48fd3 0x170c20f85b48fdb)) (q (w 0x1fc603181f28fdf 0xc562de831505e1 0xaca3f9c21303e1 0x2b408147f58352) (w 0x5cc0fa47f781c6 0x84c0f947f98e9e 0xed423284848ff7 0x1ffe19f87aa8ffb))))) (q (q (q (q (w 0x200607280e10af1 0x1fa2401c2130db1 0x8c415847e98b7a 0xdec3a185c6900b) (w 0xf540b948078706 0x20260b181ec87ab 0x202e159808d055d 0x1faa406c1c90891)) (q (w 0x1fae2cc85b500ca 0xff215ac4a90569 0x91c11a480f881a 0x22400d81389023) (w 0x51410683f29027 0x7d413482b6902b 0x20660448138902f 0x1ada40dc3b1079d))) (q (q (w 0x6e438446b78182 0x207e0d387d4903b 0x208609b813503e9 0x7f43a3c1190e8d) (w 0x1c76073871c9047 0x1c22412c0e701fd 0x134a384c15902aa 0x7fc3d3482789c2)) (q (w 0xf360ab83cc9053 0x101a415c1ff03b9 0x22c081482d81e2 0xd5c3ce482f81c6) (w 0x1400580c89063 0x20d60ab86109067 0x111241bc04f0205 0xd0421d483987d2)))) (q (q (q (w 0x140221dc41f0996 0x142a41dc05500b6 0x14641d856100a2 0x16e241dc3410871) (w 0x13243e64835906a 0x20f60ff86d48f9b 0x153a41fc0a906bd 0x21062ec856f01be)) (q (w 0x13b2209c4130809 0x210e312800d0012 0x174c00680090d1d 0x211e0348100908b) (w 0xb442ad48498166 0x1aa607186a885a3 0x2409b813503d9 0x202c271484b801a))) (q (q (w 0x7c40f6801d0082 0x1ed2426c19d0566 0x1ed60f881ed0082 0xacc0ce880b033a) (w 0x3c422484f833a 0x214e07282b290a3 0x212a42ac80b0f69 0x2154159484b801e)) (q (w 0x137e16784de90ab 0x15a4004800d09c5 0x12aa42bc569001e 0x98c157485988de) (w 0x15740e081c910b7 0x99c0f6485d90ae 0x157442b819d10ba 0xa2414286c70592)))))) (q (q (q (q (q (w 0x1c02133c2cf09be 0x384081485d80d2 0x1a40a1485f815a 0x1a409b486180ce) (w 0x8340f681f3033e 0x218e19f83a8833f 0xaba432c091072d 0x60c0f648678492)) (q (w 0x105442c48698312 0x4943dc486b858a 0x199e19f866690db 0xcca437c2c50efd) (w 0x173c2e582f7067e 0x12f42e685d50a12 0xeb43114871897e 0x14443078379088e))) (q (q (w 0x1a8c1e083c30c52 0xadc0ce81e5001e 0x414240848310e2 0xeb6081804f01fa) (w 0x1ebc37581c3056d 0x3f409283ad0cca 0xb34164826704c6 0xeb6144828d050a)) (q (w 0x1012288c4171029 0x1a40814815882a 0x67438082b290e3 0x1a04333868c90e7) (w 0x4407e8483020a 0x19c03286cd0a76 0x12fc259810300d2 0xeb61d6828d04ce)))) (q (q (q (w 0x120c25f84b30f91 0x167c2d1833f020a 0xa3407e81250a0a 0xeb61d682cd04ce) (w 0x1fa42df818f07ad 0x6740f482f702a2 0xd4c15b85b70352 0xc741cb87930122)) (q (w 0x12f4199833105e6 0x1a0c37e804f097e 0x40c03486b30fd6 0x16c432982cd04ce) (w 0x16e416482cb075a 0x3fa1a9c2cb075a 0x2cc05680d10d06 0xb341338353016a))) (q (q (w 0x90443340d18596 0xeb607485b086a7 0x34416582c904ce 0xcfc1a185f88ccf) (w 0x1e4e0b481f48d67 0x38434647c98cce 0x1422433c5cf01ca 0x17742ec85d5065e)) (q (w 0xcbe16484bd0966 0x9840b58867055e 0x1c040fb820d0416 0xb243e481f103ea) (w 0x99c333828d01a2 0x99c07180d08f93 0x1f2403480670282 0x1e0406847c984ce))))) (q (q (q (q (w 0x174c00747818f92 0x3a442247c981c2 0xb243c087c98f92 0x199c144828501a2) (w 0xb243e4478184ce 0x11f423786748f93 0xa1414682890f92 0x1e0413380d10cce)) (q (w 0x12fc259876481a3 0xa363b385d884cf 0x6d2333c411088d 0x120c32f4765808e) (w 0x19403380108f03 0x11d414a47c980d2 0x7a415b429581a2 0x219e0628870908b))) (q (q (w 0x3a4433870b026d 0xa52385c1a9034e 0xb343d742958906 0x21d607482b28f5f) (w 0x21de37e82350561 0x39407f80430565 0x21ee11a82b690f3 0x21f62db82d30b41)) (q (w 0x204e07f88130561 0x8d243fc4690955 0xbdc2da488188e2 0x204e43c88129107) (w 0xada43cc2c3055d 0xb2c3f448858272 0x221e0d4840a8fd3 0x1c3a3fec4790ff9)))) (q (q (q (w 0x1ba2387c4bd0966 0xed2100c00b0402 0x202c23281a908f2 0x12aa047c805011e) (w 0x222612688058832 0x222e00d802103e5 0x2236108820d10ad 0x73e0e781cd1099)) (q (w 0x104a426c5690e95 0x108421c41a18342 0x22460c48446911f 0x224e0f980430369) (w 0x6240c1814510d2 0x85410b88568307 0x48c26683a8912b 0x11b416184aa912f))) (q (q (w 0x226e1f482f09133 0x19f244ec5690896 0xa3c2b1851f099a 0x127407a856508ea) (w 0x15a419b843d0c86 0x147c2668790887b 0x16a233ec0f5051e 0x156428f879181ea)) (q (w 0x19f424e889f86e6 0x11b42b484750ac6 0x227421f867d8aca 0x10f62368899087a) (w 0x112c25281890939 0x227a44ec3eb088a 0x140244fc5650ad2 0x225e19b8895112e))))))) (q (q (q (q (q (q (w 0xa4428f837b0f21 0x225c22384a5093a 0x11d42b1889f113a 0x1e461f580f50aca) (w 0x215a22bc6cf08ad 0x10f621e87918f22 0x6ba22bc4570ae1 0x100c333804b111a)) (q (w 0x88c22b8411080a 0x1d14239855b0ad6 0xfac0a3856908ee 0x11a42b884a108ce) (w 0x15b222bc43d0aba 0x199c25084cd0b0e 0x11c42b581890ae2 0x157422b8473093a))) (q (q (w 0x10f41f5847705a2 0x12ea22bc56501ea 0x158c2b8851f013a 0x9cc147855b05a2) (w 0x127423b847508e2 0x12aa168c46d0aba 0x15a417844698822 0x115c42b82d107d2)) (q (w 0x1e42168c497087a 0xbc2168c2d10cfa 0xe0c3c2443d868a 0xb442b985650d7a) (w 0x1b6c2d144578a3e 0x17741bf85268cfb 0x16bc1bf85a08d7b 0x166429184770906)))) (q (q (q (w 0x1494241852a8db7 0xde41bf852c8f0b 0x14dc1bd86188f23 0xe0c29545378f22) (w 0x1e4629b860b0bfe 0x14c244bc4830d01 0x7b21bdc61306f6 0x12f41e5489d8086)) (q (w 0x15cc1bc85628797 0x7ca44fc4770906 0x11e42b8489d913a 0x6340c381f29143) (w 0x228e1048436830f 0x2fc11688450205 0x1b4e03386d2908b 0x4d2452c0e50205))) (q (q (w 0x2296452810301c2 0xac415981a71031 0x22a616585b6914f 0x16d2455c1a904a1) (w 0x223a456c5c3067a 0x16c2da48af8992 0x95623382549163 0xb7a331c4270cc5)) (q (w 0x15e2459c2bd023a 0x1d1245ac0ad0166 0xefc3a54745877e 0xede1df83b68e97) (w 0x22d21eac02307a9 0x3c28148b5816a 0x20fe1d0883e8a07 0x1442436c0b310d9))))) (q (q (q (q (w 0xe841a74511829a 0x13262648702869f 0x20ea381c14b10d5 0xe643b9483b883e) (w 0x1dce16588288733 0x802414c2cd1055 0xe8c3cc420181c6 0x1dde26287768f33)) (q (w 0x1e9a415c2cd03b9 0x4b438447a78596 0xe861d0878a8e13 0xeaa3c5c4231035) (w 0xb3432d481b898a 0x22de26387ac90d7 0x13223b1c4c70ec5 0x8c404744c98736))) (q (q (w 0x1f361cd87cc811f 0x1dca40fc00b103d 0x107c3cc47738996 0x1dde09087768f33) (w 0x1062435c4cb10d5 0x11743e548b9838e 0x21462e988508f97 0x111a45dc4110891)) (q (w 0x5c21e0c3c10786 0x1eaa45ec1470902 0x12fc3be48bf867a 0x230623e86388efb) (w 0x6ba461c0b501f9 0x6be20284030096 0x20821efc4d507bd 0x17ba26ac0bf0186)))) (q (q (q (w 0x2182462c50f0682 0x3c41048c78402 0x5a406182709193 0x34007853a9197) (w 0x1aa466c6290012 0x57c13848cf8082 0x234e04382b091a3 0x1e3a46ac58b0561)) (q (w 0xdfc3be48d788de 0x2366405853a8efb 0x24006800f0275 0x89c28148db877e) (w 0x237e007813491bb 0x238628c83410bf5 0x1e82471c3d90939 0x12f42b1856b0d9e))) (q (q (w 0xabc40588808f43 0x3ac43282b09103 0x23960d4885490cb 0x1e72473c11d0751) (w 0x18c0fa48e98646 0x7cc10788dc91d7 0x2e40b4806304e2 0x73c426840491db)) (q (w 0x73e164855d0352 0x1402426c88d0d8d 0x104271483b9076 0x1c3a477c01b010e) (w 0x1b1c108856f03ee 0x15ba387c561081a 0x12cc24783db08ae 0x15cc0688273097e)))))) (q (q (q (q (q (w 0x15cc1bf84810ad6 0x158c068851f08ee 0xb242ae819d0906 0x222222bc4df0d8e) (w 0x21a436344bf8296 0x11dc22b83530532 0x344164855d09be 0x1bd637a82ae88af)) (q (w 0x2012444c2c510ad 0x22340f648f188de 0x23ce04382b6911b 0x222247ac47709bd) (w 0x9c4444c15f0586 0x115c40582b7010e 0xb242ae84df045a 0x222436348f78d8e))) (q (q (w 0x222626f82c90aba 0x215c107801b119d 0xb0c16287b503ea 0x23dc164855d0d8e) (w 0x137c22b888904e2 0x2226164855d056e 0x136a467c40d0869 0x20ec2b048f98e82)) (q (w 0x15ac0fb820f07b6 0x22342b7848103da 0x15a416288dd02be 0x89c47a85730966) (w 0xb242ae888909be 0x73442c483b8d8e 0x1c3c280488991e2 0x237420287b5041e)))) (q (q (q (w 0x23dc26f8569039e 0x20ec164855d0566 0x120426f41cf8d8e 0x73c44487b48e1f) (w 0x10bc363870f0e6e 0xabc11382b311ee 0x137c41d88f509ee 0x1b1a0e7c2c90aba)) (q (w 0x73c2b7884d0f6a 0x20ec15782b3044e 0x137c164855d11ee 0x6a40ce88f0839f) (w 0x11dc0e782c90aba 0x540c8470f89be 0x138c387884d03e6 0x89c11688dd04d6))) (q (q (w 0x67426f84570ad2 0xb242ae81cf034e 0x223647782709077 0x215c426815f03e6) (w 0x73c0ce84df08ae 0x2232426c2c90aba 0x73c26f845703d2 0x12340498254911b)) (q (w 0xa0c1bf811f019a 0x2e4109851f0a02 0x5a413881f3012e 0x1b1c26f84570966) (w 0x24c07584e28127 0x22340e781a7109a 0x1b1c164855d0562 0x147c14186e28127))))) (q (q (q (q (w 0x21c10e84e311da 0x119c1e5827103e6 0x1c3c1ed8147100a 0xac444680930ade) (w 0x115c25985691076 0x11dc2b981a7033a 0x15ac36784830ac6 0x1b1c0d484df0902)) (q (w 0x24e0e782c90aba 0x24c1ec87a10ac1 0x6a426f84810906 0x73c164855d0d8e) (w 0xb8c08a85388127 0x7dc28f8283019b 0x11dc44580b90ae6 0x115c259816904e2))) (q (q (w 0xa9c15c86c709be 0xb242ae81cf0126 0xae425980cc843b 0x11dc2b9828303ee) (w 0x2bc0f9851f09be 0x874271809304de 0xb242ae86c7034e 0x215a066c4df039e)) (q (w 0x15740ce815f0586 0x95626f81cf0592 0x33c24780270d39 0xb0c29c8857022a) (w 0x147c0f2828306fe 0x9c404b80af019a 0x12cc23b857304aa 0xa9c0ce84df08ae)))) (q (q (q (w 0x69c10e84e30126 0x73c164855d0d8e 0x11f426f84830ac6 0x3ac3da402789be) (w 0x33617b85608127 0xac2067c27d0dc1 0xae443a41cf8586 0x242ab421d8326)) (q (w 0x95630f800f001a 0x4da137c19d1015 0x1b32171c00f0012 0x17cc007800d0012) (w 0x17d40ab85b48797 0x10ac213862a88af 0x1406164866289bf 0x12b424f83a70c2d))) (q (q (w 0x156424e456981ea 0xbb617683e08cc7 0xe721f0c4a10dc9 0x55c3a6439d85ee) (w 0x1542fd469d85a6 0x128424f85d68d9f 0x2a404c852a8dc3 0x1c3e26284c08dcb)) (q (w 0x3400780090d19 0x1d36164874c8f43 0x1b94292809b0b6d 0x1b9630787a08137) (w 0x34007800909d5 0x3c421461b8c36 0x171c0ab86308f43 0x210e07a84c09077))))))))) (q (q (q (q (q (q (q (q (w 0xcd2426c3a30669 0xcd621582f700b6 0x207242bc0a904b9 0x20760ef81db007a) (w 0x2052152c2c90549 0xbdc4264815834a 0x23b623686be911b 0x1b52477c05b0bdd)) (q (w 0x130247ac42d00b6 0xb3c01348f78856 0x10b421385f691f7 0x86e0c4821a91fb) (w 0xcca3f9c0650fe5 0x7ca47fc2f70852 0x204c07e490182c2 0xf601e819a9027))) (q (q (w 0x77a481c3230815 0x1de201ec1db007a 0x1a6416e43818702 0x4e009815a8ef3) (w 0x3fa0adc6ff07f9 0x6ac0f846ff80ca 0x241e0f488a4920b 0xd542328401072d)) (q (w 0x1de623887789213 0x1a8a485c2c905b9 0x1302486c211041a 0xb24421490f8592) (w 0x244e23886989223 0x199a052c0a5099d 0xc4c17844cf87ca 0x245e26582e0922b)))) (q (q (q (w 0x134a48cc4cd1165 0x13342ff491b89ba 0x247e0a9874c923b 0x17fa1f0c2c907c1) (w 0x112419b80f511ce 0x128432b48e78a8a 0x121c16487130e1a 0xb2445985fe8caf)) (q (w 0x22ce0fb85cd0a8a 0xaf416486ed0bfd 0x1bb634c85cd0a8a 0x128420885870c09) (w 0x181c389870d11ce 0x22cc2e682c90cae 0x247407a86ed090e 0x195e20f84368b0f))) (q (q (w 0xbc2376c4a10c11 0x7643a6470d8db2 0xa8e16482a28e9b 0x180a052c09f0149) (w 0x133448848b391ee 0x23de48785cc91cf 0x101a487c09b0ac5 0x1b2a490c1c1039a)) (q (w 0x12aa491c5870902 0x23da126c24d0492 0x173449187190942 0x17fc26680f504ae) (w 0x2bc34048f78b0e 0x249601980d89247 0x112a2c0c3450b01 0x2012493c3e3068a))))) (q (q (q (q (w 0xf6c447492988da 0x24b602289209257 0x198633086d70c55 0x17ea36bc27b05b9) (w 0x14fa497c635084a 0x87c32c493184f6 0x24d60a984d09267 0x1ea49bc1fd0d25)) (q (w 0xba41b14939866e 0x1324319493b85ca 0x24fe17b8648927b 0x1d42475c1a911d5) (w 0x7b21bbc2f506ee 0x24d60d482b7126a 0x2506212841b0bf1 0x1acc285833d0a2d))) (q (q (w 0x251621585f49287 0x1dac4a24947885a 0x9e43aa49458982 0x252e10b844a9293) (w 0x25360ce820b03e1 0x253e2da87cd0b85 0x1492458c8b10ab5 0x147a0bdc72902f6)) (q (w 0x25461ad809b013a 0x148a209c1a50825 0x341714523859a 0xc414880d885c7) (w 0xb1416186e492a7 0x10ce215843292ab 0x140a4abc27b0b25 0x196a4acc215042e)))) (q (q (q (w 0x3c4157465b84f6 0x17dc24f85fa81e3 0x235646a82ae92b7 0x1e223d0c6250f41) (w 0x10842fc478983fe 0x9ec283495d885a 0xb7c16e81fd0a36 0x12c1ff832492bf)) (q (w 0x258e24f863892c3 0x187a4b2c323080d 0xb342d14967893e 0x15d6166857492d3) (w 0xf32041c0830129 0x22842b543cd85ee 0x44c26686c89143 0x3446e81ce92d7))) (q (q (w 0x3b407586cc92db 0x25c60c9882a92df 0x74a123c2470a05 0x12842fd41d38572) (w 0x25d60ab88f492e7 0x196a4bbc83b11e9 0x55c32c465b898e 0x15c24bdc56b12f3)) (q (w 0x48c27f497d893e 0x2bc27144ff823a 0x9ec1bc848e92ff 0x13643f04981899a) (w 0x24c6498855289b3 0x260e2da827b0bf9 0x13e24c2c2cd05bd 0x261e0068009001e)))))) (q (q (q (q (q (w 0xaba4c4c11d0a85 0xebc37944d189a2 0x5641a684e49317 0xd74190831f0676) (w 0xcd447f834f0f16 0xb8a0acc2f706f2 0x128c12a431f8382 0x128c31a433590a2)) (q (w 0x181219dc6e10bb6 0xeea1a6c609093e 0x17da1a7c37905ee 0x1d42272c5cb0946) (w 0x18da3c5c2f706f2 0x15724c6c5dd0946 0x17024c7c56d0946 0x15724c8c5b10946))) (q (q (w 0x15c24c9c5cb00b6 0xc743cc49958942 0x2666191813e932f 0x147a4cdc1210a65) (w 0x261a4cec1130242 0xbdc31649878c46 0x25f64be856c933f 0x268629383830bb9)) (q (w 0x268e31984a30bb1 0x6ba1d0c2f70741 0x128c31541af8822 0xcfc28c49a58baa) (w 0x11dc30549a78bf6 0x6b420549a98906 0x3400488de9357 0x177414685d491bf)))) (q (q (q (w 0x26b63b585f8851b 0x17324d7c24501b1 0xdec30249b18dda 0x26ce02e882486f7) (w 0x149a3dcc0c30f71 0x38c3eb428d851a 0x146c02a85fc936b 0x1b3e3678518936f)) (q (w 0x20a0e8c1d10099 0x95c4a8408384a6 0xe7e1cf88fe84a7 0x234a25fc249097d) (w 0xe6c1c040898112 0xe6e26186ac8703 0x24fa323c2cd0c8d 0xf041f946ad8852))) (q (q (w 0xf7e1de83de87e7 0x2112469c14b11ad 0x10b43c4484581c2 0x235e16689368f13) (w 0xf32219c2d30865 0xb4c32d43cd8852 0x23fe262848c8cb7 0xb6a49bc42d03b9)) (q (w 0xb2c34942db859a 0x254616981e0927f 0x97a3b5c3a30ed5 0xe8c3db49b985a6) (w 0x1ede16a88568747 0xe0225dc2c90975 0x10741cd4381898a 0x1e2626587888737))))) (q (q (q (q (w 0x246242bc4c711ad 0x131c49f48d78592 0x1c361e0870c9233 0x20c23b5c2d70ed5) (w 0x2fc09b493f808a 0xd5c37449bb8186 0x26fe0e0879a937b 0x6c49f89bb1109)) (q (w 0x3a407f80fd0fae 0x71e0e382e29383 0x6ca4e1c14f05e1 0x2c49f49c58382) (w 0x336066856a938f 0x149a4e4c4a10a11 0x273629a89cb8942 0x273e29884a30a4d))) (q (q (w 0x17324e8c055073d 0x22f413846bd8d7a 0xcdc1cf48bd8486 0x27561a0839e93a7) (w 0x14c249dc93b0bc1 0x1aba4ebc60506fe 0x8b409c49d982be 0x142439385ce93b7)) (q (w 0x173a4eec2c90bb2 0x17e22e6c5cd06f2 0x1906320862d0852 0x277e30884290bdd) (w 0x7b24f0c4250be9 0xde437248939126 0x15724f1c6a3119a 0x12843d04995932a)))) (q (q (q (w 0x12842ea485190a2 0x185a4f3c62f13cb 0x17624f4c5cf0942 0x27b631c89eb8942) (w 0x18ec30383790c29 0x27c625085dc93df 0x1bb42e649f38c7a 0x1bb64f489f306f2)) (q (w 0x275a2e6c5cd0bb9 0x1af635e898d0946 0x173c4ebc4a30c25 0x27d60ce82e293e7) (w 0xe7a482c05f1209 0xa0c43549f7867a 0x27ee141852093f3 0x1f5a0b8c18502e1))) (q (q (w 0x9b415b418581c2 0x19c072810313fb 0x1c9c00849ff834e 0x2fc42282708023) (w 0x48c3e44727845a 0x211609085208f93 0x4143e480ff01ca 0x4144ce8185133a)) (q (w 0x1c9c35884f8830b 0x3441678027016a 0x2d43e481009403 0xb3433e4a03820a) (w 0xb342d54a058906 0x282609286aa940f 0x280a505c11d0a9d 0x1dc2355c1050d56))))))) (q (q (q (q (q (q (w 0x824197477180ca 0xcbe05a87710a12 0xde4506c48311ed 0xf6c3b68522941f) (w 0x230a3b6c2cd0b4e 0x2824092857501ca 0x48c3e746c78d8e 0xb343b686c70a0a)) (q (w 0xb144b646c7940a 0x1d9c275476d8566 0x4aa3b3c52113f6 0x1f3e08180fd00ca) (w 0x1d9c05f89fb81c2 0x1dc4008476793fe 0x34405a87270d62 0x4616780270ece))) (q (q (w 0x2d439386b10d01 0x120c1bc879101a2 0x61635581848ecf 0xb3c01387670022) (w 0xa0c14640118d8e 0x2772146c2c90a4e 0x199414680b50ee2 0xa3600882cf004e)) (q (w 0x9c164832f1341 0x4742a0432f859e 0x1994197828d0d57 0x7aa008c2c90022) (w 0x1db4134812b041e 0x39403382b701fe 0x188c05f84f9034e 0x1ac44fd84f883d7)))) (q (q (q (w 0x16ac0138a0103d6 0x442ec82cd059e 0x68c4b640118592 0xe0c3c241eb8eda) (w 0xa3612b87a906f2 0xcbe08e81210a39 0x25c415b428d851a 0xac411681368b57)) (q (w 0x1d9e34b86c78566 0x2c0818483127d 0x1e164b386248edb 0x2c41883230699) (w 0x191423e875f0906 0x259e1d383790022 0x1d9a491c0bd1245 0x441d281ff12ce))) (q (q (w 0x3b407588968ecf 0x1d9e1d383790ece 0x41414688c30a71 0xa363b38113023a) (w 0x25fa44bc0e50a71 0x38427d4967816a 0x44c14688970a72 0x14ca146c767023a)) (q (w 0x16a6146864d0b52 0xc8c319849f1359 0x2f423e86391062 0x1db205ec00b074a) (w 0x16c0ac464d88fa 0x20c419186330bf2 0x18842f4858d0c0e 0x18ca0acc6390016))))) (q (q (q (q (w 0x120c0ac4767893e 0x2f423e864d0ade 0x18b400883a50b52 0x15f44c240bd851a) (w 0x24e43d541599412 0xb7c2be85f900de 0x1dec0b88159009a 0x14cc14480af04e2)) (q (w 0xae416282e30eee 0x1b1c15b81cf13de 0x2f427c822d0906 0xa343118011074a) (w 0x2f607584f880df 0xa34037815981da 0x150a037c28d1416 0x7fc447833d0f82))) (q (q (w 0x25cc2e5417187b6 0xe945078170851b 0x283c3e685f482e3 0x5c6037801102e2) (w 0x16a6461870509f9 0x158419e892b0ad5 0x48c08981210b52 0xe940b8810503fe)) (q (w 0x11f442845a98022 0x50609f81410286 0x50e0378a0f0f51 0xcf436687d70a71) (w 0x3f2326c1051256 0x148629084e312ce 0x14843eb864d0ad5 0x41408e81130242)))) (q (q (q (w 0xe942d481ff0286 0x2d428e41438022 0x14e402081010b53 0x14e407184fa8c9b) (w 0x47408981210c9a 0x50e0a18171020a 0x1dbc0b8c4a11181 0x1bc0a185d90022)) (q (w 0x57c1e181ea80df 0x50e0d388f9080a 0xae416f81f71139 0x7ac0af81a70566) (w 0x190426081430f0a 0x69c15b822f0e6e 0x193623e899483d7 0xe9a3b6c1ab1205))) (q (q (w 0x440f5876f941e 0x4426041eb80de 0x1dee23e833a8023 0x7dc3bd88cf080d) (w 0x12400583db0f6a 0x190400880ed008e 0x1f1a024c06f03d6 0x1242ea87b50d8a)) (q (w 0x2c0f5804701da 0x9cc468404780de 0xae416282dd001e 0x8b43638923039e) (w 0x126340852b0c02 0x7ae0d4822d056d 0x10c61d5843105c1 0xada008c6410021)))))) (q (q (q (q (q (w 0x504362c139026e 0xd341bc83a68ef7 0x172a3e3c1eb08fa 0x22fc14648978942) (w 0x23dc1bc88c188fa 0x443bd84830f8e 0x13023bdc04700de 0x22fc4b744318862)) (q (w 0x120c0a0868106f2 0x3ac50788c08f8f 0x11c3bd80110f8e 0x4740898538808f) (w 0x1dee08985608a73 0xcba290c1210a41 0x34a3e3c00b1406 0x50201cc0d70072))) (q (q (w 0x211206bc7d709d2 0x35c3e380e31406 0x4429c8105030a 0x13e2023c06f008e) (w 0x1dda06bc0e701c6 0x50c3b34141857a 0xadc11787370c72 0x5c42ec4143834e)) (q (w 0x258a0a1c14302e3 0x13e40f5863308fa 0x1bc008814302e2 0x5640b8406f808e) (w 0x46023806f0022 0x17f2023c0670cdd 0x44037c63b0992 0x5660fb88d68287)))) (q (q (q (w 0x5c607080e50a75 0x440a1811d0aa5 0x50e37e88bc8023 0x6160f581a91109) (w 0x19be27584230aad 0x1261bc83830091 0x234a057c0af04e1 0x1d9e0d787350386)) (q (w 0x1f1e108815f03d9 0x12c422c00b1061 0x1f7e3ef86c6910b 0x7ac0c283231061) (w 0x12c40b86b0917b 0x205e0058831008a 0x7d207cc0f909a9 0x11402582b704d6))) (q (q (w 0xaca135c00b1062 0x22ca26ac6c7110a 0x20c61d2848306f2 0x22ce03a80731175) (w 0x26ec4e086a100da 0x230639a8483035a 0x20c2467c13908b1 0x2452418c3a7140a)) (q (w 0x1c9c36248d18952 0x40c032812b01a2 0x9c40b89c101f2 0x1243d440f9859e) (w 0x20c424180f904d6 0x175421485ca8093 0xc2c18780d881f3 0x108c21485f684d7))))) (q (q (q (q (w 0xc2c4f0862a8617 0x11f4024876e8617 0x14c424f85348093 0xde4241834c8d8b) (w 0x16aa40bc7a90edf 0x17b402d88d103ee 0xe9c1bc889f0c02 0x230447484d50f46)) (q (w 0x12d440b87350906 0x12e41d280110e6e 0x127c31544d58092 0x1e341a645ab8c5e) (w 0x1dbc4ad84830696 0x19e402484d50b56 0x1cdc00884d5071e 0x13543b3833a89ab))) (q (q (w 0x135639b80490022 0x1241a683790f51 0x1bb41d3462b8906 0x1354241862b117a) (w 0x1cbc18d40498092 0x11f402444d587da 0xb2414b88fa8093 0x1cd439d8136852f)) (q (w 0x19bc47d87ba8c57 0x3b431584ed0aae 0x1cdc02480e901d6 0xa5c260462b8022) (w 0x23ec260429781ce 0x18ac19d8049052e 0xe4c20142978616 0x1cdc14b84c18822)))) (q (q (q (w 0x1a3a024c0490022 0x12214bc5570946 0x48427e404988fa 0x2d438284fd8246) (w 0x1f5c07e8521020a 0x16a2290c10501e6 0x104080811d0242 0x47427d45a9820a)) (q (w 0x26d429085a909f7 0x1260248539020a 0x14862b789f90a3d 0x7cc0fa818913e9) (w 0x3ac11684588b53 0xde01b831a8c57 0x238a337c1f71055 0x11cc39b470584e6))) (q (q (w 0x94e129890e8e5f 0x1dc23b7c0e91025 0x20cc081478d816e 0x1fc0e5804c8f53) (w 0x24243d9407980f2 0x204e0bd82e08f77 0x205e07080e509f1 0x3fa418c62305e1)) (q (w 0x15023a0c73b0e82 0x18ca45ec527022a 0x17ba460c941083e 0x44c309477b8ef6) (w 0x17bc091850a91c7 0xea607a83a88a17 0x218a1d3c0f5074d 0x47c287486381ea)))))))) (q (q (q (q (q (q (q (w 0x17da08fc4fd0a5a 0xf0227ec9411182 0x41c2b248f983ee 0x184a29cc5390a8e) (w 0xc4a481c5ef084a 0xaf448549098822 0x158419e856e9217 0xd661668358921f)) (q (w 0x248e115819d0a05 0xac23bac0f50ee9 0x1fc2491c2b31246 0x84448047f182da) (w 0x24e6028882a9257 0x4da3bac7750a11 0xae442a4941834e 0x25124b1c2dd03ee))) (q (q (w 0x55c2e1494581ea 0x44443149678c5a 0x1c3e07a870e8223 0x17ba4b1c96305c1) (w 0x47430a496d9312 0x1a94178496f8a9e 0x25ce1f584448d4b 0x25fe2fe84250c6d)) (q (w 0xeaa1aec0f506b9 0x3d41b043ab81ea 0xd8e07a836286c3 0x19aa1afc0f506bd) (w 0x3d4198466b81ea 0xcce07a83328663 0xe92196c0f50659 0x3d440d43a581ea)))) (q (q (q (w 0x1f0607a87c09037 0x1d7a2cbc0f50b2d 0x3d449d475f81ea 0x12607a80489277) (w 0x10c2008c0f50021 0x6c0fa40f581ea 0x10c611682690272 0x18ba4c4c01b0f25)) (q (w 0x94c2ad49ad873e 0x2741b0409b8136 0x27061a5835e84a7 0xda38fc1570e3d) (w 0x5418d403785fe 0x164c2b042ff803e 0x16fa4eec5ed0b6a 0x2786301856b0b26))) (q (q (w 0x5ca4fac31d0661 0xe7a4fdc1f1003a 0x6fc1ef49ff809e 0xe92500c439086e) (w 0x82433d4a038ee2 0x282e15c8358940b 0x1712507c86b0b59 0x49c03b4a118902)) (q (w 0x284e19b83a880ef 0x203246bc8d70aa1 0x1b3c49b480d882e 0x5fc1ef46cf8bf6) (w 0x285608e855087bf 0x185a194c0e50651 0xb343af4a17942a 0x286602d884c8ebf))))) (q (q (q (q (w 0xc741fb882d0c69 0x10dc3b5840d05ae 0x1f32416c41f0662 0x18f250ac5fb142a) (w 0x10843af4a1b88e6 0x1e8446e88788ebf 0x25c1b048798c4a 0x275602989d4943b)) (q (w 0x1ba2479c22d11e5 0x7d250fc0eb0116 0xd04199493f927e 0x7b449681f49443) (w 0x24b60d3826911ba 0x1fe2131c263056d 0x21cc0064a238352 0x2292512c1a70e9e))) (q (q (w 0x88c2c948a582d2 0x28a61688572944f 0xc6a417c82f06ad 0x5ce0b9801907aa) (w 0xf5600680091191 0x1b923b4c4af0ed1 0x132c30a46e5899a 0x1a742dc48c9899a)) (q (w 0x1a7626686110c2e 0x5343724a2b874a 0x1b92516c14f0292 0x28be44c84ab058a) (w 0x13343084a3187d6 0xa4414782e29467 0x28de2668612946b 0x1a7434583530efd)))) (q (q (q (w 0x1a76139847708e2 0x21a44fdc9fb03d9 0x12cc23b869d074a 0x28ee26686169473) (w 0x12bc25683fd0762 0x28f651b81971466 0x13342dc4a3f8d16 0x84451f83a49483)) (q (w 0x290e11185d8947f 0x12cc34581831455 0xa3c24e418384e6 0x17ba522c8ed1457) (w 0x13343064a47899a 0x23242598a3e8c1b 0x231c0804a3f8536 0x4ac1b080970136))) (q (q (w 0x28fc37288039006 0xbdc1c588c908ee 0x28f41d28a471466 0xdcc35f8385123a) (w 0x20e420684170966 0x1afc23882f10db2 0x19da1c2ca2d1192 0x232435f8385092e)) (q (w 0x25cc24c8a2e870b 0x232435f84110cee 0x111424c8a30892f 0x135a24cc8c90d7e) (w 0x4b40bc84ef032a 0xf241e7879707fa 0x12cc1d284af095a 0x121c1b982371006)))))) (q (q (q (q (q (w 0xbdc30688c9085e 0x11dc1808a47123a 0x1afc2388a3b0762 0x22140d94179946e) (w 0x1b943bf8211032b 0x11dc23884a902f2 0x14f42ac8417081a 0x1b6451686bf1192)) (q (w 0x1a2c24b849905e2 0x28b44648a33070a 0x1bca0bcc6bf08e6 0x13342874301895a) (w 0xf3e5238055070b 0x5e60bc8a2d0c85 0xff6232874b0ff9 0xe7a24bc49b0635))) (q (q (w 0x93424e4499879e 0x28ca24dc17911da 0x11d4239891d0932 0x23242598211074a) (w 0x28cc1d883008933 0xc0651d8a3708e6 0x21d402581a50dd1 0x135e0748397058a)) (q (w 0x13be005804b10f5 0x1a7408186df0749 0xe4c192804b008a 0x1c8229ec4770966) (w 0x1104372817310c2 0x28e423b8183074a 0x6d4239849d0d3a 0x12cc20b84a9094a)))) (q (q (q (w 0x1afc0bc83e908e2 0x12ac23383008883 0xd1424c86e50392 0x20e41898a41066e) (w 0x11c4220849b08ee 0x232451682f107d2 0x1a2c07380e30d7e 0x1cbc201444181d2)) (q (w 0x11c41cb84410822 0x262a220c6bf1192 0x12ac345873508ce 0x1b940e484d70382) (w 0xcdc1a28a410932 0x19dc484849b08ee 0x11c451d84ad0822 0x232451682f107d2))) (q (q (w 0xf3c49b44998d7e 0x20e4189834503ee 0xbc4259868b032e 0x28dc51688c90d7e) (w 0x11dc27741978932 0xf3e35f839308e2 0xe94106821107a9 0x126c1e781970626)) (q (w 0x28b417883e90966 0x1afc24c8325008a 0x12720cbc4411192 0x12a425284730a7a) (w 0xfa42208499032e 0x1afc464817905e2 0x11d41ab4197945a 0xc9400586bf08e2))))) (q (q (q (q (w 0x29143e743cf8822 0x60c34e86e5074a 0x2c0458865036a 0x11d41ab83910952) (w 0x12cc239849d08ee 0x1afc0bc84710822 0x226c1e784a5082e 0x65c51686bf1192)) (q (w 0x28b444d86be8117 0xf3e0e484468307 0xc4c52089210601 0xf3c255846708ee) (w 0x11c451682f1071e 0x100a220c68b0d7e 0x12ac23383010e8a 0x2904345838f058e))) (q (q (w 0x126c238844108ee 0x65c04581830d7e 0x79415b43019192 0xd5c417858f0122) (w 0x111c3a284750806 0x11c418080e9071e 0x23240cb808b0306 0xfa4225408b8d7e)) (q (w 0xe1410982f1087a 0x1a1c02d8053074a 0x22c46484b3145a 0x6540d841838d7e) (w 0x12a423a869d032b 0x1b94476849b093a 0x85410b83a508e6 0x11c433b84b30426)))) (q (q (q (w 0x28b417883e90896 0x65e0bc88c90d7e 0x127418d84a50f85 0x112c10c86ef0316) (w 0x1afc51682f107d2 0x62e0cb81791192 0x1a2a0c1c1830a01 0x1e3c23381830dea)) (q (w 0x62c20b83cf0382 0xe942398a330762 0x28dc51d84b3095a 0x112c0fb84710cee) (w 0x1afc51682f107d2 0xbfc0ad41839192 0x28cc23a83b1006e 0x291423b847302e6))) (q (q (w 0x83441c86e5081a 0x112c0cb81830422 0x12bc2568677146e 0xbc41f484711476) (w 0x1afc0bc88c9145a 0x247417b8768806f 0x1afc23984751466 0xd141c2808b0d0e)) (q (w 0x28b41788037066e 0x151a01bca471192 0x22e01b85cf0e7a 0x12720adc0371085) (w 0xea20b9c3eb1122 0x108c3094179806e 0x62e32983a48307 0xc2c4a381a10b3d))))))) (q (q (q (q (q (q (w 0x686106884e832f 0x210a0d8c5f305e1 0xdc23b85b50596 0x9341f4849c8603) (w 0x17cc0b983cb05e2 0x84433341738822 0x5cc23683cb07d6 0x251c2cf8745032e)) (q (w 0x5ce23983010616 0x6a42cf845703b5 0x242425081f70b96 0x1cd40d885fb0326) (w 0x12d42da82cb08e2 0x5cc23984770e8a 0x6c6238895a832f 0x19c20b9c173032e))) (q (q (w 0x64c0d4859f08ae 0x5cc2fc8477080a 0x12842e584b50972 0x76e0d884710bf6) (w 0xc0615983930815 0x172a1c2c10b0f4d 0x11c42fd84a10602 0xc060d881db0952)) (q (w 0x12e417087050869 0x7fc252896d096a 0x103418081a90b3e 0x17ec25085cb03b6) (w 0x5cc2fc803708e2 0x6c623987450362 0x1eda0edc1a912c5 0x19a4170430184f6)))) (q (q (q (w 0x11064ae8842879f 0x111e01b88fb1085 0x1ad224cc1f703d9 0x1efc351449b881a) (w 0x24340f6880907a2 0x4742ff43d18352 0xf9422544af8a8a 0x13be01b83a689af)) (q (w 0x1ea2280c7730a55 0xbf2295c1b30f36 0x119c47f42fd803e 0x15162c288048a7b) (w 0x14022c2c1ff0709 0x160c07f4501895e 0x160e42f812510da 0x160c28680550bd9))) (q (q (w 0x13c2d085b70a02 0x1a6443545018b0e 0x18361a688428b07 0x14042b1805b0bd9) (w 0x7fc21945018b42 0x10ce28085a10b6e 0x160a280c0910469 0x180c2d084af08e6)) (q (w 0xf6c2a244338866 0x10bc4b18717033a 0x15160ed82dd0572 0x56a2c1c14b1251) (w 0x1512334c41b1152 0xd3423c86031226 0x10cc2578669093e 0xfd445480370b0e))))) (q (q (q (q (w 0x12a41c987f48a8b 0x1d140d484050816 0x151430285870866 0x19a434c81da8cd3) (w 0xdc45485450c0a 0x10ce25785870866 0x94616182510955 0x21622a2c1a90e69)) (q (w 0x5f41ee4669849a 0xf5c18482fc82fb 0xf940b184d703e6 0x18142cb85ec85fb) (w 0x10cc3038545069a 0xf7645480370b0e 0xf440d4841104a1 0x161c1ee81510e6e))) (q (q (w 0xb7a1e8c4330c0e 0xae40fb83dd806e 0x21bc351877f099e 0xf4443e84af04a2) (w 0x54420885870e6e 0x24221f2c4330c0e 0x1eb4178843d0432 0x12bc351846d0d32)) (q (w 0x12ac01b887d0c02 0x135e21986070822 0x51c208847310b1 0x12bc34b81510e6e) (w 0x135a302c1f7006e 0x135e2c386a30586 0x21f426b8605099d 0x1cdc219860707a2)))) (q (q (q (w 0x5442c383e5034a 0x133e13d875a87cb 0x1432302c8570a19 0x17b421e85ff10c6) (w 0x10cc3038601095e 0x6940c684d68d0f 0x181c39a88bb0cee 0x161c1f283d10866)) (q (w 0x10fc33143e58d0e 0x1832343c46d1132 0x21f42f6842d07ca 0x162a1e8c3d10b42) (w 0x9341a986fd0822 0xf4601b83d087cb 0x12bc2ff87911035 0xe441fe460d8c16))) (q (q (w 0x1a2e0a3822b1246 0x1b6419f80d50c19 0xbc42ff80950252 0x54034850d0bda) (w 0x1a04445890100c6 0x1a8c4868855034e 0x12ac04784110d16 0x129448a408f8c02)) (q (w 0x1804047846b121a 0x10cc303858707a2 0x1de2047c3d108e2 0x22a401b83d1095e) (w 0x1812047c08f0572 0x180425787ad087a 0x7dc21e844a8253 0x12bc42b82e10a1a)))))) (q (q (q (q (q (w 0x180417883ed0c02 0x113c38b827b0b42 0x181c1e880371152 0x23c35185b70866) (w 0x73c2c582ae8a1b 0x51c11582c309ae 0x23c2c383d10a1a 0x182c34c8128811f)) (q (w 0x105c0d0887f0b42 0x181c2db808f058a 0xdc2c383d10866 0x10ac27a408f9152) (w 0x6f401088188253 0x207c2bc41a189b6 0xf4623d80c50182 0x69c40f84790dbd))) (q (q (w 0x11e40a883d68867 0x13d601b891089af 0xeaa286c2090e8d 0x12c38d4587806e) (w 0x143601b850c8b17 0x16fc2dbc4291085 0x18161aa86e88c03 0x16da306c7b30352)) (q (w 0xcfc35d45b7806e 0x201c29281250a0e 0x4142dc80370b6a 0xdc3ff85b48d03) (w 0x1a0634081050b72 0x26f2345c90b0a7d 0x1a8440f81a1143e 0x5ec34541a181d2)))) (q (q (q (w 0x1a2c23986008d17 0x6842d8865f0942 0x1a04283812500ca 0x113c01b85b5020a) (w 0x22fc2e1460186b6 0x45c44588070426 0x22d429f85790a4a 0x1bfc4d98101010e)) (q (w 0x16e401b85b500ca 0x141c19f85868cbf 0x16d430085b90cbe 0x1a2e08d853e8d03) (w 0x20942bc46978b72 0x149435488490d06 0x141c34b8681100e 0x18042dc81d50cbe))) (q (q (w 0x68603481a08c03 0x212408080e30d05 0x23c0ea867f016e 0xcfc32f85068cff) (w 0xdc2da81170756 0x16e433f8525100e 0x149232fc6010a7e 0x50616481250282)) (q (w 0xdc0a088630a0d 0x16e41d68141820a 0x197c2da87430b8e 0x180404780c50206) (w 0xea21d6c53f00d2 0x20041e881030fd6 0xeb429f81410b62 0x1d0c2e3865f020a))))) (q (q (q (q (w 0x16d40ea8601011e 0x18320a0c5b9006e 0x5042e2800b01c2 0x64026807a875b) (w 0x84c0d381f30af2 0x141c2e1894d0fe6 0xcdc3f5833f067a 0xeb42dc85b503aa)) (q (w 0x40408287aa87a3 0x11c434d85b9006e 0x5042da85c508f6 0xeb42bc806907a2) (w 0x16e43a880970d62 0xbdc23d84710d36 0x16d42e284790b7e 0xd821d6c1410e32))) (q (q (w 0xbdc23d84710d36 0x16d42e284790b7e 0x14921e8c1410e32 0x170c08281250ec6) (w 0xcfc19e81010a0e 0x16e40ea83370fd6 0x11ec238869b0b8e 0xb240a085b50b8a)) (q (w 0xf4404b83ad0b62 0x40408283aa875b 0x1a6c2dc803700ca 0x5042e2847b08e2) (w 0xf461d683d1012e 0xf44283868b0755 0x11ec238869b075a 0x16e401b81410b8a)))) (q (q (q (w 0x202c07684f88283 0x2f21d6c1690fbe 0x5a43ef83ad034e 0xb0c1628986817b) (w 0x24fa05ec15f017a 0x2c05e847d0906 0x7244c343ad834e 0xf4612481ed10d2)) (q (w 0x11dc14c4601817a 0x12430a42998492 0x1804155810300d2 0xa64145863b0902) (w 0xa6625980d111f6 0x13e40fa806911f5 0xa64138822d054e 0x21d414cc3ad017a))) (q (q (w 0x183642d82708c03 0x8b4156887109f1 0x12fc2d4465f875a 0xac440b80690cff) (w 0x18040d4865f04e2 0xa6405e862311f6 0x7b415388f08533 0x190444646018d5e)) (q (w 0x1a418e856f0bf2 0x136c0d4840b009e 0x197e39b862d1112 0x15bc340c10f05bd) (w 0xae415381f500d2 0x7dc10785170cbe 0x2222300c1450c02 0x7b40e481cd080a)))))))))) (q (q (q (q (w 0x181c3008987033a 0x120439b84770906 0x89c14c80bd08fa 0xdc1d6822d09f2) (w 0x9c41e8860c839b 0xb721d6c0bd039a 0xa6415c803712de 0x73405e827104e6)) (q (w 0xa6425f88f08533 0x11dc1d681a9033a 0x2f423e81cd04e2 0x262402084f8817b) (w 0xf520e6c0bd03ea 0x10431187010586 0x7340af816909f2 0x73605e88f3056e))) (q (q (w 0xdc2b7810f0cf5 0x17c0fb80670a2e 0x9a40fa81ed0862 0x73605e82b9039a) (w 0x9a40fa80410861 0x2f40e682af0566 0x12043308446839b 0x18e424f81a71376)) (q (w 0x6a431980bd08fa 0x9ec2ee40bd839a 0x9a60838552839b 0xa6619481ad0fa5) (w 0xeb622e84a70561 0xfca1e8c5930ac9 0xf5a218c145082e 0x84440442fb85f6)))) (q (w 0x94e1bf825287af 0xe9a0cbc795032d 0x235c30b444786f2 0xb8413d8a1a88bb) (w 0x18060548362897f 0x306c92f1085 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048975366),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,74962256289190918019350625),(9,10847144907794660253719),(19,10603716638),(27,129),(28,455612715245090992391564951686),(30,6044430440735662447284741625708582),(35,7932924206644854997131),(36,74961887142613322904313953),(40,86871082655759),(55,1117024657037074464),(59,53198565918797843389317256),(60,7674566190327676354696),(65,16442941589),(68,103366643605651),(69,837722311410253856),(71,14362787926),(73,842269899086971035),(77,963870386419859479),(82,117570471175457090184601610),(87,6789226075724599992467),(94,1080966727188471920),(102,1035914781552861214),(103,4464503913093844484121),(104,12416393279),(107,1080951332146298992),(119,1115158413909048965409736184528169674993803290),(120,465521978620906287563681423374),(122,316949526463956654768890773536),(124,126456320352314),(136,576514083919224849),(143,10201727009),(148,3800308532600855978026),(153,194621209395299),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,14905419600110645796898),(159,92918531571846),(160,100067303481398),(161,467997858884264306003884032134),(168,16242262243),(172,97313289101341),(173,8188182590),(174,10847144912192706764806),(183,1035927981531660455),(184,9150427321111833264248),(185,136905372663886),(186,1035927981531652230),(188,6510215200),(189,136351656902713),(190,2271889873848535090615370587144226),(193,128650310377568),(194,71031291808897980798419078),(195,128104850071694),(197,12215238702),(202,8929278091647650201771),(203,1121528814138851406),(204,2170465435547780508135207559380998),(205,10994736881380184383498),(207,8892118868581690892434),(208,73147908135421810379579527),(215,8892389113697733558444),(216,136903694180430),(217,1053937981860438154),(218,1053944578930204810),(219,1049399193229869126),(222,1058448728716075162),(227,1067478468093370536),(230,1116994966062047287),(231,102816485359770),(232,15905955978),(233,8707655931444491026493),(237,71031291772843339081515040),(245,8670811988390866796691),(256,128653599170707),(269,1080965627274182828),(270,102815008006187),(281,1089973376620331187),(282,1089971177462849682),(286,94018647244934),(291,1103507265045233832),(294,15839207605),(296,129754922918058),(297,544983388365709337),(298,1053941280395296874),(305,842274847426166938),(307,3579064710501799034897),(308,136347495178271),(309,7416487435122425118868),(311,846779546028318867),(326,133053390217294),(330,14429921343),(331,8633913976300372017275),(332,599234010305928438636254216331),(337,549472143847866410),(338,549472143847866394),(346,1067455927970775194),(360,1121528809910419486),(365,576493741410746415),(369,1026919682631098536),(374,2434166482744992868098160277864488),(381,8560329705973458714759),(382,72846304045474636931391657),(383,8560262142083443318919),(384,544983387358937119),(389,15705358447),(393,132506990485680),(394,119309226336310),(399,1026919682966642856),(404,1058448728715944075),(406,495439944778072134),(407,10201341985),(408,495439944778072078),(409,495439944778039310),(410,8633913994994351669371),(413,133056611958907),(422,1089999767046414422),(423,36573806509518714615291935),(425,102816753819818),(428,576522878737309728),(430,48384350765126),(431,48384350765078),(432,48384350666774),(433,47834259308566),(437,118211057508499),(443,436896997912944662),(445,1053959970750283865),(448,544988886527975456),(450,576490992094666777),(460,436896997308817433),(461,544997684567400496),(462,3800466176182080233497),(463,463918595744325646),(464,3800425643785433899033),(465,4722915984151893491743),(466,11677450286),(467,70375254458400),(468,70375254392864),(469,576514084523606048),(470,134706483388570),(473,1058442130840871051),(474,15705358563),(475,1859799),(476,4722803380417313628177),(477,396364600662482975),(480,16175112368),(485,98967590600782),(486,3837386685927263756335),(487,2596448044913133964965615501705248),(488,5829603520688960233522),(490,8412526041763293757582),(491,1085494515534741673),(494,34088887386144),(495,297137347494716231541116469282),(496,517946946456313882),(498,8892172918375295860908),(504,1117024664621465768),(505,9150670557827942449320),(510,74962403921718345767469234),(519,269902968788123804504984715298),(521,1085496717980688557),(524,131957302050988),(536,1117025214175510701),(537,56523997470041351514079371),(541,62129386938385),(542,132506453680273),(544,1080934287500886063),(547,576527279267176480),(555,1035927975088218151),(556,8633918497494601515146),(558,133048557854768),(564,134156593750204),(567,136355885498548),(587,616568194240501072015941640328),(588,96218677297201),(589,1058456975657263213),(599,14362001441),(600,1117025214511390934),(603,553991138517336086),(605,517946396499173398),(607,599232799203086725201732698144),(608,132506923581595),(612,62128917176352),(615,544969643799273504),(616,56826413369817163788238870),(617,14315123789751604543522),(618,72845750562080487002939537),(619,1053969871657287846),(620,13097638680887109738530),(621,1058448728514674830),(622,3186983),(623,128658296397871),(624,3186987),(625,711649014735487006),(626,128655343706190),(627,4722645739035649351705),(628,788217906391629963),(629,1035908187906162790),(630,1089951383434608754),(631,6510280736),(632,4464621029226963197977),(633,1053958323832209555),(634,8188182587),(635,1094478076094898346),(636,1080944184179867760),(637,657601420891791393),(638,16108044399),(639,9664471073),(640,1089987120515678387),(641,1026919683100868776),(645,9664315425),(646,62126366629905),(648,1117025214175502509),(656,72541379032618709668855838),(657,95667712679960),(661,4746613740603850056077746822660248),(667,136349643120727),(668,1294369),(669,1116972981198831736),(670,1103448435669532728),(674,1085496717980688559),(683,1053922586415644778),(684,136904500256921),(692,1089938736970137632),(698,783706608773414975),(700,819735405792378934),(702,131951059410991),(704,1085497268072161425),(705,1121528264315601077),(706,4722875419867262214169),(707,53332220182560),(709,7932870154652897886347),(711,8929278091650133352622),(713,391843957598208031),(715,576527829694013502),(717,129207783759947),(722,797232803033186448),(724,68915671633582329186009230),(725,1089999768120156262),(731,67077122154558),(742,1117010367815032890),(768,391858252256043039),(770,1094503362647449738),(774,8929278044365160071230),(781,1035926881885814886),(789,8633918500243380527242),(799,508960089509019718),(800,16108011631),(801,15302598865),(802,131956831797359),(803,576491541783379985),(804,4058747620858488348719),(805,1117019159009239136),(806,837770146609061918),(807,576527280542384183),(808,125358889951385),(809,12215238719),(810,53332220182559),(811,4722875449006535335984),(812,66524144877606),(813,544997681010171936),(814,131948912025659),(816,131957100691567),(817,9187577554575086256281),(818,12483674175),(819,132506923630768),(820,1117025764334076089),(821,299615645720186729164356059168),(822,1094477525801844870),(823,797197610338566158),(824,4169459590705384341542),(825,4722911480553876947000),(826,16375980203),(827,132506923630800),(828,132506923581642),(830,1117010367009726510),(831,594281949429987560216744738958),(832,4722645739035112497169),(834,576493741612072992),(835,616566985757308730216631640217),(836,576514083986341919),(838,80273610948704),(839,837749804301860922),(840,87421241942158),(841,4722911452513108885536),(842,1080963428250878096),(845,1117010367546597430),(847,136351656443961),(848,102815008735374),(850,1638588),(851,131951999442974),(852,87971601784979),(853,102261091418145),(854,3800470679781707800623),(855,1058448728581857446),(856,842269348257251467),(857,131947905556497),(859,118208238706835),(860,9150301218122102784120),(861,576514084456497184),(862,74962034856206089942163545),(864,126454441304094),(865,128653464559646),(866,1089999762885664792),(867,6936818045460759527558),(868,576491541850488863),(869,126458199400534),(870,80273610948686),(871,73145325262422739022897194),(872,1466517),(873,842269899086880907),(874,4058499894839288782862),(875,4722911452513444487200),(877,783709904019308590),(878,128654538301536),(879,8486322025257252348046),(880,128655343706227),(881,4722911482202070384665),(883,1062977067220336736),(884,128656954572938),(885,846779546565034131),(886,9150675049329988690009),(887,833263249520951440),(888,1035929631336022183),(891,4501523521823851372599),(892,131949046661206),(893,7651246166),(894,102816753819802),(895,788217906391629969),(897,1117025764266959021),(899,1094477526070542490),(900,2089335797133173826439968242941962),(901,968376735967305887),(902,16175014064),(903,549505682375450686),(904,1117021357562339383),(905,16711041110),(906,136355750281302),(907,8053997654),(908,7651115062),(909,968384981230633102),(910,87421577379936),(911,3800421126440300699673),(913,56523849801498870038331424),(914,797207506949963808),(915,6899911046515867771027),(916,136349642858551),(917,7489887057315329925199),(918,1053940729431351434),(920,132505110683753),(921,102816283967647),(922,132506923581610),(923,16242229475),(924,252231819058208790),(925,129207784136843),(927,132506990280848),(928,1058470167984726155),(930,2040035),(931,576493191117905937),(932,1058448728581857422),(933,1859767),(934,34760712756848120325087279),(935,96218677321870),(937,8633913992245169840270),(938,67623992098848),(939,657603620183785518),(940,553996086319251481),(941,544969643799281696),(942,103366643826847),(943,8188207151),(944,8670992143371883397274),(946,1053944578930204827),(947,74962330125735402235445422),(949,576527827814703135),(950,129207784300683),(951,103366643679391),(952,788217356233130129),(954,460557220002388177728395755551),(955,544988885387018265),(957,10603839521),(958,36573806464478319221088278),(959,8929070911221921120426),(960,14429929535),(961,4464391319254533873686),(962,133056612311163),(963,14352192925980401221638),(964,508966138030972975),(965,4464575989931483717654),(966,968370137823649937),(967,134156593365165),(968,136353804386393),(969,824254950485901447),(970,132506923598041),(972,508950193568473105),(973,1053937981860438159),(974,115462278439051),(975,4169428084752130891850),(976,1089970077414260850),(977,851278747542053002),(978,544969643799085081),(980,64684246680382504472526987),(983,810743601982406719),(984,6752292044734167334958),(986,792729753094414482),(987,391843957598109727),(988,824246703410520199),(989,73753441172560931215065235),(990,824246703410495623),(992,6510280733),(994,74054676273597726984421512),(995,1085468127255675049),(996,6457076578413041164321),(997,16645005491),(998,508960090113040416),(999,788217356300255382),(1000,1089975025887764626),(1002,8929066404872709161106),(1003,824246703410593939),(1004,133606502006965),(1005,824246703410585742),(1006,128655075172406),(1007,6936818045462168944774),(1008,14315123789751940145186),(1009,115462278439071),(1010,851283146058317978),(1011,102816485294234),(1012,819754099772031039),(1014,126456051916854),(1015,131953610055734),(1016,1040428282691068039),(1017,1085463728873529489),(1018,1058449279075868826),(1019,87421443268750),(1020,8486322025257252274310),(1021,1085463728604979342),(1028,1040428282691272873),(1029,103366643761299),(1030,132505111339181),(1031,8744306190573187645482),(1032,1103514961828012178),(1033,74960116115567355374207008),(1034,129207784399021),(1036,98416425255046),(1038,10048938883754731715258243558865563937642545037318),(1039,8929066404873044705419),(1040,788210208669253766),(1041,576493191050797073),(1043,11031603344631304355874),(1044,508967234186854414),(1045,495422350444281870),(1046,40211743303207456632460107328354770958),(1048,16107765872),(1049,963870386017198219),(1050,1035927976296177703),(1051,87421510402063),(1052,1121528814205796553),(1053,9150620988537844391975),(1054,4169459582458443063310),(1055,396364601467789343),(1056,1080966175754420251),(1057,70376932360254),(1058,1089988771125354635),(1059,788217906391597191),(1060,788217906391621767),(1061,8412526042313250930856),(1062,4058639521273291726862),(1064,8929061900173704495227),(1065,846779545692659851),(1066,846779546095444138),(1067,544965794635972625),(1068,1117025764334076084),(1070,851276548451590279),(1071,842260551761551502),(1073,576514083919233041),(1074,111063292403859),(1075,968370137823658119),(1077,62126165450784),(1078,87421443252359),(1079,8929066404873380405418),(1080,788217356300238983),(1081,842269349196808334),(1082,103366643761311),(1083,73146948904731627220058258),(1084,73146911993221933660700786),(1087,136905507045564),(1088,9187325328253854843050),(1089,819711762869313590),(1091,1058470170803527855),(1093,96768768532615),(1095,4722875446807511826479),(1097,8633913992795529773222),(1098,8892141388778314014750),(1099,102262836715598),(1100,136905036882101),(1101,136905372803300),(1102,96768768655499),(1103,824245599737683998),(1104,86869069840414),(1105,4722875450107926020113),(1106,56524034363536646295699598),(1107,6936818041062713122950),(1109,1103511113872875695),(1110,1080963972637270070),(1111,4169432588351288246319),(1112,819741997224288271),(1113,1085496713618268303),(1115,72846488431799445792161824),(1116,131957302050987),(1117,132506923434160),(1118,102264782405665),(1119,4722875442959758254112),(1120,131957099716687),(1121,824246703410593945),(1122,79172421288017),(1125,6789226075725204021383),(1126,1116991675178483832),(1127,70729060313450381449445510),(1128,132506453516464),(1129,1117025764669620397),(1130,8633923006042299809964),(1132,74960337634145321691955320),(1133,124806650757288),(1134,8412557571359201657000),(1135,1026919682631073959),(1136,1089950282312196177),(1137,128649974259743),(1138,1058449279075877039),(1139,67077592064059),(1140,129206710657163),(1141,8670811983992216232071),(1143,52779712503823),(1146,355810761995763743),(1147,14362820694),(1148,16175112241),(1149,1294399),(1150,15704383535),(1151,544999333096521784),(1153,15704383584),(1154,1058442681200550027),(1155,56523739197617068433391750),(1156,132506923376816),(1157,576493191654801437),(1159,1080950778497736734),(1163,508940846511816736),(1164,66524144861216),(1165,10884029392041627942946),(1167,752164363649351735),(1170,65289410679054060817121425),(1171,1085494517279621265),(1173,1085463728806281351),(1174,4766930814040091064588401508540555),(1175,133056611369071),(1176,136351656124444),(1177,98414411309094),(1178,581888342240237841663614443542),(1179,2914864813214439653390),(1180,5829819706114920800298),(1181,14361845782),(1182,8855491055974015950880),(1183,599227663445343942683814674571),(1184,842269349062525062),(1185,131951059804241),(1186,1035898291227181103),(1187,15435948079),(1188,553975743206653977),(1189,1085495067505139857),(1191,8855256863844986175520),(1192,4058531420036948869134),(1193,75263602025642968384438417),(1194,103916399558752),(1195,544983387359035423),(1196,8892357563211104788625),(1197,133056611442766),(1198,16107036719),(1199,614073270923579870046956412960),(1200,15906463915),(1202,129758144053387),(1203,8855473083357954695207),(1204,11677728831),(1205,53330072436767),(1206,639009),(1207,16107044897),(1208,770176012641493006),(1210,3800385093794521276447),(1211,614087779435331775747003375647),(1212,544992183452057647),(1213,69519064343934264601337886),(1214,1089999763288317982),(1215,136355146301551),(1216,544992736026746935),(1217,136351656296505),(1218,576493740873867296),(1219,1080962878159519856),(1222,1117021362931589240),(1223,1053944577990287390),(1224,1053944579600900150),(1225,837756396002205711),(1226,1089973375009251358),(1227,914292852065034257),(1228,1058457524204880006),(1229,1080947480969617441),(1230,86871619936289),(1231,8855473044873370263623),(1232,9150422813660022513722),(1233,1080992565912625264),(1234,1053968769125146726),(1235,1089950282312065105),(1236,12281905238),(1237,1058470170803527819),(1238,73148498102417163108868110),(1239,65288783476259049662759048),(1240,1089988770051088470),(1241,87971601719435),(1242,100616052662419),(1243,1116971880478531599),(1244,247725470450499606),(1245,824252750724522122),(1246,8929278091646307811466),(1247,1053939631262097551),(1248,116004383023126),(1249,1638581),(1250,1053939631262097546),(1251,1089988770118361227),(1252,837748703783444496),(1253,837753101829955608),(1254,1089973374606598168),(1255,1053944577587634200),(1256,3800421136337515962385),(1257,941308952808382478),(1258,4169428079254035488785),(1259,128651115626555),(1260,8670811988390934077609),(1261,842273747645841542),(1262,7896026205546523066418),(1263,15435948128),(1264,69521130654046725679284274),(1265,9150548929847785488473),(1266,1035930177131929702),(1267,1089997566144110694),(1268,133053390217312),(1269,1080966173405634672),(1270,1090003063702249584),(1271,1117024663345430617),(1272,1116994970424639603),(1273,128655343706208),(1274,914291202865094670),(1275,4169428084752130891790),(1276,544997680473178137),(1277,8486322025807343861928),(1278,842273747041992855),(1279,644071377401937999),(1280,1427411047019658689603035964989734754109947938),(1281,5866753748655728476206),(1282,4722875422615034650641),(1283,131953073193023),(1284,842260551761551505),(1285,851250705900888096),(1286,12483747926),(1287,8929007820690331992096),(1288,133056410042422),(1289,114907555831840),(1290,1089933789570539608),(1291,16241279009),(1292,4058639521273291857951),(1294,83019034189894),(1296,4169459600052776476686),(1297,71032878246906568029356166),(1298,68915671611061580860604555),(1299,4243142982560129671199),(1300,1085462078800461854),(1301,9187577554574280925337),(1306,9187505471138766872729),(1313,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1232fc4b503b9 0x12b402d865f053e 0x197e16a8026853f 0x1fc040803f0099) (w 0xcc09340318062 0xbc4026807d00f6 0x1f64d68608807f 0x2c07584f30dd1)) (q (w 0xd6c04c871880ff 0x13ce01780d88103 0x63645d818d0ced 0x126a0f7c16103dd) (w 0x16c416449b863a 0xf4c39b467b895a 0x60426d468389b6 0xbc2345c1a903e2))) (q (q (w 0x12e407846979212 0x7fc2568a0b096a 0x1a660d6885281e3 0x198a34ec0890205) (w 0x191a331c28f08da 0xbd45004647895a 0x12e425682e085eb 0x132c0878a048d47)) (q (w 0x1afe10685028d6b 0x1b6611387c703da 0x2674296810b0ac9 0x1ec0e281b28217) (w 0x1b960ff856e838b 0x1bce01b82cd1085 0x15aa37ac1ff0bf1 0x231430a470180b6)))) (q (q (q (w 0x6a420247059286 0xc1618283de8e43 0x9a2cfc2cd0b3d 0x1cbe2cf82cb0282) (w 0x27f239ec8a509b5 0x9323a1c0e5034e 0x16a42fa83b1101e 0xab42fd88cb0902)) (q (w 0x5a40fa847d0326 0x12f425c80e11042 0x172c39e85f70be6 0x9c2cf872f0592) (w 0x17ba1d8c0270206 0x120423b85fd0092 0x9c25983b100d2 0x9c358872f0b3e))) (q (q (w 0xec616485cb0b3e 0x1b3416487430b95 0x1cbc1d880c3017e 0x23ea013c0270b3e) (w 0xa92013c02701e6 0xde41d542a59082 0xec64fc85fc8757 0x4542b688c30a61)) (q (w 0x1e82259c105020e 0xaac049459f8422 0x112c20b859e8557 0x12b450983e91072) (w 0x154408e878505e2 0xe64362472f8c2e 0x1c4c2d5828f05ee 0x185c2398173093a))))) (q (q (q (q (w 0xfa423b85c508da 0x15a2389c78505e2 0x47431a871306e6 0x1c4e39786170aa2) (w 0xd3217ec21105f9 0x185c389863d088e 0x2342397c4ad142e 0x167e16182c50b3e)) (q (w 0x10f428c886312b5 0x1e8410883ed0896 0x285c30b82f1095a 0x1e1419d859f11a6) (w 0x20412d47438e26 0x91427986c50e52 0xe441588877043e 0x25f439782f906e2))) (q (q (w 0x167c17887130972 0x1d0c2e287850676 0x20438581a08103 0x1c3443284ed1116) (w 0x1e142cf8855034e 0x21540d383250676 0x2063c2833b0b3e 0x171404081f70d25)) (q (w 0x285c31e84b9095a 0x111c38c40818e26 0x185c50b808104ae 0x20625687130c7a) (w 0xa2401681b70321 0xe84426853507f2 0xbdc074897d00b6 0xcec25a895b137a)))) (q (q (q (w 0x21e400380050c6a 0x1c642d58431032a 0x2041d284810906 0x121c19d82570972) (w 0x5940ca88788343 0x12040d084830862 0x68619d8081090e 0x1c640dbc3790c2d)) (q (w 0x11dc31e82570342 0x120402486168343 0x12b423b863d0342 0xe860a5886e8343) (w 0xfe650b84ad1425 0x14d446a83e5135d 0x55c12e80970132 0xc6413d85ab0f42))) (q (q (w 0xfe422583e307da 0x12e404083a50676 0x185c31e81a10b8a 0x234446982f10e1a) (w 0x1e6c2c541a18f0a 0x3a443a81950366 0x234446981a10ae2 0x686040833b0f0a)) (q (w 0xfa430b83f90895 0x6863c281a105e2 0x256c23989750b55 0x6840fb84b9074a) (w 0x1a4a18cc5c50102 0x7dc50b84b9095a 0xc6431e85c50342 0x18f40db85688633)))))) (q (q (q (q (q (w 0xc6412b84770e32 0x1ba20dbca170c6a 0x120c024858f000a 0xcec07484ad0902) (w 0xc9402587d48633 0x163c1cb83e580fe 0x1f544df871a87db 0xc641f6807f07ca)) (q (w 0x6dc2b880e90c7a 0x185c04081a10676 0x11dc23a83ec8343 0x6dc2b880e90342) (w 0x13b2040c0810676 0xe8420c41a181da 0x1f1425541b79172 0x8d218cc66910b2))) (q (q (w 0x1422c81b30296 0x3ac0d043ed800e 0xfe60ea807e8343 0x20431c84c912b5) (w 0x184a040c617142e 0x20424f86330992 0xcfc4a585148833 0x12b41f586bb066e)) (q (w 0x10643098081093e 0xfae040849f04aa 0x145220cc78f1279 0xcfc1f4844d042a) (w 0x132435d8633066e 0x184c20c82f1094a 0xcec3c284ad058a 0x28aa20cc081093e)))) (q (q (q (w 0x1d641d3853106e6 0x160c17883e90c26 0x10641f582c308da 0x127c19d8785095a) (w 0x12b422343eb8102 0x184c040849f0c6e 0x10c6040849f0833 0x20424f83eb0831)) (q (w 0x1066005862a87d7 0x2e4226c7a50d89 0x11dc31b82b90972 0x26f22b4c081093e) (w 0x15a42c1c2710552 0x106409f81650906 0x20424f82c504aa 0x25f20b2c33b0586))) (q (q (w 0x1534259810701d2 0x106619d8081093e 0x59400280490c25 0x18dc25684810832) (w 0x596040849f08ee 0x9cc14484e70d89 0xae425c84ad02ca 0x153416182c504aa)) (q (w 0x596040849f0676 0x160a057c22d015d 0xa24057813f0172 0x69c49f40b982be) (w 0x57c14480af0172 0x127c162825502ca 0x120c19d82c30102 0xae425c8419089a))))) (q (q (q (q (w 0x20424f84770c6e 0x12b413c84e6815f 0x17042a682b90972 0x2e6040849f015e) (w 0x1d6c0b2c11d0c25 0xae425c863704f6 0x127c05785c10a9a 0x22fc2fb44198102)) (q (w 0x153408e84ad0c66 0x2342226c081093e 0x9543c2844d0422 0x127c19d82c3058a) (w 0xeec4be444d8102 0x16ac3ea82f701d2 0xd340ca847300fe 0x2bc2e0895b08ea))) (q (q (w 0x113419d82c50832 0x127c3098081093e 0x12b436b41958102 0x1066253849c8777) (w 0xeea0b2c1650a99 0x12e405785c10572 0x2be040849f02ca 0xbc21ddc4750c6d)) (q (w 0xfbc20c444d8f0a 0x2bc31b8291089a 0x2e4298819506e6 0xcec16182c504aa) (w 0x40a057c081093e 0x65603480b98186 0x11dc218441981d2 0x25f2218c483069a)))) (q (q (q (w 0x10c4082876f11c6 0x2bc040849f0676 0x12d425688a28863 0x10c421781b6889b) (w 0xbe418d41b78676 0xfac1d3808f06e6 0x12ce01584ad087e 0xdc41ec83cd0699)) (q (w 0xe941d383730636 0x18c00f801b0b56 0x256c259803f124e 0x6dc319878f087a) (w 0x2bc25c84ad0056 0x3b42ab84310b82 0x25f42a6810701d6 0x1e14178833b01d2))) (q (q (w 0x20424f86130722 0x218c2fb41b7894a 0x41c25681b70a2a 0xcec074897d0a9a) (w 0x6de040849f0c26 0xbc18c849701b1 0xdcc255837106f6 0xfa43278636805f)) (q (w 0xf644ad833d0c66 0x170401780170636 0x6dc255808308ce 0xdcc3448337015e) (w 0x155c1788391074e 0x1e1421880eb01da 0x3a44be854d020e 0x20424f86130676))))))) (q (q (q (q (q (q (w 0xfac4ad402f895a 0xbc401782f9069a 0x25f42a68557020e 0x1e1407580e901da) (w 0xbe040849f0676 0x18c10987cf007d 0xfb446986d109e6 0x11d415982b110ee)) (q (w 0xd941788007000a 0xcf419f86330a2a 0x2bc218833b066e 0x20424f86130f0a) (w 0x1ba400389bd12b6 0x12b41d48005005e 0x127c2a68613023a 0x26f4374836d0102))) (q (q (w 0xfe0038005005e 0x207c158872d0aad 0xbc01f807f0107 0x20424f80af0862) (w 0xbc158407f8676 0x24ca083c33b015e 0x211423f85ab02ae 0x1fc083855707ca)) (q (w 0xbc01f8083074a 0x170425c833b015e 0xeec040849f0862 0x1fc2ab83e5108a) (w 0x127c19d803f0106 0xbc21880af0102 0xfe1e181c6805f 0x23dc1bc89d70b99)))) (q (q (q (w 0x128c28a407f890e 0x11f401740818a12 0x2be238802e8107 0x41e43689b3052d) (w 0x6de2a084a30a99 0x45c4e786a9020d 0x4244c7811b0102 0x41e4f981b7020a)) (q (w 0x10c00d8201026d 0x3a415b80fd01fe 0x41e08381050a72 0x4a208bc4cb06b1) (w 0x10b450c411b85a6 0x71e20f8a208253 0x122133c267004d 0xb343384049898a))) (q (q (w 0xb4e0058604852f 0x191a18cc4771101 0x1df4013410f821e 0x77616b81dc8677) (w 0x97216bc2d703c1 0xef40be434d85aa 0xa7e164829e82fb 0x198a1acc4cb0b09)) (q (w 0x3945124365829e 0xdee166895e86db 0x113214cc00b0531 0x133407a43bb8682) (w 0xf96263884281eb 0x122167c2cf07b9 0x108414b4049890e 0xfae2618672852f))))) (q (q (q (q (w 0xdb21f6c34509a9 0xa3c343436d80ce 0x10c623d808e851f 0xb3a226c05b0749) (w 0xeb4232449783ee 0x12ce17b860088cb 0xd7a261c0b310e1 0xff41a5835b0f22)) (q (w 0x25c1ad802f075a 0x131601784710206 0x131e3748355026d 0x69c01784c500d2) (w 0x14aa262c0e9056e 0x3a43ae82b7058a 0x13161ad8083098a 0x3fc092847106f5))) (q (q (w 0x12e425683a50f36 0x13140838083005e 0xadc3ae82c50572 0x130c26344cb81d2) (w 0x3a415b84cb034e 0x1c92262c4c5005e 0x202263c4b9095a 0x263401884cb90ae)) (q (w 0x12e442483a5028a 0xc4188838c8063 0x20c4c8810701aa 0x1a40f740318166) (w 0x7bc42b83a483df 0x25401881250102 0x12e40a281b5098e 0x9ec0038005020e)))) (q (q (q (w 0xc60418991131a 0x6d64c681250995 0x1c0da809501a5 0x19cc4d140d38166) (w 0x940b689a50a22 0x1fc06c838d04d6 0xd6c2568069012a 0x6d64c680b3000e)) (q (w 0xcd40da80d30749 0x41c25c80310526 0x26444c6827b06b6 0x268a018c083098a) (w 0xb841d28209033e 0xb4040833510ae 0x12b401880190052 0x9ec00381070972))) (q (q (w 0x13144c680831322 0xbdc23c89a48053 0xbc1ad807f06ba 0x11ac1fe834b09ca) (w 0xd6c017898d0052 0xa60178471098a 0xb613c84ad0dc5 0xb423389c107f9)) (q (w 0x274057898d0d7a 0xd6c0178029139e 0xa604184c51322 0x1a3c016c78709a5) (w 0xb42ab40318af6 0xb601884a30b12 0x8140fd8a030101 0xafc0db40318972)))))) (q (q (q (q (q (w 0x187425185d08103 0x67e1bc84b681a7 0x6d62f384a30b91 0xb840dd80310059) (w 0x34c25c84ad05ba 0x20416e402d836a 0x28c05589cf005a 0xd540cf8097013a)) (q (w 0xbc25c84ad0696 0x14f41fe402d84f6 0x41c0178379005a 0x263413d802906b6) (w 0x27cc04184c51322 0xa60178471098a 0x2a41a5819f13e5 0x20c4c88029131e))) (q (q (w 0x12341ad807e805b 0x9ec01683fd08ce 0xd6c01784ad090e 0x2632016c0831322) (w 0xb6017802d08e2 0xc616282c311b5 0xd2c03fc4b30bf9 0x20c2e380290ae6)) (q (w 0xbc05784790c62 0xc4c10989c48103 0x1324088863b0a36 0x129c25282af0c32) (w 0x11c42fe8107095a 0xeb407682f1005e 0x11c4314857307fa 0xa41ad802f0102)))) (q (q (q (w 0xf6c3734029805a 0xb8424581f707b2 0x129422386110d3e 0x41c04184b9095a) (w 0xd6c1fe847908ce 0x2060178029090e 0x5f2051c27b0ab5 0x111c34f40ab83f2)) (q (w 0x12e4256872281a7 0x2041c8802d020e 0x41c04184ad01a6 0x16e2014c029090e) (w 0x10c2016c5c30f9a 0x20601780830052 0x34e29382830bb9 0x1aa04cc0990699))) (q (q (w 0x772083c0070016 0x8241e7419f80b6 0x28e05185728377 0x18ea0e6c1cd0b61) (w 0x15ca0f7c5c304f6 0x28c48b42058a42 0x64c0ee426b91f6 0xc4647785648527)) (q (w 0xcd62fc83b10a51 0x15bc135c1ff04d5 0xe462068788871b 0xec62b7805b0bf1) (w 0x1afa045c69f0115 0x10a431843cf8422 0x8c43dd43fd8bfa 0xd5c1cb443181d6))))) (q (q (q (q (w 0x100c01f840a86af 0x11ae4cf85f8807f 0x121e2df80a90ad5 0x15641b0809d1399) (w 0x12842e244b786e6 0x53442844c58b62 0x1312263c14f0292 0x23c17b84c7096e)) (q (w 0x11cc4f3847708ea 0x128435544b7851a 0x132414644cb942e 0x11b4017846913da) (w 0x13244f644cd8996 0x92424e828d1136 0x11b426384cb099a 0xbc2124c9e9096e))) (q (q (w 0x19d420244cb898e 0x1cdc42884150922 0xbc26583e707de 0x1cac01f43e78492) (w 0x1d1423a89e71362 0x27a44f6828d08e6 0x27a201fc02f0492 0x926146831d0f3e)) (q (w 0xa3650b84a11179 0x27a423a87591361 0xfc14889cd051a 0x12941248402807f) (w 0x11d44f389b1005e 0xfc24e84730e8a 0xfe25b89ed07ce 0x10f44f484ff0751)))) (q (q (q (w 0x10441788839066e 0x12b401784c7007e 0x151c08c850e807f 0xcf42ec411989fe) (w 0xfe238803e8493 0xd7441f8883090d 0xa361ae80cd06be 0x23da077c30301dd)) (q (w 0x210a148c37908f6 0x5b40fa4303805e 0xf9e21586f286bf 0x175a20ac47f011d) (w 0x23a243c5d90836 0x352248c47508ee 0x150a06ac0db0496 0x5ec43540db857a))) (q (q (w 0x12964c189dc8497 0xcae1b0832b0ca9 0xb741d480ef074d 0x3be15e82c90d0a) (w 0x2021d3c11d0c31 0x14b2256c02f0456 0x151a25bc51d023a 0xf442dc4115822a)) (q (w 0x131e1db840a87a3 0x8f2265c42b0c91 0x1bfc3f98849015a 0x63410c423d8ee2) (w 0xdc43144cd9176 0x139633681bc89ab 0x712273c0370755 0xeac30841c5938a)))))))) (q (q (q (q (q (q (q (w 0x1bca1d5c6030c62 0xa1413845118c8a 0x74a142c31f11ba 0x74e17082dd03ee) (w 0x25228ac1ff115d 0x1bca28ec0d9028e 0x51c34a4521885a 0x14ae1ed89808a4f)) (q (w 0x1f92298c37907d5 0x14f6453836d034e 0x4e22abc1410ca5 0x7ac1d984db00d2) (w 0x1a434743b3837a 0x1ef22b4c0ff09d2 0x241c15b457b80d2 0x161619b87308b07))) (q (q (w 0x23a2b4c7d70ad1 0x33c30c458988ea 0x210a067c5b90a5a 0xbc0ad458b92fe) (w 0x167e31a841b0b1f 0x1714240848300f9 0x17ec470859f0596 0x1f7a03ec04f00ca)) (q (w 0x2e616585c50172 0x26ec138807d0b51 0x17140de81a702be 0x23ec16682cb0b5a) (w 0xadc0e181cf05c6 0xb242ed86250562 0x1a403384ec80fb 0x18f419d85348b3f)))) (q (q (q (w 0x40c23b8097016a 0x1824240862f0b3e 0x16b42e28483045a 0x176c47d82cd0596) (w 0x1e4a03ec07d0592 0x16b42e284ed0b3e 0x23ec16682cb01ca 0xb242ed808d055a)) (q (w 0x19fa2d5c07d0677 0x30c0b488cb0e7a 0x16b42e284ed0b3e 0xb3416580e501c2) (w 0xb242ed862511f6 0x1f62d5807d085e 0x9c40c789d30895 0x40c108815f009e))) (q (q (w 0xdb416289bb0f42 0x18bc0e782b1056e 0x182401386250902 0x23ec16585c50906) (w 0xb242ed807d0c72 0x176c07482cd0b5a 0xcec0afc8fb0592 0x2e415381f08677)) (q (w 0x8b4113859f079e 0x23ec16485db0c4a 0x1f431c833b02be 0x1f416585c480fb) (w 0x1f416685ac80fb 0x13b205cc84300fb 0xdc05c415f8d52 0xa0c0908a0e8173))))) (q (q (q (q (w 0x119c15c84688677 0x2e401788ff0eee 0xcec31c85fb085a 0x16b403e82830706) (w 0x119c234433b8a6a 0x18ba233c2b9005e 0x11cc38b85c50e3e 0x18f42d6807d08ee)) (q (w 0xcee30b85350676 0x167e2d6842d0bf5 0x7fc30b833d0cf5 0x108442185fb0b5a) (w 0x16ae01b85ad00fa 0x22ec39a81f70525 0x167c05c802f0e6e 0x17ec02d85ab0c72))) (q (q (w 0x5f424542938b5a 0xb84233823903f2 0x164413d873905ba 0x16ac31c803700fa) (w 0xa4c1e3859f0172 0x17ec30b85ad0702 0x8e61498a11142e 0x12042e280a90df5)) (q (w 0x8e614983c70472 0x8e2149c9f5072d 0x16ac31c8625087a 0x85414787a08473) (w 0xcdc31288bb031a 0x285c30b80370752 0x167c05c802f007e 0x18e411c863d0676)))) (q (q (q (w 0x5e430b42398b56 0x8e430b89a7142e 0x133440688d28473 0xdc03e82de851f) (w 0x26cc0af42df942e 0x15c419d812510da 0x874367415f8472 0x1f441185db05be)) (q (w 0x57c28c81fd006e 0x8e42b885510b5a 0xc1c24482ec82bf 0xc9c207417f82fe) (w 0x24b424b89d883fb 0x1fd40de87d50572 0x57c0d3800b0c4a 0xdc03e860c843b))) (q (q (w 0x6c26d4239805e 0x21c0de42ed8042 0x57c17684ed1032 0x14f410e8570864f) (w 0xc9c0af82ed0c4a 0x104341873a843b 0x285c0af8327043a 0x106c0ad421d8472)) (q (w 0xc9e01b86848473 0x18bc24084bf0b89 0x7dc03e85fb0852 0xe0631286968677) (w 0x7dc22e43a9805e 0x106e49a802e881f 0x57c105820f0f41 0x5a40b580488417)))))) (q (q (q (q (q (w 0x242c13d871882d7 0x18f41ad8037142e 0x2e42ed803f0aa2 0xa4c241850088bb) (w 0x6f412185fb067a 0x1d240d48093009e 0x2e4017845d11ca 0xea431c424382be)) (q (w 0x18e2121c0b90486 0xfc37683a9142a 0x106a1d4c0b90486 0x269c03285710152) (w 0x7ac04882930b8a 0xadc00e84ed0bf6 0x271c049804f03da 0x18241d487490352))) (q (q (w 0x2e4017807d0486 0x7dc16f424382be 0x5e216fc2b90486 0x82c1e785190d66) (w 0xabc1218a170c4a 0x57c01781a905be 0x4442fd43a98172 0x97c0a988eb0a32)) (q (w 0xea411385c50152 0x87c0d0803700fa 0x6a443a8571055e 0x57c01782df0fea) (w 0xdc088407d8172 0x6a443a85710223 0x2e40af802f05be 0x18f41c480d88753)))) (q (q (q (w 0x641c286590a6a 0x57c28c88eb02a6 0x171410e81f7005e 0x82c1138353048a) (w 0x18242fd83a90a32 0x68410f857100fa 0xb7c3fa82af10ea 0xbc01b815f0352)) (q (w 0x90a03ec2430172 0x1f603e85db081e 0x1f401b8a170675 0x57e45584688173) (w 0x18e449780b90701 0x1f603e85fb083e 0x23aa05cc4110e7d 0x1f430b41a182da))) (q (q (w 0x82e21386f280fb 0x1f210ec47b00f9 0x11c403e422788f2 0x143c4e885ee8487) (w 0x91638285a30c22 0x10ac16b819309a1 0x20d406742df82ae 0x14cc04e85c2819f)) (q (w 0x91e1e28246813b 0x121219dc39f011d 0x113c42c4353889e 0xe2622a82428703) (w 0x13a21d4c45b00f9 0xdc220440f81ce 0x146c35a863a8837 0x7d40f6805f079e))))) (q (q (q (q (w 0x15cc15982b9056e 0x110631487e706da 0x87c12f80a90e29 0xdb432f8573056e) (w 0x54c2e386290fce 0x2332220c4410e0e 0x116e0b08455858a 0x1f9c22d8499059d)) (q (w 0x9a42b982b30572 0x1d3c46642698ae6 0x19b4134806910ba 0xadc3f382b30882) (w 0x5a426d830284d3 0x146a220c03711f6 0x23ec22080630d02 0x5a424c81950ae6))) (q (q (w 0x9a41fe82b90fa2 0x11061598037000e 0xff4421445b91b2 0x12a4202445d806e) (w 0x9a439b845d005e 0x8b42e382cb08b6 0x23ea220c4410a76 0x18a422087e706da)) (q (w 0x18dc017859688b7 0x17f4220845b0eda 0xadc01b82690e6e 0x1f9c22a82b284d3) (w 0x1e641fb83ba8883 0x40a1fbc0370746 0x21cc466445580ca 0x116e0d487e70d16)))) (q (q (q (w 0x1f42220c1a90881 0xa4a22ec1070902 0xadc22e83b30a02 0x116c02782b30fce) (w 0xd0420f816308f2 0x83c28d83d70c76 0x17f422082691012 0x11a429343b38352)) (q (w 0x6a423c877f11ca 0x110623c84811022 0x2394314815f079d 0xeea0afc3b30552) (w 0x18ec1d187990936 0x17f42e382d502be 0x57e01b851b0ae6 0x1cdc31d8997110d))) (q (q (w 0x11040af84f70db2 0x1a403185730a36 0x234472853b03ce 0xecc02086290552) (w 0x1a02046c1a90bfa 0x15cc08387b503ee 0x23415782b90766 0x23601b851b0352)) (q (w 0x14ea0afc06902e1 0x104046806301d6 0x57c47d83b302be 0x3443e740418766) (w 0xb2c2e38727017e 0x1a4033815f0a76 0x1cb43ae408d91f6 0xa9c040858a82e3))))))) (q (q (q (q (q (q (w 0x1040af808d02e2 0xdc03380690a76 0x1ba4048873282e3 0x1040af817103cf) (w 0x57e03380690a76 0x1c040866d005d 0x23442181718016 0xaa601b804112fe)) (q (w 0x17e031805f0a75 0x25fc046847b0605 0x26f216ac0370082 0x23418143a3938e) (w 0xc0e01b804112fe 0x12b41e782ad0125 0xfdc421863b0102 0x25fc2fe86370c52))) (q (q (w 0x118437443b3806e 0x71a1ddc3cf113a 0x82435a89d505ea 0x54c1dd863b0682) (w 0x164c12f827704ea 0x87c11785c70152 0x18a42ca8081095a 0xdc1d9897f0bfa)) (q (w 0xb5430583030b2e 0x13c154805f0a36 0x15cc04680410c6e 0x10601b85fd02be) (w 0x26e202fc1bd0749 0x1daa098c131025a 0x11dc1fe415f806e 0x10b41d281690092)))) (q (q (q (w 0xcfc1d541c7897a 0xe9423b82130a26 0x277c32084bd085a 0x144a117c0370852) (w 0x8bc0f980630772 0x11dc318804906f2 0x12f421683a50d96 0x71c01b842913be)) (q (w 0xdc4a241c793be 0xaa61a8807c845f 0x1f216ac47d00f9 0x113c237422b8456) (w 0xc0e336807c85eb 0x1f20a8c44f02a1 0x117c03e434188c6 0xb8601b82e086a3))) (q (q (w 0x123211ac44f0469 0xdc24743b3806e 0xeee01b848a8773 0x1f21aac35500f9) (w 0xdc21b43f788c2 0x10d601b8434886f 0x1f2119c44f0465 0xdc16e42318462)) (q (w 0x10e601b843885bb 0x1b22220c0370d11 0x113c39b445b806e 0x117e227881e88bb) (w 0x223a230c0370e8d 0x113c3814463806e 0xb6e01b82da88cf 0x1f2237c44f11a5))))) (q (q (q (q (w 0xdc4c2447190fe 0x11ee227877e88f3 0x27a223ec44f138d 0xdc0084485889e) (w 0x122e22787668023 0x1bb2246c44f1329 0xdc409448f889e 0x1266383807c892f)) (q (w 0xe1224dc44f1379 0xdc4854385806e 0xdee01b837a897f 0x1f21d6c3ad00f9) (w 0xdc32b42d385a6 0x76e01b81da899b 0x111a14cc44f0531 0x113c3ea4447806e))) (q (q (w 0xbe227802e89a3 0xe82232c46500f9 0x113c1ab43a1889e 0x131622784c486af) (w 0x1f20ddc0370375 0x10c403e42918522 0x3be01b80ee8863 0xa3a1d5c0370755)) (q (w 0x139403e428f889e 0xde01b81d289cb 0x163a0e9c44f0a01 0x1f6403e44e9889e) (w 0xe8e22783a280fb 0x2492227c65d0bb1 0xa243e7438b8716 0x8b407082b112aa)))) (q (q (q (w 0x1a4033868d017e 0x10ee325843a8513 0x219a276c2cb02b5 0x19040ad44f781d2) (w 0x146627e815a8a03 0x1392154c2a90dd1 0x190229ac1a909a2 0x13b423f845d0e6a)) (q (w 0x154623f830a8a7b 0x14f6165853d02b6 0x14f40d4855109d9 0x120c2bc453d843a) (w 0x14f424181408aa3 0x5c40f581408a7b 0x14f407484f70aa2 0x1174254872083d7))) (q (q (w 0x5c427287f508fe 0x154629e80e909ee 0x154429a802f0551 0x13dc29e81eb04ae) (w 0x19c21941eb81d2 0x3a40f580470d62 0x19c0d587f8808f 0x10942eb41eb800a)) (q (w 0x109c1d242a98b96 0xc1421a4425897a 0x1f342e74305886e 0x173c3e685ca8867) (w 0xc540ad44378bb2 0x12f62ab88fa862b 0x13de2d884c509e9 0x16e229ac795129d)))))) (q (q (q (q (q (w 0x15e229ec53f023a 0x56a2a8c05d00c2 0x1a7c01b44218842 0x7241d484aa806f) (w 0x53417884170626 0xb2c12b80368753 0x1f2c0144037888e 0xdc31b842502b6)) (q (w 0xb2c08c87350956 0x83418f81c90396 0x5340a2814b042a 0x95c0478313082e) (w 0xea40a682f1082e 0xfa01bc243043a 0x1174276802f0826 0x5ca0e5c473006e))) (q (q (w 0x834321818b085a 0xfa40e58313088a 0x105c0a6825705e2 0x7240a688d082e7) (w 0xde01b817308de 0xee20b9c3a70aa5 0x4742e741cb87b2 0x268427742158a82)) (q (w 0x5140ce89fa8627 0x96c0098258828b 0x12dc09081148027 0xe9e20d83a4822b) (w 0x152a1d4c4a10841 0x13221f4c611023a 0xb242db44178a7a 0x84c14f85988843)))) (q (q (q (w 0xcfc45d850703ee 0x1a6c2108587066e 0x170c11385bf0486 0x8742d8853d082e) (w 0x12f418a429f8b72 0xc5429a802e862b 0x16e42de853d06e6 0x1a43e4868c862b)) (q (w 0x107c2ec406780ce 0x14f401685b486e7 0x117a20bc69b005b 0x1a41af40e581ca) (w 0x62e240818a86bf 0x38440581e90d39 0xf0411c883083d3 0xada0f1c2ef03c6))) (q (q (w 0x233412a81e31266 0x3840f482c311be 0xb2c072802f026a 0x1f9c46f415382a6) (w 0x1c8409a83c301c2 0x5b41e981530352 0x50423980e502c6 0x4141ee41538902)) (q (w 0x6f415c881901fa 0xb2c07280e11016 0x1cca070c1a903ee 0x6a41af80e10272) (w 0x12040a080e50d5e 0xb2c28c40e182a6 0xf0417e884a82c7 0x79c0e781e502c6))))) (q (q (q (q (w 0x3a437483a30122 0x544017848101ca 0x120448c814082c7 0x58c0a981f303ee) (w 0x78e240814101c2 0x79e08280e901fd 0x217c29d80e90985 0x3940f381e3092e)) (q (w 0x58c0f981f70596 0x54c239814101c2 0x1a3a070c18b0902 0x188a072c0e301ce) (w 0x278c277415391f2 0x5340a782c682c7 0x62e1e183c50956 0x18a40f1c4cf0b79))) (q (q (w 0x47415c824305aa 0xf0c1e284ab0a92 0x108c0ad41e78c1e 0x53c0a484730c36) (w 0x79e0f3849f029a 0x152408e82b903c5 0x183c1e183c50956 0x58a0f1c1e70c52)) (q (w 0x4740f381e30906 0x53c0a4860f0a92 0x54c23c4163829a 0x152408e82b90992) (w 0x17cc39083a50c1e 0x62c1df81630c3e 0x54e1e183c50956 0x11dc31484190091)))) (q (q (q (w 0x1fa43d788fb0902 0x183c0a982c90ba6 0x5260a68149029e 0x3d20a6c1930235) (w 0x10d20a7c27b06f2 0x60c308415383fe 0x4dc09d840a82c7 0x60e0a482f08277)) (q (w 0x3a0c5c1490ca1 0x524006400f8292 0x260a48008801b 0x15620f1c1490c85) (w 0x52428141e78292 0x8e60a488dc83d3 0x234212ac14905c5 0x5242d442c78292))) (q (q (w 0xbbe0a4895885c7 0x28d2178c1490879 0x5241ea435f8292 0xdb60a4836c877f) (w 0x65a18fc149063d 0x52436c41978292 0xf0e0a483ce8783 0xa121e2c1490d2d)) (q (w 0x5243ca42858292 0x26613c80988293 0x24ea1e7c42b1141 0xf121e9c5e10152) (w 0x9ec17083d583ee 0xbac25086f6887b 0xde42f1444585d2 0x17ac17482e506ba))))))))) (q (q (q (q (q (q (q (q (w 0x117e23f85e108e6 0x178c1bc82430bd5 0x178417282e906ba 0x1116222846f843a) (w 0x117422285450b91 0x1672222c45f08de 0xbac17284450996 0x1672222c45f0bca)) (q (w 0x16141fd446f8c92 0xb9c17283c9065a 0x1ba2196c42305d6 0x157c36980e907ee) (w 0x12b41e1821d07a6 0xcb40da8081005e 0x11142f3845f0bca 0x179c211846f0bbe))) (q (q (w 0xb9422f85e5088a 0xf6421a41b585d6 0xb9431f85e285d7 0x177c0da85e905ce) (w 0xba4172835c836b 0xde423b85ea85cb 0xb960da85b305ca 0x16cc17284830bc1)) (q (w 0x4d20dac5e3036a 0x5a43b6818501d6 0xb9e178844885cb 0x1342174c0bd0bb1) (w 0x1172196c02f0352 0x434277435d88fe 0xf260308102821b 0xd7424543d3818a)))) (q (q (q (w 0x21aa1aec03f005e 0x21b406984a1042a 0x225c4f580550a12 0xfc25c83a506ba) (w 0x1284350883701ca 0x13c44e54055809e 0x14240b6878d13ca 0xb840fb820903e6)) (q (w 0x120c26284b9039a 0x173c01f89f10942 0x40408286a10942 0x17641db84c081a7) (w 0x20dc072805501a6 0x13c250802f0d42 0x199c0c383f280ab 0x225c02985090426))) (q (q (w 0x13c250841108fe 0x1212029c02f007e 0x27ac44b85390992 0x128402a855d00a6) (w 0x12e44c983a480a7 0x15402980d38942 0x5bc0c0807680a7 0xe940288077804a)) (q (w 0x13c25c8007065a 0x1e60938078830f 0xe92093c04f00a2 0xc5c0c381271446) (w 0x12e41b8818b03c6 0xe4c2418055009e 0x2054026838f0306 0xbc029847f08ba))))) (q (q (q (q (w 0xc5e3808456830f 0xac4196c2b908f1 0x7dc10d80d90da2 0xe94028812700f6) (w 0xc2418686771446 0x61c1b382f9061e 0xe4c0c18539009a 0x11fc22e8483102a)) (q (w 0x14c02a804f0972 0x16c102404d805e 0x5b422e4127866a 0x61e26d8821110e) (w 0x78c04a80d900ed 0x51c0c081d100f6 0x100c24186f102de 0xe9402a805108ba))) (q (q (w 0x14c026836b030e 0x8c25c802f009e 0x60a00cc47f0032 0xac0c1402385f2) (w 0x14400c8023004a 0xdac0c383a500aa 0xbc0278053009a 0x1341b5813b0972)) (q (w 0x113200cc02f00a6 0x138c09a86cd09b6 0xad42024023809e 0xdbc1f681268057) (w 0xb0c12a847506d2 0xac04480510306 0xedc07580b1102a 0x3ac0de8539074a)))) (q (q (q (w 0xbc25c88190046 0x4dc26840238032 0x8c06380c101d2 0xe0c08640238032) (w 0xae2ae89cb090a 0x27c434780c10162 0x6401184a1007e 0x267423a81268047)) (q (w 0xbc17683a50622 0x8c05d80c50972 0x5c03c83450032 0xbb41d280510176) (w 0x13c00c80c50972 0x1360118183005e 0x13401f802b13e1 0x6401180c50176))) (q (q (w 0x6ac26340198942 0xbc00c832301a6 0x45418984848047 0xfc0118055016e) (w 0x12a415940238942 0x8c0d680ed080e 0x6601780190646 0x1a2c43987e7077d)) (q (w 0x11cc0f740238352 0x170c4b389508057 0x120c23f86a303fe 0xec416b404d896a) (w 0x145c091891880a7 0x144202ac63b0b86 0x2a420a407783aa 0xb241748a0680f3)))))) (q (q (q (q (q (w 0x15a42bd80e480f7 0xb2c16485b111f6 0x5a407240b18cca 0x23ec03287fb08aa) (w 0x199416582c90b62 0x2ec13385088177 0x4142e78361012e 0x9c16485d505ee)) (q (w 0x2ec219807a8177 0x41416585b1004e 0x1732058c2c90162 0x23dc05884770592) (w 0xb2416585b10f02 0xb2c16485b10902 0x2c435088fa8163 0x30602485a28177))) (q (q (w 0x11dc2d78481000a 0x99c2d140c7859a 0xf2407e8505020a 0x31c2ba88fb0f62) (w 0x3a416682cb0db6 0x25a2069c0b111f6 0x3f4082867d04ce 0x34c436850501d2)) (q (w 0x1ec423b84830162 0x31c2ba82cd11f6 0x3a41d186a0818f 0x16ba069c0b111f6) (w 0x31c00384770182 0x34a060c481059a 0x120c16a80f7030a 0x1a405887270d62)))) (q (q (q (w 0x3f2063c0c111f6 0x2c447d80c701d2 0x7d41568270818f 0x31c08180c10162) (w 0x23ec06388a511f6 0x126a063c0c10162 0x120c0de89fd034e 0x23ec05880c10e4e)) (q (w 0x3a4063826d05aa 0x2c2063c0b111f6 0x23ea069c8fb01d2 0x17fa06cc0d3032a) (w 0x3641e389a90092 0x31c14a82cd0b42 0x31c14a84810c06 0x2c414488fa81ef))) (q (q (w 0x11dc0468049018e 0x36414a82cd01c2 0x67406380b111f6 0x2c2046c2d50162) (w 0xb8c06980c70dfa 0x23606380b1011a 0x169c17b8a1d0175 0x3dc013837f0902)) (q (w 0xb3406380d10a46 0xa1c00640bb811a 0x68c05d85af0516 0x23406380b1059a) (w 0x343d88102801b 0x23406988fb059a 0x9c3e685a2801b 0x1ea013c105059a))))) (q (q (q (q (w 0x63c07e80270cce 0x23ec0d287af0312 0x9e06980b1018e 0x6cc0e186eb0745) (w 0x10c16a80c7052a 0x34c058808d001a 0xdfc14585ae80f7 0x1ec0d280270f5e)) (q (w 0x34429180f70162 0x3402187b1018e 0x1bf404682cd11f6 0x98c06980c70162) (w 0x3606380b101a6 0x98447d80d90b05 0x2c4063800d04ca 0xb2c2ab80c101a6))) (q (q (w 0x9e2db800d91f6 0xfc021c00d02b5 0x236273857280f7 0x96a058c7590a65) (w 0x111c30a40bb801a 0x7e411f817c8183 0x3741f08226818f 0x346075844f0bb2)) (q (w 0x34606884810b85 0x34e00689eb02b5 0x3ac06cc9eb0a01 0x30437c40dd801a) (w 0x56c01f80c18c76 0x37600680dd01d6 0x153c2b781090c29 0x3dc32080dc81ef)))) (q (q (q (w 0x133a068c0d101c6 0x15bc30a8113089e 0x18ea06ec00d0c76 0x111c30340e3888e) (w 0x43630a81098c76 0x1852060c2430181 0x41406e86a91336 0xb542e182430182)) (q (w 0xc0c3b084648183 0xd541cb80c1000e 0xed206ec00b01a2 0xc0c06e8465044e) (w 0x3441aa80c1000e 0x113c15240c18016 0x3428040dd8bb2 0x27ac10f80dc824f))) (q (q (w 0x120432040dd8182 0x13c3828293026b 0x3744da8103024a 0x1c005881901a2) (w 0x38a06ec5f90122 0x17e4149864108e6 0x40c30a8705009e 0x44430a413b820a)) (q (w 0x145c2fc813b0ade 0xe606880070072 0xe2c07b80e30c29 0x21401c87710306) (w 0x244003800b1032 0x3041198241028e 0x3044f580dd074e 0x18ea01cc00d0c0e))))))) (q (q (q (q (q (q (w 0x10c32084730f06 0x274006853313d6 0x181c060821f0b86 0x4d40ad40398072) (w 0xe406089eb01bb 0x11fc3204039801a 0x27ac01c815b01c7 0xb7201cc00d0182)) (q (w 0x341d340f783de 0x4ee006841a8223 0x133c20287450c75 0x1fd40d482b90952) (w 0x153c30a811d0222 0x2c374822d0b86 0x3401c80d10122 0x18ec0f3895282fb))) (q (q (w 0x261c4a484cf0a66 0x170c23d83a10572 0x25842554181801a 0x4741cb8181054e) (w 0x135428b854f0c2a 0x5f42a78615023a 0xe411682290bf2 0x1c04288190122)) (q (w 0xe606080d10016 0x6441af83990a65 0x11ac0ba847903ee 0x11dc23983ef0b86) (w 0x5f60068607074a 0x133c2e184810091 0x261c01a817d0c76 0xac40e781a50572)))) (q (q (q (w 0x145c0c18007056e 0x5c40de861509aa 0xd600680d10bf2 0x7bc15b81930099) (w 0xd4241801908ea 0x5c40de83a50182 0x25bc00680d10072 0x2304216805e806b)) (q (w 0x1984021404d801a 0x145c4a980b080bf 0x4444b784d50926 0x69412382f50c2a) (w 0x17e406080d10dd2 0x1c0058819010a 0x181c11480390122 0x1f2a042c0d10566))) (q (q (w 0x1fd437440b188ea 0x24401c80b1010a 0x34415880d10016 0x17e4026815a810b) (w 0xd2026c00d01a2 0xd6042804d094e 0x21401a84a70071 0xe606080d3006b)) (q (w 0x34060803501b1 0x11cc4f7404d8902 0x2a419540858c82 0x181c2b785f9010a) (w 0x170a042c0390c2a 0xd44f5808501ba 0xe2042c00d0182 0x181a042c08501c6))))) (q (q (q (q (w 0xe4320809d08fe 0x30406582790976 0x2462e180350bb2 0x4142a7802b097d) (w 0x176404885330d52 0x21401c8641006a 0x34267402b809a 0x13600680f6806b)) (q (w 0x782042c00d03bd 0x341704091801a 0x2c600683dc813b 0xb72060c00d04b9) (w 0x3433540cb801a 0x366006825881a3 0x66206ec00d04bd 0x3445b40e3836a))) (q (q (w 0xe0da800281ef 0x1c22088c00d0749 0x3401e415b836a 0x5c60068936807b) (w 0x5f600681b51039 0x2920c0c00d0e1d 0x3407a40a5836a 0x61600683e481eb)) (q (w 0x76a0c3c00d092d 0x340dd4189801a 0x3be0da80ee831f 0x33a0bfc1b502fd) (w 0x3416f40cf801a 0x66600684e8832b 0x53a0d1c00d045d 0x34009414f801a)))) (q (q (q (w 0x6d600683a88027 0x22a0ddc00d0879 0x13f4021400d801a 0x74610f80ba8117) (w 0x3820bfc3bd02fd 0x137c02141db808e 0x78626f819883bf 0x3720f1c6e10085)) (q (w 0x72c2254205844a 0x10a0e5c587066e 0x7dc04e421b883e 0x8b607c8042844b) (w 0x1fea117c8fd0085 0xc9c07c406380c6 0x164c23f88f68467 0x9060568770847f))) (q (q (w 0x8f4088842d0a85 0x48408e84b7020a 0x107c4b642478232 0x1572123c24712de) (w 0x11ac12942598226 0x6ac4b2425b8a66 0x97652185c28357 0x1f3411d830707bd)) (q (w 0x10a11dc0b1013a 0xc2c021425f8942 0x186030811884c3 0x48e28981230c21) (w 0x31408280610201 0x9642e740618a72 0x17427d868c84b3 0x45408c80b701f6)))))) (q (q (q (q (q (w 0x14e408286b700c2 0x39c27d871c816f 0x41429c86b7016e 0x1fcc088406180c2) (w 0x3ee1098110816f 0x302131c02f0415 0x4742a6426584f2 0x9f40e88080823b)) (q (w 0x99e41a834c83a3 0x442136c20d0221 0xe2406e419d833a 0x442138c1570d5a) (w 0x263402141898312 0x8e011811084fb 0x94a066c0cd0731 0x1f3444b428785ee))) (q (q (w 0x2a419584a48513 0x10a145c223011e 0x3b41344295891a 0x10a134c53b034e) (w 0x8340a2416382c6 0x8363e6862c828b 0x242001c0030279 0x10da096c12f025a)) (q (w 0x121c021412f8b9a 0xa9621485be827b 0x2c2153c21305cd 0xa7c2da42b58572) (w 0x111c2fe429f8152 0x243c04642c98992 0x4e48d8012811b 0x16d20f8c1f10221)))) (q (q (q (w 0x16c2165c5fd0376 0x23da166c5dd0376 0x97411f42d78b26 0x27211fc5c303de) (w 0xd0c068425d8412 0x3d42e740d18412 0x1a7c51340f5839a 0x3cc12c84810a7a)) (q (w 0x44e0308113095e 0x8ee19e823b0871 0x154a12cc4810599 0x14fa166c51b08c2) (w 0x2c416ec2bd0376 0x7dc12c8481059a 0x60a058c4110e7e 0x2c420882598b02))) (q (q (w 0xb7e19e84408163 0x2c42ec85cb0b9e 0x8ee20f823a85c3 0x2c4240821b047d) (w 0x4a10dc2e10942 0xd410182070576 0x16d44c18223013a 0x15fc2fe81b50902)) (q (w 0xf1c10d85f90be2 0x44c11382e10162 0x111c2e74013844e 0xb2431d40b18bba) (w 0x4c0cc4113888e 0x23dc1bc828a836b 0x12043ee847f01e6 0x6d44bf89030552))))) (q (q (q (q (w 0x1dd20dac2270026 0x3e4024816b00c6 0x172c2ee85cf0b62 0x36c1ea832680c7) (w 0x120c2508043038e 0x10842da40db836a 0x18c25080db0b7e 0x10442458403063a)) (q (w 0x982031c1b508ba 0x6d403180db805e 0xbc0da826080c7 0x5ae0dd85dc81f3) (w 0xb7411941c780c6 0x7dc10982cd0086 0x122c0318257078a 0x71c25081b508ba))) (q (q (w 0x27c4021406381f2 0x176416f85ca81f3 0x10a0e3c25f00c6 0x19040e38203890a) (w 0x662031c063036a 0x6fc0fe41c78cc2 0xa0416c839b0872 0xb520dfc3db04fe)) (q (w 0x2c447b41fd80c6 0x1d52109c063043a 0x37c15081fd1262 0x2ea06fc0430426) (w 0x154a05dc0cb053a 0x2a405d869f01de 0x18c06f821d11ee 0x10c2ee85950c4e)))) (q (q (q (w 0x44206fc1fd0b8e 0x1e2c2dc40ef854e 0x23dc0dd829f0b7e 0x86e0da8063043a) (w 0x26944c8834f13e5 0x6d410e88f70436 0x7f402180df00c6 0x264410f895681bf)) (q (w 0x87447b82cb0102 0x10c06f80630bfa 0x44c30c40df83fa 0x1e2c106411381be) (w 0x1a7c05d420d86f2 0x44c10685cf0b72 0x6d410e88f7053e 0x37c03181fd0086))) (q (q (w 0x260c14f80ba81bf 0x23dc03185b50b96 0x7f402180df043a 0x9ec16b40bb80c6) (w 0x2044c8821d043e 0x10c0fe80bb131a 0xa944c140bb80c6 0xb7406540df84f6)) (q (w 0xff418582d501be 0x18c0da80bb0426 0x18e0da80bb0c82 0x18e03180f30a71) (w 0x81c04e40bb80f6 0x3ce12485ca81bf 0xf1206fc27701bd 0x44e39a81af0382)))))))) (q (q (q (q (q (q (q (w 0x18520d7c2f11175 0x172a0dac5ef083e 0x107c2fe41c186e6 0x47436e41fd8c76) (w 0xf9c2df411d884a 0x8364d08436840f 0xd5a109c1b50405 0x39e00580e70646)) (q (w 0x22a10dc2530a59 0x107414a42338102 0x9262358648847f 0x5ba12dc3db04b5) (w 0x7540ba416f83aa 0x6a60d4811082eb 0x4420b4c1690221 0x584088416d82da))) (q (q (w 0x1a6034811082c3 0x442036c1d500d9 0x7cc08841ed83da 0x846108811083e7) (w 0x8620d9c1d50365 0x7d4088421983aa 0x69e0d3811083eb 0x44213bc1d50c89)) (q (w 0x794088406580ca 0x83e107811083cb 0x442145c7530221 0x75437742958dbe) (w 0xa7e0ea87a2853b 0x442150c8090221 0x1ed408842a59092 0xaee26d8110854f)))) (q (q (q (w 0x442137c26f0221 0x1f1c08840938126 0xb5e0ea88ce859b 0x50a089c1d50225) (w 0x2414088414383aa 0xb760ea845885b3 0x169216fc7f10221 0x1bfc08842e183aa)) (q (w 0xb9e1df811085c7 0x442174c7f50221 0xdb408841bd837a 0x5060a0811085db) (w 0x44205ec0bd0221 0x151408842f58e42 0xbf617e8110860f 0x442184c78d0221))) (q (q (w 0xf5c088430d9256 0xc4e20c8110861f 0x442155c2ab0221 0x1dc408843278782) (w 0xcde26181108657 0xa3a1a1c3c30221 0x8f4088428f83aa 0xd3e2728110847b)) (q (w 0x4420e2c1d50389 0x75412241a18342 0x1060208110848b 0x4421aec9410221) (w 0x7ac0884145828a 0x11e023811083d7 0x4420edc1db0221 0x224c088406780ce))))) (q (q (q (q (w 0xb96172811086bf 0x4420d5c1ab0221 0x9a40884367908e 0x906120811084d3) (w 0x44208ec1d50239 0x1842574111881e 0x47608e804283ab 0x6021b4c981011d)) (q (w 0x8742b14181883a 0x15bc11f83eb06f2 0x28c2b585730aca 0x6ea11fc25700c6) (w 0x18c2b9823f0a72 0x49407282e2847f 0x9744e589c910da 0x60410a84f110d6))) (q (q (w 0x9ec2e785d50bb2 0x3e4320823f04be 0x1840dd40e58c82 0xd4c030816a81f3) (w 0xd4a0c0c0e504ae 0x396072825701f2 0x128407283fd09e9 0xc2428440e58302)) (q (w 0x60610e836881f3 0xb8e1ed825d84ae 0xcf4072821d0755 0xb8e07282e30bea) (w 0x17fa1b4c4bf0a8d 0xda42e7421b8436 0x96a171c27b05c6 0x23c2c3870510da)))) (q (q (q (w 0x13e412e8291043a 0xb8c30a802b0c5a 0x8fc12b81eb01ca 0x976033875684b7) (w 0x48425b82a50d52 0xcac08c4291820a 0x86c152868d015a 0xa4430885ef05ee)) (q (w 0x96c082806103aa 0x2b611f825703d6 0x2b42ee84bf0aa5 0x1fdc02782928437) (w 0x96e35c853b06aa 0x21b428d850d0aa5 0x39410d872904b6 0x8fc12b81eb0c82))) (q (q (w 0x18642fe833d0bba 0x2b40b980ad0c76 0xd210dc86b015b 0x9ec10d85d90cba) (w 0xfa4295896e8437 0xf32148c21b03aa 0x184430a85ef0c96 0x2b410d81d50522)) (q (w 0x18640b9806e815b 0x2b60dd806f815a 0x48425b823d09fd 0x3bc08c4121820a) (w 0x5ce0378411015a 0x93412784f30305 0xc3405982e700fa 0x161c29b825b00d2)))))) (q (q (q (q (q (w 0xff4077851b067e 0x5cc30c81210bfa 0x7ac10e808f0962 0xdc072823f04ae) (w 0x23a03ec06f0822 0x18c42fe821d0d5a 0xebc0728257015a 0x2b6037807d0226)) (q (w 0xfa40ea86ad12d9 0x1bc03e8113075e 0x12fc2a7406f815a 0x190403d806e80fb) (w 0x396124862c815b 0xc7c15c846d08d1 0x64c48482a30422 0x3be11187350306))) (q (q (w 0x486037803f0459 0x4820b9c1250479 0x2b4037803f01de 0x2b6037824308ba) (w 0x2b2077c37502fd 0x1be037803f0346 0x3e2056c2790195 0x3d4106812f031e)) (q (w 0x173c07985d90bba 0x1d6404740f58382 0x1d5c120847f1396 0x272403282d905be) (w 0x3d404e81f70412 0x173c0e685d90aba 0x11fc03740f58026 0x95c12f80f481f3)))) (q (q (q (w 0x53c03e412180de 0x4840da81fd04f6 0x95c07a84a1011e 0x10a03ec0f900de) (w 0x1bc009848d0d4e 0x97c12381b481eb 0x1f407ac0f5042a 0x3e60dd857280fb)) (q (w 0x1f403780130a72 0x4860b5807c8027 0x1cfa097c1bb00f9 0x5cc208861902b2) (w 0x4bc2a984bf0e52 0x486009807d0242 0x48408c81730229 0x1762009c01300fa))) (q (q (w 0x1f600985dd0cb6 0x13d202ac57d00a9 0x9ec250809d0e9a 0x18ea090c07d0026) (w 0x128400981210ebe 0x5aa03ec0f500fa 0x17f207ac07d04be 0x1f407a842d0376)) (q (w 0x91c2f7407d8026 0x3d612f842d0ef6 0x4e03e82150026 0x89a03ec1251065) (w 0x1bc239806f0026 0x1be20683048027 0x13f4090c01303c5 0x19408c412f8026))))) (q (q (q (q (w 0x5660978242829f 0x60209ec0130279 0x176409789a507b6 0xfc12b8013131a) (w 0x4bc2e7813d044e 0xae41c88470827b 0x28c298416b822e 0x606009805e82ff)) (q (w 0x59406582bd036d 0x6044c684a304f6 0x4bc113813d0026 0xaa4090412f82b2) (w 0x1b0c090413d8026 0xc2a0acc01300c6 0x247c1af41658026 0x4f4009812f006e))) (q (q (w 0x4f613d822504f6 0x25fa0c0c1f7030d 0x4860908013027a 0x8406481730231) (w 0x40407f80870516 0x4840828061029e 0x4bc009825702b2 0x874058808e8043)) (q (w 0x72a043c2570042 0x24640fb800d06f2 0x23c13d812f04ae 0x239c30c400d84ae) (w 0x4c043800d131a 0x89c1858021043a 0xa52006c0210026 0x53c08080ff0eca)))) (q (q (q (w 0x340828539044e 0x4bc01b801304ae 0x86379800d8042 0x87c00689791349) (w 0x89a043c0130102 0x8404380130dc2 0x3447e801304fa 0x59403d800d8026)) (q (w 0x4c239800c8027 0x34240855a801b 0x340a0401380c6 0x15b2043c4810043) (w 0x23450640b18416 0x34031855b0aca 0x156c3f780ba811b 0x236006808d08ee))) (q (q (w 0xe0c28383090a49 0x171c20b802d01a2 0x23400685c30fde 0x10c2478288805b) (w 0xb409a802d0906 0x27ac24081268177 0x1ec016c02d0176 0xb205dc00d0fde)) (q (w 0xcaa016c0bb08ee 0xa0c1dc40b5816a 0x143c05a85370a5a 0x2d630c843b0c96) (w 0x1d7c016c02d0425 0x1f3424484628177 0x128444b80f310d6 0xb40ff80bb13e2))))))) (q (q (q (q (q (w 0xfc09d802c8177 0xb44ae80d30176 0xb6016895d0406 0x8404640bb843a) (w 0x1a6a010c02d05aa 0x16d4456858702d6 0x2ec010802d001a 0x21b438285148193)) (q (w 0x17f419a85f507b6 0x1e4443689b681a3 0xbdc199858706f2 0x34419e83ab067a) (w 0x23dc010895d0022 0x23604680c90176 0x23401f813b0041 0x16d434d87cc8043))) (q (q (w 0x840168226807f 0x170c01682d48043 0x16e2010c00d0042 0xb4006802105aa) (w 0xb606183668043 0xb52046c5390041 0x4143dc80110406 0x34010853d011a)) (q (w 0x27fc3ed40bb8c82 0x142c08f81230e0a 0x8429e81d5020a 0x120404680bb001a) (w 0x11dc00680210a7a 0x8600680210a7a 0x10c006864d0ab5 0x4e00980630d82)))) (q (q (q (w 0x11dc031c00d0fd9 0x23403d8012811b 0x4e00984730026 0x5ec29283830395) (w 0x8400685b90b8e 0x26ec34881368177 0x2ec0b480b705b2 0x4c03281f302e6)) (q (w 0x78a032c02101f6 0x19603280b78616 0x18e006806309ed 0x7944dd83930205) (w 0x19e439a81ab0172 0x2e601080130822 0x2e2024c0490d19 0x2dc032806308ba))) (q (q (w 0x1174089802080c7 0x1b84379402180c6 0x8603189470042 0x18e01080870025) (w 0x342da84c50a41 0x1204010406380c6 0x26d412e402180c6 0x4c082802d0222)) (q (w 0x4e00680210a7a 0x4c01080f50429 0x11cc046807b0027 0x1a6c3e040138026) (w 0x3429f85b9043a 0x4c16a400d8026 0x360098243001a 0x132434f40138536))))) (w 0x340c481ef1306 0x218a72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,247603725700723652258024210438),(4,98967590600839),(6,186),(7,98967590600851),(8,9150666050926625734753),(9,59),(12,118205755318287),(16,9150666053675337891886),(17,1058448727105191982),(19,8188125263),(20,128654806835287),(21,16107331696),(23,15704481907),(24,124807254859944),(26,66524480462880),(27,16174653495),(28,131951261253742),(30,737845512785097024938428432422),(31,74961296842287817618276384),(32,1116995521522630702),(33,999534),(35,118210050646062),(36,8486326512911813492857),(38,9150666024533581332512),(40,86871082655759),(41,594258975559423404115272974367),(42,74962256072996693952176175),(47,131957100691578),(48,1761313),(51,716152614697680929),(52,87420772081710),(54,648596970684858415),(55,39380813544088269037154027066498580514),(59,131956831371311),(60,1040431573171953687),(62,64684246689392452439253131),(63,74957828498603295002517535),(64,15704932475),(65,15704973435),(66,495422350444249102),(68,103366643605651),(69,16108044410),(71,14362787926),(72,495421800352890894),(73,842269898751303726),(76,30239120154649),(77,963870386419859479),(78,3758489632),(81,1116992773749678110),(82,14351814606019314769930),(85,277330306866150144393750110242),(86,32989040082969),(87,16712024187),(88,1053929182410956830),(90,5030607089437908361009636586414126),(94,1080966727187955758),(96,30790016876566),(99,2373319253934111589751169952899106),(101,4026990624),(102,69519064235865466065895449),(103,74961887138119616733831215),(106,7969808679346279465096),(107,1080951332146298992),(108,30790016974886),(109,15705358451),(110,30239925518358),(111,62126098292768),(112,69823362131476081516896302),(113,264949393471234821048244518918),(114,594280736224176495480984231983),(115,1058463570847686771),(119,33853797202363193859080249),(120,56523849661879034245808142),(123,8892393607397393236000),(124,74962293205183314377572382),(125,132503030603822),(131,86871284777103),(132,9150666042125767680032),(133,10604445729),(134,1117024663345430560),(135,553973543646519313),(138,1245217),(139,62126433886240),(140,1179681),(141,463901001410535466),(142,128651048116257),(147,16108011642),(148,355825057190502431),(150,60476293931022),(152,30239724167190),(153,194621209395299),(155,94018043199622),(156,98416089710726),(157,16107126831),(159,92918531571846),(161,467997858884264295008499187759),(162,8892366574258851520558),(164,16175161561),(166,770172164820566063),(168,15705333875),(169,508967238281003055),(173,255045873156951779398740230154),(174,10847144912192706764806),(175,67075511279647),(176,92919940833326),(177,128658296488032),(182,127004801294382),(183,1035927981128998959),(184,355810761995796494),(186,1035927981061619759),(188,6510215200),(189,136351656902713),(190,149740858032515981467977709750960246636550),(191,5030488239636948639366060964503582),(192,1116992775025524768),(193,200),(194,8188272750),(197,14564384921),(198,132506923434153),(202,465521975853646970280265039886),(203,136905372819534),(204,15704416366),(205,10994736881380184383498),(206,102815948431406),(207,4058639506978097152031),(208,8671010148971480932398),(209,15436038191),(211,102815813951534),(212,129205167022126),(215,132506923171985),(216,136903694180430),(217,1053936882281431087),(221,1085496710933176352),(222,1058448728715903022),(223,2454451369740101830311414631702562),(226,579418808837617502599097942063),(227,131957100691571),(231,102816485359770),(232,8633630235774381400086),(233,950359589014364275),(237,8523238029752802369582),(238,4058499894839557218318),(239,128658296487983),(240,128658296430639),(243,16711884953),(244,98968060395688),(245,8671005642624014049326),(246,96768433111086),(247,1117024661197946937),(248,96768432914478),(250,93469629595694),(256,128653599170707),(258,517944196267687955),(259,1035927978041065519),(263,97318121644078),(264,132503030800430),(268,797231703320035375),(270,1761394),(275,1892466),(277,102816485367922),(279,15704473647),(280,102816350888050),(281,16108044466),(282,819754100241612915),(284,842273747646120104),(285,2434168957718266371149902758821920),(289,2039922),(290,8855473062466160353327),(293,9150404799262586429472),(296,129754922918058),(297,544983388365709337),(298,98967590625448),(300,132506990731409),(304,15705358458),(305,128650578845743),(306,30239120105494),(307,569507427738094486052137066518),(308,74961887160634318886207534),(309,74960116142580705794457630),(310,132503030833198),(311,846779545893888046),(312,616525272614081764629946949654),(315,131956831281199),(322,3793263735438554786575352534868118),(323,4464575984433388511257),(326,8486322015905900060754),(327,74962293205210808141635631),(331,62125561430054),(332,71031291804385585078034547),(334,833263249386504239),(335,851278747340455983),(336,1040428282355720238),(339,792727003308638254),(341,851283145722650670),(346,12683968544),(349,1058448727910498350),(355,16174784688),(356,1116954836505124896),(357,9150670557274964607008),(358,1085468126920122414),(359,32988570320927),(360,1121528809910419486),(361,128653196419186),(362,1499250),(363,70729060223373990318620719),(365,32989107322927),(366,8633918497493259206703),(368,797231153564221487),(370,8670987630975894478894),(372,1058449279075696686),(373,1049400842967154736),(374,842272097036230702),(375,1085466478256726161),(376,16174948497),(378,1062978719843835950),(381,8560329705973458714759),(382,8892371099301103083566),(383,8560262142083443318919),(384,544983387358937119),(385,842271545871089778),(387,1085496717980688430),(389,15705358447),(391,1085494515199189038),(392,86867861430287),(393,842273746303639598),(394,119309226369078),(395,69519949954308827194384399),(396,1121499673859096746),(399,98967926169768),(403,72844680538322124657705006),(404,1058448728715944075),(406,103907070435360),(407,10201341985),(408,495439944778072078),(411,716157013416009774),(413,7896026175310087708686),(416,124808731189362),(417,1085466478256726062),(422,252231818252902422),(423,71031291678273249297186862),(424,15235440754),(425,1117019165787865203),(427,963881381267652723),(428,508936997617000473),(430,842267148361449518),(432,48384350666774),(433,47834259308566),(434,136904768397465),(443,436896997912944662),(445,9150404794860983148576),(448,1117022462577901683),(450,30239791243289),(454,74962256073004386170961950),(461,544997684567400496),(462,3800466176182080233497),(463,463918595744325646),(464,842273197487636595),(470,134702725021810),(472,1080950779504091151),(473,66528238829624),(476,66527433523256),(477,66528238960696),(482,16175161520),(484,716157013214765191),(485,98967590600782),(486,3837386685927263756335),(487,711631420736790558),(488,6715326464353798389810),(489,968361341395017863),(490,16175161393),(499,8188125231),(504,1117024664621465768),(507,14161436786),(508,128655411011631),(521,1085496717980688557),(536,1099007514245226610),(547,66526963752992),(555,1035927975088218151),(557,30789547065375),(558,15436898419),(561,508963937866612783),(563,1117021912754921587),(565,1080990361923018823),(572,32988570443808),(573,6936818044912748806259),(574,963873134192189555),(584,2039894),(588,842273747041992818),(589,8634040081488521805939),(598,128655411290235),(600,1117025214511390934),(601,3800421137437027655711),(603,10200817688),(608,132506923581595),(612,62128917176352),(614,508966136890122288),(616,6899902032168378056819),(617,14315123789751604543522),(619,1053969871657287846),(620,13097638680887109738530),(622,3186983),(623,128658296397871),(624,3186987),(627,544988887064903712),(629,1035908187906162790),(631,6510280736),(633,65289410679054060817121415),(636,1080944184179867760),(654,65288783422201560281792648),(659,131953543487632),(668,1294369),(669,1116972981198831736),(670,12214255649),(680,6715330995445109481526),(700,819735405792378934),(702,131951059410991),(707,53332220182560),(708,16711598166),(713,391843957598208031),(717,129207783759947),(805,1117019159009239136),(813,544997681010171936),(823,797197610338566158),(838,80273610948704),(844,1058449279075737739),(845,1117010367546597430),(847,136351656443961),(848,102815008735374),(850,1638588),(852,87971601784979),(867,6936818045460759527558),(870,80273610948686),(874,4058499894839288782862),(882,1080950775276232734),(884,128656954572938),(890,131946630225967),(898,16107307089),(904,1117021357562339383),(921,102816283967647),(922,132506923581610),(924,252231819058208790),(928,1058470167984726155),(930,2040035),(933,1859767),(939,657603620183785518),(951,103366643679391),(964,508966138030972975),(965,4464575989931483717654),(968,136353804386393),(974,115462278439051),(980,64684246680382504472526987),(987,391843957598109727),(998,508960090113040416),(1003,824246703410593939),(1008,14315123789751940145186),(1009,115462278439071),(1011,102816485294234),(1019,87421443268750),(1029,103366643761299),(1036,98416425255046),(1043,11031603344631304355874),(1044,508967234186854414),(1045,495422350444281870),(1050,1035927976296177703),(1053,9150620988537844391975),(1054,4169459582458443063310),(1062,4058639521273291726862),(1074,111063292403859),(1077,62126165450784),(1078,87421443252359),(1082,103366643761311),(1098,8892141388778314014750),(1100,136905036882101),(1103,824245599737683998),(1110,1080963972637270070),(1112,819741997224288271),(1113,1085496713618268303),(1121,824246703410593945),(1133,124806650757288),(1140,129206710657163),(1146,355810761995763743),(1150,15704383535),(1156,132506923376816),(1164,66524144861216),(1180,5829819706114920800298),(1187,15435948079),(1195,544983387359035423),(1198,16107036719),(1200,15906463915),(1203,8855473083357954695207),(1205,53330072436767),(1208,770176012641493006),(1211,614087779435331775747003375647),(1213,69519064343934264601337886),(1216,544992736026746935),(1217,136351656296505),(1228,1058457524204880006),(1237,1058470170803527819),(1245,824252750724522122),(1249,1638581),(1261,842273747645841542),(1264,69521130654046725679284274),(1275,4169428084752130891790),(1284,842260551761551505),(1300,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbd4206839b0179 0x1332016c00d08ba 0xb430885f5067a 0xaec0f6804103ee) (w 0x117417a82e5081a 0x3401080bd0352 0x1342010c02105aa 0x202a016c00d0726)) (q (w 0x102c006802d0952 0x340d4845d05ea 0x8423b80210486 0x32016c1c70043) (w 0x8ac00640638452 0x1ee161800c80cb 0x32043c1a50019 0x6a4006408d835a))) (q (q (w 0x2e6181800c816f 0x3205dc0ed0019 0x3a400640c981d6 0x34e156800c81a3) (w 0x32074c2af0019 0xac400640eb8566 0x3ce15b800c81db 0x3207ac0130335)) (q (w 0x69c0064101833a 0x44e118800c8223 0x3208fc2c50019 0x1e7400641218d42) (w 0x4be43a800c8247 0x3209ac4670019 0x8e4006413d9132 0x53e474800c8283)))) (q (q (q (w 0x32044c0890019 0x4c01e415990ca 0xf60e7800c8027 0x320b2c26f0019) (w 0x11f400640938126 0x5ae16b800c82d3 0x320a1c1430019 0x1b1c00641739412)) (q (w 0x62616e800c830f 0x320c7c9ab0019 0x11ec006419b8932 0x696174800c833b) (w 0x320d3c3290019 0xbb400641a9837a 0x6b63b7800c8357 0x320dac2510019))) (q (q (w 0xeb400640bd817a 0x6f617a800c836f 0x320e0c3070019 0xa6400641c787f2) (w 0x73618c800c8397 0x320e7c6990019 0xc400641d58fc6 0x78e189800c8063)) (q (w 0x320f2c2ab0019 0x134400641f3864e 0x80e209800c83fb 0x32078c0f10019) (w 0x12b400642098742 0x836218800c8417 0x32109c34f0019 0x6840064215850a))))) (q (q (q (q (w 0x86e3f3800c8343 0x32020c0410019 0x65400642238e66 0x8961ae800c832b) (w 0x320a2c1450019 0x76c0064047808e 0x386070800c83b7 0x32114c2e50019)) (q (w 0x8c006422b93b6 0x36134800c8047 0x18c2116c02100bd 0xb410e407f80fe) (w 0x164c16481ee8463 0xfe01f85c28473 0x15bc2b5817f0ae5 0x87c01f823902ff))) (q (q (w 0xf4201fc08f0102 0x20410f803f0d3e 0x8b41188243011e 0xb629c802d0042) (w 0x84016808300bd 0xde403f85728043 0xb6047828d0d36 0x1ec12a8211058d)) (q (w 0x20405b8260807f 0x2dc0cc405f816e 0x17ba03fc0b70616 0x16e42b286110966) (w 0x8741a5808f005a 0x17c069807f0dd2 0x702016c0b70222 0x1cd202fc02108ba)))) (q (q (q (w 0x79410880318062 0x63a03fc0e901e6 0x84c4cc814f06a2 0x7a40f682a702c2) (w 0x1fc03281130686 0xb4010814500be 0x98203fc0db00bf 0xfdc09140db8102)) (q (w 0x7c40b0813f008a 0x44c1a181e903da 0x17c03f80db00ca 0xb60108145005a) (w 0xb401087450381 0xb40cc8242808b 0x8a2016c0450616 0x6a40cd81f308ba))) (q (q (w 0xc40744045816e 0x114049826d0282 0x126a018c0b7059a 0x44401f832502b2) (w 0xc2c0418042807f 0xb401080318062 0xb6024853a8043 0x592022c2b90399)) (q (w 0xd4a007c00f023e 0x8a024c021008e 0x17e0f5821300d2 0xde43c883370019) (w 0x1ba2006c0d1008e 0x20410583f70356 0x34277406981a2 0x11c04780d105a6)))))) (q (q (q (q (q (w 0x8402480d100be 0x12402f8162801b 0x17c00680690042 0x36010804901a2) (w 0x41407f820100cd 0x84068805f001a 0x2d42ff400d8092 0x2f400885ef008e)) (q (w 0x3401081e30062 0x117425481bc801b 0x84068805f034a 0x3405782610023) (w 0x26ec08140118022 0x3423b80108043 0x46032803c801b 0x2dc018c02f0115))) (q (q (w 0x41a024c00d044e 0x3400782a1041e 0x1240fe821b0046 0x82410d81e8801f) (w 0x89c00780308047 0xf8c17d400f801a 0x3423f803e8093 0xfe05b8101001e)) (q (w 0x3c187802301e5 0x34113803f001a 0x3c0698232801f 0x270c12a4023816e) (w 0x5b423f804905fa 0x40400680c9044a 0x8c05b8151001e 0xd2011c00d044e)))) (q (q (q (w 0x15e409c80e90572 0x2ec06480230a76 0xd42dc403f801e 0xae4047870509ce) (w 0x24c293819d08fe 0x7d402081a1001e 0xfc006802302da 0x6d446d40318062)) (q (w 0x1d5a01fc7350822 0x82401f404180d6 0x340118031061e 0x135c21f81b4807f) (w 0x240b681f5003e 0x24c07d826d0082 0xc3c00780c90176 0xfc00680230062))) (q (q (w 0x120400682270a72 0x260068473001a 0x3408081db044d 0x824070400f8012) (w 0x34004800f008e 0x17ba004c00d044e 0x1204004400f8662 0x644144009801a)) (q (w 0x49c004827706a6 0xae429c804d0326 0x5644b08380801b 0x3600680ed046a) (w 0xa5c415811b062d 0x196c004401f83fe 0x20ec47a85fc8047 0xc600481ff0046))))) (q (q (q (q (w 0xf6c23188ad0b71 0x7fc01885bf0b8e 0xc6004826b0012 0x9dc018803903f9) (w 0x3629c800d0012 0x4e0dc88270025 0x2413b8193003d 0xc402282ce8063)) (q (w 0xc600481ff001a 0x22c42c489f70b71 0x3401885bf0b6a 0x7fc0a6400d8012) (w 0x24006855b0ad6 0x11e415c80ea801b 0x36006800903fe 0x259c2b7819300a5))) (q (q (w 0x7f4006800904ee 0x3400482770072 0x88413a80d8801b 0x3629c800c8063) (w 0x30201fc1a30011 0xc448c87e1014a 0x16c4c185f10afe 0x64c337404180ae)) (q (w 0x11740048735078a 0x11e01784b5008b 0x11c024c01906a5 0x24240fb8170808f) (w 0x65c026c1830326 0xbc029c0090e6a 0x15c02d819680af 0x11740178009008e)))) (q (q (q (w 0xb440248044808f 0xbc10184b5008e 0x3622e800d007e 0x54c29783d906c9) (w 0x1034175849c807f 0x6fc2e3813d08da 0x11e13985bb0aee 0x49c00684110279)) (q (w 0xb841a280f68093 0x1cd420883c50d4a 0x124318827b00f6 0x340a3845d0012) (w 0x27c1024049824e 0x241f3804880af 0x240ef8009040e 0x64c0cf85f48093))) (q (q (w 0x17e2b580090e6a 0x4f42068385007d 0x18c201fc62d0012 0x18b4004803f0cb6) (w 0x18b201fc56b00be 0xfc0fb83c503fe 0x53439a403f8012 0x21202fc02f0012)) (q (w 0x1960048157096a 0x25ac4c181e70361 0x17e41ac85290bde 0x196004806500b6) (w 0x4f420687890ac9 0x15bc2b0886b0146 0xfc004805f00ca 0x3402484b5005e))))))) (q (q (q (q (q (q (w 0xf14017405f88ba 0x23c054819480cb 0x19e03d800908ea 0xbe401280750635) (w 0xcc06a803b09f2 0x14cc04b80a5070e 0x23c0c18099069a 0xfc431d81ef0602)) (q (w 0x188401c84d300ce 0x7fc0fd81f90b1a 0x55c0a3816f046e 0x96004857d007e) (w 0x194012805b0de9 0x3402484b5005e 0x17c0fb800908ba 0x941e286e4804b))) (q (q (w 0xbc004805f03ee 0x22c441540258092 0x1cd41e2819303ee 0x21aa019c4b50012) (w 0xe62e18479008e 0xc5424f84b50012 0x16fc01985c303fe 0x1174024802f004a)) (q (w 0x3629c8009001a 0xd8a012c1d90181 0x1174260403384e2 0x3400480770077) (w 0xb040378404807f 0x7fc0c9802304ea 0x152c00f886b022e 0x11aa00fc0090c5a)))) (q (q (q (w 0x214229836303fe 0x4c400f815701ba 0xfc26084b50012 0x3404780a908ba) (w 0xc402b817c8047 0x15fc08b81ff01be 0x1641d884570be2 0x12d4004802300b6)) (q (w 0x1174006803f0982 0x25c0c583708047 0x7bc04c834d0a66 0x1bd409482f303fe) (w 0x102c18e839508ea 0x55c04280910326 0x8c00c812d003e 0xfc26084b50012))) (q (q (w 0x45a00fc45d001a 0x7fc06f82970026 0x8e0dd8a288027 0xc4009856f0406) (w 0x55c2b3855507ea 0x2400f856b0856 0x8d4078401388ba 0x10ac18a83f50072)) (q (w 0x242e181ff0b7e 0xec01f80c91162 0x78400680090026 0x75c48c400d8012) (w 0x4e02d85fd0082 0x1c4403c802508b5 0x242398199084e 0xbc00480b1001a))))) (q (q (q (q (w 0x7c13185c0803f 0xdc011401f8012 0x11cc004838d003e 0x57c1654023801a) (w 0xf5422d40258012 0xae40da819c8063 0x7dc41582cf0326 0xe62088009078a)) (q (w 0xee191808d080d 0x8c01284b50071 0x9640284025803e 0x10440068009004a) (w 0x960068473003e 0x3201cc13b0011 0xdf4055403f88fe 0x88431d83b30776))) (q (q (w 0x164c22d886b08a2 0x6e411d86188083 0x9ec0ff811703ba 0x4c4020898303de) (w 0xe401f808f0152 0x2574011800d078e 0x8c0098009004a 0x11cc00640138012)) (q (w 0x3d2009c0130047 0x1374270815d0002 0x5dc13f81b909a6 0x23d422d82cf03ba) (w 0x170c0ff8001885a 0x16ec2bb83f5078e 0x9600485b50b8e 0xf1c00483d50001)))) (q (q (q (w 0x16d4458802507ea 0x16ec2bb855b0012 0x8c2e3800d003e 0x38c04840018026) (w 0x4e1178008801b 0x200fc4810001 0x12a407540238906 0x9604680bb0076)) (q (w 0x54a01cc4770001 0x17fc17b81290b36 0x1174264864b0c22 0x111c2f6403b8012) (w 0x257401d85ef0bfa 0xafc065403b8012 0xec086403f84fe 0x8e01c8023003e))) (q (q (w 0x15bc2b0889f0f99 0x8c2b280230002 0x8c017813a8047 0x13439a40238012) (w 0x117402d80398012 0x50401e403b8012 0x24e2023c3cb0083 0x64c0fb8047042e)) (q (w 0xec39a84c1078a 0x117401180010406 0x664004801f128e 0xee00f8009128e) (w 0x14410b80411129 0x42608039078a 0x80c004803b0ac2 0x664011801f08ba)))))) (q (q (q (q (q (w 0x2401d8561085a 0x4dc0fe40018a72 0x3f400d806c803f 0x1740b5402381fe) (w 0x1ea201cc00901fe 0xe40b5812500ba 0x13c41540398012 0x7fc15a80888077)) (q (w 0x25c411140418012 0x7fc196819c808f 0xfbc24a81908093 0xa7c4b082550956) (w 0x74c0ea8049010e 0x18c0ff80470396 0x13c0388073008e 0x7fc020810301fa))) (q (q (w 0x5d400f802b0306 0x40e584730012 0x14cc05685c28083 0x8d407682b9022e) (w 0x7f41ab8961027a 0x24020800710da 0x344248835b0002 0x4aa020c0010332)) (q (w 0x8c036801f0fee 0x952024c0090002 0x60c08182ff07de 0x258405981e7027a) (w 0x7f404383570256 0x72c0118049000e 0xd6c0cc80010012 0x34402083490922)))) (q (q (q (w 0x3fa020c4770002 0x13602e810300fa 0x7f411a814b0365 0x11cc13b40518312) (w 0x7a020c0090082 0x46408a804d02e6 0x3f407f801b00c2 0xb6a02bc001020a)) (q (w 0x1aa425b81ff04f2 0x6b400f82b90056 0x14f4030800902d2 0x41407e80ff0036) (w 0x34423b80410002 0x72c0cc40418002 0x1fda00fc001003e 0x166005817300da))) (q (q (w 0x16401580410495 0x16e00f80090002 0x92c059803b0205 0x64c020800903fe) (w 0x402d800703fa 0x241e980548077 0x1854000804100b6 0xec30a81090076)) (q (w 0xee00080d10082 0x64012822b008d 0x6601780010012 0x11c111804f0041) (w 0x2400c80e70456 0x13e200cc02f0002 0x640ff802b004a 0xec0218009005e))))) (q (q (q (q (w 0x17f41bc85ec8033 0xc7400783310b0e 0x13c003848306ae 0xf2438280c30206) (w 0x10400080190186 0x1204016400f8076 0x4068800e8033 0x15a007c00912ba)) (q (w 0x86000800f01a2 0x8408288c30229 0x3e007800101a2 0x8622b82650a51) (w 0x6bc01e8217063d 0x2c00088190446 0x40c45980fc804b 0x400481c7004a))) (q (q (w 0x2e007800b0092 0xbc409e818d063d 0x960d784110e6a 0x8a005c00b003d) (w 0x1d1400480250256 0x4005800f000a 0x40c0278052803f 0x1d14005801f0166)) (q (w 0x11200fc001001e 0x4081804f08fe 0xbea011c001018a 0x864221834702ce) (w 0xf141a98259051e 0x1004043800f0012 0x1c0fe835707fe 0x7c007800b0046)))) (q (q (q (w 0x1c002800900a2 0x2e24180058016 0x4ac12a80750319 0x88c0a181c30206) (w 0x61c3eb80bf00b2 0x11dc00480190456 0x85414e851c8033 0xf14095874b080a)) (q (w 0x242088149026a 0x407e800f08ee 0xf240818015003a 0x39c00c80070186) (w 0x1400780010016 0xbdc01940058332 0x40688004800f 0x2e15c837a800b))) (q (q (w 0x23f424084730595 0x142168947001e 0x120402b80058012 0x4dc02c8114801f) (w 0x11743a0881901e6 0x3fc00d8009001e 0x4002810501fa 0x3c017811c801f)) (q (w 0x406880050012 0x1609b80f28003 0x1492007c0010485 0x1ce44f085b9073a) (w 0x6600082d4802b 0x89a00dc0010439 0x259c3db401d8002 0x5ec435856f0b86)))))))) (q (q (q (q (q (q (w 0x6c04782270216 0x7e00780010012 0x147c2b280cd0ab5 0x6c047801d0062) (w 0x3c0bd810b003e 0x14ba00fc00105aa 0x1e0048279000e 0x16e4292839d0b7d)) (q (w 0x612003c17b000e 0x87c00a402383a2 0x240af80070052 0x16d2003c09b011e) (w 0x6c04d80070042 0x1e00f8009003a 0x15bc01b80231451 0x9e400d809b10d6))) (q (q (w 0x42c003851f0ab6 0x1e004801f11fa 0x7c00380830025 0x11ac129863a800f) (w 0x2443585c30a66 0x2400e80cf065e 0x6c047800f02f6 0xf1408a81808027)) (q (w 0x184200ac013001e 0x14b42f78619050e 0x743c8808f09de 0x7e007801b022a) (w 0xbc409080170389 0x4ac2a8804d0072 0x32c15c81ad025e 0x4c06881c7003e)))) (q (q (q (w 0x454004800f02f6 0x64003801b002a 0x4e07c855a800f 0x56004883b01b9) (w 0x20d4188883d0c29 0x39200bc2770aca 0x9d426c401984ee 0x643db86d50266)) (q (w 0xec42c689670c42 0x2413b80010ade 0x260c13d89768033 0x2400b81ff12d6) (w 0x5c0bf8564802f 0xfd400d808f0032 0xcea00bc00f003a 0x16d42df88b1115a))) (q (q (w 0x2400b85b9043a 0xeca00bc01d0002 0xd44c0896b018e 0xddc318827b06f2) (w 0xd8200cc0a90262 0xbdc1e6834d01de 0x5e419c801902ae 0x6604780a90012)) (q (w 0x644c183d512d5 0x3c00b801b085e 0x1a7c1334019803a 0x23c00480a90032) (w 0x4c00e800f0036 0x171a009c00f002e 0x23c00985b9088e 0x416a800f0036))))) (q (q (q (q (w 0x22c4456839e8027 0x5e2dc85b50b7e 0x52009c5390025 0x255c040821f0152) (w 0x137c0218081043e 0x4c00d808f0012 0x56a00ac00f003a 0x14fc0fc8321007e)) (q (w 0x137c2dd809d109a 0x28417b88b10b82 0x171c2dc85b50f16 0x2400e85bf001e) (w 0x400a821d011e 0xc8400140198026 0x9fc071884d03ba 0x15dc26f81550032))) (q (q (w 0xbdc45885c10b76 0x16d43c580a1014e 0x16fc00785c70b72 0x8740478009003a) (w 0xe0098001002a 0xf6417782f10895 0x171c08783b90a0e 0x23c00780170d36)) (q (w 0x740048015043a 0x4c040820b0002 0xa0413f800c802f 0x16ec26f8003002e) (w 0x29c45880130b82 0x16e42da878b0142 0x742df800f0b8e 0x5410e808f0012)))) (q (q (q (w 0x16fc2da80270002 0x25ea001c015003a 0x24040821f003a 0xf3c00981850ab6) (w 0xc2b980010012 0x14e400082d5001e 0x35c02684f88007 0x27da006c02b10da)) (q (w 0x3fc27586cd009e 0x5cc4368125009a 0x134346808f000e 0x5cc00d800d01a2) (w 0x74001800710da 0xd042548408801b 0x73c0a78323011a 0x1c140bc4013834e))) (q (q (w 0x2400d808f048a 0x46200ac01d001a 0x12006c015001a 0x6c068804d0172) (w 0x1c0b9886d0002 0x2cc27940058006 0x72410c829d027e 0x60c255820d012a)) (q (w 0x4c0db83c50022 0x1c000800901a2 0x6c25884110006 0x1400680010486) (w 0x12c005812e800f 0x3441fb86e903aa 0x1400780030002 0x10c00380810012)))))) (q (w 0x46400e8009128e 0x82d5000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h95 h96 h97 h103 h109 h110 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1192,Z2745,Z4117⟩,⟨Z405,(R u32 Z1412 32),(R u127 (R u123 Z3062 123) 127),Z405⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,Z3897,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z997 82),Z2240,(R Z3994 u103 103),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1239,(R u63 Z2815 63),Z4145⟩,⟨Z525,Z1457,(R u63 Z3137 63),Z525⟩,⟨(R u32 Z796 32),Z1868,Z3921,(R u32 Z796 32)⟩,⟨Z1053,(R u63 Z2401 63),Z4023,Z1053⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2901,(R u65 Z231 65)⟩,⟨Z551,(R u32 Z1514 32),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z551⟩,⟨(R u82 Z902 82),Z2021,(R Z3945 u78 78),(R u82 Z902 82)⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2583 82) 98),Z4045,(R u82 Z1103 82)⟩⟩,⟨⟨Z331,Z1369,(R u123 Z2954 123),Z331⟩,⟨Z656,(R (R u32 Z1631 32) u160 160),Z3498,Z656⟩,⟨Z949,(R (R Z2195 u59 59) u171 171),(R Z3969 u103 103),Z949⟩,⟨(R Z1155 u151 151),Z2673,Z4081,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),(R Z2751 u125 125),Z4121⟩,⟨(R u65 Z446 65),Z1428,Z3091,(R u65 Z446 65)⟩,⟨Z781,(R u98 Z1826 98),Z3902,Z781⟩,⟨(R u82 Z1007 82),Z2259,Z4007,(R u82 Z1007 82)⟩⟩,⟨⟨Z172,Z1267,(R u63 Z2823 63),Z4150⟩,⟨Z531,Z1479,(R u126 (R u110 Z3223 110) 126),Z531⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u34 Z1918 34),(R Z3928 u103 103),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1064,(R (R Z2459 u46 46) u176 176),Z4029,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),(R (R Z2909 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z562,(R u63 (R u32 Z1557 32) 63),(R u63 Z3272 63),Z562⟩,⟨(R u82 Z909 82),(R (R (R Z2061 u102 102) u103 103) u112 112),(R Z3954 u78 78),(R u82 Z909 82)⟩,⟨(R u82 Z1113 82),(R (R Z2615 u59 59) u179 179),Z4051,(R u82 Z1113 82)⟩⟩,⟨⟨Z343,Z1381,(R u126 Z2992 126),Z343⟩,⟨(R u109 Z660 109),(R u34 (R u1 Z1668 1) 34),Z3641,(R u109 Z660 109)⟩,⟨Z960,(R u123 Z2206 123),Z3974,Z960⟩,⟨Z1167,Z2690,Z4095,Z1167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1215,(R u126 Z2781 126),(R Z4135 u112 112)⟩,⟨(R u65 Z452 65),Z1440,(R u123 Z3099 123),(R u65 Z452 65)⟩,⟨Z786,(R u98 Z1836 98),Z3911,Z786⟩,⟨Z1021,(R u110 (R u109 Z2309 109) 110),Z4011,Z1021⟩⟩,⟨⟨Z184,Z1280,Z2869,Z4156⟩,⟨Z542,(R (R Z1496 u95 95) u125 125),(R u63 Z3235 63),Z542⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u167 167),Z3935,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1071,Z2499,Z4034,Z1071⟩⟩,⟨⟨Z308,(R u82 Z1332 82),Z2919,Z308⟩,⟨Z597,(R u63 Z1566 63),Z3318,Z597⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2102 109),(R Z3958 u78 78),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1121 82),Z2624,Z4057,(R u82 Z1121 82)⟩⟩,⟨⟨Z384,(R Z1388 u95 95),(R u127 (R u123 Z3045 123) 127),Z384⟩,⟨(R (R Z695 u46 46) u142 142),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3799,(R (R Z695 u46 46) u142 142)⟩,⟨Z966,(R Z2218 u111 111),Z3978,Z966⟩,⟨(R (R Z1179 u95 95) u119 119),Z2695,(R Z4106 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1229 u96 96),(R Z2802 u102 102),(R Z4139 u112 112)⟩,⟨Z518,(R Z1446 u96 96),Z3111,Z518⟩,⟨(R u32 Z791 32),(R u98 Z1841 98),Z3915,(R u32 Z791 32)⟩,⟨Z1039,(R u63 Z2388 63),Z4017,Z1039⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1293 18),(R Z2884 u184 184),Z4162⟩,⟨Z546,Z1500,(R u63 Z3240 63),Z546⟩,⟨(R u82 (R u65 Z864 65) 82),Z2013,(R Z3940 u78 78),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1081 18),(R Z2539 u97 97),(R Z4041 u112 112),(R u18 Z1081 18)⟩⟩,⟨⟨Z317,(R (R Z1363 u59 59) u155 155),(R (R Z2938 u59 59) u185 185),Z317⟩,⟨Z615,(R u32 Z1617 32),Z3489,Z615⟩,⟨Z936,(R u34 Z2132 34),Z3963,Z936⟩,⟨Z1136,Z2647,Z4061,Z1136⟩⟩,⟨⟨Z401,(R u32 Z1400 32),(R u127 (R u123 Z3055 123) 127),Z401⟩,⟨Z755,Z1781,Z3866,Z755⟩,⟨(R u18 Z974 18),Z2229,Z3984,(R u18 Z974 18)⟩,⟨(R u32 Z1184 32),Z2717,(R Z4110 u103 103),(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1197 32),(R (R Z2747 u119 119) u125 125),Z4118⟩,⟨(R u65 Z437 65),(R u32 Z1413 32),(R u127 (R u123 Z3063 123) 127),(R u65 Z437 65)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1810 34),Z3899,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2242,Z3996,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1248,(R u63 Z2817 63),Z4146⟩,⟨Z528,(R Z1469 u157 157),(R u63 Z3139 63),Z528⟩,⟨(R u32 Z797 32),(R u109 Z1898 109),Z3922,(R u32 Z797 32)⟩,⟨Z1057,(R u63 Z2402 63),(R Z4025 u112 112),Z1057⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),Z2904,(R u65 Z232 65)⟩,⟨Z555,(R u126 Z1533 126),(R u63 Z3269 63),Z555⟩,⟨(R u82 Z903 82),Z2031,(R (R Z3949 u78 78) u103 103),(R u82 Z903 82)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2586 82) 98),Z4046,(R u82 Z1107 82)⟩⟩,⟨⟨Z332,(R u123 Z1371 123),Z2958,Z332⟩,⟨(R u109 Z657 109),(R (R u32 Z1632 32) u160 160),Z3517,(R u109 Z657 109)⟩,⟨Z950,(R (R Z2196 u59 59) u171 171),Z3970,Z950⟩,⟨Z1156,Z2679,(R Z4085 u112 112),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,(R (R Z2752 u119 119) u125 125),Z4122⟩,⟨(R u65 Z447 65),Z1429,(R (R Z3093 u59 59) u188 188),(R u65 Z447 65)⟩,⟨(R u32 Z783 32),(R u98 Z1827 98),(R Z3906 u103 103),(R u32 Z783 32)⟩,⟨(R u82 Z1008 82),Z2269,Z4008,(R u82 Z1008 82)⟩⟩,⟨⟨Z174,Z1268,(R u63 Z2824 63),Z4153⟩,⟨Z532,Z1481,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z532⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z1964,Z3929,(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1065,(R Z2460 u176 176),Z4030,Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R (R Z2910 u119 119) u128 128),(R u65 Z239 65)⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z3273 32) 63),Z565⟩,⟨(R u82 Z910 82),Z2064,(R Z3955 u78 78),(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),(R (R Z2616 u59 59) u179 179),(R Z4053 u103 103),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z348 u103 103),(R u123 Z1382 123),(R u126 Z2998 126),(R Z348 u103 103)⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1669 1) 34),Z3756,(R u109 Z663 109)⟩,⟨Z961,(R u123 Z2210 123),Z3975,Z961⟩,⟨(R Z1176 u95 95),Z2691,Z4099,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,Z2783,(R Z4136 u112 112)⟩,⟨Z459,(R Z1442 u96 96),(R u123 Z3100 123),Z459⟩,⟨(R u32 Z787 32),(R u98 Z1837 98),Z3912,(R u32 Z787 32)⟩,⟨Z1023,(R u110 (R u109 Z2311 109) 110),Z4012,Z1023⟩⟩,⟨⟨Z185,Z1283,(R Z2880 u184 184),Z4158⟩,⟨Z543,(R (R Z1497 u95 95) u125 125),(R u63 Z3236 63),Z543⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u167 167),Z3936,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1072,Z2513,Z4036,Z1072⟩⟩,⟨⟨Z309,(R u82 Z1334 82),Z2931,Z309⟩,⟨Z612,(R u63 Z1571 63),Z3325,Z612⟩,⟨Z917,(R u109 Z2103 109),(R Z3959 u78 78),Z917⟩,⟨Z1126,(R u123 Z2635 123),Z4058,Z1126⟩⟩,⟨⟨Z387,Z1394,(R u127 (R u123 Z3049 123) 127),Z387⟩,⟨Z724,Z1746,Z3800,Z724⟩,⟨Z967,Z2223,Z3979,Z967⟩,⟨(R (R Z1180 u95 95) u119 119),Z2697,(R Z4107 u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1230 u96 96),(R u63 Z2808 63),Z4142⟩,⟨Z519,Z1447,Z3112,Z519⟩,⟨Z792,Z1850,Z3916,Z792⟩,⟨Z1048,(R u63 Z2390 63),Z4018,Z1048⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R Z2885 u184 184),Z4163⟩,⟨Z547,(R u32 Z1501 32),(R u63 Z3244 63),Z547⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R Z3942 u78 78),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1087 18),(R u34 (R u18 Z2551 18) 34),Z4042,(R u18 Z1087 18)⟩⟩,⟨⟨Z320,(R (R Z1364 u59 59) u155 155),(R u123 Z2940 123),Z320⟩,⟨Z616,(R (R u32 Z1628 32) u160 160),Z3491,Z616⟩,⟨Z940,Z2170,Z3964,Z940⟩,⟨(R Z1151 u151 151),Z2652,Z4062,(R Z1151 u151 151)⟩⟩,⟨⟨Z402,(R u32 Z1401 32),(R u127 (R u123 Z3056 123) 127),Z402⟩,⟨(R Z772 u111 111),Z1782,Z3868,(R Z772 u111 111)⟩,⟨(R u18 Z981 18),Z2230,Z3985,(R u18 Z981 18)⟩,⟨(R u32 Z1187 32),(R Z2721 u181 181),(R Z4111 u103 103),(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),(R (R Z2748 u119 119) u125 125),Z4119⟩,⟨(R u65 Z440 65),Z1423,(R u123 Z3068 123),(R u65 Z440 65)⟩,⟨Z777,(R u34 Z1811 34),Z3900,Z777⟩,⟨(R u82 Z999 82),Z2257,(R Z4000 u112 112),(R u82 Z999 82)⟩⟩,⟨⟨Z139,Z1251,(R u63 Z2820 63),Z4148⟩,⟨Z529,(R Z1470 u157 157),(R u126 (R u110 Z3220 110) 126),Z529⟩,⟨Z808,(R (R (R Z1901 u97 97) u102 102) u103 103),Z3923,Z808⟩,⟨Z1058,(R (R Z2456 u46 46) u176 176),Z4027,Z1058⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R (R Z2906 u119 119) u128 128),(R u65 Z233 65)⟩,⟨Z556,(R u126 Z1535 126),(R u63 Z3270 63),Z556⟩,⟨(R u82 Z906 82),Z2056,(R Z3950 u78 78),(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2587 82) 98),Z4047,(R u82 Z1108 82)⟩⟩,⟨⟨Z334,Z1375,(R Z2963 u125 125),Z334⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z3632,Z658⟩,⟨Z951,(R u123 Z2199 123),(R Z3972 u112 112),Z951⟩,⟨Z1158,Z2680,Z4091,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,Z2753,(R Z4133 u112 112)⟩,⟨(R u65 Z449 65),Z1430,(R (R Z3094 u59 59) u188 188),(R u65 Z449 65)⟩,⟨Z784,(R u98 Z1828 98),Z3907,Z784⟩,⟨(R u82 Z1009 82),(R (R Z2270 u106 106) u112 112),Z4009,(R u82 Z1009 82)⟩⟩,⟨⟨Z175,Z1273,(R u63 Z2826 63),Z4154⟩,⟨Z539,Z1490,(R u63 Z3232 63),Z539⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u167 167),(R Z3931 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1069,(R (R Z2461 u46 46) u176 176),Z4031,Z1069⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R u82 Z1329 82),(R Z2911 u128 128),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨(R Z588 u140 140),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z3274 32) 63),(R Z588 u140 140)⟩,⟨(R u82 Z912 82),Z2067,(R Z3956 u78 78),(R u82 Z912 82)⟩,⟨(R u82 Z1115 82),(R (R Z2619 u59 59) u179 179),Z4054,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z349 u103 103),(R u123 Z1383 123),(R u126 Z3004 126),(R Z349 u103 103)⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),Z3765,(R u109 Z664 109)⟩,⟨Z962,(R u123 Z2212 123),Z3976,Z962⟩,⟨(R (R Z1177 u95 95) u119 119),Z2692,(R Z4103 u103 103),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1224,(R u126 Z2788 126),(R Z4137 u112 112)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R Z1443 u96 96),(R u123 Z3101 123),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u32 Z789 32),(R u98 Z1839 98),Z3913,(R u32 Z789 32)⟩,⟨Z1027,(R u109 Z2320 109),Z4013,Z1027⟩⟩,⟨⟨Z186,Z1285,(R Z2881 u184 184),Z4159⟩,⟨Z544,(R Z1498 u125 125),(R u63 Z3238 63),Z544⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u167 167),Z3937,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1074,(R Z2537 u97 97),(R Z4038 u103 103),Z1074⟩⟩,⟨⟨Z310,Z1337,Z2932,Z310⟩,⟨Z613,(R u63 Z1572 63),Z3328,Z613⟩,⟨Z924,(R u109 Z2109 109),Z3961,Z924⟩,⟨Z1129,(R u123 Z2640 123),Z4059,Z1129⟩⟩,⟨⟨Z388,(R u32 Z1395 32),(R u127 (R u123 Z3050 123) 127),Z388⟩,⟨Z751,Z1751,Z3813,Z751⟩,⟨Z969,Z2224,Z3982,Z969⟩,⟨(R (R Z1181 u95 95) u119 119),Z2700,(R Z4108 u103 103),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1234 u96 96),(R u63 Z2811 63),Z4143⟩,⟨Z522,Z1454,(R Z3123 u128 128),Z522⟩,⟨(R u32 Z793 32),Z1852,(R Z3918 u78 78),(R u32 Z793 32)⟩,⟨Z1051,(R u63 Z2392 63),Z4020,Z1051⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1302 18),Z2897,Z4165⟩,⟨Z548,(R u32 Z1503 32),(R u63 Z3245 63),Z548⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,(R Z3943 u78 78),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1088 18),(R u34 (R u18 Z2557 18) 34),Z4043,(R u18 Z1088 18)⟩⟩,⟨⟨Z328,(R (R Z1366 u59 59) u155 155),(R u123 Z2942 123),Z328⟩,⟨Z618,(R (R u32 Z1629 32) u160 160),Z3495,Z618⟩,⟨Z941,(R (R Z2191 u59 59) u171 171),Z3965,Z941⟩,⟨(R Z1153 u151 151),Z2670,Z4063,(R Z1153 u151 151)⟩⟩,⟨⟨Z403,Z1404,(R u127 (R u123 Z3057 123) 127),Z403⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1794 u97 97) u103 103),Z3895,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z983 18),Z2231,Z3986,(R u18 Z983 18)⟩,⟨(R u32 Z1190 32),(R Z2722 u181 181),(R Z4112 u103 103),(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),(R (R Z2750 u119 119) u125 125),Z4120⟩,⟨(R u65 Z443 65),Z1424,Z3071,(R u65 Z443 65)⟩,⟨(R u32 Z780 32),(R u34 Z1813 34),Z3901,(R u32 Z780 32)⟩,⟨(R u82 Z1000 82),Z2258,Z4006,(R u82 Z1000 82)⟩⟩,⟨⟨Z141,Z1262,(R u63 Z2821 63),Z4149⟩,⟨Z530,Z1478,(R u126 (R u110 Z3222 110) 126),Z530⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u34 Z1917 34),Z3924,(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1063,(R (R Z2458 u46 46) u176 176),Z4028,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R Z2907 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z557,(R (R Z1547 u78 78) u96 96),(R u63 (R u32 Z3271 32) 63),Z557⟩,⟨(R u82 Z907 82),(R (R (R Z2059 u102 102) u103 103) u112 112),(R (R Z3952 u78 78) u112 112),(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),Z2594,Z4048,(R u82 Z1109 82)⟩⟩,⟨⟨Z340,(R u123 Z1376 123),Z2965,Z340⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1666 1) 34),Z3639,(R u109 Z659 109)⟩,⟨Z953,(R u123 Z2204 123),Z3973,Z953⟩,⟨Z1161,Z2681,Z4093,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R Z2778 u62 62),(R Z4134 u112 112)⟩,⟨(R u65 Z450 65),Z1436,(R (R Z3096 u59 59) u188 188),(R u65 Z450 65)⟩,⟨(R u32 Z785 32),(R u98 Z1829 98),(R Z3909 u112 112),(R u32 Z785 32)⟩,⟨(R u82 Z1011 82),(R u110 (R u109 Z2307 109) 110),Z4010,(R u82 Z1011 82)⟩⟩,⟨⟨Z176,Z1274,Z2859,Z4155⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R u63 Z3234 63),Z541⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1981 u167 167),Z3934,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1070,Z2488,Z4032,Z1070⟩⟩,⟨⟨Z300,(R u82 Z1331 82),Z2912,Z300⟩,⟨(R Z590 u140 140),(R u63 (R u32 Z1563 32) 63),Z3317,(R Z590 u140 140)⟩,⟨(R u82 Z914 82),Z2080,(R Z3957 u78 78),(R u82 Z914 82)⟩,⟨(R u82 Z1120 82),(R (R Z2620 u59 59) u179 179),(R Z4056 u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z352 u103 103),(R u123 Z1387 123),(R Z3015 u106 106),(R Z352 u103 103)⟩,⟨(R (R Z694 u46 46) u142 142),(R u98 Z1737 98),Z3794,(R (R Z694 u46 46) u142 142)⟩,⟨Z965,(R u123 Z2216 123),Z3977,Z965⟩,⟨(R Z1178 u119 119),Z2693,(R (R Z4105 u103 103) u112 112),(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,(R u126 Z2794 126),(R Z4138 u112 112)⟩,⟨Z512,(R Z1445 u96 96),(R u123 Z3105 123),Z512⟩,⟨Z790,(R u98 Z1840 98),Z3914,Z790⟩,⟨Z1038,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4014,Z1038⟩⟩,⟨⟨(R Z188 u66 66),Z1288,(R Z2883 u184 184),Z4160⟩,⟨Z545,(R (R Z1499 u95 95) u125 125),(R u63 Z3239 63),Z545⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,Z3938,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1075,(R Z2538 u97 97),Z4039,Z1075⟩⟩,⟨⟨Z314,Z1341,(R (R Z2934 u59 59) u185 185),Z314⟩,⟨Z614,(R u63 Z1573 63),Z3488,Z614⟩,⟨Z935,(R (R Z2114 u97 97) u106 106),Z3962,Z935⟩,⟨Z1135,(R Z2643 u119 119),Z4060,Z1135⟩⟩,⟨⟨Z400,(R u32 Z1399 32),(R u127 (R u123 Z3051 123) 127),Z400⟩,⟨Z752,Z1763,Z3854,Z752⟩,⟨(R u18 Z972 18),Z2228,Z3983,(R u18 Z972 18)⟩,⟨Z1182,Z2708,(R Z4109 u103 103),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1235,(R u63 Z2814 63),Z4144⟩,⟨Z524,Z1456,(R u63 Z3135 63),Z524⟩,⟨(R u32 Z794 32),Z1855,Z3919,(R u32 Z794 32)⟩,⟨Z1052,(R u63 Z2399 63),(R Z4022 u103 103),Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1306 18),Z2898,(R u65 Z221 65)⟩,⟨Z550,(R u32 Z1512 32),(R u63 Z3246 63),Z550⟩,⟨(R u82 Z901 82),Z2020,(R Z3944 u78 78),(R u82 Z901 82)⟩,⟨(R u18 Z1094 18),(R u98 (R u82 Z2577 82) 98),Z4044,(R u18 Z1094 18)⟩⟩,⟨⟨Z329,(R (R Z1367 u59 59) u155 155),(R u123 Z2952 123),Z329⟩,⟨Z621,(R (R u32 Z1630 32) u160 160),Z3496,Z621⟩,⟨Z948,(R (R Z2193 u59 59) u171 171),Z3967,Z948⟩,⟨(R Z1154 u151 151),Z2671,(R Z4079 u103 103),(R Z1154 u151 151)⟩⟩,⟨⟨Z404,(R u32 Z1407 32),(R u127 (R u123 Z3061 123) 127),Z404⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1798 u97 97) u103 103),(R Z3896 u78 78),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z985 18),Z2233,(R Z3993 u103 103),(R u18 Z985 18)⟩,⟨(R u32 Z1191 32),Z2736,(R Z4115 u112 112),(R u32 Z1191 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
