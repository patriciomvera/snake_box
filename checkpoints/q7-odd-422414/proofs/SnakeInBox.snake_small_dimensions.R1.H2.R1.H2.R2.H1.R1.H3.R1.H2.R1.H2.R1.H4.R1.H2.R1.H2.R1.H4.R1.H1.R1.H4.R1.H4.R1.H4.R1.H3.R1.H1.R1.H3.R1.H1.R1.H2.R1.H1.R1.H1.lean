import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 113259898847256) (lf 286727) (lf 286727)) (lf 56628003266567) (lf 15638143177) (lf 9298226494919463764140)) (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 132505178579089) (lf 2072811)) (node (node (lf 99516071190675) (lf 737347) (lf 99516071190675) (lf 99516071190675)) (lf 4094107701) (lf 8120901719) (lf 3178801)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 9298010295745849426076) (lf 1908965) (lf 3309929))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 5436448843) (lf 132506990739632)) (node (node (lf 113809185431687) (lf 126455514972206) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 1056881)) (node (node (lf 47830836371475) (lf 117661569302606) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501828630) (lf 1117012018828214424) (lf 3440961)) (node (lf 10671579279) (lf 1728707) (lf 62129454243913) (lf 3473779))) (node (node (node (lf 900812294115631238) (lf 113260301500446) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 1695823) (lf 16309182643)) (node (node (lf 10035389090457605750796) (lf 133053121708086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030849681) (lf 6241820693) (lf 3293449)) (node (node (lf 118208171532435) (lf 133055269191766) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 139103053652125) (lf 3440975)) (node (lf 105563720712336) (lf 56630151012359) (lf 8855486620552901755048) (lf 3473791))) (node (node (node (lf 11476885643) (lf 12885426211) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 5436465229) (lf 9150688575524852891828)) (node (node (lf 3422773267) (lf 2064570) (lf 3422773267) (lf 3422773267)) (lf 11289920812058490978322) (lf 12617996333166656897094) (lf 3522847)) (node (node (lf 10330573028832560988168) (lf 16241279077) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35738221912093) (lf 1585318752055656528) (lf 3490139)) (node (lf 1384611) (lf 1646665) (lf 15772246187) (lf 9664503824)))) (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 58829979623499) (lf 62129722695729)) (node (node (lf 43433863536651) (lf 16241680498) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510351) (lf 1080978823360118928) (lf 1925307)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 5973385241) (lf 3326259)) (node (node (lf 837756402579759242) (lf 16913465464) (lf 837756402579759242) (lf 837756402579759242)) (lf 1441222253865304120) (lf 1612345848116297798) (lf 3178861))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 7315529805) (lf 1990771)) (node (node (lf 96217938911371) (lf 16912859182) (lf 96217938911371) (lf 96217938911371)) (lf 35737416572945) (lf 133605092909203) (lf 3187075)) (node (node (lf 47832447049751) (lf 126457662455886) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 12765570287955625001034) (lf 3547567)) (node (lf 10671595665) (lf 1679555) (lf 108807456308923179341512744) (lf 3252619))) (node (node (node (lf 1812062219) (lf 15369224222) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 12322848423588720623630) (lf 66528306159701)) (node (node (lf 14026940559) (lf 1523779) (lf 14026940559) (lf 14026940559)) (lf 106114751733905) (lf 16443416787) (lf 3178773)) (node (node (lf 118209782210711) (lf 1876058) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023577) (lf 138553297830044) (lf 3244369)) (node (lf 352291) (lf 98531217821732469624815622) (lf 59930565173291) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 1597603) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 62127843434513) (lf 66527500640313)) (node (node (lf 12013707411) (lf 12885639232) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 119311441748167) (lf 3309861)) (node (node (lf 1269787) (lf 2064485) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 1859683) (lf 3440993)) (node (lf 1482921) (lf 5973352521) (lf 62129722712109) (lf 133050571571216)))) (node (node (node (node (lf 1597579) (lf 133051108442136) (lf 1597579) (lf 1597579)) (lf 127005875364007) (lf 58829979607051) (lf 13577380161132188991536)) (node (node (lf 43433863667727) (lf 2064547) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688294) (lf 50033618231379) (lf 16980549821)) (node (node (lf 954862087250813074) (lf 16107044931) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 8117414155484147122316) (lf 12953551024) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 15906480331) (lf 1666395641519816754)) (node (node (lf 113810124955783) (lf 113261912113206) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783085) (lf 1089988771729391762) (lf 3293443)) (node (node (lf 118207768879251) (lf 136353267253326) (lf 118207768879251) (lf 118207768879251)) (lf 12282282134) (lf 1810525) (lf 3260741)) (node (lf 12953313425) (lf 1876169) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 5033385995) (lf 133051511095326) (lf 5033385995) (lf 5033385995)) (lf 8633913990596238000266) (lf 114912858267791) (lf 139104933028083)) (node (node (lf 14027202705) (lf 1523802) (lf 14027202705) (lf 14027202705)) (lf 7084346957107568115856) (lf 14564368533) (lf 3490073)) (node (node (lf 7896026205551489900690) (lf 16241279066) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12685107371) (lf 778271) (lf 3408215)) (node (lf 1400995) (lf 127008023060679) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 112710479093899) (lf 14362632278) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 5436416017) (lf 13872528070709319761976)) (node (node (lf 14161207443) (lf 128655746220096) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 118761685926086) (lf 3162411)) (node (node (lf 50029859659795) (lf 133056342933606) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3539297)) (node (lf 1876149) (lf 5973286921) (lf 132507057873101) (lf 86871619387416)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1053955576194228418) (lf 132507057856689)) (node (node (lf 96216999387275) (lf 13087653934) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 63228026216531) (lf 25636634718)) (node (node (lf 30238650343447) (lf 16643981379) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796967) (lf 136903762043033) (lf 3277117)) (node (lf 1288081172555055126) (lf 680003) (lf 127558852591782) (lf 3506545))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 14027432077) (lf 134706483716307)) (node (node (lf 7600770206283894702214) (lf 15369420854) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 97318524493969) (lf 7852433491) (lf 3482023)) (node (node (lf 100615582834823) (lf 15369683030) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 6241820701) (lf 3211591)) (node (lf 12953264273) (lf 1026937276964864194) (lf 136905372803273) (lf 3359103))) (node (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (lf 3020251149) (lf 114363102478478) (lf 139104933028053)) (node (node (lf 3422724115) (lf 15704997994) (lf 3422724115) (lf 3422724115)) (lf 63225610018867) (lf 1761367) (lf 3408159)) (node (node (lf 1253401) (lf 15436914790) (lf 1253401) (lf 1253401)) (lf 12550758555) (lf 6376054863) (lf 3539287)) (node (lf 434211) (lf 127008023044231) (lf 15906726059) (lf 13087408144))) (node (node (node (lf 918828892453732493) (lf 1876131) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189349391) (lf 114912858316945) (lf 16712106200)) (node (node (lf 7748434236364146507923) (lf 16913006656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 118211594469526) (lf 3440943)) (node (node (lf 87421711769739) (lf 133056611369066) (lf 87421711769739) (lf 87421711769739)) (lf 139101174472877) (lf 860261) (lf 3457383)) (node (lf 56628003282983) (lf 15638012103) (lf 132507057627309) (lf 12483493912))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657945423896) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88858040197222780681601030) (lf 15638012041) (lf 9298240007367613317292)) (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 132505178546321) (lf 2072763)) (node (node (lf 117108257235091) (lf 1597530) (lf 117108257235091) (lf 117108257235091)) (lf 7852204085) (lf 5973401625) (lf 3162419)) (node (node (lf 102815008776331) (lf 16913399920) (lf 102815008776331) (lf 102815008776331)) (lf 9298023808193998979228) (lf 1941733) (lf 3342697))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 6241755211) (lf 132506990543024)) (node (node (lf 96217938927759) (lf 128654538260526) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 133605092925651) (lf 8657969217)) (node (node (lf 47832446984211) (lf 13825163342) (lf 47832446984211) (lf 47832446984211)) (lf 1396146674501730326) (lf 51133398278171) (lf 3473729)) (node (lf 10671546511) (lf 1859779) (lf 62129454243881) (lf 3506547))) (node (node (node (lf 900812294652502150) (lf 117658348077086) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 44535523106831) (lf 133605898215603)) (node (node (lf 10035389090457605750792) (lf 136351656640566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766673) (lf 7852433429) (lf 3211535)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023605) (lf 138553297895628) (lf 3457359)) (node (lf 105563586494608) (lf 56630687883271) (lf 9150634525732254580904) (lf 3506559))) (node (node (node (lf 13624369291) (lf 12886237248) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 5436465225) (lf 9298262528114529304756)) (node (node (lf 5570256915) (lf 13087801408) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 12617996333166656897046) (lf 3178789)) (node (node (lf 14563877015) (lf 16242221170) (lf 14563877015) (lf 14563877015)) (lf 1423171020843745308) (lf 1585337443887579224) (lf 3244381)) (node (lf 1417379) (lf 5436416071) (lf 1062978719843958954) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 58829979639883) (lf 62129722499121)) (node (node (lf 25840603750407) (lf 16643981347) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 1080978823360086160) (lf 138554707361978)) (node (node (lf 117108525703317) (lf 15436636262) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 8120901705) (lf 3359031)) (node (lf 837755303000948874) (lf 1441222253865304112) (lf 1612345848116297766) (lf 3244397))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 7315628109) (lf 64329148424243)) (node (node (lf 113810124955787) (lf 12483739702) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446953) (lf 1089988771796639938) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 128656685744206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12282380454) (lf 12765570287955625000986) (lf 3178821)) (node (lf 12953313437) (lf 1745091) (lf 108807751456828358694338600) (lf 3375481))) (node (node (node (lf 2885804043) (lf 126454441230366) (lf 2885804043) (lf 2885804043)) (lf 129204361715851) (lf 12322848423588720590862) (lf 66528306159669)) (node (node (lf 11879456905) (lf 1597626) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 14295916693) (lf 3277077)) (node (node (lf 118209782145159) (lf 15435874394) (lf 118209782145159) (lf 118209782145159)) (lf 94300641405253634983526424) (lf 778331) (lf 3162451)) (node (lf 417827) (lf 118211393167559) (lf 59930564976683) (lf 86871082516496))) (node (node (node (lf 95117487743115) (lf 13825064995) (lf 95117487743115) (lf 95117487743115)) (lf 11879686285) (lf 7583965261) (lf 13872528070710125199448)) (node (node (lf 14161191059) (lf 12885729344) (lf 14161191059) (lf 14161191059)) (lf 102816619585683) (lf 119311441748119) (lf 3326245)) (node (node (lf 17044376608787) (lf 2064613) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 63229100089443) (lf 3473761)) (node (lf 1876137) (lf 7047094345) (lf 13429720636300764741676) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 129206509478091) (lf 13577380161132188794928)) (node (node (lf 81605370651179753903570950) (lf 100067235512366) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96768768688270) (lf 63227757764691) (lf 16980484317)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 136903762043093) (lf 3211577)) (node (lf 1302559) (lf 1597507) (lf 127558852821190) (lf 3375473))) (node (node (node (lf 13355835527) (lf 16912711708) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 13758980237) (lf 1666395641519685682)) (node (node (lf 113811198697607) (lf 117659958689846) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 1744981) (lf 3326211)) (node (node (lf 87421443301511) (lf 16913121358) (lf 87421443301511) (lf 87421443301511)) (lf 100617260679318) (lf 6241869909) (lf 3293509)) (node (lf 10537345169) (lf 1745101) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 5033517067) (lf 136350046027806) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 113813078204559) (lf 136905641320661)) (node (node (lf 7674638247921714299016) (lf 1523813) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 16443482325) (lf 3522841)) (node (node (lf 7896026202252887867526) (lf 16643981402) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107355) (lf 6376087639) (lf 3424599)) (node (lf 1466531) (lf 127008023109831) (lf 1630361895557480490) (lf 100065222246416))) (node (node (node (lf 112711552835723) (lf 737315) (lf 112711552835723) (lf 112711552835723)) (lf 8707709976289488486540) (lf 7583965201) (lf 136905641238745)) (node (node (lf 12013756563) (lf 131954281152576) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 118761685926038) (lf 3244331)) (node (node (lf 50029859659787) (lf 136354877866086) (lf 50029859659787) (lf 50029859659787)) (lf 106115557138589) (lf 8929260084949279064226) (lf 3162467)) (node (lf 1026919682631073954) (lf 7047028745) (lf 132507057873069) (lf 10200834072)))) (node (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (lf 8486322021408760414342) (lf 1053954476615417994) (lf 132507057660081)) (node (node (lf 113809185431691) (lf 113261375242286) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622125) (lf 50033618214931) (lf 8658034801)) (node (node (lf 47830836387863) (lf 16644595832) (lf 47830836387863) (lf 47830836387863)) (lf 31339772698647) (lf 136903762026649) (lf 3326269)) (node (lf 1288081172555055118) (lf 811075) (lf 127008761233574) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 12483543070) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994466657705893576714) (lf 15906611405) (lf 134706483585203)) (node (node (lf 7600842263877932630150) (lf 126456051843126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849705) (lf 6241853525) (lf 3514795)) (node (node (lf 118207768879239) (lf 126458199326806) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 6241755165) (lf 3342663)) (node (lf 86871888822416) (lf 1630279) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 114363102445710) (lf 139104933028021)) (node (node (lf 1812127763) (lf 16107651184) (lf 1812127763) (lf 1812127763)) (lf 63225475784723) (lf 48934106587207) (lf 3440927)) (node (node (lf 48932092846103) (lf 15704342629) (lf 48932092846103) (lf 48932092846103)) (lf 846779546229620890) (lf 6376054815) (lf 3211609)) (node (lf 368681) (lf 7896134315035445444742) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (lf 3825639475) (lf 1777753) (lf 3457327)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 893029) (lf 3506535)) (node (lf 56628540153895) (lf 13490512009) (lf 9298240007368016167116) (lf 105563317338136))))) (node (node (node (node (node (lf 1138823) (lf 10201284632) (lf 1138823) (lf 1138823)) (lf 88859811120682653817520134) (lf 1663051) (lf 1974385)) (node (node (lf 25840603750411) (lf 16107462768) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 1080978823360118984) (lf 1990891)) (node (node (lf 99516339626131) (lf 1597541) (lf 99516339626131) (lf 99516339626131)) (lf 4094074901) (lf 66526426882073) (lf 3277107)) (node (node (lf 711654513434574986) (lf 136355683172466) (lf 711654513434574986) (lf 711654513434574986)) (lf 1581121) (lf 2007269) (lf 3391851))) (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 3288670217) (lf 7315497035) (lf 132506722107568)) (node (node (lf 113810124972175) (lf 131953073193006) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 118211795902611) (lf 1056833)) (node (node (lf 30238650327047) (lf 13825253454) (lf 30238650327047) (lf 30238650327047)) (lf 1396146124410372118) (lf 51133398212635) (lf 3506497)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 66527500755017) (lf 3277173))) (node (node (node (lf 1138699) (lf 10603937822) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 43435743043599) (lf 1099011914909499570)) (node (node (lf 9731956873) (lf 16912924726) (lf 9731956873) (lf 9731956873)) (lf 132504104607917) (lf 14564368595) (lf 3244303)) (node (node (lf 100615985488007) (lf 16913186902) (lf 100615985488007) (lf 100615985488007)) (lf 35737953443865) (lf 121510263619740) (lf 3490127)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 3539327))) (node (node (node (lf 13624500363) (lf 1597475) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 7583965263) (lf 2039929)) (node (node (lf 5570453523) (lf 113262583201856) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 12617996333166656798742) (lf 3195173)) (node (node (lf 14563877013) (lf 16643981413) (lf 14563877013) (lf 14563877013)) (lf 106115557187765) (lf 1585337443887579216) (lf 3318163)) (node (lf 1482915) (lf 5973286983) (lf 1941613) (lf 128652524994576)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 50033081278475) (lf 62129454063665)) (node (node (lf 43432789794823) (lf 16644333688) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 1080978823225868432) (lf 16980549869)) (node (node (lf 117110136348821) (lf 15704342595) (lf 117110136348821) (lf 117110136348821)) (lf 16443154611) (lf 5973286937) (lf 3424567)) (node (lf 837756402512576650) (lf 1441222253865271344) (lf 1612345848116068390) (lf 3309933))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 14027432139) (lf 63228563054643)) (node (node (lf 113811198697611) (lf 105565330604086) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446929) (lf 963886882651390098) (lf 3227907)) (node (node (lf 87421443301523) (lf 131955220676686) (lf 87421443301523) (lf 87421443301523)) (lf 12282380438) (lf 12765570287955624935450) (lf 3195205)) (node (lf 10671562897) (lf 1679561) (lf 108807751488355205353373736) (lf 3424633))) (node (node (node (lf 5033287691) (lf 128653464518686) (lf 5033287691) (lf 5033287691)) (lf 8633913991695816810658) (lf 12322848423038629232654) (lf 13724904574675183108148)) (node (node (lf 14026940553) (lf 13825949774) (lf 14026940553) (lf 14026940553)) (lf 132503030800529) (lf 14832836821) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 15704342618) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399648939) (lf 778327) (lf 3277139)) (node (lf 811043) (lf 127007486189767) (lf 1630362445917470794) (lf 9663963152))) (node (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (lf 15906250925) (lf 5436448785) (lf 13872528070710125199416)) (node (node (lf 10403111059) (lf 15369502784) (lf 10403111059) (lf 10403111059)) (lf 133603213631667) (lf 119311441649815) (lf 3162407)) (node (node (lf 17044376608779) (lf 128658296356966) (lf 17044376608779) (lf 17044376608779)) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 1482925) (lf 5436416009) (lf 13429734148748914294828) (lf 16912613392)))) (node (node (node (node (lf 1597587) (lf 16912678936) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 113813212455051) (lf 13577380161131920359472)) (node (node (lf 81605370723237347941498886) (lf 12483674158) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768655502) (lf 63228026200147) (lf 16980484285)) (node (node (lf 17044108140563) (lf 16241279043) (lf 17044108140563) (lf 17044108140563)) (lf 1098981675319574676) (lf 119311441764505) (lf 3277113)) (node (lf 17044242358287) (lf 581699) (lf 127558852821158) (lf 3457393))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 14832771277) (lf 1666395090623021106)) (node (node (lf 113811198828687) (lf 12214550582) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 5973385299) (lf 3350935)) (node (node (lf 100615985504407) (lf 14362034262) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 6241869901) (lf 3342661)) (node (lf 12953297049) (lf 1876173) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 9597722763) (lf 16912728094) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 1204243) (lf 1876154) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 16443416725) (lf 3244315)) (node (node (lf 7896026205551489900678) (lf 2064474) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824107) (lf 6376087631) (lf 3473751)) (node (lf 1859747) (lf 118211393151111) (lf 15906726115) (lf 12483428368))) (node (node (node (lf 112711552868493) (lf 1335386) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 101553901283135817486237712) (lf 136905574121688)) (node (node (lf 14161240211) (lf 133053792796736) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3309867)) (node (node (lf 10404368996933625331722) (lf 16913317990) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 139101174472885) (lf 8929278099347788546210) (lf 3408231)) (node (lf 1368103) (lf 14027399367) (lf 139104396091597) (lf 10939990040)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 1053955576127045770) (lf 132506789224625)) (node (node (lf 87420906365063) (lf 117659421818926) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622121) (lf 63227757748243) (lf 1056889)) (node (node (lf 47832447000599) (lf 2064451) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 136903761928345) (lf 3350935)) (node (lf 1288081172555022350) (lf 1630403) (lf 1908841) (lf 3391859))) (node (node (node (lf 9740205152083657170950) (lf 105563719991326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 10994736873683535806474) (lf 15906480269) (lf 16309313747)) (node (node (lf 7600842271574514024582) (lf 128655075131446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751783057) (lf 7852466261) (lf 3547567)) (node (node (lf 118209782161559) (lf 128657222615126) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 12839352759550854397980) (lf 3359055)) (node (lf 105563720745112) (lf 56630687899719) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 11476787339) (lf 1523747) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 113813011087502) (lf 136905641074869)) (node (node (lf 3422740499) (lf 16241868914) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 48934106587159) (lf 3473695)) (node (node (lf 48932092846089) (lf 15705350250) (lf 48932092846089) (lf 48932092846089)) (lf 1548349) (lf 6375989279) (lf 3359067)) (node (lf 434221) (lf 8486430125394151096454) (lf 15772442827) (lf 117657408552976))) (node (node (node (lf 17043571204107) (lf 15436374118) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417126) (lf 114912858284177) (lf 16712007896)) (node (node (lf 10182981059645553156114) (lf 14362001475) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094074931) (lf 5973401685) (lf 3506479)) (node (node (lf 102814874558611) (lf 16913350762) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 958565) (lf 3539303)) (node (lf 30239724199943) (lf 14564335817) (lf 9298240007368016167084) (lf 10201096216))))) (node (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 50033081294923) (lf 62129722695761)) (node (node (lf 43432789794827) (lf 16241279011) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 941365585509941392) (lf 1990843)) (node (node (lf 117110136283283) (lf 1876163) (lf 117110136283283) (lf 117110136283283)) (lf 7852236853) (lf 8120901717) (lf 3309875)) (node (node (lf 837756402579759250) (lf 16913416306) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222010417) (lf 1892455) (lf 3457387))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 113811198713999) (lf 133052584837166) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 133604958691475) (lf 3162371)) (node (node (lf 47830836371463) (lf 15369617486) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 50033349713947) (lf 3522881)) (node (lf 10671595673) (lf 1646787) (lf 66527500754985) (lf 3309941))) (node (node (node (lf 2885787659) (lf 10604027934) (lf 2885787659) (lf 2885787659)) (lf 102816082649227) (lf 12322848423588720623686) (lf 2007157)) (node (node (lf 11879456911) (lf 12886425664) (lf 11879456911) (lf 11879456911)) (lf 132503030833297) (lf 14832804051) (lf 3490065)) (node (node (lf 118208171532423) (lf 827482) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023593) (lf 138553297895580) (lf 3539279)) (node (lf 319523) (lf 98531217785703672605851654) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 1335363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 5436465169) (lf 66528305946681)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3260709)) (node (node (lf 972861642219094152) (lf 16644874360) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187757) (lf 1585337443887546448) (lf 3375457)) (node (lf 1417385) (lf 7047028807) (lf 62129722712141) (lf 131951059927056)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 58829174300683) (lf 13577380161132188991568)) (node (node (lf 43433863536647) (lf 2064419) (lf 43433863536647) (lf 43433863536647)) (lf 792729753094504590) (lf 1728595) (lf 16980549853)) (node (node (lf 954848893111279762) (lf 15705071722) (lf 954848893111279762) (lf 954848893111279762)) (lf 12685058197) (lf 8120901657) (lf 3506487)) (node (lf 1286173) (lf 12953559217) (lf 1612345298024710182) (lf 3342701))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 14832738507) (lf 1666395641519816786)) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (lf 91882494649641645356941328) (lf 1089987672217763986) (lf 3260675)) (node (node (lf 100615582834835) (lf 133054732320846) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 12765570287405265141786) (lf 3227973)) (node (lf 12953313433) (lf 1745097) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 2885902347) (lf 131951999451166) (lf 2885902347) (lf 2885902347)) (lf 8633859947400709554314) (lf 114912858300615) (lf 13724918087123332661300)) (node (node (lf 114910844559497) (lf 14362820694) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 16443449557) (lf 3375385)) (node (node (lf 7895918115861830975622) (lf 16107044954) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107379) (lf 778319) (lf 3359063)) (node (lf 1368227) (lf 113812943986823) (lf 1630362445917470762) (lf 10939924496))) (node (node (node (lf 95118293049483) (lf 14362001443) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 7583965257) (lf 13872528070710125068344)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 133602945163411) (lf 118211661586583) (lf 3326247)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 103916399599773) (lf 133606435250403) (lf 3514795)) (node (lf 1876141) (lf 7047159881) (lf 139104396091627) (lf 85772107743256)))) (node (node (node (node (lf 873787397950750854) (lf 10469269532) (lf 873787397950750854) (lf 873787397950750854)) (lf 6715398561535624495238) (lf 129206509461643) (lf 132507057856721)) (node (node (lf 87420906365067) (lf 105564793733166) (lf 87420906365067) (lf 87420906365067)) (lf 96218677297294) (lf 63227623530515) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 16241942642) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 136903762043081) (lf 3326265)) (node (lf 10551960965571011592206) (lf 614467) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 15906513101) (lf 16443662515)) (node (node (lf 6420178585566483398790) (lf 12214640694) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783081) (lf 6241820755) (lf 3449251)) (node (node (lf 118208171548823) (lf 14362124374) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 6241869853) (lf 3162439)) (node (lf 12953297041) (lf 1876181) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 936862535504150670) (lf 134706483601589)) (node (node (lf 1812111379) (lf 15436562534) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 9003002018649834406036) (lf 3359007)) (node (node (lf 7896026205551422750854) (lf 15435874405) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824091) (lf 6376087583) (lf 3490135)) (node (lf 335907) (lf 127007486173319) (lf 15906726091) (lf 105562780467216))) (node (node (node (lf 112711552966797) (lf 1335397) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349415) (lf 132505178595533) (lf 16712106216)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (lf 8929061901273685835922) (lf 118761685827734) (lf 3408175)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 827491) (lf 3424615)) (node (lf 30239724216359) (lf 14564270279) (lf 139104396091565) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 12483526684) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 1679437) (lf 132506990739664)) (node (node (lf 96216999387271) (lf 11677679662) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 63228026183699) (lf 8658034753)) (node (node (lf 30238650327059) (lf 2064579) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 977398781112287384) (lf 3375425)) (node (lf 10671579287) (lf 1663171) (lf 66528037642343) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 8707854109071898132620) (lf 16309313715)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 7852499029) (lf 3383707)) (node (node (lf 100615985488019) (lf 131955757547606) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 139103053717661) (lf 3408207)) (node (lf 105563720745104) (lf 56630687948871) (lf 9150666052579048063176) (lf 3441023))) (node (node (node (lf 13624270987) (lf 1523875) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 1712209) (lf 9298276040563618513108)) (node (node (lf 5570224147) (lf 16644522104) (lf 5570224147) (lf 5570224147)) (lf 11289650596080848748562) (lf 48934106488855) (lf 3490079)) (node (node (lf 10330573028832560988180) (lf 16107044965) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35738221977629) (lf 6241853521) (lf 3391835)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 15772442795) (lf 9664413712))) (node (node (node (lf 25840603766799) (lf 15704342563) (lf 25840603766799) (lf 25840603766799)) (lf 11142049619144025096206) (lf 132505178595473) (lf 2072819)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 5973401673) (lf 3522863)) (node (node (lf 102814874558603) (lf 133057014022256) (lf 102814874558603) (lf 102814874558603)) (lf 139100905906333) (lf 1876195) (lf 3211625)) (node (lf 56628540203047) (lf 15638077641) (lf 8855504637150434525356) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225a4c5c57b0bd5 0x1f5a4c6c2a3055a 0x1f464c687d10542 0x11944c6c54f088d) (w 0xe541cd8588931f 0x71c0e6858a9323 0x26561fe83b89327 0x265e22e83f508b1)) (q (w 0x1b5a4ccc3bb0b11 0x266e38f86d78f76 0x26763bb87af0df1 0x1c7a4cfc50f1015) (w 0x143c40749a18f76 0x11e422c49a39302 0x1af439349a5814e 0x267e4cf89728e4f))) (q (q (w 0x1c844d3c7af0f59 0x26a61c6866d0e43 0x1eb44d5c7af0ed1 0x159a3d6c66f0ace) (w 0x167c33549ad8aa2 0x26c636b8766935f 0x26d64d689b3833a 0x1afe35f87b90d31)) (q (w 0x1ee24dbc9b11359 0x1a643b389b98f76 0x1f8a4dec5671377 0x1f2a4dfc96f08e6) (w 0x1ba24e0c84f08e6 0xe940ef87330eca 0x1de635c87789387 0x26dc0cc49c58b1e)))) (q (q (q (w 0x271e03f87e2936f 0x1a644dcc9b90f55 0x8bc2e249af935e 0x272e017845a9393) (w 0x116c4e6c42d1329 0x27463dd8792939f 0x11f41dc49d38f72 0x1af437049d588f2)) (q (w 0x1cbc3d4878a93af 0x1b1a2f5c3a50bd6 0x27663cc86c78ede 0x9f24edc249052d) (w 0xa841c649dd83fe 0x253c29b882c93bf 0x278e3e1869893c3 0x1b8434c86bd0f89))) (q (q (w 0x1bec3cb86dc8dc3 0x279e1dd845a93cb 0x24d24f4c4730acd 0x11724f5c54b0a9a) (w 0x69c41349cf939e 0x143c49a88030a6e 0x27b62b385650a02 0x159c4f7c6690c29)) (q (w 0x1c7c3b38793071a 0x1f741e987e293e3 0x24d41e9894a93e7 0x1c0e3d9870293eb) (w 0xc7a4fbc1490349 0x16442e149f9867a 0x105422a49fb87f2 0x10dc31049fd88ee))))) (q (q (q (q (w 0xff427b49ff8c4a 0xf4410c4a0187ea 0x27940cd4a038072 0x281e08c819c940b) (w 0x1882504c5ef0c3d 0x8442ca4a0b8b5e 0x22b447785af141b 0x283e47b88f3112e)) (q (w 0x672508c5190cf9 0x2382509c38b1336 0x231a50ac8f906d2 0x285650a837b06e2) (w 0x285e47f8871002d 0x247c45480a9002d 0x1dbc3b64a199122 0x1d0a50ec7251437))) (q (q (w 0x1dbc3a247438f2e 0x1ade35b870c8e8b 0x1d72386c9b10ac9 0x231a3aec7670f76) (w 0x21d400b4a1f8d4a 0x5f40bf88759206 0x247c00b4a2191a2 0x218c00b4a239122)) (q (w 0x217c00b4a2591c6 0x289e0bc885f9196 0x1a62514c3d308a9 0x1ae437d47bf8f7e) (w 0x62400681869457 0xee443c8016830f 0x21e62a589548313 0x1c7c385c7bb0e15)))) (q (q (q (w 0x1ebc3a94a2d8646 0x28c627286db145f 0x1b6a3a7c7bb0e9d 0x216c00b4a338d6e) (w 0x1e5c3e0485b915e 0xa0c37dc6990df6 0x1af635e86fe915f 0xa4a37fca2f0e81)) (q (w 0x84419947418482 0x22cc28088c2946b 0x28e63a78766946f 0x19e235dc6bb0dbd) (w 0x1ed437246df8a32 0xa4a389c1df0e26 0x21c40f94a3b816a 0x1cac1d248719272))) (q (q (w 0x25ac44881f2947b 0x1baa51fc6831123 0x19e235ac1df0d6a 0x28741c546eb8ca2) (w 0x29060558a24943b 0x290e0e781d30665 0x29160c1818110e9 0x60c523c0a90349)) (q (w 0x290652088e49493 0x292e1ce83a109f1 0x29360c18181002d 0xe42527c0b50349) (w 0x1eec39e4a51857e 0x1d7a52ac76714a7 0x1d463a88a578f6e 0x16bc4c14a598a56)))))) (q (q (q (q (q (w 0x194433a4a5b92ea 0x1b763a186dc94bb 0x212c35085af109d 0x298634e885294bf) (w 0x116a531c69d1185 0x17c05b4a65815a 0xf7a533c45b08aa 0x28c40ce4a69873a)) (q (w 0x29b6108829694d7 0x116c22c83df00ca 0x12644a54a6f815a 0x26843dc4a7192e2) (w 0x23d24d0c6990716 0x2382539c8e90932 0xe8c2cd4a758d02 0x167c2c64a77873a))) (q (q (w 0x2594389834a94f3 0x215c44c80168e27 0x290e521801690af 0x21b400b4a7b9496) (w 0x15ac426486d91f6 0xa4a53fc85114fb 0x2a0e0568a81848e 0x2a1614189e50339)) (q (w 0x2a1e2a0837f0321 0x1454544c4a509e5 0x8660e782189517 0x188c31083ff0b85) (w 0xc3431b82f4951b 0x1f0e3b787c2951f 0x2602548c6e10339 0x19da549c6a10d3a)))) (q (q (q (w 0xcb254ac5810b0a 0x2a660978a9785d6 0x2a6e1fe84010c49 0x11741fe842d0919) (w 0x1ae43ca4a9d88b6 0x160c21b8602953f 0xebc1d9848c8c07 0x2a8e1eb845a9543)) (q (w 0x1e7a552c29f0719 0x1794310479f8f5e 0x22d40ff894a954f 0x2aae3d586709553) (w 0x1a9a556c5830c01 0xc3718aaf8f66 0x8dc11c8ab183be 0x2ad6324866e9567))) (q (q (w 0x1e7255bc50f0cdd 0x1edc3ba4ab98f6e 0x1a9c00147758f3a 0xfd453446a78d52) (w 0x1e7601b845a8d53 0x1aa622e86a908b1 0x204a55dc26304a1 0xe4255ec33b067a)) (q (w 0x79c0f482cb0702 0x2b0623d83b8957f 0x69255bc33f156d 0x7fc2c74ac38226) (w 0x7542bf8572958b 0x2b1e19e838c8ae7 0x1c8a39ec9d10e79 0x185235cc7950d72))))) (q (q (q (q (w 0x1e562cf872388e6 0x246a4e8c33d1079 0x1982564c8e3067a 0x1e5c3c34acb899e) (w 0x99413482928f0f 0x2b3611582928f2f 0x116a3c2c7b70f09 0x186c2ff4acf88f6)) (q (w 0x2b462f285cc8c37 0x1d2a569c54b11a1 0x16742c4474b8f66 0x229414f87e695ab) (w 0x2b5e13a82a1114b 0x23da452c7d11149 0xd40d24ad9867e 0x1ebc3bb4adb8162))) (q (q (w 0x1ebe1e9845c8eef 0x13e256ec05b08b1 0xee256fc0350072 0x2d422c4ae1899a) (w 0x23940588a4095c7 0x2b961fb84f29483 0x170a573c1ed05a9 0x2ba630f86230462)) (q (w 0xcca575c3d509f1 0x1a1c4634aed85ae 0x2bc634088f895df 0x238c4318a4d118d) (w 0x23bc2b588f090c7 0x2bce2ce867c949b 0x174257ac24b052d 0x28ac1404af78f0e)))) (q (q (q (w 0x2bee05a845c95f3 0x1fd63ff87f5002d 0xe940018aaf0e55 0x7860f080168e57) (w 0x19da3ffc2ed0665 0x15fc2b84aaf8b3a 0x2bf635288f88ae3 0x158a57fc3f707b5)) (q (w 0xecc2a44a1d943a 0x1a9450e45478a8e 0x1e663b787988a93 0x1f4a50ecae509f1) (w 0x158a449c89300fe 0xcb24d8c1991362 0x1edc36c4ae585ca 0x1a644dc866e8f6f))) (q (q (w 0x2c064dd85629373 0x14a4581ca570f79 0x10343954b058d32 0xfd42cc440d880e) (w 0x28cc0ce4b0787fe 0x10ec3004a338642 0x2c26323866a8c03 0xb601683fb0085)) (q (w 0x1d7a1fdc5af0c49 0x1244395475f8f6e 0x167431244918936 0xe3433882990f6f) (w 0x5bc2964b0b8692 0x9040f94b0d8816 0x2c3e1098209002e 0xa5a588c3d309f1))))))) (q (q (q (q (q (q (w 0xc45334acd959a 0x18c56e4b1388b6 0x14ac3ae856295bb 0x1db63cc876c8ebb) (w 0x1d4e3a989ab0ac5 0x6623ccc4650c1d 0x16524d5c1291462 0x159a518c20d0b66)) (q (w 0x8ac10c4b1588c6 0x1a643e18756962f 0x1a6258cc4e50f87 0xdc440d47bd8f7a) (w 0xe9240dc5371152 0x1d9c2b247358e6a 0x1ee634c87b90f76 0x2c623abc76f0ead))) (q (q (w 0x1ca438847bb8252 0x1a6419087c50e23 0x13c401b84f29633 0x2c7622f84549637) (w 0x2c7e22c803308a9 0x13c2590c02f08b9 0x159258dcb1b07ba 0x2c7c1ef4b2388ca)) (q (w 0x119430943df88aa 0xcb401a8218964b 0x4a40cc4b278656 0x274e4e986989653) (w 0xcb2595c59f0b11 0x16dc33e4b2d81e2 0x16dc1068594965f 0x1cbe39783a49663)))) (q (q (q (w 0x164c2ca803907b5 0x2cd61eb859a9667 0x27262c989c90b35 0x116a59bc5af0ce9) (w 0x8bc2e04b398062 0x13e409e85209677 0x1ccc1d24b3d89e2 0x2cfe12f85ea8e67)) (q (w 0x14aa3b0c76f0ec1 0x111a581c6991606 0xefc4c74b41877e 0x2d0e1e984f0931f) (w 0x66a5a2c5af0c3d 0xeec2254b478102 0x2d2e19d838c9693 0x15c22b9c3a30ae5))) (q (q (w 0x74c17a457183aa 0x85e0e7821685eb 0x197a10ec1cf0439 0xe84256465f8b0a) (w 0x19862c28660895b 0x15d2331c5850cc5 0xe741ed457583aa 0xbce0e982f287b7)) (q (w 0x932257c3a1095d 0x744128424d83a2 0x93e0e8824e84a3 0x12c2255c3a10955) (w 0x73c10d44b18742 0xbde0e982f68437 0xf724fdc58113f5 0x74c17843dd873a))))) (q (q (q (q (w 0x106e1cf841a85e3 0x10622ffc5830bfd 0xe7c20e4419873e 0x27361cf89cc883b) (w 0x17022dfc5810b7d 0x16042e245c18b02 0x17ee2c185fa8b8b 0x170a2fec5830bf9)) (q (w 0x74c54745c38b02 0x22961c288a4951f 0x2aea565c5851595 0xe7457f4abb83a2) (w 0x280e0e78a0295ff 0x19322d4c5790b51 0x1a944d6464d8afa 0xf261ca83c8935b))) (q (q (w 0x16aa11ec1c90479 0x15e42d645ab8af2 0x193e2be864e8b5b 0xb7a170c1cb05c1) (w 0x71c10142df8396 0x17b62bd85ec8407 0x8ea250c3990941 0x71c102423b8392)) (q (w 0xf1e1ca83c6840b 0x15b21e2c3950789 0x1544503456d839a 0x2a2e0988a8a940f) (w 0x2982543c077150d 0x1a7455b4a5f94be 0x186e2c1861a94c3 0x27a255bc0a915e9)))) (q (q (q (w 0x222c38949e98d42 0x2c3e0e88b0e8e27 0x29ba4f5c9eb13d9 0x72455949ed8022) (w 0xe5e1cb840c94df 0x26da206c3990921 0x152c3ae44918aa2 0x26de34f89f08ebb)) (q (w 0xa358c6b10005 0x1aac00146b38d66 0x1ab635680028d57 0x77a001c6af0005) (w 0x1b940ef46af8dc6 0x1b9637381de8dc7 0xe920efc6e903bd 0x1cc41d246e78e5a))) (q (q (w 0x1ba63e28698874b 0x1b4234cc7c10d31 0x1ca436946d18ede 0x1ca63d987728da7) (w 0x1bb2396c7b30e6d 0x1ecc37846ed8f66 0x1aae3da86aa8de3 0x1b9a371c7b50dc5)) (q (w 0x1ea435646e78f6a 0x1cbe3d4872e8d5b 0x1b92001c7910005 0x1e441d246e58f22) (w 0x1b063b286c0874b 0x1cca358c7650d61 0x1c7437747318eca 0x1c2638e87088ddf)))))) (q (q (q (q (q (w 0x1c6a38bc71d0e2d 0x1c74359471b8e3a 0x73e0e780168d67 0x5a0f2c1e5002d) (w 0x71400b41d583aa 0x7460e88016838b 0x5a0e9c1d3002d 0x219c00b41e383c6)) (q (w 0x1cce43b80168e3b 0x5a39bc837002d 0x222400b476590fa 0x1dce44280168edf) (w 0x5a3c8c819002d 0x220400b47a9911a 0x5e3e780168f67 0x7ca004c00903e5))) (q (q (w 0x4c0f9400f801e 0x7ce43481f28027 0x15b62bb839b0ad9 0x15d22b8c3a30ae1) (w 0x8bc4fd45758afe 0x7561d181d48f6b 0x1c720e2c8650389 0x2414399471d8726)) (q (w 0x7ce48381f28e67 0x1cda30dc4370c35 0x242c3b24737907e 0x1dbe48b876e8ecb) (w 0x1e423b9c9130ee5 0x246c3d447919046 0x1ece48787b28f53 0x2ca200bc7d9002d)))) (q (q (q (w 0x1a744f547c18ab6 0x1f3e00289ec8f8b 0x2d023ddc55b0f75 0x295c39f47d98816) (w 0x79c2e186248e7f 0x2ba440ccaad04da 0x3c00481d29047 0x219e2058b04906f)) (q (w 0x270a434c43b0c45 0x1c7a43bc5a50b4e 0x1ac4383487d8d7e 0x22060b787c08e0f) (w 0x66a442c5f515d1 0x106a36ec44d0dba 0x116c22a888980be 0x18941368aac911b))) (q (q (w 0x48435949078c3e 0x2cda485c19d024e 0x21f41c649178ca6 0x27ae07884ac9237) (w 0x1c861c687210ce1 0x62a4f6c6e10331 0x8ac19549f1800e 0x2ace0a081d093f7)) (q (w 0x1dea1cbc49f072d 0xefc2c485290ec2 0x21f41c4477b8816 0x14534845a960b) (w 0xf7c20d8b2980be 0x2d3608984f69683 0x73a5a7c11d09c5 0x191c3174b518062))))) (q (q (q (q (w 0x1b8c3bf85a896a7 0x139403d89e68b53 0x2d5e03d845c96ab 0x22525acc04102cd) (w 0xf1a454c8a90d06 0x13ca5adc6b30e76 0x1ae430a4b5d891e 0x3dc59646b9871a)) (q (w 0x2d7e01984f8965b 0x2d862e6825b0bd9 0x13ca5b1c0230791 0x15041dc4b65826e) (w 0x1ad43c7453f8a7e 0xeec24784f08a83 0x13c407884ae8f1f 0x16c42c94b6789ee))) (q (q (w 0x164a5b5c3d116d3 0xfd430f4b6d87a2 0x2d8c2234b6f87f2 0xb3c3124b638892) (w 0x19c4181864c96e3 0x108c22343038cd6 0x7c359464d884e 0x2dce2258447009a)) (q (w 0x14f639787630a79 0x12823b1c4651379 0x2dd6318862f01ca 0x2cfa5bbc4650acd) (w 0x167c30786150856 0x2de61dd84f6967f 0x108e21584230b99 0x16525bdc6b50f05)))) (q (q (q (w 0x13da5bec59b07f2 0xc241794b7f87b2 0xff42008a089703 0x2e0e38f838c9413) (w 0x13825c2c0f30659 0xfd45b34b87877e 0xf445b34b89875e 0x16c44834b8b875e)) (q (w 0x44c5ae4b8d875a 0x2e46176832a971f 0x85a5c9c14716fd 0x2e562ca85930072) (w 0x2e5e0a282150661 0xf461e8851709ed 0x69427b807b1691 0x273626289cc9733))) (q (q (w 0xee25cdc5b90771 0x164a5cec5170a26 0x16d45b64b9f8b6a 0x2e860a58b7e96db) (w 0x2e8e2c983f71665 0x146e28e851b0771 0x265228ec5af0cf9 0x19f24cac4cd086a)) (q (w 0x198c33c4ba58b72 0x13dc2c88330974f 0x2eae32d86769753 0x2eb635786f10475) (w 0x2ebe3df879f0c5d 0x16325d8c2eb0665 0x2ed633a8bb38b3a 0x19f25dbc3110cc5)))))))) (q (q (q (q (q (q (q (w 0x7a43314bb98b76 0x12541cb4bbb8b82 0x2e1e24c8b86872f 0x195433c47c38f86) (w 0x2e361fe8b8c977b 0xe425dfc1190331 0x15bc5b64bc186ce 0x2f1611885c09787)) (q (w 0x164a5e3c5f10771 0xfdc1ef4bc987a6 0x15ac2c44bcb88aa 0x2f3e32e8678979b) (w 0x272e1ea89cb09ed 0xee25e8c6590cf1 0x16bc10c4bd38992 0xbfc3274bd58b76))) (q (q (w 0x2d3a5ebc62f0c6a 0x1db43094b4f8a06 0x138401383c697b3 0xf2c5b34bdb89c6) (w 0x5240dd4bdd875e 0x2f860a18b1097bf 0x1ce25f1c10301f1 0xebc2a24be58dce)) (q (w 0xa9c15586b497cf 0x169c0fd858a97d3 0x2fae094819c8b4f 0x2b825f6c031042d) (w 0xfe422a4ae1885e 0x2fc6218861e97df 0x2fce23b85af1452 0x116a560c4771581)))) (q (q (q (w 0x22261e98a291112 0x20625fac3cb1119 0x2fc448348198862 0x206640c8ae897e3) (w 0x1a1444683f9120d 0xb7a5fbc47b075a 0x1cc43d34bf98e0a 0x2ff6280856697f7)) (q (w 0x2cd25ffc3eb0b11 0xf5c2cc4c01842a 0x13142574c03842a 0x13dc0788b42980b) (w 0x3b45884c0787a6 0x10044e44c0981ea 0x1d5c3d14c0b8b26 0x2e7e1e68b9e8f47))) (q (q (w 0xee2606c22b042d 0x168c1014c0f886e 0x19c4306838c8407 0x286c4d3871f0ace) (w 0x30464f187bf0d7e 0x27a43b6c76d0c29 0x12642714c1388e6 0x305e24c84e0982b)) (q (w 0x1d46294875109cd 0xeb41fb8a091119 0xb7c38487349413 0x19e260cc2ff0e13) (w 0x196c34b4c1b8cb6 0x28ce08c8a32983b 0x10ee1dc843b0c3d 0x187a60fc5af0b25))))) (q (q (q (q (w 0x133c3314c218ce6 0x27a2612c6771847 0x19da5ecc47317b2 0x1db42b34c278622) (w 0x30ae1a7832a9853 0x30b601a80f1039d 0x8f2617c3d509ed 0x230a618c6af0de2)) (q (w 0xc040ef4c338692 0x1fda61ac261068e 0x13da61bc8c30a1e 0x30e65298b499692) (w 0x30ee22e84790835 0xf5427b84c5139d 0x143c5804c3d95d6 0xa6c14e86ae987f))) (q (q (w 0x5c40b986b09883 0x311621485ec9887 0x311e14d829d03bd 0x312601682330cf9) (w 0x22e4009800f10b5 0xc41458c0c9897 0x312e0048c4a981b 0xa4a626c6811189)) (q (w 0xad41494c4f8582 0x314e056845c98a3 0xa5a62ac4c50959 0x296262bcacd0436) (w 0xa5a52ccc170932 0x22aa55dc2951576 0x9441484c598d06 0x3176341825098b7)))) (q (q (q (w 0xa52535c11b14d5 0x8242ca4c5f8582 0x318e05a845a98c3 0x106a4f5c4c513d5) (w 0x60442d4c65885a 0x29542244c678306 0xc0e5fd830294ab 0x278a45cc8b91895)) (q (w 0x167c3904bfb8d4a 0x8bc10d47218542 0x31a610482909897 0x31ae0b785570335) (w 0x31b61ea80a108b5 0x19e2637c1f50505 0x18ba5ddc67d1776 0x191c33d47758eea))) (q (q (w 0x31be35e8c6e98e3 0x13da639c30d05e5 0x2a3263ac4f1185a 0xa4a63bc1e7056a) (w 0x1af41404c798c3a 0x28b6516838c98f7 0x2bac63ecc0509ed 0x3bc0e94c7f87aa)) (q (w 0x3196632845a9903 0x18455d4c8395f6 0x273427b4c85852e 0xfdc1ee49cd88b6) (w 0x322627c84f3190f 0xcc2645c2571561 0x73c14b4c8d8422 0xe7c57d4c8f83a2)))))) (q (q (q (q (q (w 0x29144684afb873a 0x28b619d8a2c9923 0x324e0a3814110e9 0x164c2cd822f042d) (w 0x200c0a087f4992b 0x32661e9859a992f 0x325264dc5c10ced 0xbd41964c9d87a6)) (q (w 0x327e198821903d2 0x2ac2650cc7d09f1 0x259a0fcc20103f2 0x15cc2f14ca3952a) (w 0x2f941e245738d0a 0xa8451645e3872a 0x2f9621a848c945b 0x9f2652cab90c65))) (q (q (w 0x2f244ac4ca78d7a 0x2d2a654c57f0b02 0x27345884b4b8542 0x273a4e6c3d30f5e) (w 0x1162655c4c509d2 0x15dc5584cad882a 0xb145e04caf8736 0x21e43418ad29963)) (q (w 0x2b4e0ff88d690f3 0x32ce20083f909ed 0x13e42798033190d 0x2de627d8b78990f) (w 0x32d601880330b35 0x2fd265bc52109e5 0x285a5fac3ad1402 0x54a65cc145027e)))) (q (q (q (w 0x320265dc005001a 0x32f6198832b028a 0x116a567c3cf159d 0x32fe23d890707f2) (w 0x1eda660c5af0b29 0x2a6c5e347b788be 0x2bb60fa8aec978f 0x29a2661c42f0835)) (q (w 0xfdc5344cc587f2 0x33261ac8296998f 0x187a665c56b0c61 0x2443e54ccd8b72) (w 0x1fc3ed4ccf8106 0x112a667cccf1082 0x11a430a4cd1877e 0x33560488a9099a7))) (q (q (w 0x2dda66bc12909c5 0x7a464d4b778d42 0x336623284489937 0x20f23ccc6a10f31) (w 0x1bd266dc8e50122 0x2266ec23b0d62 0x20da66fc2b70562 0x942670c2b70562)) (q (w 0x2442f4ce384ca 0xa42672c8d5001e 0x3c00481d1039e 0x16c5a84ce783e6) (w 0x1d9a5a8c2930522 0x1a1c1794c399872 0x4c6734ce986b6 0x33ae26384ae99cf))))) (q (q (q (q (w 0x2124004800f0e6d 0x2892424c8490026 0x23b4004800f0026 0x189421b8aac99db) (w 0xd441484cef8c42 0x4b40c081a499e3 0x6040c18a2499e7 0x33de1eb803a99eb)) (q (w 0x166a1edcb7d07b5 0xefc473456f8ade 0xeec2cd4cf991de 0x33f626384ac99f7) (w 0x33fe14b82431575 0x231263bc5f718ed 0x11cc4964d018d06 0x14dc4194d0388ce))) (q (q (w 0x341e10782969a0b 0x1fba684c8d50025 0x2012685c8310a1e 0x170a686c9530a1e) (w 0x14dc40f4d0f9966 0x344e52984489a23 0x112268ac40b088d 0x6c43ea4d178816)) (q (w 0x2b7c01c8c7c9a33 0x34760a48a7a9a37 0x29ea68fc20f0665 0x29ea68dc1831a36) (w 0x34860a48097013a 0x692691c0330349 0x349e6408d258176 0x32da691c1471a45)))) (q (q (q (w 0x32de1d683b3095e 0x1512694cd0512a9 0x1a1c6504545899a 0xd6c344824e9943) (w 0xd6c0778ce89a57 0x1d4e3a98c149a5b 0xd6a697c56b1175 0x15d42ca4d3185d2)) (q (w 0xa52699c6890d0e 0x212269ac02f006a 0x2cea69bc2bb056a 0x34e633b86790802) (w 0x133c1d78b3b0cf9 0xf269dcd390cc6 0x77a01ec3f1003a 0x30c12c803d0d82))) (q (q (w 0xeb4245403d8182 0xecc24342598912 0x122e2cf86108913 0x1bfc22346c18542) (w 0xdac1c8444789c2 0x278c3a284488dff 0x20ea69ec5550816 0x102c2964d3f8d06)) (q (w 0x120e24183b89a83 0xf723bac7750b11 0x350e2578b67000e 0x6326a2c5b70b29) (w 0x10bc4464d4780c6 0x26226a4c3df14d2 0xdfc34b4d4b8d3a 0xcec48d4d4d8a7e))))))) (q (q (q (q (q (q (w 0x271434c4d4f8d4a 0x12643a849c58ad6 0x35461ff85c48ea3 0x354e0f782711519) (w 0x355628085031025 0xbd26abc50f1005 0x18ee186863b01ee 0x17026acc327052d)) (q (w 0x250a63cc3ff18f2 0x25f26aacd551aae 0x140c4904d578816 0xc341954d5b9002) (w 0x357e31d832c9abb 0x2c6a6b0ca7b142d 0x162a1fcc4f107f2 0x20323d0c7a10ef2))) (q (q (w 0xde41c84d638a06 0x1741484d658562 0xcac07782f49acf 0x17fc34b4d698662) (w 0x35b628088429ad7 0xa526b7c13d1085 0x133c5e34d679ace 0x2f1e33e8cef0cee)) (q (w 0x35a269fcd3f10a9 0x1e8c31a4c2b9856 0xa523d1c499182a 0x323a6b8c231045e) (w 0x6046b04d738282 0x35d60a489f70306 0x35de6628c7908b5 0x265a65fc3ad197d)))) (q (q (q (w 0x33ba6bcc3ad0836 0x4fc54b4d7b8b76 0x35f60548a80952f 0x35fe27d867d1aa9) (w 0x1aca6c0c0911161 0x147a6c1c735010a 0x15d26c2c3ad0766 0x9b430d45758746)) (q (w 0x30b61d08c2c8c37 0x33aa4f5c4eb13d5 0x160c3004ceb81ea 0x2cee2c08b3a8c03) (w 0x2b8265cc1491971 0x4c41b4ae1873e 0x11ee23d8ccc906f 0x305266bc55b19ad))) (q (q (w 0x7bc63b4c158aa6 0x361e1218c5098ef 0x339268fc14b1a3d 0x15545864d099a12) (w 0x1f662aa87d8961b 0x2e225a3c55d168d 0x15545c34b8987fa 0x28261fe8a08970f)) (q (w 0x2fea5f5c55b17d5 0x7346574bfb8aa2 0x2c8e3508b22995f 0xe22360c69b0d81) (w 0x15543e14d898d4a 0x33760e48cdc8f87 0x34e2655c3a11955 0x7bc6a64d39952a))))) (q (q (q (q (w 0x35ee0f38d7a9a9b 0x2f624d7c69b135d 0x2c61e4bd98d42 0x7e60e381f8987b) (w 0x29aa43bc57910ed 0x15642234a6b8ab6 0x242e2ad890a888f 0x2dda3bdc5590ef5)) (q (w 0x1a7c5854b778a9e 0x54400381549617 0x5560f9883682a3 0x305a41bc54d169d) (w 0x145c5ee4b4f8aa6 0x305e2a78cd897bb 0x2d2a591c54f1645 0x15544334b4b8d46))) (q (q (w 0x29662a98a5890cf 0x1d42641c0b51905 0x1a8c51647518aa6 0x1c863518720945b) (w 0x2cfa66ccacd1aed 0x99c2ff4b3f8d36 0x119c041844a9aef 0x2526c5c54d077e)) (q (w 0x2d7a04ac6ad0d8a 0x83c19846c5805e 0x338e671828e96bf 0x162a561c07b1585) (w 0x144f84d8d8ad6 0xe42c88c4a93e3 0x36461ba83909b1f 0x364e49984670fd9)))) (q (q (q (w 0x36563e484671049 0x1946cbc26704a1 0x359c6cb45db8bb6 0xeb45564d998522) (w 0x367609f8ae49b37 0x367e03d81f50529 0x8626d0c59d19dd 0x18826d1c2f5000e)) (q (w 0x25d26d2c5810b06 0x18826d3c933077e 0x11442cd4da98d2a 0x36b61ee84f69b57) (w 0x36be10882071519 0x170a6d8c02f0661 0x84469c4d9b9b36 0x4fc17783329b67))) (q (q (w 0x36de6bc8a689b6b 0x1943544db99906 0x3c0f981ce9b77 0x36fe6d983309b7b) (w 0x17126e0c06116a1 0x4a2e2c59516fa 0x167c4c44d9d9b3a 0x14dc3ef4dc392ea)) (q (w 0x371e5bd85aa9b8b 0x2b3a6e4c5af0ced 0x83c0e74dcb8162 0x34a452c4dcd997a) (w 0x4fc0a28c8e94b3 0x3746059879c9b9f 0xcb26e9c2e50655 0x323a6eac677061a)))))) (q (q (q (q (q (w 0x337c0078dd78026 0x376615882b703e6 0x2400780130f51 0xf6c2cd496792ce) (w 0x2e1609f8b8487b7 0x376e00284170d51 0x37346e78b85149d 0x6926eecafb016a)) (q (w 0x32e45254ddf827e 0x14ba6f0c00b142e 0x2a8428f4de38816 0x379e20585d29bcb) (w 0x13ca32bc6570c89 0x90c1484de98992 0x37ae103832a8487 0x19e26f6c4030085))) (q (q (w 0x8bc6784def8a26 0x37c623f81ba99e3 0x339a6f9c0a701a5 0x34aa6fac36706ca) (w 0x15d2695c00d01da 0xb2c1c84df78d12 0x37ee09e832c9bf3 0x18ba6b7cd6f0fe1)) (q (w 0x27640614dfd8932 0x3c00981d493b3 0x17126ffc57f0012 0xb8c0aa4e018422) (w 0x381600981ce9c07 0x2f02703c1f3001e 0x13243314e098562 0x383612b8bac9c17)))) (q (q (q (w 0x305238cc6e50e31 0x15ac5954e0f8236 0x17041ff8bee9c23 0x2f2c1ce845497df) (w 0x384e2cf866c9797 0x5b60b6816b0d65 0x38561b682e306b5 0x385e16182c91c05)) (q (w 0xcb270cc0370661 0x386e1768b91006a 0xd41058e030659 0x387e5f487349c3b) (w 0x2152710cdf70b35 0x13b40a74e238d06 0x389e343883a9c4b 0x38a632c84cd0cf1))) (q (q (w 0x19f26d8c0311b61 0x198a1fec3ff07fa 0x3852715c2ed05c6 0x30ac1c84e1582fe) (w 0xd6c076832c9c5b 0x4f43f84e2f85d6 0x38ce55c86309c63 0x33ba3bdc4990ef5)) (q (w 0x50c1964d9b9b36 0x38de108832a9c6b 0x38e602e806508b1 0xcb4198820d1c05) (w 0x3096612867c9c77 0xadc6344e3d8b76 0x3906611867c9c7f 0x38fa721c5b71849))))) (q (q (q (q (w 0x5246464e458492 0x278c3a2844c9c8f 0x13640a38c969c93 0x4fc0a287f4992f) (w 0x3c00987f49c97 0x393640480091012 0x4c00780090f65 0x240e8495d92ba)) (q (w 0x244364e4f8026 0x249e4938013001e 0x394649481ff1161 0x1582729c6190ced) (w 0x119c041840b14aa 0x13ec22a887910da 0x19e448788750c3a 0x1a5c34085310cee))) (q (q (w 0xe7c44c80171ca6 0x2c1ce8011002a 0x29560f28ce49133 0x1f5422c80831199) (w 0x24ba672c28300f6 0x1fa422a856108ce 0x162c2c6856b0776 0x1ddc50d88d710f2)) (q (w 0x158667286f90dfa 0x23642b08ad31155 0xc540b2810e8ac3 0x225427d856095a7) (w 0x4c5ea8dd28ac3 0x4e40dd4ce5800e 0x1dea72accbd0662 0x234446688cf0ad6)))) (q (q (q (w 0x2b7c46c88dd11ae 0x29541678b1f1caa 0xa642b08ce5095e 0x167429886810cfe) (w 0x14fc57085af0c3a 0x199465186770b72 0xb3c16288991c52 0xe4434b86791bf2)) (q (w 0x147a2b0ca510d06 0x1dee64f816317be 0x3c3bd82f715a5 0x14fc2b08005001a) (w 0x19dc33c85b90b5e 0x19fc34b8e291946 0xb1444c86650d06 0x29446fc8391059e))) (q (q (w 0x2e522b0c3911ca6 0x1a0c42f477b8b5e 0x4c00780091133 0x15842c2865b14ab) (w 0x15861c882c51bf2 0xdd41bc836b1a11 0x1a4433b4ad38ac2 0x158656985610b76)) (q (w 0x252a569c6510ced 0x1a0c46a4bdf8ad6 0x4a408c880299cb 0x38a634e87b89bf3) (w 0x21e43fc869d187d 0x1e4429b8874987f 0x3c00980091ca7 0x395e68888d09cab))))))))) (q (q (q (q (q (q (q (q (w 0x237a72cc69d1379 0x26f272dc7f90a1e 0x397e34e8e5d90f2 0x1401882510525) (w 0x398e0b7881e9cc3 0x1fe441d811b119d 0x1fdc08d88b29ccb 0x345c45848b39bf2)) (q (w 0x243b24d17917a 0x25664ac800f0026 0x2a126d4cda90721 0x20ec08c807f03fe) (w 0x37e63fc87d511ae 0x25ca653cca70dd1 0x30fa733c8c303fe 0x158446f8d11035e))) (q (q (w 0x1a0c46881ab0d06 0x7e42ca88d6987f 0x5cc0b8823703ea 0x1af40cd82810506) (w 0x1fc4f186e90d76 0x342441d869d05f2 0x234c46488df0faa 0x225461f88d111b2)) (q (w 0xb3c16282bf10f2 0x15d46d482990596 0x158434086830cfe 0x39a623f8624987f) (w 0x26ce59180911365 0xc8a36ec55d0db9 0x12c6454e6b8252 0x1c82736c28304fa)))) (q (q (q (w 0xa841c547218692 0x4c409d81d09cdf 0x4ee0488a848263 0x25b2738c0910339) (w 0x112c22483bf0816 0x2b5c3e888f29ce7 0x246e19e891a95af 0x210a73ac0a3189d)) (q (w 0xd246c44e7780fe 0x2c562858b149cf3 0x35a273dc1390661 0x84c59a4e7d8c52) (w 0x16546b885c4966b 0x3a060be8a169cff 0x17aa741c0a11545 0x26454045eb8856))) (q (q (w 0x3a163c385ce9503 0xf6a743c0ad0525 0x2cc55d4e89996a 0x35161048d449d17) (w 0x3a36505826719dd 0x2a9a2a8c5511609 0xab46694aa78b3a 0x3a3e23387dc960b)) (q (w 0xa3a3cac7950fb9 0x35545804e9183ea 0x3a5609286a69d27 0x387a74bc30914a1) (w 0x1d7c5864e1f88d6 0x3a6e0188c4a9d33 0x116274ec4b90c9d 0x2d1a5f2c99717ca))))) (q (q (q (q (w 0xf9c2d64b478dc2 0x39a274fc58b0b1e 0x47c74a4e69859e 0x3a8632c8ac09d2b) (w 0x3a763188e9d0c69 0x3a8e04580850d61 0x184c30883eb0b55 0x188a752c25d04c2)) (q (w 0x22cc42145ef8bde 0x154635285509d4f 0x1446373875b0a21 0x188c31285f91735) (w 0x120e24084828eb7 0x34d46404b9b8eb6 0x844646832b1ace 0x34e41868d3a9d53))) (q (q (w 0x3ab62b586349d57 0x285a62dcd6718b5 0x10045e24eaf825e 0x19e25e2c6eb15a6) (w 0x2eac32d85c10802 0x15062a085ec9d63 0x15ac3de87850ba5 0x3ad63c18e9e9d67)) (q (w 0xc241954eb78d6a 0x3aee1038d689d73 0x20725e3cbc70c41 0x1c1c1704ebd867a) (w 0xdb41b788b88e0f 0x1ab436a81749d7f 0x6744f2828482eb 0x279605982948dab)))) (q (q (q (w 0x3b061ca839909cd 0x1c1a761c2951151 0x35ea070c1cb01c2 0xaa41c647078492) (w 0xd8a762c3390553 0x3b1e17e87198e32 0x2b32764c4731305 0x1fc5094ecb815a)) (q (w 0x9c41348a0a9427 0x3b3e05982969d9b 0x2ff2509c29f1425 0x1025fec9891b26) (w 0x11943f34ed18806 0x1f8a681cd030fb6 0x5bc4d84ed388ce 0x11cc28089809363))) (q (q (w 0x166276ac5650ac6 0x134c71545998b6e 0x3b660408a909daf 0x147a76dc4671245) (w 0x19e433b84cd0802 0x16ec16686249dbb 0xacc1494edf88fe 0x360441c4ee1847e)) (q (w 0x2af461987f69b03 0x2af456c87fa9867 0x22cc08e87f0957b 0x133c7154ad989b2) (w 0x3b8e2d78dc90cfa 0xa52772c4670fbd 0x2682773c2b9040e 0x3c7274ee98542)))))) (q (q (q (q (q (w 0x3c0c24e4f83e6 0x274c30a41858026 0x22be0ff88ae93a7 0x360a775c22b1729) (w 0x127c25a84210116 0x275c295852d18d6 0x1ba45808a5707d2 0x5bc29b87bd0f72)) (q (w 0x5524a0c9411b07 0x360a776c2c7059a 0x20ac4ad890d10fe 0x14dc4d8495b92f2) (w 0x1d5c29184e292f3 0x26c64f18b0113da 0x3bbe0ff83bf1389 0x3bc63f5833d0fa5))) (q (q (w 0x3bce1c58389053e 0xcaa592c2a11649 0x20c3eb4ef5839e 0x2e1c4504ef791ca) (w 0x226e44f889b114e 0x3be6232876d1645 0x253a77dc435090d 0x31aa77ec82d02de)) (q (w 0x1cd274cc5371d32 0xcc229cc53b0a72 0x31be089853b98de 0x35a277fca910dd2) (w 0x117c4d64f01841a 0x15f42bc866a9e07 0x3c160fa83308cd7 0x3c1e49a81291169)))) (q (q (q (w 0x164a784c6bb18d5 0x14b21d1c3a3073a 0x1ef43dc8a570842 0x85467b4f0b8a6a) (w 0x33de01f81390142 0x3a02786ce03164d 0x21f44ef4e8182fe 0x24d44a088269e1f)) (q (w 0x250647e893710de 0x35a2788c9df1305 0x74c77a4f13845e 0x1cbc3a484749deb) (w 0x4ae366812a88eb 0x246a366c2e71bf5 0x3ba23a4c69f0542 0x38ac33c4ee98d46))) (q (q (w 0x14b41cb852a9e2b 0x3c5e1df858e872f 0x212256acad50cf9 0x20c278cc36f06da) (w 0xcf44984ebd9d7a 0xdf46844f1b9162 0x1e2c2f64f1d86fe 0x18841388cee9e3f)) (q (w 0x3c8e32a86769e43 0x2082249c4930e55 0x14dc5864f258a6e 0x5cc208852e9e4f) (w 0x3cae1318e4e9e53 0x3c9e46c8f27103d 0x25b2796c1ff1b19 0x25ea797c92b170e))))) (q (q (q (q (w 0x3cc64be89770ac2 0x235c46d8e1311bd 0x3cce1628dfe9c27 0x1c3629b870d18d5) (w 0x260a79acc6b11a1 0x7b41694f378d42 0x24441d4f3983d2 0x3cd440f4f3b919a)) (q (w 0x3cf616283909e6b 0x26c6281811b1361 0x4c007800910e9 0x254c4bc88309e7f) (w 0xe4416781ba9e83 0x200428789309e87 0x3cfe4a48f3e9e8b 0x26227a3c07f0fa9))) (q (q (w 0x159a7a4c8150a1e 0x140c4a24f4b9b26 0x3d247a54f4d902a 0x37c66f886229e9f) (w 0x8ac1188b911849 0x11944d14b9183d2 0x3d462b185651e8a 0x2c027a9c5031015)) (q (w 0x3ae46b44f559a52 0x3d6632e851e9eaf 0x2d527adcca302a9 0x2d563df8a91145e) (w 0x33544994f5d8236 0x117c5aa4f5f8236 0x233408d8b55937a 0x26d27b0c11b19aa)))) (q (q (q (w 0x23324dacccf1a06 0x140c7b04f6399aa 0x140c5aa8f5e9ec3 0x3d7e7b086830236) (w 0xcc427c80391911 0x67404888cc9ec3 0x19dc28b85c09ecb 0x9ac0c84f678cf2)) (q (w 0xe427b4c3770722 0x9be16180d304de 0x164a7b5cf690375 0x35ea7b6c4f10ce6) (w 0x3b243f64f6f8596 0x6727b8c5671d93 0x10c43114f739e8e 0xb3c7bac8891452))) (q (q (w 0xdcc6de4f7788fe 0x3de603f87ec9b7b 0x13da7bdc07b1521 0x5a40c84f7d9816) (w 0x3e060db8f549eff 0x7527c1c06b01a5 0x23827c2c1430296 0xdcc1c84f878d0e)) (q (w 0x7b416981bb06e7 0x3e2e276867c9f13 0x3dca7c6c5af183e 0xddc6de46e18dc2) (w 0x187430b83911be2 0xf4c5e48ca914ce 0x56413a89450286 0xd47c385751ebe))))))) (q (q (q (q (q (q (w 0x32644a24a678b0e 0xb40694dbd8aea 0x159c23289829be3 0x37546124f8f9266) (w 0x13dc2628ac09f23 0x2c441e98ca91626 0x9ba7c9ca4b0b0e 0xedc1d98155090a)) (q (w 0x13cc0168a030a42 0x3407b80bd09f2 0x24ca05ec32d05ea 0x32a47be426f88ca) (w 0x11cc3f6448587a6 0x3df64c18a03937a 0x1efc4d38dc30ce1 0x2e2c4e44f959306))) (q (q (w 0x161c1e98ca91816 0xa14027819a9817 0x12162c384849f2f 0x1ba435d86bd1f2d) (w 0x3c027cbc08513c6 0x3e3428f4f0183d2 0xcb433e84cf07ee 0x3b8c2d78dc9183e)) (q (w 0x3e364dd8f4e9dc7 0x1a242ba8ee31f02 0x3e660ac88e11f0e 0x1a247af8a671b79) (w 0x3262533c8e11f0e 0x3e0453389451f26 0x15d47af82751f32 0x36f64708f870d12)))) (q (q (q (w 0x3c3654a8cb11e19 0x32c47c0c2e31121 0x238413a8dbd164e 0x380c70b8bc09b7b) (w 0x20940b789229c2f 0x275c0ce81990122 0x6dc69485630ee2 0x24fa7c9c113136a)) (q (w 0x328414c87dd1826 0x16441758e171782 0xcb471d83310b3a 0x3dfa7ccca951f22) (w 0x124408884350872 0x117c550848d06d2 0x10e67c48b130376 0xee45a184c90cf1))) (q (q (w 0x117423c839f173a 0x275c0ce807b08b6 0x6dc69485630ee2 0xf4c64c81430872) (w 0x44c7c98b9f128a 0x2a5434485751f32 0x26ec7c7443984ea 0x302c4a244919b7a)) (q (w 0x10e424886890aea 0x23847c38f5f02b2 0x10045d344399b7a 0xb8c61285c1075e) (w 0x7bc70b4491964e 0x286c7b88b271f02 0x36f421c827513c6 0x834615443991c2))))) (q (q (q (q (w 0x26ee165839103d2 0x38b2589c1e91c79 0x7ac0f48b911a76 0x2e9e1a783909723) (w 0x36f6198832d0456 0xb241c883691a51 0x44c548807f0fda 0x238421c8dbd1602)) (q (w 0x1d9c2338d128873 0x342c0db8f4f0fd6 0x3d14048840b1d32 0x1a244bd81591a1a) (w 0x299c27b4d138a1e 0x355468983d31eee 0x56434485751dc6 0x3e1c21c84fb11c2))) (q (q (w 0x299c7868f4894cf 0x10e4470815904ea 0x19742c88b6694cf 0x2a54701800f0656) (w 0x642689c6790cfa 0x134c26a81bb02fe 0x2f0433182c304d6 0x288c68981ed06ce)) (q (w 0x19e44a28ba10286 0x13547b54ba189f6 0x385c1ab8ed71c56 0x19e45d0832d1c76) (w 0x5647a484fb152a 0x3d7c21c88e11f0e 0x2d0c2648b669743 0xf4c27b4d1387a6)))) (q (q (q (w 0x2e842488f489b7b 0x3e1c0ac827514ce 0x3d22533c43911c2 0x10e47c381591626) (w 0x2cbc7a44ba194ce 0x2e447a44e1789f6 0x10e45338ba11c2e 0x10e60ac8f8711c2)) (q (w 0x1a5a533c3791e79 0x1d9c2b185311612 0x3dcc36d86d7134e 0x3d0c1c881b70c32) (w 0x3812584cc3f0b3a 0x2e4600781f30012 0x237c58483751856 0x16044dd856114ce))) (q (q (w 0x158446f4b09987e 0x2aae35f8aaa9743 0x2c2633f81131611 0x186434b80110a7d) (w 0xe441868d611e86 0x55410a837505ca 0x1604533832d0662 0x26ec5848c3f0b62)) (q (w 0xb3c7b945b18cfe 0x3bc17a83750722 0x8bc3124b098226 0x9d4593832b0596) (w 0x117c4f186bb1612 0x1a5c30c8c3e9613 0x38161ba8391061a 0x864165822f1b51)))))) (q (q (q (q (q (w 0xcc470282f5000e 0x26f42988b09065a 0x19fc13a85b11602 0x1a0c0ac8f5f0872) (w 0x158472d45b18872 0x10e40ac85b10d06 0x248c4bc88248b63 0x3952584c9e108ca)) (q (w 0x252a6d4c37b06f2 0x14824bcc82912f2 0xfde27984f907ee 0x2aaa290c6511a71) (w 0x19fc21c46518b3e 0x158c58485669c2f 0x6dc7b286d70ece 0x16c408989b5936a))) (q (q (w 0x12bc4f58bd09613 0xc540db810e9c5b 0x273a72ac3751f12 0xf4c3d78e99873e) (w 0xe446d485629dc7 0x2a1436b82990ece 0x3954771807b033a 0x38b45a18f6d0a26)) (q (w 0x50c64c81f5064e 0x44c54a88cf07a6 0x3c04340857504ea 0x36a460588ce9b53) (w 0x56458486810aea 0x385c2d884391ebe 0x18ec6f784ae9613 0xb0c0dd4da981ee)))) (q (q (q (w 0x3cc0748391150e 0x19dc17a81550d22 0x13e45ce85911756 0xcb47808da909e6) (w 0x233c5258a950662 0x10e47af81591bdf 0x2482716cb091c2e 0x1a5a72ac93f0ec6)) (q (w 0x7b41ba85ff098e 0x18ec17a8cb7095e 0xdd46b545ff81ee 0x3cc7b54d6b83da) (w 0x35ac17a8155017a 0xecc26784d1099a 0x1a0427983f7076e 0xcc410a832d1e02))) (q (q (w 0x9d41968e2d0bfe 0x233c5848e1702b2 0x3d7c2d884390d02 0x37bc24288ce817b) (w 0x2c2405e86810aea 0x10e470b8f5f02b2 0x4ec6ad40bd8b62 0x16441c88b670532)) (q (w 0x35a4348811303ea 0x19e432d86591bde 0x56472d84fb0cfa 0x19e468988ce87ef) (w 0x2c246058d549613 0xfdc27d86810aea 0x10e47af8159017a 0x3d8205ece170b62))))) (q (q (q (q (w 0x26d4089832d1b52 0xcb42ff8f6087ef 0xfdc3408f630226 0x1c17a43f79caa) (w 0x35a41178219164e 0x26d633e86790cb6 0x278c08987451691 0x3d140488cd508ca)) (q (w 0x26d427d89a31aaa 0x56413a83f709f6 0x385c2d884391ebe 0x196c17a43f7817a) (w 0xe42584cb271ece 0x34e45a4c22b0d22 0x2c240f48d139ad2 0x22c5484b098286))) (q (q (w 0x12dc39a86b3022e 0x18cc0e6839b0aee 0x278423788dd0c62 0x26f45808f971572) (w 0x8ac1c8837b0f7a 0xbd457580d50432 0x191c32d863b083e 0xb5c0fa8d39173a)) (q (w 0x2c2419683311496 0x9d454a89b5119e 0x1cd40b6881e9613 0x26bc4c98991097e) (w 0x25e4335846f0b3e 0x6dc0458f4113c2 0x1eac37089ed1522 0x109c3df87770d7e)))) (q (q (q (w 0x395a370c9bd1602 0x864115839106f6 0xcb419885ff15d6 0x233c58086e10226) (w 0x56458482750d02 0x13ec4da8e5a86f7 0xdee13a815906f6 0x17fe5658de90cc1)) (q (w 0x385c05e837b07ed 0x1a0c2d884391ebe 0x16cc67740bd8872 0xfde0f382cb06f7) (w 0x3c3221cc0bd1075 0x2f442a45b19626 0x1f5205ec4390d06 0x13b457f443997b2))) (q (q (w 0x2f43fc46e1806e 0x26d674c845c92f3 0x1d5c60a4aeb80f6 0x207c0b788d095ff) (w 0x2b960978ae49613 0x237c5ecc501119d 0x3ce418883909ad7 0x37a60dc87f89b53)) (q (w 0x37be54a8d3b1ad1 0x274a70bc0390431 0x368c6b449d38b3e 0x6d44bc4da3964e) (w 0x4f45d48a1092f3 0x38b633f88e09753 0x304a72ac1b90fa9 0x360c4684e998546)))))))) (q (q (q (q (q (q (q (w 0x234c464881f11ba 0x20ec4bc8e2d10ba 0x2f605e881492f3 0x261c4198d8312a9) (w 0x6d4447891d12d2 0x2f64bc80bd0d0e 0x165277fc07f1dfd 0xa027a0c20d0462)) (q (w 0x14044a24a05940a 0x59a7afcf7d1e87 0x1a0c05e4f618996 0x25e4341885512f2) (w 0x133c276851e817b 0x307c5c68f9112f3 0x15d428e85af1b92 0x3dae6c989bc9ecf))) (q (q (w 0x3db64078503127d 0x20b63e484731059 0x233a6b1cd631279 0x209a7b8c7f90a06) (w 0x19da7bbc7ef0a06 0x260a7bfcc251b52 0x32f27c4c7ed1d32 0x3d9a7c7cef5042a)) (q (w 0x24c22d8c5b10d12 0x6927b3c7eb0106 0x16c47494f918156 0x34a413a8687035e) (w 0x3a4e05e81ab11c2 0x13ec27b83d31f19 0x34a474981491602 0x1a1c0d785b10356)))) (q (q (q (w 0x16c613a88e1017a 0x2fda6f6c2331bd9 0x9d456b4bf78cfe 0x325e09b8c9695af) (w 0x2b62725c1351c95 0xdc478e4ad9862e 0x37860088de086e3 0x33426bac4d91ae9)) (q (w 0x155468a4cd18ab2 0x2c163518b049a2b 0x34aa2abc5571e51 0x7a47214d2b81de) (w 0x4ee2ae813a9c87 0x2c524efc6a313bd 0x1a6c2454b158a9e 0x2c4e2b08b128917))) (q (q (w 0x371a546cda51519 0x7245d64dc78af2 0x38360e48e0c975b 0x26aa2f5c57b0bd5) (w 0x15ec2a0455b8ab6 0x1eb634e87ac8a83 0x39ca4d5c6a11825 0x153c4d94c138aa6)) (q (w 0x76e0ed8ea48a9f 0x2e6a3adc1ef0eb5 0x157466a49b383de 0x33562a68ed49737) (w 0x3bba3a9c54b0ea5 0x152c38645598ab2 0x34ee54a8d3a8e1b 0x3aaa724c5551c91))))) (q (q (q (q (w 0x15745a34e73952a 0x15362a68bfc8abb 0xc0a5a3cda5178d 0x72401e43038cd6) (w 0x152e2a58d82807b 0x2c525e3c0151bc1 0x15546a04b158d3a 0x35063508ef897fb)) (q (w 0x1e8a592c6a31649 0x1a7c48d45538aa6 0x246e16389b28f47 0x16c21cbc555072d) (w 0x11222aac0bd0362 0x119c66845b188ce 0x12261d784889367 0xe446d882cb0431))) (q (q (w 0xcb41ab834f034a 0x155474981490662 0x155613a80bd11c2 0x360e0a2813f03a1) (w 0x24ca6f0cd551ef9 0x16742c983bb0896 0x6c46f04e938c2a 0x3d347c44de1835e)) (q (w 0x2f42aa81af0362 0x1a1c6f08f7f0b3a 0x2f40d8855511c2 0x2d3c47e4de184ea) (w 0x3e3a1cac395122a 0x3a4c4964915801e 0xa64115844b0432 0xd3c65083910776)))) (q (q (q (w 0x1d9c3b58a53153e 0x2ac681807b0aea 0xcb41758db1039e 0x13645e381490662) (w 0x2ac7a781b113ee 0x2f1c4fb8db1039e 0xcc40d781b109b2 0x3a4e0a4832d05d6)) (q (w 0x3a4a68dc1491a35 0xcb41758d1b0d12 0x3282749c1490662 0x3a4c7bf8d3b0b22) (w 0xcb419882e305d6 0x2f413a81b10292 0x15566f0855511c2 0x1b16362803318f9))) (q (q (w 0x155647086870aa9 0x1f263ef85370f91 0x371263ec2671c9d 0x26f44f0882d08e6) (w 0x1a0c2aa482d9602 0x10e621c88da9b8b 0x2c024d5c59f1355 0x6ac0d78d551cae)) (q (w 0x344a6f0cdc5017a 0x344e2b081e91e02 0x24560f98d9d1229 0x20c22485cb04fd) (w 0x196428f8b9f119a 0x1af452986770cfa 0x3a643b887670b3a 0x1f5421c89e908e6)))))) (q (q (q (q (q (w 0x6bc0d888d911b6 0x35a40fa85610aea 0x24541bc83910532 0x9d46e28d131b46) (w 0x15546f080bd152a 0x2f46e281af1ee2 0xdd479c839084ff 0xde4340827e86f3)) (q (w 0x158405e82750362 0x155433f85551bc2 0x10e6131824e84ff 0x3cc07b8b111a4d) (w 0x20b22e5c2f5001a 0x396c05e81b10356 0x2f42aa8683035e 0x343c0f48f129a27))) (q (q (w 0x19fc3418c3f1a1f 0x9fc05e81491a26 0x151427b4d278aaa 0x245470287b5196e) (w 0xcb453383311b3a 0x26ec0d781ab0292 0x349c61f85810cfe 0x2f413f85551a26)) (q (w 0x34e45a48da28a8b 0x1a0c17a80070b96 0xcc419684d9178e 0x6c42b083790292) (w 0x155413a85450cfe 0x77a13fc0bd04fe 0x15ac2a943798bd2 0x172e16b835a8a8b)))) (q (q (q (w 0x31aa3dacaff13c5 0x2554419891580fe 0x30924ddc8550fda 0x252a57fc1e90462) (w 0x2d262728c15077e 0x23f25e3c46919a1 0xadc4544cb79d82 0x349e1038c2a9a27)) (q (w 0x344c1c881e91152 0xbac0e94d1384fe 0xaf47af89889b3b 0x371613f88a90722) (w 0x236c46b89ab0fa9 0x2fe26f0cbd91357 0xd9c4484bf98006 0x3a4e4708e0586ca))) (q (q (w 0x3a4a74cc68911c1 0x3aa2689cdc51a26 0x22a26e2c21114ee 0x9fc6898e9394a2) (w 0x36946938df49d4b 0xe3c689827f1152 0x2a32689cea506ca 0x344c4704d279b36)) (q (w 0x251428089889a27 0x376e0568dda9b37 0x344a4d5c2bd1355 0x3d743e34d139f0e) (w 0x349a752c7dd0f96 0xafc5288abf1aa6 0x3aae1178c5a9aa7 0x354c1bb8cef1a4e))))) (q (q (q (q (w 0x1a1c44a82bf14a2 0x9fc4544ec18d0a 0x162c01485e29dab 0x25bc15187e28bc7) (w 0xb8c10388909ddf 0x524704832d0662 0x2cf277cced51a26 0xa3a59ec39d0756)) (q (w 0x52c0e982471ef6 0xbac1718ce10226 0x162c0fa832b0662 0x25d46e188550ad6) (w 0x25ac48f898312fa 0x344c3df8777130e 0x2d3277ccef91daa 0x1a1c77c4b4d8776))) (q (q (w 0x9fc44a4ef98d12 0x3be677c88e09e27 0x3c762b9828908b1 0xe4275dc1e91d75) (w 0x3aa21bbc3770562 0x8447008a771e82 0x3be434485751daa 0x20ea7aecf131e53)) (q (w 0x391c64681131522 0x15d42ef8a6d00f6 0x3c046898f5d1c02 0x3c4a794cef91e52) (w 0x17127aecf290d0e 0xcac754863f056e 0x3ca47ae821114ee 0xadc754463f9df2)))) (q (q (q (w 0x2d7627d8b5c9df3 0x1f52794c1131735 0x2456468881f122a 0x25547aec16f1065) (w 0x37d41a78dea9ebf 0x3b5415f8da514a2 0x17646cb4deb8c7e 0x293c05a829300c2)) (q (w 0x18944ff8a01090e 0xafc0a481b11a1e 0x6ec04c885e890f 0x3a5c1078e351bf6) (w 0x176467382910526 0x121c6d28d530be6 0x37ac15f8abf151a 0x121e31f8d131daa))) (q (q (w 0x1a2c2f9837319cd 0x3aec5468da5090e 0x18fc76a82bf1bd6 0x18fc76a82751d82) (w 0x121e2548be086e7 0x3b5415f8dc506e5 0x12a634183738c7e 0x441cf80b708b9)) (q (w 0x3c4a31fc00b073a 0x245441d49ff8952 0x27ee4fd8b26922b 0x237a500c073087d) (w 0xa646c84abf9bc2 0x35940d88abf1a12 0x27fc2548ebb06e6 0x340a55fc3730cfe))))))) (q (q (q (q (q (q (w 0x26f44f4845f1d4a 0x2f866aa89e31436 0x26f408d8b551a05 0x2f8449f884f101e) (w 0xe4255fcabf1aaa 0x342455f8375057a 0x27fc1b98d651d76 0x14044b34abf8952)) (q (w 0x1e5449d487190e2 0x237c280893f0a02 0x21c41ba83910532 0x2afc0dc81b5105a) (w 0x359475d8699153e 0xdd625489ff06e6 0x1e564c08501127d 0xdd61b9867f06e9))) (q (q (w 0x3422416c2991355 0x237c4168d911aca 0x27fc2548ebb06e6 0x259e29b8952905b) (w 0x20b24d5c64b10ed 0x18d2416c3730cfe 0xb5c24781f50f42 0x4f46fd84f30662)) (q (w 0x23643fc856b0b3e 0x13ec28788dd11ae 0xdcc1ba8681105a 0x2bb42c743758952) (w 0x13dc24783bb0c6a 0xdd446f47a189e6 0x236c1b9867f0952 0x3aec67343758952)))) (q (q (q (w 0x31dc6d28d910cfe 0x12a41ba89ff057e 0x3aec700437586e6 0x27fc33f86830aea) (w 0x12a61b983750d02 0xafc1088d911ad1 0x12a433f868313fe 0x38d21b9c37306ea)) (q (w 0xe8459e437585d6 0x1c8c3f643a7874e 0x15ac3d044a98b3e 0x20b61038d668e47) (w 0x33424ffc2ef1c69 0x1a40de4abf88ca 0xd2440a4aed81a6 0xcb259ecf9511f2))) (q (q (w 0x3d2459e4b5585da 0x9b43014b3d86e6 0x2b4149857308b2 0x270a2b9c24b082e) (w 0x122c32485e9123a 0x25d44c3897d135e 0x11bc3358689111e 0x1eac1a3834308d6)) (q (w 0x1afc7ca8e590f26 0xdcc47c88a90542 0xd741ad46039306 0x3b8414c8f811342) (w 0x24cc5418add1d96 0x280c3b1845f0132 0x91c1b988f91cb2 0x192454c8a228c93))))) (q (q (q (q (w 0x180e4c18603167a 0x1c8a324c13d1ac1 0x3d0c4be8723827a 0x13ec3448975130e) (w 0x1efc3bb87bd1572 0x23843438b3d0c06 0x1d4a4e1c6830c07 0x2bec6474a038a6e)) (q (w 0x2cf605181c29533 0x2f8667a80970349 0x1fbc402854b1021 0x201c3f987fd0fe2) (w 0x252c2a5897099eb 0x24244ab884b1052 0x1ed43ef454b90f6 0x3aba3dac7e90fba))) (q (q (w 0x25044214d0f827a 0x6040bd87909283 0x344e33f8c9e8f23 0x233a6a9c1b30fc5) (w 0x358627d850109e6 0x344a4e1c9c311b5 0x9842454d978226 0x1cd45f486b51342)) (q (w 0x26bc1a38343097e 0x167c4c889930ca2 0x19ac3df87770f26 0x11bc46b86bf0f56) (w 0x122e72c8b0108d6 0x29e24c8c13d1cb5 0x13dc1dd88d71e0a 0x13ec28088cf1322)))) (q (q (q (w 0x231c3df87770916 0x122e301868306e6 0x180e08989ed1add 0x3bd2324c6490fe9) (w 0x3c944744993874e 0x23a46f188e4935f 0x122c4e14a7991e2 0x270e34189888917)) (q (w 0x122e2458d6f91be 0x27da389c5a30e25 0x4fc5274de18152 0x2c045ae852a9bc7) (w 0x27b408989e30ec2 0x6040c187a896bb 0x29046c5889a9bd7 0x294c3a787d70156))) (q (q (w 0x1d9c5f081a51492 0x14dc50185630226 0x23a447a88ef001a 0xb5c50a835a9137) (w 0x69403281130aa6 0x111a501c0ab0d52 0x239467c84670816 0x1264477856b1406)) (q (w 0x23c40d487d711ce 0x140444d88210d12 0x111e47a88e911ce 0xeec2728b0b1005) (w 0x116c393874f134e 0x11fc3b887670ed2 0x4d46aa81c30ac6 0xdcc05581a50226)))))) (q (q (q (q (q (w 0x24840d68e8e8ed3 0x38a458085011aaa 0x4d40e147698ed2 0x2d3c05589e69043) (w 0x1f0c3ab845f104a 0x20bc28089e31cb2 0x226e29b8829104e 0x1da4501c6831a51)) (q (w 0x154c40d85ca8ed3 0x228c44e856b0ea6 0x200a2a9c8a1114e 0xd241dd8811169e) (w 0x28bc22f8aa508b6 0x1efc72c87b50e4e 0x44c6aa85530dd2 0x1aa40d28065034e))) (q (q (w 0x6422a9c1a90156 0x1a0c7a545cb89aa 0x28fa3a9c6bf0ece 0x19476582b51c2a) (w 0x2ac35485531afa 0xdcc34384470ed2 0x35540d487530916 0x1a1c2238769034e)) (q (w 0x154e344848b06e6 0x3cfa3dac87d1549 0x35f45668e15056a 0x227a40dc2470152) (w 0x1f7c1a4881b0f6a 0x6a40d38553100a 0x122c1b984470ed2 0x36b2223ce230d0e)))) (q (q (q (w 0x154e25783af098a 0x5240558b55190e 0x1e823b4c00d13ee 0x1e7c27d850f1c62) (w 0x29fc3df8b010eee 0x206e425868910a2 0x111e22387691c45 0x1da60e581cd0c69)) (q (w 0x4841de87350d66 0x126460a8b4f024e 0x2856341898690fb 0x19ac3cf875710fa) (w 0x14d429987bf134e 0x28fe4f18a1b0ac6 0x49c09083e30e55 0x21ec4b88c15169e))) (q (q (w 0x19ac72c8757147e 0x14d429987bf134e 0x28fe4f18a1b0ac6 0x28fc552c6831289) (w 0x28fe4f18757072a 0x11451f86831e85 0x2d563418974947f 0x28fe2238687147d)) (q (w 0x28fc5f0c68312a9 0x33d4391882e947f 0x2d7427d850f02de 0x1ddc3cf8a031602) (w 0x22a43df854b12b6 0x11dc03c454b8326 0x20bc391882a80f3 0x143c0b787ef1052))))) (q (q (q (q (w 0x280c5808b5d09f6 0x1a243df87770f3e 0x23e23f7ca3f088e 0xf2c40c495b8d06) (w 0x3bfa67ac45b08b2 0x26c67a4d8b853e 0x3c7a4b5c96b0fda 0x17342e9872f046e)) (q (w 0x25ac499840b162a 0x18142b58683123a 0x1ef43c289e31436 0x36b6341897c92d7) (w 0x36b450a896b16a9 0x14d422f895b1b16 0x2c0472c866b0a66 0xdcc45487bf134e))) (q (q (w 0x3d1423f8cf492d7 0x2e6c40487c700f6 0x1e84089813d1522 0x1efc3cf87770ad6) (w 0x143c4be8d8b09f6 0x6cc4084cf58d06 0x354c4cf4e8f8fd2 0x256c6c58e8f19ea)) (q (w 0xdcc454896b0a1e 0x1fbc51f84470916 0x313e04c8c4e92d7 0x7d41dd89c512b9) (w 0x3b2c14b845b056a 0x2d543a980ad1506 0x385472c845f142a 0x1fea3a9c247189e)))) (q (q (q (w 0x23bc47a88f10e46 0x2d5615a800e8e47 0x1ec14b8293040e 0x44c09e8a911012) (w 0x2a0c7658b549013 0x12bc1d783b707ba 0x143c40484f309ee 0x34245875309f6)) (q (w 0x91c70a8a3f088e 0x1a1c34487ef12d6 0x3d0c580444797c2 0xdd44c947539a52) (w 0xf8c32587088fdf 0x138406a8baf0c6a 0x25d4511856b0932 0x14d44be8945130e))) (q (q (w 0x39641ca866b0a66 0x269c4f187571602 0x1c267a187bf0f3e 0x12647564809862e) (w 0x1fbc341880892d7 0x23c2223c689088e 0x202647788f5138a 0x111e5f08687088d)) (q (w 0x23740068d971829 0x140447089e30eae 0x210251fc447119e 0x1fe25aacb8710fa) (w 0x269c09e88c71616 0x117c35f871f0f7e 0x346898b879cb2 0x2f86245837311c2)))))))))) (q (q (q (q (q (q (w 0x28fc5f08991193d 0x103251fc447001a 0x138c44383c307c6 0x30544b88c1509ca) (w 0x10362a98c888787 0x27145aa83bb14c9 0x154e022884d10a2 0x278c3ab887d11b9)) (q (w 0x14d429987bf0f3e 0x38e414b487d9602 0x154c5aa81f5015a 0x1d5c022887d10a2) (w 0x14cc3df879f13c6 0x235c22f8b010a6a 0x19ac1e18113148e 0x1d5c4d38535072a))) (q (q (w 0x278c3df8b011cb2 0xf0e4678501008a 0x20ac41789c51051 0xcb417a830b0322) (w 0xa6440489a106ba 0x116c14980590776 0x2b471c81f508b2 0x117c5c3840d0662)) (q (w 0x2c0472c85310a6e 0x21da2a9c3c3001a 0x117c17c8e290a6a 0xa4c1208e391c9e) (w 0x15441c6829904ba 0x7341cd8a7f0cd2 0x1efc3bb858f0b1a 0x2b428386bf0e3e)))) (q (q (q (w 0xaa61a382a88737 0x81c1db839b11ad 0xcc425783bb03ea 0x13cc27b8723081a) (w 0x154c27d850f1322 0x343df87770f3e 0x122c22383c31bc2 0x2d621cdca3f06e6)) (q (w 0x29d41cd43c3989e 0xe6e2238e2d088e 0x20b22a9c8850771 0xf8c60c46698576) (w 0x12645a78635175e 0x1efc3cf89e30eae 0x154c54587f88e47 0x2cb46448bf51616))) (q (q (w 0x117c39188cf0286 0x158c2b385330a6a 0x1eac3b3871f062e 0x23541b988c70d7e) (w 0x35446488d31196 0x122c46b88d90ad6 0x35ac4c887a08aa7 0x1ddc470855309f6)) (q (w 0x15ac42f87bf0f3e 0x154e46e88d711b2 0x111c71684470736 0xe6c2238a748737) (w 0xed42188ae88737 0xed64468455075a 0xa42391c4051639 0x23423d0c2bb040e))))) (q (q (q (q (w 0x373a1cdc4470736 0x15ac46b44478346 0x21de5968c9e905b 0x115243eccf911c9) (w 0x180c27948859582 0x13ec280850f1282 0x5fc69488a91602 0x3d52443c1690306)) (q (w 0x250651188d582fa 0x25042808e810ea5 0x25523a9c39b0fde 0x34a4258881b0a96) (w 0x340c1817f110e 0x152e470839b0ea6 0x23e23a9c6a91ed5 0x286c3a9881b17f6))) (q (q (w 0x5fc6278d290ac6 0x18c02d80610306 0x122c2a5839b06e6 0x1c2638489548a97) (w 0x152c38488d51325 0x3d222a5c39b062e 0x13ec7a184f3027a 0x2d744aa47098a96)) (q (w 0x5fc694881b1a52 0x3d425886490306 0x152c280850f0e12 0x1a24345839b02d2) (w 0x264c50b454b91c2 0x1c26341854a8c93 0x1c240c5889b11a1 0x2b7420647538736)))) (q (q (q (w 0x26f422f87530292 0x1c241cd818b1602 0x1d4e384839b144e 0x2d54297840b1251) (w 0x1aa446e84991e5e 0x233c4688533072a 0x16c0228d4702d2 0x1d843ab839b031a)) (q (w 0x109c3df879f13c6 0x1eac3358b01137a 0xe5638487530d7e 0x122c22c8b870819) (w 0xe6c0c6805b1a8e 0xdcc3a989bd08be 0x70a1cac3950e12 0x265c62784cb0786))) (q (q (w 0x1840bc84af040e 0x103464f806300b6 0x5243248d610662 0xf0e28088cf09f6) (w 0x3c30d837d0d2d 0x327c1038c7716a2 0xedc26480610662 0x103467584af15ba)) (q (w 0x152c0b486031ac2 0x140446783a70a1e 0xe541e1818d030e 0xdcc384848b0736) (w 0x63676d87de830f 0x1c240c3800d0aa5 0x152c340870911a2 0x18c02d86a8830f)))))) (q (q (q (q (q (w 0xe56343818686fb 0x61e1ca8e2d030d 0x116a1cac56b1bcd 0x61c6b7439b88fe) (w 0xede24e8492874f 0x3a2a1e1c3bb0735 0x15d42cd4493841e 0x152e0038c7e893b)) (q (w 0xcba2a9c0070d89 0x2a62197cc990c86 0x1d040074603816a 0xb9c32b46439bb2) (w 0x195e08881908c93 0x1b161ce839f08a9 0x1c261d0839d09e1 0x2fc23a0c683119d))) (q (q (w 0x208a3a9c8190b02 0x3e0a3f7c9070b02 0x160c30f4819858e 0x75464c481b8b02) (w 0x208e1e98c0718ea 0xa423bac56b0ee9 0x2b6475348878532 0x28a421788889137)) (q (w 0x2356002841a9113 0x17124a0ccbb0349 0x22324b8c1cf03c2 0x2c1445f49918d12) (w 0x2e8a4c9c8b10fa6 0x8ac6bd49bd8b5e 0x1dec2d78595144f 0x299619d87f8947f)))) (q (q (q (w 0x2a660c081830ee5 0x117256cc24718ad 0xa8435c4b058836 0x2c7605881a48d73) (w 0x2af44564b55828e 0x24cc5fe8954957b 0x36643114b5d92fa 0x2f8604087ec970f)) (q (w 0x1f525fac1a90fa9 0xebc2a14c07836e 0x69c3fd4543875a 0x1d7c5fe4c198a1e) (w 0x7fc37d82848ebf 0x10d443446fb90f2 0x1ee643c87b8886b 0x253a434c083002d))) (q (q (w 0x2c02627c92308ca 0x34345804c7790f2 0x16045ca4b0190f2 0x2f9a63fc57f03d6) (w 0x1a744984be7875a 0x344e619838c99eb 0x2c064a9869d1601 0x26822b1c8790ac5)) (q (w 0x2c3442a49a190f2 0x2c36499883312fa 0x351e33e85bb1e19 0x354e3f181ff0fa5) (w 0x2d421bdc1e706f5 0x35860bf817d03a2 0x1d7e43c875f0335 0x16626c5c46512ed))))) (q (q (q (w 0x84c2cd45998412 0x102c6c54d9787b2 0x362e43c844d0896 0x36660bf817d10d9) (w 0x3c3a716c24703a1 0x7fc45f4e5990f2 0x134c33c4e8192de 0x2c8c0898c3889a7)) (q (w 0x30e643c84650a9e 0x692581c8791605 0x27ac1964b3d967a 0x347c0a181d093d7) (w 0x21e40cc4e8b8666 0x67643c819c8333 0x159a270c87909c1 0x21e40cd456790f2))) (q (q (w 0x65e43c81968337 0x14b24f4c87913d1 0x21e4295452d90f2 0x14a643c85288a57) (w 0x13922b2c8790ac9 0x21e427344e590f2 0x138e43c84e289cf 0x26da297c8790a5d)) (q (w 0x21e422449b790f2 0x112e43c844a8893 0x2a42226c8790899 0x21e45424a9190f2) (w 0x152643c8548950b 0x1afa58cc8791631 0x6bf90f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(22,109412682498185),(30,3033037474736217297269997036726999103628779534),(60,72845492303143909704466573),(74,1582191371073917348503010435743750),(94,7121267458053705023535),(112,34456821063449881121734662),(149,118477903405421912725274630),(152,7932973744041330139274),(157,2914801762269296582678),(168,963870386419859607),(170,1026919683100868776),(182,123615100178952994481725446),(186,222849155601896803509655912454),(194,68915413320611903885770907),(195,74961887142613322904313950),(196,64080595611984007657504902),(198,113259362074705),(203,1288046537603203086),(204,157232243359766),(205,157232243359758),(206,157232243326990),(226,80273610948643),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(237,911232676960712175905661231149),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(252,2089335797133173826439968242941962),(257,727942899128487870845396770822),(258,10847144912192706764806),(267,819750800968704134),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(285,1342097980676988938),(286,1342130966025822218),(289,1058442681200779430),(294,1053944579064430763),(295,1053937981860438154),(296,1053944578930204810),(300,131955422773392),(311,138552290451537),(319,869295341987151919),(340,11806492734451232350225),(367,1378131176279400466),(368,1378164161628233746),(376,1089973376620331187),(377,1089971177462849682),(378,1089973376486105234),(379,1089973376620322962),(385,62476312249936261170533370821792563266),(407,601708682491827883464031781014),(440,139100905865373),(441,1116998822741934174),(442,118210050842771),(443,106114617548957),(444,1000289707918863523600560095266),(445,9298244509318174343337),(446,8486466158036507517062),(458,109412029908202684592807978),(459,57491443542417847953778846112267059206),(461,1085481322938507406),(465,15571148995),(466,14794739153262386675778),(467,9150620989088540393566),(474,74962293200719307437891782),(475,19109680895795185690677187267669344262),(481,1085481319381712967),(482,12027664488512367419398),(483,12027736546106405347334),(484,12027736550504451858438),(488,1121523315238314134),(493,8523413693231168536710),(494,1035941177416278150),(495,69521130771167260737863874),(507,9298244509318174482601),(508,70428415467721786926940354),(509,1121528813870252208),(510,16711819465),(518,73148498557346151113310342),(524,128656686547147),(525,128656552321162),(526,128656686538890),(529,1630361895557636173),(538,132505983885488),(540,1053939631262097546),(541,596757225045801650684908077250),(547,7158160955549053804682),(548,1504246261309063182),(549,1504246261309030414),(550,1504245711217672206),(570,2271877489007275099306782794203152),(573,1121528814205788361),(577,8892357580805304238225),(578,74962256293718162583183510),(579,8966158069548157690003),(580,117112015798416),(581,74962256289190918019350622),(584,5111783787408652625982783657197736),(585,70729798237272470224715911),(590,1089999768187879590),(592,12470404365078758055954),(596,911200036553914424472453832752),(597,133055269994707),(598,117661972979858),(599,133055135768722),(600,133055269986450),(617,136904030486741),(624,1540279456911474758),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(648,2434136767347830231678982132613144),(653,9187505488733100589209),(654,136905372786904),(656,9335174031211019157671),(660,1558296054712647754),(661,1558296054712647706),(662,1558296054712582170),(663,1558295504352788506),(668,15052993575241854238749),(669,15975704609030874193934),(670,247616118703174372530829410332),(671,9335079443521531822237),(672,33853944681719847509622818),(673,16913244361),(674,284758551601751309691830812694),(675,16913244316),(676,414379548592275504),(677,1089989321216409735),(678,106394770402106483938426967),(679,4169378535257940418582),(680,35738154893343),(681,1089989317391147143),(682,9298028308491601166383),(683,12765628834200420605963),(684,316947410622438421332469669935),(685,3247018808627060531226),(686,576504185093308433),(688,139104932995265),(689,193522637176920),(690,193522637176912),(691,193522637144144),(694,194621209362531),(695,1094503917571063974),(696,15705358563),(697,76171182131349388753494155),(698,16242262243),(716,1121523314097250473),(723,13208413748962376736809),(724,2271889873848535090615370251567138),(725,13282196222757367775272),(726,13282196226605859799080),(728,12322848423038628798478),(735,1117024664621465800),(736,1080992019110232232),(737,1117020816129196200),(738,9150666051479267508390),(741,74054823978158554413744268),(749,130305752514731),(753,487301631484064890391735115939970007236679),(757,32947139713123221101887532),(758,1639371844329504812),(759,1139543212648169648),(765,1135039063399416012),(766,1135039063399415980),(767,9150688575523980214422),(768,1135037413930541228),(769,7637740263871517638790),(781,130307833077937),(797,134704335896755),(799,932352336927637648),(801,68915892971990466314748043),(804,8966135550450710536373),(806,12322848430735546228806),(807,1675405039931916340),(808,38690090848697360352739384),(811,4462655056206179551408873255616652),(815,1135043461982863572),(816,1117027414004367540),(817,1135041812513849524),(820,1085468127255666827),(821,1693423836756484184),(844,28455207006),(851,14351864145614343323654),(852,8486466158039661658246),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3449143),(860,38689795660247138023440431),(861,3514655),(862,3547439),(863,3383424),(864,111225640025577860217970735),(866,13960339651),(867,3514641),(870,1094492919233421465),(872,3514649),(873,3547417),(874,28411490944058791454490638),(875,3383583),(878,2914918868503522131982),(879,136905573982361),(880,119310837670039),(881,14499591230488700059682),(882,14794739135668052885538),(883,14499591248083033849922),(884,28992077918),(885,139104933011672),(886,3186983),(887,3350823),(888,3186987),(893,4722830383870988599310),(895,139101174456496),(897,3186995),(899,623997044324275582642374926505),(900,14497276099),(901,3383607),(902,4722776354418281652238),(904,3547447),(905,41208502038291017242015732735114838040),(907,3350841),(908,30225396227354094496661532),(909,3350845),(910,80273610948675),(912,36574175471422335386771481),(913,113812741693515),(915,3547457),(916,3187043),(917,2028448957264014187361744988487686),(918,3187015),(919,14647165200672710262850),(920,14942313105852063088706),(921,80273610948709),(922,15052993570294320398402),(923,711649014735487006),(926,3023183),(927,2842959),(928,16980295766),(929,3481935),(930,3514703),(932,4464621024277013389359),(933,3187027),(935,3383639),(936,34760011924705551143452694),(937,623996742093032377856596467912),(939,3514711),(941,75264524556531677361733805),(942,4722780864069048614938),(943,32342160285471891861487630),(944,3514715),(945,576522881019347023),(946,1035908187906162790),(948,203417369329699),(950,13023977838920633810992),(951,1089951383434608754),(953,1080944184179867760),(954,35063092001903540909523014),(955,3449191),(956,3481959),(957,75264524642109965081100456),(962,3416427),(963,3481963),(967,118761684885575),(968,6899798441129537486876),(970,1117024663345430617),(971,103915594293390),(972,1657386792527921231),(974,936862532081139847),(975,3449203),(976,1085468127255675049),(977,544987236320862256),(980,1116972981198831736),(982,4464634535077439209528),(983,1040449725315760270),(985,1053922586415644778),(986,4722789856972504424465),(987,132502963167313),(988,8590688336),(989,4722762847470307696671),(990,27918336094),(991,28186771550),(992,1288077325875011610),(993,38689869442725882091987023),(994,1585384727249887312),(996,85771571404816),(999,64685206127272410331078795),(1000,864786795631353905),(1004,100949254004974105169363023),(1015,623996742093032377856596476104),(1018,684627416971264024),(1023,1094477526070509718),(1028,4908922549542408554641803662852134),(1036,72845455256518530608226440),(1037,16175112400),(1040,7084373970457921249424),(1041,69823436044572409723961478),(1046,1035930176594993251),(1051,1540278906819895321),(1060,810742502202261534),(1067,783706608773414958),(1069,819735405792378934),(1071,102264380407942),(1073,864778550032515136),(1075,4722848418613416312911),(1076,44131105699797614385815567),(1078,927821796849270862),(1080,9150548929847785488473),(1082,80273610948698),(1083,599232500034115663481835536518),(1084,95),(1086,8486466157489234174016),(1088,10551947485560401289245),(1090,72846193301955953345216706),(1091,96218677297201),(1092,8634116679520457720015),(1094,1053956675907190982),(1096,138550546104488),(1097,6715398548333900587023),(1100,139098019938438),(1101,7896026205551489114135),(1106,1080959577744744497),(1108,1425454),(1111,38689426680315922522431502),(1113,963870386016215063),(1116,819754099772031030),(1130,128656552321159),(1155,9298244509318241714380),(1157,1012721393541574235948121702410),(1162,10552375366564443193391),(1163,9187573055923462799573),(1165,9187564032778806075537),(1171,927840490828922958),(1184,64684246680382504472526987),(1196,1035926881885814886),(1197,12886433856),(1198,1053941280395296874),(1203,136347495669789),(1205,111829881547431942942285874),(1208,614090803558139176332473483398),(1212,9039881987201338376343),(1221,1639370194860736556),(1222,1504246261309063238),(1223,12322934004626561294410),(1224,936862535638368443),(1225,911196412064095052748571549750),(1226,1026942225639678146),(1227,113813011112078),(1228,1612398074985767010),(1229,2629919),(1230,2941231),(1231,1117019161626460249),(1232,70373106745392),(1233,1117024659184681049),(1234,932357836364963985),(1235,3449209),(1236,38690090862208707044245552),(1237,20106946762928426961919654196513439778),(1238,1585315452715278367),(1239,105563586011200),(1240,4722789871268235829273),(1241,12322888959833657188366),(1242,8412692695292820635790),(1243,15200662114419358572592),(1244,4722911482202540408888),(1245,10552672604139849646127),(1246,616566985868164853188513087682),(1247,1080990364070625361),(1248,1080950781651853342),(1249,16644530296),(1250,38689869460746878073749542),(1251,8486150848330982481935),(1252,74962256293719262832951494),(1253,972895730972352647),(1254,8523422700980246069390),(1255,68916778559838786648817806),(1256,7084261359569871495198),(1257,38690090848697360352673840),(1258,8412670175645416308881),(1259,3547423),(1260,13614057440757258764296),(1261,1058448728514674830),(1262,11142297321521979711530),(1263,1441214007528063023),(1264,131951865233501),(1265,28723642462),(1266,932341891634348167),(1267,114363101986887),(1268,193521630511121),(1269,119311173083314),(1270,576512431430516758),(1271,911162559004888571988586995760),(1272,102265051635847),(1273,7637848342013284106256),(1274,932354531118497878),(1275,968374535870169230),(1276,11437526296992653131814),(1277,1035928531555983534),(1278,1085481323408703627),(1279,133605092679827),(1280,71334740861516989502693515),(1281,12550635613),(1282,28411527860067136033734670),(1283,1288059732078305294),(1284,1139543211440201929),(1285,1121528814205984944),(1286,1044962122311065775),(1287,559606930624056423382736355374),(1288,136904768675993),(1289,316941062212165265560269144081),(1290,16241877106),(1291,963850593868234838),(1292,9297875165764312416302),(1293,3514721),(1294,118211594494102),(1295,12886425729),(1296,86322065752154),(1297,138548264124550),(1298,864771402066083904),(1299,9298280541963685273767),(1300,1040449725382910154),(1301,3481903),(1302,34154552728566677006131222),(1303,3449175),(1304,1085494518957400233),(1305,28411823044005510452027406),(1306,1040432131183337622),(1307,1117010367546597430),(1308,2892119),(1309,932341891634380959),(1310,14315123807345938333762),(1311,623997044324487282064853745838),(1312,7084265876919165763648),(1313,7158160941804285935750),(1314,842260551895662682),(1315,788217356300238987),(1316,842269348257251467),(1317,14430003350),(1318,8634112159971199967296),(1319,932341340804694166),(1320,132504104698031),(1321,3383631),(1322,1139536062131306664),(1323,3416411),(1324,623968932149957641990610403354),(1325,1135044010932306022),(1326,1139547611231748312),(1327,1049425583253798942),(1328,1693419988129865753),(1329,136351656714294),(1330,837753097937166391),(1331,139104395731117),(1332,1035945575462789254),(1333,3247018808625449869326),(1334,1040432130981970062),(1335,2170465435547780508135207559380998),(1336,1089997560506671187),(1337,1089976668779077696),(1338,1925306),(1339,15503745190),(1340,856725236946853907216254631962),(1341,7932924192900087103622),(1342,8633787858466026315806),(1343,8929278060856559296542),(1344,842269899086766219),(1345,932347939015483531),(1346,1771099121151404851214),(1347,9334975834338937225364),(1348,972895731307430035),(1349,118211795427475),(1350,9150670557827942449320),(1351,134702658117778),(1352,70370824732686),(1353,16644964481),(1354,2040037),(1355,102816619421843),(1356,8855279415932480438384),(1357,132505715417264),(1358,8855414550312466382990),(1359,3481969),(1360,131955691233424),(1361,1040445877024571527),(1362,14362828886),(1363,132502963200105),(1364,1035927975893524519),(1365,4722911475605470642232),(1366,1135037413930401964),(1367,16712106089),(1368,2028404384168011861222355525255174),(1369,64986920911189875035816070),(1370,113643749955256794804297784),(1371,1058442130840871051),(1372,3416435),(1373,8633913992245169733770),(1374,9150449851754151936057),(1375,12322934004626561294350),(1376,8892357580805304344770),(1377,87421509361679),(1378,13208332681418425950255),(1379,11806492734451232464944),(1380,1116999922856960055),(1381,1117027414004408500),(1382,96218677321870),(1383,1085481323139809415),(1384,1630433364417462346),(1385,139104933011688),(1386,13208990271837423026246),(1387,1080969473349263407),(1388,69520134529876093897367686),(1389,932336942758183047),(1390,114363102093451),(1391,118211594215559),(1392,1026942225639629000),(1393,936862535503962271),(1394,100617461899411),(1395,8855301946026721869968),(1396,74962293209726508034818248),(1397,8412692695292820635663),(1398,4219216619733198953004432920502408),(1399,16309026880),(1400,15772155968),(1401,16711876713),(1402,1058442130840731787),(1403,1914089222441615402),(1404,1914056233065988110),(1405,113812541137055),(1406,16913006721),(1407,1135044011536818345),(1408,136349643145306),(1409,576511335945879578),(1410,8634008583782410600586),(1411,127007620407462),(1412,102265050619931),(1413,931027632500442595834974445593),(1414,856730678146122926759397261403),(1415,571997214079711165617330774162),(1416,1040449725517127830),(1417,1121529364297031849),(1418,193522167308361),(1419,1035925232752582790),(1420,576491542320398358),(1421,69521204589670402503540930),(1422,932332544376094855),(1423,114363102478471),(1424,932356186828890247),(1425,193521630543951),(1426,13577312604387052888111),(1427,1035928531555958952),(1428,69521130771167260804972683),(1429,13208413754460270772294),(1430,14161469587),(1431,136904701575337),(1432,1121523315976364201),(1433,70126220951341723301773506),(1434,1040455772629491847),(1435,1121530463808970968),(1436,936862535235461255),(1437,1080992019110232231),(1438,58034896418086111723847830),(1439,500915750973232424705161973518060919259202),(1440,579425459516329135913662218434),(1441,1040450275608510671),(1442,1121528814205984976),(1443,76171514199765411928866988),(1444,846820504349002472911067013142),(1445,11806425149669825175577),(1446,118761684787223),(1447,12618090910408166268998),(1448,7158129430352400441490),(1449,1666466560019808338),(1450,968387730009702535),(1451,113813011087375),(1452,534850549461060152197859377286),(1453,2068998919981883390543564107759622),(1454,12766281934769792712730),(1455,100617059221639),(1456,901329760518984575619112189995),(1457,6775131975356348764950071230414920),(1458,972895731106177177),(1459,1089989871509602502),(1460,1085494518957547718),(1461,1085494518957662409),(1462,1121523315976626377),(1463,132506990485703),(1464,1085495067505336465),(1465,67963555842068352477073370509482319890),(1466,916177787583101432530488442964),(1467,193521630511183),(1468,118207567044679),(1469,13318999609771288756258),(1470,127008761258150),(1471,1040450275608019079),(1472,1089975025887764626),(1473,1855553419583356976),(1474,100615985520787),(1475,72846414644858892733243558),(1476,133055337078985),(1477,1089998117913944265),(1478,9298244509318174679241),(1479,118761684885527),(1480,1026919682631073959),(1481,1040450275608092807),(1482,8560329705972183711912),(1483,127005875232903),(1484,6774859662702258768415708425093199),(1485,576504186167091222),(1486,9187505488733838868674),(1487,1121523315976560841),(1488,1139543209829417080),(1489,70126220951343373106135234),(1490,136905372664009),(1491,106115422904496),(1492,9187518998982964994201),(1493,139104932921525),(1494,30225064158939170161885194),(1495,4722888963654916227154),(1496,842273746773524627),(1497,1612416766616059942),(1498,108208048433055081739894822),(1499,1135041812513849533),(1500,136905372663977),(1501,623997044361407791259610415304),(1502,136905506881717),(1503,10551960978765486702617),(1504,106115422879917),(1505,9187573052624927908041),(1506,9335174031211019157681),(1507,100949475365900790123339790),(1508,1044962122311327951),(1509,8486479672687237652682),(1510,13208386729564038815814),(1511,136903694917813),(1512,139104932790485),(1513,9039931532844889342146),(1514,9187564044322335940742),(1515,112443752355270242096283730),(1516,117660227412057),(1517,6937391252185562137352696987500616),(1518,1121529362552316105),(1519,1035891143395270746),(1520,1134986276236419087),(1521,64383048328715367900954771),(1522,8855432564711244300430),(1523,14832705692),(1524,123616834470152191827386402),(1525,1288077325875011598),(1526,819750800968704143),(1527,8855486620551492485288),(1528,9298244509318241714379),(1529,9187564043225576104141),(1530,102265252978704),(1531,133606837706953),(1532,163424407602926079720237907974),(1533,28723126303),(1534,12765628834750780792858),(1535,13208332681419164295238),(1536,1040455772629557383),(1537,1044962121035997319),(1538,133055471313042),(1539,106115355615248),(1540,1040449725315375251),(1541,74962330121229603585056975),(1542,100067437764751),(1543,8744783628215627874498),(1544,38690090848692412147572792),(1545,827014676888993628745944915982),(1546,12618090910408166268950),(1547,1504264403250921486),(1548,7084265882965003411520),(1549,139104932790453),(1550,9335174027361385939125),(1551,1121528813870399686),(1552,9187582063123053093072),(1553,1135041812513890484),(1554,1135044011537268916),(1555,136904768463029),(1556,38689795660254836148535344),(1557,1089975025954881702),(1558,116009685147786),(1559,972895730904776839),(1560,262473513392650549699564290058),(1561,1116992773347090489),(1562,1000292125770471208420668547106),(1563,1116992773347287094),(1564,534855080903467100332502540302),(1565,70729872118832601561677962),(1566,8412683685340961161351),(1567,139104396050625),(1568,117269494144196338226946082),(1569,122407096840658888262115334),(1570,1639371844329545772),(1571,122105197422654854925770786),(1572,1121515067826962569),(1573,1049465169229701254),(1574,15772074038),(1575,131955220496465),(1576,1085463729074946190),(1577,932356186829086859),(1578,119311374639250),(1579,8486322025257252274310),(1580,16980033590),(1581,8633913992795529773222),(1582,1139539360129310858),(1583,1085463728604979342),(1584,1044962122311000233),(1585,936862535235526815),(1586,8634008583232654786698),(1587,6899902026121131114550),(1588,1040428282691272873),(1589,1288079523287638030),(1590,968388282986668167),(1591,15975704552955713871886),(1592,136904768684149),(1593,1103514961828012178),(1594,7969961822627082592394),(1595,8590688344),(1596,70428415436174596618125454),(1597,1950085030084952078),(1598,1067478468093370536),(1599,127008962429102),(1600,873796744135131270),(1601,8634008580482332352650),(1602,8633913992245169840270),(1603,8486470663288824971407),(1604,8486470663288824971398),(1605,16616688737389691836617105506075492358),(1606,127005875363990),(1607,7158124910807975280774),(1608,87421577379930),(1609,968361341193633882),(1610,8523413684433464967302),(1611,968361341193633816),(1612,1040455773166624934),(1613,9187577558973267116213),(1614,69823804979453883109982342),(1615,599232499111764944048062873734),(1616,968382784086392978),(1617,1876088),(1618,1878064824006098994),(1619,4722789847626051567654),(1620,125908511481958),(1621,8412692696942356586638),(1622,936862535705018507),(1623,29922832695026112912244742),(1624,132504104689837),(1625,128107534688406),(1626,127008760782983),(1627,1540348726613663766),(1628,824246153117778006),(1629,963870386017198219),(1630,873798944165191818),(1631,9298244509316563935374),(1632,1121528813870399654),(1633,128657693171850),(1634,1049465171377447046),(1635,1035947225669755014),(1636,842269348727054478),(1637,13651113095330943262770),(1638,1121528814205796553),(1639,927828394320977935),(1640,12322888959833724805134),(1641,111225898279992691517685777),(1642,106394622792082212799569937),(1643,12617969311018801094687),(1644,576949579437753854169768378502),(1645,7600923336362504347663),(1646,19948973322278186973741062),(1647,8412584591307564245127),(1648,564559297937638673671957897362),(1649,579413066993516285054074077322),(1650,2072805),(1651,8412526042313250930856),(1652,56826413423925238221193362),(1653,133055739748507),(1654,864790096045736000),(1655,9298244509318241452204),(1656,8597034021494373867689),(1657,842260551761551502),(1658,136353267327054),(1659,8523328107792261324935),(1660,8486466149785069477952),(1661,127008760971335),(1662,121510397894802),(1663,6862977020473640075402),(1664,12550848566),(1665,131955220938833),(1666,138548934844507),(1667,824254950485901447),(1668,102266662387880),(1669,1116978479696125980),(1670,136349643128921),(1671,6752197464743073595478),(1672,102265051127899),(1673,96723215973969597569703984),(1674,12322906976431257542726),(1675,6774904225824438227951665614864398),(1676,106115355631632),(1677,599227965676834873488390185106),(1678,7932924197847889428614),(1679,968374537145409671),(1680,7932924197847889485967),(1681,968383331963191431),(1682,510083890325488161882828259462),(1683,623996742093032377854448730280),(1684,16912711773),(1685,6936818040514165268627),(1686,56826413423925238221193367),(1687,8486321992267675230262),(1688,6936818044362321772691),(1689,1044962120163614886),(1690,96768768532615),(1691,8892141388779454971934),(1692,1121530463741853863),(1693,76171514204273412018700455),(1694,4722848418062922276878),(1695,1294366),(1696,508963938672173104),(1697,599232500218713724553526886600),(1698,1121523315976298665),(1699,616566985831226315848868618414),(1700,4746653366473609831164455358578822),(1701,16913465473),(1702,76473561164692741804105885),(1703,423374102792110105),(1704,1117024664621293736),(1705,8486322008206566809616),(1706,136353804386393),(1707,1135035755065368651),(1708,6752314571529672384654),(1709,963883580156223566),(1710,134702456807590),(1711,1103497919666249878),(1712,58639802126322834567553158),(1713,1053959970750283865),(1714,139101174358189),(1715,96768768655499),(1716,1089973376687440038),(1717,136353804664921),(1718,963857189796782110),(1719,2031736),(1720,128104850071694),(1721,532372856252041408883350126726),(1722,7932942225441410891910),(1723,1080994218401956011),(1724,1053956125748215946),(1725,9298280541963685331113),(1726,842269899086880907),(1727,127557711364185),(1728,7600878300365559554063),(1729,7158160953350030549130),(1730,119311374590104),(1731,1085496714558021774),(1732,175926223011896),(1733,100954161428869262558674958),(1734,13208386729564038815782),(1735,128106460790951),(1736,139101174407344),(1737,138552290705489),(1738,927827294809628700),(1739,1040455773166362759),(1740,7600900817820719300686),(1741,138555109851225),(1742,7158178974346951868550),(1743,96768767614991),(1744,9298244509314483322985),(1745,73148498426729119549341864),(1746,16175112368),(1747,1135033563759697991),(1748,9039985566143269421200),(1749,8523413690482456576143),(1750,15705006186),(1751,614091105974070521880817033383),(1752,12282093703),(1753,9187577558970112794791),(1754,1094475325906346131),(1755,579425459516324627911827079302),(1756,4746653364357731243776642494054534),(1757,69521130766643865874161798),(1758,1040450275608486038),(1759,9187577558970112794774),(1760,7158129430351393734795),(1761,1135043460975173737),(1762,127005875372207),(1763,297137347494716228791800496162),(1764,136905574195431),(1765,1085481323139948679),(1766,7158160955549053763722),(1767,58639654547857848767987850),(1768,936862533691826311),(1769,100617462005907),(1770,1121523862846480534),(1771,4624869764775942602002249773301894),(1772,8412584591307564245134),(1773,8671005660219421614219),(1774,932345739924988042),(1775,824246153319178382),(1776,7932924206644854997131),(1777,7637776301465502171283),(1778,72543556027690973073178768),(1779,13355924648408021327914),(1780,106115355516952),(1781,9150427321111833264248),(1782,128103306305670),(1783,623997044361407791257596911796),(1784,515043206896254624415253381260),(1785,62871780364736984255660168),(1786,68915893012529460567990440),(1787,16242204859),(1788,4665414770292676692516417453817903),(1789,118209782366361),(1790,13651113095330339184727),(1791,124806650757288),(1792,74962256293718160435437736),(1793,8412557571359201657000),(1794,1135013221654552744),(1795,8412526040113757872262),(1796,106115422871725),(1797,1135041812513841332),(1798,30225396227355194209665034),(1799,103367400738063698075312153),(1800,108203325485551235583762502),(1801,931005871798895159291025457208),(1802,6899906541816393212043),(1803,1035937327380496551),(1804,109413689245831),(1805,133603213631623),(1806,8412557571358731853959),(1807,18777373889420711876228171802628988962),(1808,1089998116705755302),(1809,12550651934),(1810,65591568229887283272237190),(1811,16308748318),(1812,66526762467408),(1813,9298262511619103187123),(1814,7158178969948368552070),(1815,846779546565165203),(1816,7932924197298468274200),(1817,1878064824006230066),(1818,118209782366355),(1819,127005875388591),(1820,114363102224523),(1821,8523422685585472848022),(1822,9298280542513910939817),(1823,1040437628540108969),(1824,9298280544163245916340),(1825,1135044011537260713),(1826,8671010152272834715817),(1827,1040449723704926367),(1828,4722776353871411855374),(1829,824246153117777944),(1830,810742502202212376),(1831,1026919682631098536),(1832,8486430115490425069607),(1833,702641815480746077),(1834,106115355582480),(1835,12483526749),(1836,576522879072927791),(1837,136351925338201),(1838,8590655568),(1839,8120893520),(1840,70729023428980979902242951),(1841,837755298705039387),(1842,963872585443115031),(1843,9150620988537844391975),(1844,1085495067438227601),(1845,11437373169657520111647),(1846,3367548648892260790728930442054176270729756678),(1847,11806492730053185994799),(1848,10551960991960700018710),(1849,76171514204273412018692263),(1850,1085463728873529489),(1851,7895918079570966880271),(1852,1441218405574606873),(1853,100616455266439),(1854,837770148085809267),(1855,74962256293718159898493070),(1856,8855473083357954695207),(1857,1040445877024596103),(1858,1914089222441812010),(1859,932341891634380939),(1860,8523413693231168536719),(1861,532372856547274895651708911754),(1862,623997044324487282614945054891),(1864,792729753094307879),(1865,132504104697902),(1866,117570471175457090184601610),(1867,1085473625216540847),(1868,2064619),(1869,1049465169229701263),(1870,112443752355270242096021554),(1871,891425031574052344718489354278),(1872,626472924550663518751311913154),(1873,122406174417886809864421391),(1876,1040438178832842927),(1877,70730757467960454830981289),(1880,9335174029561080225960),(1881,38689869460746878073782314),(1882,1010267275345448851108805279782),(1883,487304290122605574901487157182466651111458),(1884,103916131229862),(1885,1089973376687399081),(1886,9150404801458388541468),(1887,6973711533059362496566),(1889,96768164479022),(1890,11806492703664235683857),(1891,30225396222850494869291036),(1892,138554572406865),(1893,932341341543014539),(1894,1121528813870096557),(1895,932341341542989959),(1896,1049431081818857606),(1897,1035907085978181711),(1899,9298262516566905512115),(1900,4722789864667407892497),(1902,1121530462466654360),(1903,1121528812259319953),(1904,842269349196734606),(1905,69823878775441777262977166),(1906,79170877661263),(1907,824254950418817166),(1908,508958439301939247),(1909,70126220951324129169359015),(1910,8892357563211104788625),(1911,8855473062466562695215),(1912,9150404794861318774800),(1913,792356585258722914493996171311),(1914,873798942822842502),(1915,7600923328665922953231),(1916,8523269566496677159081),(1917,995410430440046736),(1918,1080949679992332315),(1920,1089998115900416169),(1921,1585381973705629727),(1923,963870381855465495),(1924,1932094270001618958),(1925,576512435457466394),(1926,616566985831122729758635704488),(1928,96723363809117767266140207),(1930,76171514087164425658622131),(1931,13208332681419566997542),(1932,6973711525362110013470),(1933,9150512902143969075257),(1934,584378731421040985658298343599),(1936,9298244509318241558704),(1937,136905507012789),(1939,104580717310647218387673119),(1940,680113917779107871),(1941,1026919682966642856),(1942,108203104088588605979025455),(1944,1053948423730757738),(1945,8892353066758370107560),(1946,1288131758478581774),(1947,16913399937),(1948,1080963428250927248),(1949,927843788423290895),(1950,132504104698029),(1951,98967590600794),(1952,1040455771018895529),(1953,138552827387993),(1954,1117005967486820430),(1955,837748698682482703),(1956,138555109343321),(1958,138552827641945),(1959,871585959134056320822714302558),(1960,871584749913088801013112750172),(1961,1035911484024758359),(1963,1089975026156232870),(1964,75264672153005564112576664),(1965,810746350761476216),(1966,1134992874111492123),(1967,138548934336539),(1968,7969952822571901829256),(1969,62266542475461254954868758),(1970,86445796998725565218545686),(1971,9150512881256066572303),(1972,8117436682278578372756),(1974,1080981568514555993),(1975,9298280541963685470377),(1976,117660227666009),(1977,86445058939811432486920214),(1978,72846414748457629229113520),(1979,963856092365529116),(1980,1134986274088935439),(1986,1022435325195247754),(1987,2064627),(1989,1121523864994111639),(1991,8523269560997508169866),(1992,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba24dcc8791371 0x21e43df46e990f2 0x1ef643c87bc8f7f 0x1a624f1c87913c5) (w 0x21e45b1469990f2 0x2dce43c8b7296c7 0x19324f6c87913d9 0x21e45cc464d90f2)) (q (w 0x2f6e43c8bda9733 0x2eba4e2c8791389 0x21e43d64baf90f2 0x353e43c8d4e8f5b) (w 0x345a5dfc879177d 0x21e46fc4d1790f2 0x1e8e43c87a29bf3 0x3aca714c8791c51))) (q (q (w 0x21e46534e8f90f2 0x22be43c88ae994f 0x284a752c8791e15 0x21e476c4a1390f2) (w 0x3ab643c8f509d4f 0x1d224d8c8791361 0x21e4519474990f2 0x3abe43c8ee89467)) (q (w 0x9fa502c8791409 0x21e42aa427f90f2 0x2f643c80bc8aab 0x1b52328c8790ca1) (w 0x21e45a446d590f2 0x16c643c85b09693 0x3d3a759c8791ee5 0x21e45554ec190f2)))) (q (q (q (w 0x3b5643c8f629557 0x32da76cc8791ec9 0x21e41b94cb790f2 0x30a643c8c2886e7) (w 0x1ed20c3c879030d 0x21e440447b590f2 0x29e643c8a789013 0x1d8a245c8790915)) (q (w 0x21e4608476390f2 0x274e43c89d29823 0xe9a738c8791ce1 0x17dc72043a790f2) (w 0x21e65058dc90b5e 0x278a683c02f1a0d 0x1d844f14e419e12 0x25fc2b089869db7))) (q (q (w 0x1a0c46e4ee98d42 0x1392782c9871dff 0x226c41c4f098eae 0xb9c7ad489b9166) (w 0x27ae4f586449167 0x26f26fccdf91155 0x38624decc1f073a 0x3c2e22d8e198072)) (q (w 0xa4a787c0310435 0x24f274dc2911d36 0x24d2609c40b1826 0x662668c94b19a2) (w 0x357c33c4f139cc6 0xd945288d2a9abf 0xcac70e814f0026 0x2c4c54a8e03065a))))) (q (q (q (q (w 0x39dc3ee4d2b9962 0x3c7e040819c9cef 0x154a792c07f0339 0x2d342254553805e) (w 0x14242868734969b 0x1a245138d329e5f 0x3aa44544a278b5e 0x3d2e1c58e6f0532)) (q (w 0xf6a7a7cd5d0cf1 0x35a41318d071bee 0x98e1088c8d1d52 0x3aa610a83d71c41) (w 0x38d27a8c09b08b5 0x50c5444f5585ca 0x159421586129513 0x3d8e23587670f26))) (q (q (w 0x2f4a617c14b185d 0x2f4e33e86790b72 0x28027b2c0910895 0x14d42b24a018bf2) (w 0x32cc2e04f6b88c2 0x3dce08a86b29967 0x53a6aecd5d1b91 0x1caa7bdc005001a)) (q (w 0x9f225bc4b701c6 0x35c3954f7d8442 0x88464544c18982 0xa0406d804f004a) (w 0x1af40ce819b0506 0x2cda012c30113ae 0x9b41fd4c8b8cb2 0x2cb4644426d968a)))) (q (q (q (w 0x282a7c0c0071eff 0x8a46e345f38be6 0xe34012838a9b8f 0x1aec0cc40258e4e) (w 0x57c06b81989f07 0xeec27240d7822a 0x3e264eb86e8822b 0x37027c6c67d06e5)) (q (w 0x1c9c3744dc1801a 0x3e5611a835a9f27 0x3ba634e8ee91309 0x276a7cbc1ad0ff5) (w 0x30544744f99841e 0x3e7605681d29f37 0x1cfc2244f9f9d9e 0x3e86632845c8e7f))) (q (q (w 0x1e40334fa3851a 0x8442cd407988b2 0x3e9e66481a49f4b 0x12327d4c0391f41) (w 0x346c198448d81a2 0x346e0a381811c36 0x3eae0a381411449 0x2d3a7d6c4991605)) (q (w 0x12642974faf8eae 0x3ece2b5897a9f63 0x22a25e6c7791799 0x246eb4fb58506) (w 0x361e6c38dd7801e 0x287a7dbc41500cd 0x317250fcafd0d06 0x2b46dd4afd9c72)))))) (q (q (q (q (q (w 0x31761268251000a 0x18942fa85b91681 0x1b142f7862307f6 0x331c46a8bca9683) (w 0x2356362888d173a 0xe8a5e5c7890bd9 0x30cc55e4dbb8b5e 0x1a363468674957b)) (q (w 0x12aa47fc70911fd 0x1a044874d439a86 0x3ee634188ca921f 0x16bc7ddc3a31665) (w 0x353432c891a9f7b 0x1a0c46c4d4d8bee 0x3f0634188cc9f7f 0x242fa8b9f0311))) (q (q (w 0x2d146ff8013001e 0x196c7e08ac104da 0x16bc1d18b2f0b0a 0x2e0a0c4cb371916) (w 0x1a3430f4b838d7e 0x17d45e883b88d1b 0x3f0e34685b91036 0x1a342dd881b14a9)) (q (w 0x1054347843e94ab 0x9ac33c86590772 0x16e47e18a550c46 0x66a7e2c81b0d1a) (w 0x3f140f14fc780fe 0x1a0c6b44fc594aa 0x3f263118b170cfe 0x3ac0d281671bf1)))) (q (q (q (w 0x2d9c279845301ea 0x235c45788aa88a7 0x39c54389149bf3 0x3314229814101da) (w 0x1a3c1dc843f08b6 0x9ac40d86790cb2 0x1aec2dc85bb0082 0x22a46fc807b13c6)) (q (w 0xb1c15a8fc51f92 0xa6452a867f0d1a 0x1a0c50f8fc30c46 0x7fc2b588c088a7) (w 0x212a347c58d0b12 0x230646c868f138e 0x23bc45d8d4f1015 0x7fc34788bc922b))) (q (q (w 0x62c0d389150b1a 0xeec01b88c1034a 0x1ddc6fc807b08b6 0x287c45486830f7e) (w 0xb1c14c868d0b3a 0x143118681056a 0x295433f8453000e 0xad44fd418b9f86)) (q (w 0x1a0c17a468d8c46 0x114c003818b0d1a 0x62e7e18a550cfe 0x62a229c4990a55) (w 0x1264273418b9836 0x5c14f88ae8a57 0x287c3b28a2510b6 0x1b140c4818a8d1b))))) (q (q (q (q (w 0x1cd42ab890a8317 0x137427f8a570d76 0x278c54885330a6a 0x240c3dc8e5d0f7a) (w 0x243c47f845d00f6 0xe7c1c9839d08be 0x287c41f890510ca 0x137678988d08727)) (q (w 0xe222abc5851d41 0x155c33c45859f26 0xe4e0c583930d1f 0x541cf8b570d19) (w 0x1a3c005839d0022 0x147d0468d88fe 0xa546258d8f0d1f 0x2bec2ab86750c3a))) (q (q (w 0x1a0434688a9016a 0xe40028b048d1b 0x140c72e486597aa 0x155c57d8da29183) (w 0x1a345dc86790cb6 0x62c1c986830cfe 0x62e7e081898312 0x98e646813d04c5)) (q (w 0x164a346c3491001 0x1a6247fcb3307ea 0x3c6c4724903953e 0x2e0c54f89ee920b) (w 0x3e0c387490b8d32 0x245659d867c921f 0x11224e3c75709cd 0x1aec0cd49ef9826)))) (q (q (q (w 0x1ef252ac09113c6 0x11142734b33994a 0x2efa0cbc52f032e 0x11fc3114b5782de) (w 0x2bde57b8698977f 0x1892609c40b0b61 0x1e1c34c4c4b8b66 0xa4c7878290994b)) (q (w 0x3a8629b87b89bf3 0x1baa787c6bf0ecd 0x1d044a246eb8a36 0x3c4e07b82f28e83) (w 0x3b3a78dc4730ac9 0x11442cb4ecf8426 0x16a22cbc2950c4a 0xc6474f45a9844e))) (q (q (w 0x3e4e3a289e29f07 0x187c14c859d1351 0x308c28e49a98c46 0x303422d4fc19b92) (w 0x3f0e052845a981b 0x5b257bc40b15ed 0x5b60cd819d024a 0x3f161b7836d19cd)) (q (w 0x29e24c9c9931159 0x102c2974a7394e6 0x22d445888bd0932 0x3f2e59588ee9f93) (w 0x3f3627e84ff0e69 0x2c2a3eccf930fb1 0x2312585c71f0f56 0x28e460a4fcf8ac2))))))) (q (q (q (q (q (q (w 0x278a7e8c5030ace 0x3f561df8fd39e12 0x6c12e83051561 0xe3406b815f044a) (w 0x236a06bc19d02c2 0x1a0c4c142258d0e 0x38bc1438390860b 0x3f5e14c8b829563)) (q (w 0xe227ecccb514d9 0x141453540d781ae 0xa5c04c82d48713 0x3f6e1238a6b9ace) (w 0x3f543bb84fb15a9 0x2b561df856b0f7e 0x236a7eeca1f0f79 0x32942e94fdf860a))) (q (q (w 0x13947838844994b 0xcf44634fe1969e 0x1d444744fe391be 0x2a3247ac8f51fcb) (w 0x9f2546c1e70bee 0xaec634427d8542 0x3fa61038df49fcf 0x2d456e806118f1)) (q (w 0x33641238c5c9fd7 0x147f589f71bb6 0x7b40f480b51bba 0x237408e8fd098bb) (w 0x17027f5c8d10ff2 0x19dc0f48fed8802 0x4e46874fef9bde 0x31606281669a1f)))) (q (q (q (w 0xc8a7f8c0910899 0x305c4994ff38676 0x19f41188ba69feb 0x15562aa88a89fef) (w 0x3fee3418ff99e6e 0x3fdc0aa8e091962 0x12427fbca9505c6 0x1a0c34484ed093a)) (q (w 0x38246588163029e 0xb8c17582ed02aa 0x3fdc54a802f064e 0x3fde57f8ba68923) (w 0x124617684910d06 0x359a7feca910e6d 0xb8c1768c250462 0x98c0e04fff864e))) (q (q (w 0x2b40088fc11fb6 0x3c52131c0990152 0x30942e083af0802 0x55278ac2e305da) (w 0x3c5414882b5152a 0xb8c1768fff04c6 0x2a42488247064e 0x3f6e15a815484c7)) (q (w 0x1e8617187a10522 0x44c2488a1f1ff9 0x3ff60d1807b05d6 0x38aa7ffc5611225) (w 0xbac0e983ab0d06 0x13ec78184568757 0xeac794867911f6 0x287c51289e31436))))) (q (q (q (q (w 0x1cdc7fe839f073a 0xeae17581d310ae 0x9fc3508fff123d 0xbac0e988570756) (w 0x115e1aa82968757 0xeae7fe83270756 0x32e472584651181 0x3c3242bc6a10756)) (q (w 0x287c56a48c19626 0x1a243b287b31182 0x44c42b89131b76 0xbac3b78cb903a6) (w 0x23ea1d5c3ab05da 0xe7c1ce83ab08ba 0xeae7fe82eb03a6 0x3ff41d5832708ad))) (q (q (w 0x212c56a884c8757 0x1dbe50f88511086 0x248242bca1f1736 0x24bc495892912d6) (w 0x3b5c76e49139246 0x1dbe3b78840925f 0x244a56ac5030f8d 0x215c3df879f1f42)) (q (w 0x287c34485750b36 0xa3c1a683909973 0x388478a434d99c2 0x34ac5d3868315fe) (w 0x4e40a2832705da 0x2bfe1d580370296 0x22a2295c3bf0a55 0x44c16b84571972)))) (q (q (q (w 0xdc0a58db1064e 0xbb41d5814515fe 0x2bfe7cd88e68757 0x53a65cc2470f41) (w 0x2532695cb9d0a36 0x20aa4a8c9511996 0x25440b7882f1996 0x20a40b7894a905f)) (q (w 0x3f744f68ab9105e 0x19e4323882f943e 0x1a24711811305ae 0xb8c3418fc11182) (w 0xeac54a8cb905da 0x10546674ccb864e 0x9cc30e8a011522 0x1cc2fc85471236))) (q (q (w 0xbac6658d2b0766 0x388c00880050226 0x16ec0aa8245143e 0x3f0446088a9184a) (w 0xeac54a8cb90d06 0xb8c19382ed1856 0x1ec7db8cce80e7 0x34ac1d9891b1522)) (q (w 0x4400281130cf2 0x38aa48dca1f152a 0x246c2e5ced70b96 0xd5c615807300de) (w 0x23040aa82451152 0x1a0c6128fc10b76 0xb8c17582ed1c46 0xc9c1d58a951972)))))) (q (q (q (q (q (w 0x24bc268819080e7 0x5241b7806f0a3e 0xeac0398183026a 0x30942dd81550b72) (w 0x246e1718a9505da 0x34c20cc47f0831 0x68c0e180671dda 0xecc0c1813505c6)) (q (w 0x32e446081351bda 0x1a240398005064e 0x16ec0aa83ab048a 0xb8c7e08a95184a) (w 0x227a497c91b05da 0x227445188a10a8a 0x3f543ee489d914e 0x29c4271489f8fc6))) (q (q (w 0x1ac0e148a19faa 0x4d448d851f125e 0xc9c65c88c10b72 0x5541d580730292) (w 0x3f0454a8c250b76 0x1ca2dcc2ed05c6 0xc9c65c88c11042 0xb8c7e08a950756)) (q (w 0x1bc2e5482185da 0x106403348a386de 0x3bb404b806b01a6 0x1409a8ded0306) (w 0x20841718155048a 0x19e471583b31146 0x16ec0aa86890b72 0x2a5417182ed184a)))) (q (q (q (w 0x1a0c1d580730306 0x6a45018c7680e7 0x13ec0558a9d143e 0x253c2a2896e8833) (w 0x3ba4350893f12ee 0x44c16b841904fe 0x331c27d82ed00e6 0x10660a483ab000a)) (q (w 0x15160558247052d 0x16e63418f3704fd 0x3972410ccc50cf9 0x208422d88a788be) (w 0x2ac00285b9143e 0x52444e841900e6 0x44c19383ab0a8a 0x278a20cc2d705da))) (q (q (w 0x1a0c7a645b9943e 0x10640a481351043 0x1e4c30a89828833 0x16e244eca1f0d7e) (w 0x3d34460c9451e12 0x166c1dd86831ff6 0xc9c08985450832 0xeac09a814900e6)) (q (w 0x3c5220cc2ed0aea 0x14193868307b6 0x3fdc1d5814900e6 0x246e34182ed0aea) (w 0x244c4508763127d 0x16e43df87570f3e 0x15d41ed8821143e 0x4d40a480050226))))) (q (q (q (q (w 0xeac03984191236 0x106616b82ed064e 0x18ce319849912a1 0x210220cc6890831) (w 0x91c6ac4821905e 0x1a0c13148a18756 0x12ba450c3ab1142 0x228445449138992)) (q (w 0xa3c1188f149143 0xbb4612826314da 0x91c039832705c6 0x1d7c4a742638756) (w 0x31da3afc84f12ee 0x9ca48dc67909f6 0x3b5c48d4273848a 0x1a0c0398f370a62))) (q (q (w 0x5942688110925f 0xbac2e581910cf2 0x2a443b7416585c6 0x333c33c84c909e2) (w 0x1c40348d2b0772 0x44c175817f02ca 0x228420c8a950022 0xf7449780731e6e)) (q (w 0xeac00285bd0b6e 0x1a0c61282310722 0x215a034c2e305da 0x382c611882109e2) (w 0x3cdc694891b0c8e 0x16f41ee839100d2 0x44c16b85b70462 0x228420c83ab000a)))) (q (q (q (w 0x1a0c1718c2500e6 0x30e477e406985da 0xf742a7875e87bb 0x34a442a89330122) (w 0xf6c2cd81130dc2 0x5921eec0050aea 0x3c541ee817f00de 0xbb4497806902aa)) (q (w 0x1cc1d5832705c6 0x1a0c4508a950832 0xa8447c40698d12 0x244c33c406f9306) (w 0xd3c0344165980a 0x15ac30a897e80d3 0x25d42c6858904f6 0x2a443c9877712fa))) (q (q (w 0x9ee1dd86bf0f7e 0x32643d784170ae9 0x3cdc05e88a887bb 0x1064248834d00e6) (w 0xc9c1d58011152a 0x2f634182eb05c6 0x212c53f8e331fb9 0x1246417834d90a2)) (q (w 0x1ec2a7ca9110a9 0x2f450f81130b7b 0x2bb22e5c6830832 0x440028d2b08f2) (w 0x2bb422f827a88f3 0x19e42788647069a 0x2a54089813d08f2 0x59450f8c250b3a)))))))) (q (q (q (q (q (q (q (w 0x191c0d9849084f7 0x9ec0a781630cf2 0x215213dc0050226 0x8cc13d854f1ef2) (w 0xbac16b8f150462 0x309450f83ab0226 0x106405e88a905c6 0x98c034868905da)) (q (w 0x9ee2e580730d06 0x1fc3f484990fbd 0x1d5c73b885509ce 0xd3650f85b90a9e) (w 0x1c5435981d70695 0x38c2bd83a51f9a 0x32dc27386111ec6 0x1d5c3c9808b0602))) (q (q (w 0x26845c1898307d2 0x16e435f854f13da 0x23044a288f5113a 0xa644518d2910aa) (w 0xee413986790966 0x101420a85fb1a56 0x5641a6806b00ce 0xd541ab8c2b0776)) (q (w 0xf742cd8155029e 0x172c13d85b70b6a 0x199418b86890aea 0x14193811305d6) (w 0x1cc1d580450022 0x167450f8a9500d2 0x22a417182ed184a 0x106405e868304c6)))) (q (q (q (w 0xcc471d8e7280d3 0xb8c17681551c7a 0x6e4405406b80d2 0x3db42328d5a80e7) (w 0x8ac5e28d68817b 0x75e34e88de81c7 0x33d4139c5611265 0x287c037861484f7)) (q (w 0xd36234844a85db 0x22a21d5c3eb1b8d 0x19546e44419910e 0x19544f58bbc88d3) (w 0x94c684447985ce 0x133c54d851e8923 0x1392259cdc90a3a 0x3e822e5c503023a))) (q (q (w 0xa4a2fdc0370d12 0x1a0c499471586a2 0x376c1258a6c8ebf 0x2d457d81491b9e) (w 0x331c26789ce8edf 0x141be47e98cee 0x31743f48f8c9043 0x1454a80b515f6)) (q (w 0xdf23f4c3731bba 0x2b721bec06114da 0x2a72417cdc101a2 0x336242bc1631c4a) (w 0x215c7c68bbb17ba 0xd4108828b057a 0x13b4663485786e6 0x38241038e02910f))))) (q (q (q (q (w 0x39ca44ec331065a 0xc347ad8d650c6e 0xcb46df8c8d040e 0x22861b986650662) (w 0x228e673820718b5 0x9943cb8a3b0b79 0x19fc2b884791146 0x37140898a950d0a)) (q (w 0x37ba132c3730722 0x3d5c6d986910622 0xdcc6e2839104ca 0x16f60a487e884cb) (w 0xe7c7c68cc7139d 0xdcc54a86a919b2 0x1a4471a88568d23 0xa2c6f7865d0b7a))) (q (q (w 0xc9c1088db3050e 0x38e22dec373006a 0xdc1e981d11bca 0x1a460b18297153a) (w 0x29dc348802f1f39 0xc3433b8fef0802 0xcac6b480ef1e9e 0x16f615e83730b7a)) (q (w 0x1a4401b80b5029d 0x170453b859b1932 0x3d3c5d581630802 0xdcc1958d6901de) (w 0x3762348c6810aea 0x1a446d9828b0cb6 0xaf41b98a950b7a 0x19546ec45bd856e)))) (q (q (q (w 0x22cc1958db30516 0x99415b82b10b7a 0x2a5433288a1119a 0xe7c22e426586e6) (w 0x10b422d439d873a 0x164454e439f88ba 0x99413f88a8885b 0x16f635088da84cb)) (q (w 0x19fc75d426584ca 0x2fbc1d6841a8d23 0x100459d47e99676 0xb9c5de8f230656) (w 0x86470b8b389143 0x23d66a583729183 0x23842b081d706e5 0x246e341826584ca))) (q (q (w 0x215c499492f9ff2 0xa1c717835b033e 0xd941c888a10cba 0x36cc10782111c0e) (w 0x2274035832b040e 0x3cdc54a892f1c12 0x215e132891b11ea 0x246e19580690661)) (q (w 0x25e2497c68704c9 0x372460f8b8d02c6 0x29444fd85750a3a 0x381c1b283910d12) (w 0x3874196892f1626 0x158448d8cb100d6 0x215e42b8265152a 0x215c132868311e9)))))) (q (q (q (q (q (w 0x215e280856284cb 0x1892497c5010acd 0x82c48d49518b76 0x11045ce818892f3) (w 0x273e0508ace8313 0x236a4f5c58318f9 0x82c4604a018542 0x1e460c187909407)) (q (w 0x287a0c5c5610315 0x1a8c737427b84f6 0x2a6e0088dc094ff 0x31d2576c6a11e35) (w 0x1a740c34b398e12 0x2fbe3508f62830f 0xaa2513c683144d 0x206c57442a98d3e))) (q (q (w 0x2c6e3848b1a95d3 0x2ca41efc6c507bd 0x2e8e1d18ba29653 0x30a21fcc70907f1) (w 0x14746a347098d42 0xe8e1d188fe9847 0x13ca0f9c1f31bad 0xe845e948ff81ee)) (q (w 0x16a62bc85a897a7 0x20ba02dc05b06f9 0x2d46dc437d8022 0x274e34d89d2905f) (w 0x12da614c6a31e95 0x13647f044b78732 0xe661cc83b69857 0x2c421dbc6a51821)))) (q (q (q (w 0x1a8c35c432f865e 0x12a634e84a88d47 0xe2a34fc69f1351 0x1c7c1c5c385143e) (w 0x221a352c19d0dae 0x19940c346b9806e 0x221e6dd8a26830f 0x2022328c69b0ca1)) (q (w 0x7b443c469b943e 0x21e607788fe9013 0x1d8a02dc00500b5 0x50c7c047638d42) (w 0x26a604888a891ff 0x2d1a513c3bb09cd 0x6b43ea4c118b5e 0x27464e888389873))) (q (q (w 0xf4c0028ee31671 0x317664e8c99196a 0x265e4cb8c0f08b1 0x75a31cc63909e1) (w 0xdcc47a8c0f8d06 0x23d633f8efe86e7 0x14b24f7c9ef19a1 0x38c1b9473f8e7e)) (q (w 0x2b4c78040e383d2 0xcaa63ac3730b6e 0x19946518f5b1722 0x31d40714c7d86e6) (w 0x2f865f0885481c7 0x1f9a348c69118f9 0x359434847e78106 0x31d634185bc8d23))))) (q (q (q (q (w 0x1b8424e4cb79e6e 0x7a460d8eb105ce 0xcc419582650882 0x177c55d449d86e6) (w 0x31f22efcd070b36 0x32e65e0839106ca 0x368a662c6871a75 0x38c7588c7d1aca)) (q (w 0x12725e2c373178a 0x35941088c7d0d02 0x9fe13f8894893b 0x1bfc34886ff196e) (w 0x38c24e46919b22 0x32dc13f8691178a 0x9fe7fc80e38d06 0x32046d880370bbd))) (q (q (w 0x38dc646891b14ee 0x3d3a24ec3730422 0x34d46ec8a8f1fde 0x38c3328ca30d0a) (w 0x3bc48d827f093a 0xdcc6d8832b0662 0x1a467f686768bbf 0x37bc75d830d1e9e)) (q (w 0xcac13f849d01c6 0xe4237fc3731236 0x36c42ef8cdf19c6 0x228448d86651946) (w 0xdcc13f849d0dfe 0x246c19880ef10be 0x27ba2efc3730656 0x2c8c232876714a6)))) (q (q (q (w 0x232c77a82250286 0xddc31b8d29065a 0x32e418888a31a76 0x328c03d828b0722) (w 0x81c13280e30cca 0x12742ef8d39041e 0xe42112c37304fe 0x228463e82b10f2e)) (q (w 0x12742ef820706e6 0x2382112c22504fe 0x34ec1888a231562 0x127469c80e3044a) (w 0x9fc2ef820f06e6 0x233c7e888d0844b 0x38d457287f911ba 0x39cc1968d030226))) (q (q (w 0xc441c882bd196e 0x1a1407186891bde 0x12742ef8d39044a 0x994220827f06e6) (w 0x894344820f10be 0x1ee2112c27f0bbe 0x32dc13284411a06 0xdde0d580e31a52)) (q (w 0x2f1a24ecf4d1cb9 0x32cc6ea45df9f26 0x37bc0f48a910226 0x18de0718cb706e6) (w 0x44c27d8d5f1911 0x275c3b38f1f16ee 0x994220874714a6 0x102c46846ff86e6))))))) (q (q (q (q (q (q (w 0x1bfc3428c1711b2 0x142ef88cf0c6e 0x235c46d8cb7044a 0x20ec13287d50102) (w 0x16746a0437786ee 0x6ec69481630cfa 0x31f465c8e150532 0xc1444e8e09040e)) (q (w 0x1994651827f048e 0x246c132822501c6 0x32e20ddc37306ee 0x98c103835b071e) (w 0x246c0718a49048e 0x98e112818306e6 0x6ec1318da91989 0xdcc1bb891b1a72))) (q (q (w 0xaf465c41bb81c6 0xdcc48d827f040e 0xc4432142638376 0x19946518d39040e) (w 0xaf41c882250132 0xe021bbc1bb06e6 0xddc75c828f0482 0xaf404c8391036e)) (q (w 0x98c0dd822501c6 0x6ee0718cb70aaa 0x10fc2988d4111b5 0x2adc57a8d2b00aa) (w 0x166c2ba85d50bba 0x3d3c33b86e10b3a 0x338454788b304b2 0x3be414c82b1057a)))) (q (q (q (w 0x246c198827f1b8a 0x328c13284410656 0x4400283730cca 0x8960dd8225001a) (w 0x6ec11282110aa9 0x189a071ccb701c6 0xff45c68aad13f6 0xdcc0718561075a)) (q (w 0x4ec14c8cee8377 0xafc7f48a508277 0x246c07186651946 0x4ec42a422586e6) (w 0x133c28f81491152 0x2f540b186770376 0xcb408982251846 0x387434481f500d6))) (q (q (w 0x328c132891b1962 0x38c1b985610cca 0x21540d887ec80d7 0x304209dc0910106) (w 0x158447041bb9d9a 0x1ae1b9806b01c6 0x3972071cdbb0375 0x18cc53841bb9b26)) (q (w 0x159a112cb331572 0x22d212cc4d91e9a 0x2552131c8050232 0x3c3c7564265961a) (w 0x1fe41a488de84ff 0x59c0dc804086e7 0x85c115837a86ef 0x155619f89b88703))))) (q (q (q (q (w 0x1776630823118d1 0x2e22efc22b0661 0x22d2313c007001a 0x355c4aa46339a2e) (w 0x9ee79b827b0c6f 0x24cc4c186371fe9 0x227623387b88dff 0x242a450c13d0381)) (q (w 0x274442948b3855a 0x27467f188aa91bb 0x22fc479833d1301 0x27ee3b1898093df) (w 0x1f2e42782ad0f95 0x1c82538c2ad1341 0x24b440089311e8a 0x143c3b14a8f9252))) (q (q (w 0x281a558c7f110a6 0xaec7ed4af580f6 0x13861df84e0961b 0x18525c6cf9f052d) (w 0x92c5c64bc584de 0x38dc108812f1902 0x6cc0164b8d991a 0x58c527402d81a6)) (q (w 0x304628d867c978f 0x10ee26689950875 0x308e479846511c9 0x2542266c4cd09a5) (w 0x100c0b344d38576 0x25461258a6a8807 0x214a535c8a51341 0x38c23f8c7f10692)))) (q (q (q (w 0xae44244c7d8292 0x389c42848498566 0x3086610869690a3 0x1f2c4d04ca38bea) (w 0x22f4563897a8f97 0x20c39f4ac791e2 0x1a643a1844c8e7f 0x331620584489973)) (q (w 0x29ca665c3bf1c21 0x23a2539ca1f1db6 0x20f2668c8050676 0x20723e5ca1f0f96) (w 0x25ba66fcc6b17d6 0x25fc4a7897712d6 0xa843094ce1927e 0x24d4665894a99c7))) (q (q (w 0x208a67ac953129a 0x272c514845b00be 0x178e2f185889397 0x6324fdc9fb1261) (w 0x31dc72e8d950a6e 0x108421485cc831b 0x8a4110858a8843 0x282c21b83fa8853)) (q (w 0xfc44ec86149453 0xfdc79943f187de 0x20b641688d893b3 0x3972683cd2f1179) (w 0xe43474d178a02 0x1a3e05a829718ae 0x3e42695c3ed0981 0x1e0c2d64d2f95ba)))))) (q (q (q (q (q (w 0x35063a2844c9a6b 0x32e650f8cf91971 0x32e237ac6f50479 0x32e647488f10816) (w 0x379c02783c10e55 0x10841f1849f092a 0x219c2b58bfd089a 0x1e1c3a1840b198a)) (q (w 0x1cae4f187610d32 0x3304505822b0ef5 0x33e62cf8f2c8457 0x20f2119c2331da1) (w 0x143c72f4d479d4e 0x355e47b81370ff6 0x39726accdaf0529 0x16744cc4d5f88ce))) (q (q (w 0x359603588c69333 0x18526b4c1451639 0x2cc7cc49039206 0x36563448d649b23) (w 0x256e6b2806b12b5 0x359614f807f0049 0x36a64c087951cbd 0x3aa26d7c49912a9)) (q (w 0x1a2420d4db98d0e 0x188c2fc841a9b7f 0x1fa26e0c005163e 0x144bc891b0d12) (w 0xf3c1ff89908fd3 0xf3e3f485bf075a 0x83c01c839f10c9 0x16fe48d86891b62)))) (q (q (q (w 0x44c42a8f250fd9 0x141988cbd0d06 0x255c6b247e98016 0x21963f1890910f6) (w 0x251c4b08dfd126d 0x1fa2484c57d0aee 0x35c445489e30d76 0x287c6bc85c3045e)) (q (w 0x36e41e785bf00d6 0x25521e7cdb1000a 0x1a241e745bf9f62 0x89611287bc879f) (w 0x26244aa8667169d 0x287c4f18757044a 0x384449e45c380d6 0x261c2e1893b1286))) (q (q (w 0xca416b86831706 0x1a641dd80370ef2 0xa5448d8fa10532 0x2cc1078d91060a) (w 0x144ad806b143e 0x1f92182cdb90d0e 0x21322e1c7e312d6 0x199e425884512d6)) (q (w 0x1fc486887f0049 0x170e43285c312d6 0x21cc4808d650fbd 0x170e50f86670b86) (w 0x117c4e986771311 0x16fc4ba8405163e 0x1a0c2e18d6902d2 0xf3c55282250c8e))))) (q (q (q (q (w 0x1ba44ad88a51152 0x338448489e30ec2 0x287c18287bd1572 0x28543438db900d6) (w 0xd419542258d0e 0x1a2411282d7065a 0x1401785fa844b 0x24ec4978972860b)) (q (w 0x1ac50f88a68b87 0x20c40bd8d688bf7 0x222c6b2853710a6 0x140448c87eb12a6) (w 0x117c4ad85fb0f72 0x1ef455c89090dd2 0x17ee343806b143e 0x250c6b287c51085))) (q (q (w 0x17ec3ee88fd10de 0x1ef450d8ab91212 0x1ac50f89e30dd2 0x17ee22f868712b6) (w 0x17ec6ea86831849 0xc1618283cf0d0e 0x2c7c30f84311b7d 0xf3c00288a9060a)) (q (w 0x115c1994225844a 0x83c6c88fa1006e 0x89600282250166 0x3972182c8a51705) (w 0x1ac50f845f1aaa 0x97425f89aa879f 0x19bc4bf89111106 0x19c43908e791706)))) (q (q (q (w 0x1eac37487270692 0x397463b84270d7e 0x214c0d4883088af 0x254c25fc9b10a6e) (w 0x8944ad84571286 0x115e0358a1f18ee 0xedc23787311869 0x203c2998eaf0d82)) (q (w 0x201440987f30ffa 0x397463b842708ae 0x242435f879312b6 0x1ac50f87bd1572) (w 0xd241db44579aaa 0x115c4b9896f1016 0x214a22bc95b1aaa 0x26144a988131c1e))) (q (q (w 0x115c45445fb9286 0x14cc23a44578d0e 0x397463b83bd084e 0x16e43ab8d55169e) (w 0x201c40587fd1022 0x287c22088051006 0x181411280bf00d6 0x355435f8b0a877b)) (q (w 0x256c1de806b143e 0x254c25f8c7688eb 0xef46aa84751286 0x1ac50f83cf08ae) (w 0x3c2a1dec687044a 0x115e11280a108fe 0x1a2420d8e19073d 0x8940508b1f000a))))))))) (q (q (q (q (q (q (q (q (w 0x240c180871288eb 0xa8475789df13a6 0x286c18b85c31b52 0x287c37487270b72) (w 0x98467144bf80d6 0x117c6d484bf1d5e 0x115c35f879308ea 0x1ac50f83bd02b2)) (q (w 0xf3a1dec8a912b6 0x2a8c11283bd19ee 0xef611280a1077a 0x17ec17183491c99) (w 0x35545c18dcd0656 0x14003895b0016 0x1d5c14a82991dc2 0x3b9c0358a1f13c6))) (q (q (w 0x89405083bd041e 0x380c19443cf8d0e 0x25244388b4e8653 0xca40f8893912c6) (w 0xfc3ff803b0776 0x278c3ab83cf0272 0xef41078ee71dc2 0x894050806b143e)) (q (w 0x2c4ea845a807f 0x196469c43bd8142 0x3bb46e043cf9ce6 0xef41e7847f0d12) (w 0x2c9c70c8e1d05c6 0x25e41128e1b1236 0x1a1c6fb4225807e 0x8966dc822485c7)))) (q (q (q (w 0x8961128a95007d 0xfc112820f1235 0x33fc54a8008807f 0x2cc1078005007e) (w 0x3b9c6e681c08013 0x1c005806b0012 0x3742004c0b3000a 0xa5403582d501a2)) (q (w 0x83c19881e90166 0x89462f81c0844b 0x2cc1078cff00d6 0x1c00580091b9a) (w 0x83c73d803f000a 0x8966b286e88013 0xff433c84d50771 0xe7c54a851b02ce))) (q (q (w 0x2409c800b1182 0xe410582150062 0x3c2a015ce7b0056 0x27a422f87d50142) (w 0x287c46d8f711cba 0x1ac2dc8a1b0056 0x117c785420b807e 0xef60358a1f1cba)) (q (w 0x138a1e7c5af1805 0x1ec1de44578eae 0x3dc4732883b033a 0x152a1dec02b007e) (w 0x8540028f85065e 0x275c1de42159802 0x287c15086150f36 0x22a44ad8c030b3a))))) (q (q (q (q (w 0x236c10a806b0012 0x2c00380051f1e 0x8561e78215007e 0x85422f8db11545) (w 0xcbe017879c842b 0x8541978a030661 0x2c40e043bd8012 0x52c61e8c6d0a32)) (q (w 0x1ac40d83bd185e 0xf3e54a8b9c877b 0xef423b800b185e 0xac7b88e5c88eb) (w 0xef422f8475007e 0x2a72015c06b143e 0x30bc1ea802b0162 0x14847bc8282877b))) (q (q (w 0x1ba419886bd03ea 0x1ac50f83bd1382 0x9d4105814b114a 0x52c2a582150056) (w 0x287c72e802b0416 0x82c61784fb00d6 0x52c61e42158056 0x85454a820b0142)) (q (w 0x33c22d40a18056 0x52c1ea8a9d0076 0x83c14a8009185e 0x22a2004c02b0166) (w 0x264ad80090142 0xae3eb89e911e5 0x1c2201dc0050925 0x1a7479840a18542)))) (q (q (q (w 0x2b456c40cf943e 0x1054442420b800a 0x2a542788bd30992 0xad414842158022) (w 0x19a1dec20f047e 0x2b7420a806d1c72 0x7a457340678136 0xa844858e5e80db)) (q (w 0x32d41098e7e88eb 0x12fe28083b68927 0x23c226ac13916bd 0x2daa290c7e5055a) (w 0x241c1dc83f50c72 0x2cdc52e83b91786 0x36945148b9d122e 0x33021fac5af1b76))) (q (q (w 0x30322e1cb911bfe 0xf4c5e48c990c3a 0x2fb401a8c3c8bf7 0xee231ccc99193a) (w 0x6ac6944667873e 0xf4c65486668d83 0x1c265a184a30ccf 0x1c4e1088b9707b5)) (q (w 0xdc1238ab307b5 0x237a390c59b052e 0xe3c6fa479d830e 0x1cf639e8cd28f8b) (w 0x7240e68de710fd 0x36943e28a508fbb 0x32641e98fa28fd3 0x1db63b685648ffb)))))) (q (q (q (q (q (w 0x21e4186891b05e9 0x147459386790432 0x14cc23187349007 0x3dac7978c771cba) (w 0x14ba403c9e31436 0x1d840b889ed01be 0x143c1db481193c6 0x82415d85969037)) (q (w 0x79c75545978b66 0x126c090819690cb 0x126e26f844a832f 0x3232437c76308ca) (w 0x1947d0487f826a 0x3dcc79748a588ba 0x23062d78e8c914f 0x61a47ec2111761))) (q (q (w 0x116a480c20f0422 0x242e31282951b1e 0xfec2d784510b25 0x1a9603d86a4921b) (w 0x2ba2488c0b507b5 0x225a48bc3ad0bea 0x225c144806b1b8a 0x1b847a7492f80d6)) (q (w 0x3d3a49bcfa50422 0x32644738fd309f6 0x3e941dd8a1f126e 0x225c1088d950aea) (w 0x20f249bc11300d6 0x1ba44fb89d71e3e 0x1f5c22c88e507b6 0x24dc2e282c10c3a)))) (q (q (q (w 0x18403283310226 0xa5455d8f2b000a 0x23b450f8f01125e 0x36542ba8a0d0422) (w 0x23b61aa806b112e 0x38da497ca911079 0x23b6035889711da 0x2b40548d4711c9)) (q (w 0x1f5c0898a6d143e 0x15d42ee85c50582 0x84447682911b2a 0x20f249bc06b112e) (w 0x4fc47387fb0712 0x24dc0f28143025e 0x23dc2e282b519da 0xa447d283bb11c6))) (q (q (w 0x15d47ec85dd0422 0x23b4536807b1b2a 0x24ba0a1c06b112e 0x1ec0358a1f027e) (w 0x1cf41a643898226 0x2b404c88e50fae 0x19945078389144a 0x161c50f83170286)) (q (w 0x3e941dd8a0d0b3a 0x1ec6ca85751fb2 0x23b4148829914da 0x323403588970422) (w 0x2c320a1c06b112e 0xd3671b8dc505ce 0x50e0358aef0285 0x1cbc16d84970c69))))) (q (q (q (q (w 0x15043c4878b0d4e 0x97c11386090bda 0x329c1f3804d0046 0x1ba435e8d8d050a) (w 0x1ef455c86990ef2 0x97e2b58ca5084a 0x3c1216dc6851e09 0x149422443898d0e)) (q (w 0x17b61e989ca892f 0x3c7a342cf931a29 0x3c1239ec081169a 0x14d451e456f8ade) (w 0x1584407478b8a66 0x205434e86a11026 0x23b635088be912f 0x159a497c6a1129d))) (q (q (w 0x14144a949378d3a 0x13942738499100a 0x27a43e4856289cb 0x24e67a38a908f93) (w 0x75e0eb85610b79 0x2382067c6a1019d 0x1b3a0ebca1f03ae 0xb6453745bd8e16)) (q (w 0xc840fb81fd05ba 0x1a0c6a541f78646 0x2472350c1d703fb 0x2472385ca1f0ac2) (w 0xbec37149498d06 0xc941148e9f0efe 0x25d40ff8f2d0ad6 0x3c142ba81f7147e)))) (q (q (q (w 0x8dc0e4827500d6 0x25a43328605019e 0x7de50f8cb70ac2 0x7f43bb86b70d0e) (w 0x67436d81fd9292 0x15d2371c1d700fe 0x352c0358a3f0d0e 0x7f40eb4949943e)) (q (w 0xe441b2889083fb 0x32c43f682cf1dbe 0x7f436d8e711266 0x1b8c3418a1f1a96) (w 0x298a0feccb703ae 0x1b8e50f806b1f9e 0xeec34387751e09 0x13cc27b8647091e))) (q (q (w 0x146436f859d14b6 0x352c30288151422 0x46408986830eeb 0x1b8c0fe81290e82) (w 0x7f60eb80cf196e 0x75a4abcc870349 0x2e9c0eb49618d0e 0x381450f4963943e)) (q (w 0x225e44b8a1e92ff 0x1d54388877903ed 0x1a1c7828c150eb2 0x47438581d712aa) (w 0x13647a686e3112e 0x1a842b08855035e 0x7de50f81fd196e 0x1c441418ac30649))))))) (q (q (q (q (q (q (w 0x1674796877d0d7a 0xb14448830d0cee 0xb5c50f85610532 0x258c3438f0506ae) (w 0x7fc0fe885503ae 0x287c350856112ea 0x1b8e0678cb70dc6 0x24cc6c9827b0e7d)) (q (w 0x67c0c18a230a96 0xd6c34381690302 0x7dc3a081b10fda 0x8d44aa81ab1a52) (w 0x15840fe885503ae 0x7de50f8cb70d42 0x287c4b182cb0dc5 0x258458941fd996e))) (q (q (w 0x32dc2b081d712fe 0x7f2343c6a1143e 0x158434381f71292 0x287c65b81d70d42) (w 0x267479641d784ea 0x1ac46241f793ba 0x2abc0fb41fd943e 0x21540d788968d0f)) (q (w 0x7f450f8129023a 0x1d0432084f88dc7 0x16742c683bb0dc6 0x44c3438f051e46) (w 0x1be435b8777064a 0x25d40fe89dd03fe 0x352c448830d1b92 0xb14165829905ae)))) (q (q (q (w 0x2e8450f42c5943e 0xb14165c6830d3a 0x3cdc162c1d7019e 0x1d0464e8f3a8c83) (w 0x166c50283bb0ab6 0x10042e08a5f1cc6 0x19e433b892f09f6 0x1a1c0db81b1042e)) (q (w 0x7a432d8f39000e 0x15d434182f105ee 0x23b4067867f1e0a 0x9d450f806b1526) (w 0x1904162829903ae 0xbde1c88a1e858b 0x18ec27942c5858a 0xdac33f82f08ab7))) (q (q (w 0xbc61848a1f00d6 0x3b7c5df82711121 0x1fc49987ed059e 0x287c6a588550122) (w 0xdae3ba874084e3 0xb14178834f11c1 0x287c7b78d4a858b 0xbc44bf88e085e3)) (q (w 0x28fc791857485e3 0x292a31dc06b0b5e 0x26d4442851f0346 0x19f432e827b08f6) (w 0xeec0d781f10cee 0x7fc37c87770b1e 0x173c2f285d3080a 0x33c7918f050ad6))))) (q (q (q (q (w 0x25d44ee86f70f0a 0xe4414c82750c76 0x7f450f82f11a96 0x3ac087427b83ae) (w 0x2ef418a8645098a 0x16740fb8f050caa 0x18ec2b8897504f6 0x6ac1c88299035e)) (q (w 0x33c16281d704ea 0xbc450f81fd1a96 0x2c4c79e8890821f 0xbc450f8d4b0c52) (w 0x3e1c782410f821e 0x4641b5410f821e 0x33c5428beb0226 0x21543f6807f03fa))) (q (q (w 0x1bf435d88e1021e 0xbdc14c82cf13ba 0x7f40eb8a1f03fe 0xfd460884b283ef) (w 0x276463f85751452 0x16bc51f8dbb0c76 0x1b5213dca1f00d6 0x25d40fb81ff04e2)) (q (w 0x9d40eb8d4b04f6 0x21540fe88970232 0xd9447042c5821e 0x7dc16282f1943e) (w 0x9d46a5827b12ea 0x25d417881f6858b 0xbc613a8d4b04f6 0x44c3a0877511c1)))) (q (q (q (w 0x1bf435d86d517d6 0x5641788271050a 0x25d40ff81f7058a 0x7f4087885504f6) (w 0x75c13a80cf1a96 0x43e31e8574819f 0x1652067c2cb019d 0x33c63a41d79dd6)) (q (w 0xee2067c0cf1e6e 0x33a0fbcbcf174a 0x7f650f85611d32 0x33c0fe86811e6d) (w 0x33c3408d4a83fb 0x158463a40cf83fa 0x23420fecc0f143e 0xafc79b42718d06))) (q (q (w 0x37e40f38b4684f7 0x1a840fe806b1d36 0x287c06788a9057e 0xb140718390858b) (w 0x33c45482bf0d42 0x3cdc0fe891f143e 0x1c1c4bf40e383fa 0x287c15f80e303fa)) (q (w 0x238435080cf1152 0x3cdc0fe8a1f0722 0x22a40fe827b03fa 0x3e24067ca1f019e) (w 0x1ec54840e38f82 0x18746a841fd819e 0x254a13dc59308b6 0xb16067897b1a7a)))))) (q (q (q (q (q (w 0xf043978bff0d09 0x329411d8cdd0de6 0x33c3df87770816 0xbc6067855c8597) (w 0x24c403d84670589 0x1fac34480b505ef 0x2643d4436b8146 0x1a2417b43f5813e)) (q (w 0x219c25a8c7685ef 0x5cc353878b147a 0x1aec226819b004e 0x2a4423184610e86) (w 0x1ec162869913c6 0x214c44589651232 0x25ec4a9840b06d6 0xfd406a89310d12))) (q (q (w 0xb1606782f70fd6 0x295217bc0cf1521 0xfd6466836b819e 0x38dc6e282e71091) (w 0x12d6067890285cf 0x23ca0cbc171032d 0xad4121455d9f96 0x3cec0418d188487)) (q (w 0x21a443645d3919a 0x354c0418e508c77 0x19563f3892c8c83 0x3b522e9ce230ba5) (w 0x200408c89330d06 0x36040dc85d30122 0x174e067806b0362 0x9ca33fcbb30cf9)))) (q (q (q (w 0x9d479c85610276 0x3d140c6413b8ba6 0x143c0c64273819e 0x3d9c13980830f8e) (w 0x333c0d581af019e 0x24455842738276 0x20045ab89228ba7 0x27842e98841104a)) (q (w 0x278c3b386bb1d5a 0x6dc0dc8d810d7e 0xb3c09d806b0362 0xbd2139c0cf04e6) (w 0x191478242f58c52 0x1916314865e8ba7 0x198a32fc6290cc1 0x18a42ba46618c52))) (q (q (w 0x18f631e8f048aeb 0xbca1c6c0cf0719 0x18a425742f38c52 0x159e0678566895f) (w 0x19ba2b1c0cf0ac5 0x33c3384663819e 0x19b6067866c8cdf 0x3c12251c4a31e09)) (q (w 0x18a425544a7894e 0x12c631484b08957 0x183a309c0cf0c25 0x33c308460f819e) (w 0x159606785648c23 0x3c12338c6290d15 0xbbc78246538ca6 0x1856067861485df))))) (q (q (q (q (w 0x2ad2343c6291595 0x33c63b468b819e 0x1a860678b188d3b 0x1d7236ac7ff1e09) (w 0x33c3dd46e3819e 0x1be63148b668def 0x26e235fc0cf0d7d 0x33c37446fd819e)) (q (w 0x1c1e06787be8dd3 0x278a385c0cf0f79 0x33c34c472f819e 0x1cfe06788668d33) (w 0x2e2a3aac0cf13d9 0x18a45c4475d8c52 0x1df606787c28eeb 0x3c123ddc62917b9))) (q (q (w 0x18a464f47bd97ee 0x1f0e0678e5c8f7f 0x2eda3f3c6291775 0x33c18147ff8c52) (w 0x21263148cea8607 0x34ea433c0cf1389 0x33c5d748698c52 0x1ee606787b8912f)) (q (w 0x3c12476c6291c85 0x33c724490395a6 0x252606789a0925f 0x3a3a0edc0cf03b5) (w 0x33c6534961819e 0x1b363668f0492c7 0x22ba335c0cf0cd5 0x33c5cd48af819e)))) (q (q (q (w 0x26160678ea492ff 0x33524c3c0cf1d89 0x33c5094991819e 0x26860678ea6933b) (w 0x15622a6c0cf0a99 0x33c7564559819e 0x26c60678e129357 0x302a386c0cf0e19)) (q (w 0x18a46d149b98c52 0x17fe31485fe938b 0x2aaa4e5c0cf1d81 0x18a475d49d9819e) (w 0x1ed606787b493c7 0x122a34dc6290d35 0x18a443b448b819e 0x154e314855290ef))) (q (q (w 0x10322a5c6290a95 0x33c1d3440d8c52 0x27b63148f00874f 0x1bea324c6491e09) (w 0x33c68946fb819e 0x28163148b809407 0x2c4a507c0cf1605 0x18a44044a138c52)) (q (w 0x28560678f6a9013 0x3eb2012c0cf0049 0x33c5c14a1f819e 0x296e3148d4294ab) (w 0x382a52ec62918e5 0x1bac7824a5f8c52 0x33c3148fea8dd7 0x2a160678ef294c7)))))))) (q (q (q (q (q (q (q (w 0x3f5206bc0cf01ad 0x33c7204a91819e 0x2a560678ca49527 0x1f62551c0cf15ed) (w 0x33c42b47d9819e 0x2a960678fd290af 0x96244fc0cf113d 0x11a47824259819e)) (q (w 0x2aae3148c2488d3 0x12720b2c62902c9 0x33c2a7449d819e 0x2abe3148c048a9f) (w 0x2cca0ddc0cf0375 0x18a41ee4ab1819e 0x2ace0678f1087bb 0x3c12489c6291225))) (q (q (w 0x121c782447988f2 0x636067818c890f 0x9fa539c62914e5 0x33c535427f819e) (w 0x29c60678a7094d7 0x22ca2c2c0cf0b09 0x33c2aa48b3819e 0x27fe4ff8f048aab)) (q (w 0xfc255ac0cf1789 0x33c56343f1819e 0x2b1e0678fd69587 0x3962112c0cf0449) (w 0x33c1824acb819e 0x1cae067872a860b 0x22723b6c0cf0ed9 0x33c23a489d819e)))) (q (q (q (w 0x2426314890888eb 0x3c12403c0cf100d 0x18a440147098e12 0x2b4e0678ce29007) (w 0x357a314c6291e25 0x36d47824ad9819e 0x2046067881095bb 0x3c12573c0cf1d41)) (q (w 0x33c68b434d869a 0x97e067825e95df 0x3e4a342c0cf0d09 0x33c3e44af7819e) (w 0x33e06789388f93 0x3ed2173c2e71e09 0x3bc43eb47d18fa2 0x16ac12d89dc9273))) (q (q (w 0xfbc398878103be 0x28ac56986150856 0x259448c888b153e 0x188c48a49198542) (w 0xa4c10882e513d6 0x10406580cd018a 0x3a40b38007045a 0x2c241fa40cb81de)) (q (w 0x116c5588499108a 0x19f433c85910c8e 0x3bc27988cf05ae 0x271417782eb01ee) (w 0x6b406680cb1152 0x8b402080c50366 0x3bc074800702ce 0x10617582e505de))))) (q (q (q (q (w 0x37ec09e85190ab5 0x3a420140cb8dbe 0x306c33e82f50082 0x3361568a548083) (w 0x1c1a116c0b51399 0xe465042e58d6e 0x2bc0a380071f4e 0xe5e58a839685d7)) (q (w 0x36946fa8cf11e41 0x1a0c5288689057e 0x293c1058d7287eb 0x100e1758afb016a) (w 0x1ac2018d2904fd 0x6bc0d5868307ea 0x156e69487b884ff 0x9fc4dc89159a06))) (q (q (w 0x6ac0d883890aea 0x9fe34183f50d12 0x156e68181ab0ab5 0x29461fa86830362) (w 0x199c54e8bcf0c85 0x23b41e98c8f1952 0x15d40d8858716da 0x293c1c484030282)) (q (w 0x9fc5288afb016a 0x1ac17583f50d06 0x1a0c511427f8d12 0x604175818307eb) (w 0x1c2a13fc27f0807 0xbac1fa464394ae 0xfd63448dac85d7 0x24cc31b85b10fd9)))) (q (q (q (w 0x294639787450b63 0x171c0a081a500f6 0x6940518a4f0d06 0xbac1fa84030282) (w 0xfd668e885a85d7 0x1a0c54ec94911f1 0xbac6be829904fe 0x100c6f08d0084ff)) (q (w 0xb941924ad385d6 0xd741ad82d715a6 0x44c14b81f504fe 0xbac12380a91492) (w 0x117c2b2427f8806 0x100e0bc8a4685d7 0x1ebc30180651475 0x2b1c6b34a3b816a))) (q (q (w 0xb96172832295a7 0xa6454d8a470226 0x291e56981f514aa 0x299254dcc3314a9) (w 0x217a532c27f026e 0x5046cb8a65148e 0x15ac7424a4784fe 0x24a44958a658d32)) (q (w 0x2a8c5ef85ce95a7 0x254a581c6990f0e 0x17945814b0b8a02 0x8d42ec8ad3046a) (w 0x296c58d4b0d8bca 0x17645868dac94b7 0x2c362ec8b0d11b2 0x17644be85d91f7d)))))) (q (q (q (q (q (w 0x2c6608281909627 0x230666082871181 0x2a8e4668aa311a1 0x2cce58982350bca) (w 0x1f0a086c10d0321 0xb44e54b4d89f6 0x1a72016c1910212 0x1d841324b5789f6)) (q (w 0x70a132cd290e5e 0x2d5c1328b651be2 0x1a0c01684af1a52 0x272a016c72f1436) (w 0xe440164b6781a6 0xf6c2d9861913d6 0x28fc1c08c950b2a 0x340028b0d0aea))) (q (q (w 0xd4402e805700c2 0x10dc1d98601048e 0x2ccc34185fd155a 0x992016c2670bb2) (w 0xb42c18e3b026a 0x17645998683161a 0x34c0c645b384ce 0x10c7dd8d550c32)) (q (w 0x6f2069c5751462 0x34e03580d31aea 0x3ef440186e11ba9 0x6f651885af183e) (w 0x17402b85b301a5 0x28c44f581bd086e 0x17f455683ad005a 0x2ccc12382670d06)))) (q (q (q (w 0x17642ba8b0d000a 0x16ce50d89ca81a7 0x286c4b1829916cd 0x1a0c45481f50e5e) (w 0x64408480430656 0x28c44f581bd01a6 0x17f41d68437005a 0xd541238601155a)) (q (w 0x174599868306a2 0x8d4002806100ae 0x2c342ec857504ce 0x34e14683da805b) (w 0x174434186370ebd 0x8d42f286990f0e 0x176401682511626 0xe24599402d84ce))) (q (q (w 0x15c423c402d805a 0x2f3434c410988d2 0x6f61dd894d13ea 0x11a64148c6b1095) (w 0x15ac53e8a931055 0x275c3bc84690b12 0x2c64234c6e90d32 0x10f430084d313d6)) (q (w 0xd640e8807b0776 0x13640de80b506a2 0x16741d68b1f14d2 0x93c22c828919de) (w 0x11dc71c82510712 0x160c1d98431110a 0xb41338aad0752 0x13ec4ec44798bb2))))) (q (q (q (q (w 0x39c07f84f3157a 0xe44234819101d6 0x3a2c0de84791386 0xeb43008a6909b2) (w 0xecc44283bb087a 0x744146807b0b06 0xe241ac83a9163e 0x2d4128835506a2)) (q (w 0x11641448cef0b3a 0x11dc71c824f0862 0x99c2ec802d155a 0x44c51a8cde81ff) (w 0x6f6635819d104e 0x28bc4a28501169d 0xe2442a81bd0db6 0x44c51a8f06837b))) (q (q (w 0x2c640de895488d3 0x23041bd89c313d6 0x2d42ba80ff0ffa 0xd641c4835106aa) (w 0xeec03d828903a2 0x116458f8251049e 0x10c421e8e39110a 0x2ab41d983a908ee)) (q (w 0x99c2ec85830c02 0x28e45a740ff805a 0x207c29b850110ae 0x298c45541bd91be) (w 0x23440de818b0a36 0x84458788cf021a 0x1a5447a84410f5e 0x18400685f50d26)))) (q (q (q (w 0x442c1899700ae 0x17422e83bb08be 0x38e430d8d670bb6 0x1a0c1268251005a) (w 0x6f62ec826701fe 0x2b9c41588671051 0x236443388d683a3 0xea62de815e849f)) (q (w 0x22f440683230a1e 0xea4191443d92f6 0x219c45d880b133e 0x13cc55e8113087a) (w 0x3ec26884cb0216 0x3ee08681911146 0x7444a6886713e9 0x1aa426c818901f6))) (q (q (w 0x30fc6b381f5037a 0x117c30b861b0776 0x17471c845d132e 0x14008806100ae) (w 0x17d4128824d0bb6 0x1a0c47a86950d26 0x99c2ec858301fe 0x10dc57e405d805a)) (q (w 0xb402e8d770bfa 0x363202ec5d904ce 0xeac30840618b3e 0x8c443240fb8c26) (w 0x42e0f48eb081ff 0x2d3c0dec7570e5d 0x1a042ba859b0776 0x1a0c46788f509f6))))))) (q (q (q (q (q (w 0x3fc2e041d184e2 0x3fe34086830802 0x191c24c882d112d 0x93647a86810d06) (w 0x236446b8f2d1155 0x39f4383877704a3 0x3fc2e0889503d2 0x93433b859d0802)) (q (w 0x233c138868103a2 0x387a07fc8f50d06 0x395c34e41d188de 0x99e3d28e9c849b) (w 0x23d4341810b1cf9 0x353c30685e28753 0x231c455876308de 0x236c46b882d0ff2))) (q (q (w 0x109c383877711a6 0x1a74299869d0f86 0x146426c84fb04e2 0x23d41d4868301fe) (w 0x27a460343a98d02 0x1cbc50d88db049a 0xea61d484fb0d06 0xeae46d87631199)) (q (w 0x3fc1d48c990d06 0x1a0447a857509f6 0x1d8450d839681ff 0x1d8c45f43978e5e) (w 0x100662c88c48753 0x3ec221bc1bd1829 0x1a9c0b9819b009a 0x397c34e83e30f16)))) (q (q (q (w 0x1aec21b8121024e 0x159a21ec72f0ec2 0x16bc4c944798ece 0x395c3dc44d18b3a) (w 0x16f619e8d888b07 0x30842e8c45f0f85 0x296a2ecc5f709f6 0x1f6446b45db8eea)) (q (w 0x176c3a088d911a2 0x1dea2edc45f0882 0x17f60f38a0b056a 0xad42ce82511151) (w 0x1c1c311861f0eee 0x17640c585fd0bb6 0x1a5c34086590aea 0x17dc47a83170d06))) (q (q (w 0x232c29f45d986fe 0x17dc0f78683199a 0x14c43dc45db8bb2 0x17662ec85db08be) (w 0x1a5c2edc5310d39 0x17dc0f684fb0d0e 0x2da2300c5d906fe 0x3ee429f461796de)) (q (w 0x1a042ba861703de 0x117c34246178bee 0x274446c88cd0d3e 0x23445a18317118e) (w 0x117c6b587ac8c33 0xc5c46389d10d3e 0x17643238a670d06 0x17dc1bf86170d2e))))) (q (q (q (w 0xeec30c461b89b2 0x1a0c30d874109e2 0x191c3008a670d02 0x17640f6865f0992) (w 0x17dc1bf86170d2e 0xdfe2ec868311be 0xa6446f87a3118d 0x1a0c533837f151a)) (q (w 0x1fc457437f8bb2 0x180619a87188bb3 0x13ca1bfc37f11e9 0x117c2c146179ec2) (w 0x6fc16385838c46 0x1a0c533837f0bee 0x2dfc1198616858f 0x3ac11981668c2f))) (q (q (w 0x2d945c98617095e 0x188422f8b4d026e 0x23d42fb8a8d0c46 0x2ba4444818c8c2f) (w 0x18665f384fb132a 0x3ac4248d2316b1 0x2d9427b84c7095e 0x9a434b8be70c32)) (q (w 0x4dc2ff8a4b0c2e 0x17dc0f782c7035a 0x7b434088f506fe 0x2f6412642c783ce) (w 0xb1c341837f11be 0x58f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,136903090692231),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,8782530966338704686193726175043598),(21,12987588797364873920576),(22,15906488491),(29,8634008573885799587975),(30,3033037474736217297269997036726999103628779534),(31,963884132261617799),(32,42041886221535592520729387290466631795),(45,7896138809287613046923),(46,1941675),(48,108203325485551235583762470),(51,936862535705043083),(52,1121499123834839191),(53,1581239),(54,1080969475833340048),(55,1135039060378001455),(57,1035934026898915352),(60,40047192331988312521137636160897663115),(74,1582191371073917348503010435743750),(80,4169432583403486060591),(94,8855401038960740999249),(98,7969682573058819367055),(101,1121514517198987417),(102,62126769504273),(103,837748698682482710),(105,571996610354788214841436921990),(107,29233222134314316329596799643072931737703702249482),(112,34456821063449881121734662),(113,47832447049754),(125,61146921975065661993044060364001869858),(127,1139547611030298790),(132,9187564044872695849074),(133,1139547611030405301),(134,66498779238556251163148428),(135,15705333971),(138,1540340479873966102),(149,118477903405421912725274630),(152,7932973744041330139274),(157,75263233198863280224198671),(161,127005874454574),(168,963870386419859607),(170,1026919683100868776),(178,136903358824563),(182,1012721392766761445256419581966),(186,222849155601896803509655912454),(194,68915413320611903885770907),(195,126456119214201),(196,5132066196709630052102306700738752),(197,1139547611097399374),(198,113260167823448),(203,856757880895007686586643243027),(204,157232243359766),(205,157232243359758),(206,157232243326990),(221,138552290705496),(222,343),(226,80273610948643),(231,873790146729820294),(232,2292159898610926715681485860773922),(233,873796743799586950),(234,124804368777350),(235,8560329705972183736494),(237,111234457600773039487164461),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,8412526041763293757582),(251,75264524628593670117408949),(252,2089335797133173826439968242941962),(254,9596821526),(257,727942899128487870845396770822),(258,10847144912192706764806),(261,8486434621845811880075),(266,616568195162874312195623665803),(267,819750800968704134),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(274,30225580753343275612758033),(277,75264524664630714949877934),(278,69823878766430177478303894),(281,128102769434758),(285,1342097980676988938),(286,1342130966025822218),(289,1085496714558021798),(294,12483526744),(295,8634112156672664846374),(296,886435798775119776134854410287),(300,1585405617500774480),(303,156548001685547136136507382776407676731426),(305,819738701105192983),(306,1135035762783535260),(307,120906233092572646318964786),(310,1121528813870252205),(311,138552290451537),(312,2072666),(313,7600927852614098739215),(317,614088083290492036487918715022),(318,11142342363015744405542),(319,118210050777247),(340,1441218405574451217),(354,9150512904899258343544),(355,9335169526507383234615),(357,9774940824157369249809953751065190910142424694794),(365,1925234),(367,1378131176279400466),(368,1378164161628233746),(369,1859771),(370,30790016876566),(371,69822218379292618475323422),(373,23624032348),(374,911200040095977512602188775471),(375,100617327632498),(376,43432789884945),(377,819754100241612915),(378,837768498751094899),(379,2080555022),(385,7626485626920758319577906935300162),(386,1080959577744744504),(404,68915671624570731414995094),(407,114363102060679),(422,8892371100398534385778),(437,43433863667738),(440,139100905865373),(441,1116994972370346041),(442,118210050842771),(443,534850550383464911527149207686),(444,1000289707918863523600560095266),(445,9298244509318174343337),(446,932341340536184971),(447,1139543208487002167),(448,623994626214580098034163835014),(452,1532018),(453,175926223011888),(454,175926222979120),(457,626472924402976964624937893966),(458,109412029908202684592807978),(459,2454456318477427859907135211257862),(460,2332724718724998253256490438705158),(461,1085481322938507406),(462,13893132430),(463,113813212414094),(465,8560329705974331482318),(466,14794739153262386675778),(467,136354878382214),(468,1080963972033273910),(469,131955221282904),(474,74962293200719307437891782),(475,544997683224911928),(478,8892172917275381571719),(481,1085481319381712967),(482,12027664488512367419398),(483,12027736546106405347334),(484,12027736550504451858438),(487,1121515618656944322),(488,1121523315238314134),(493,8523413693231168536710),(494,69823399115032921807872115),(495,8486466158589753508040),(504,34155438284886500071055374),(506,7932816104309470052406),(507,9298244509318174482601),(508,8597218685024632193230),(509,1121528813870252208),(510,16711819465),(512,1490998),(513,788217356501565579),(518,69521167655616869062197363),(524,93469628833838),(525,128656552321162),(526,128656686538890),(528,1630361895557537869),(529,1630361895557636173),(532,1612345298024603689),(534,594281647309348241084620341390),(538,132505983885488),(539,517963990832963606),(540,1053939631262097546),(541,72846340947973834647601346),(542,20106906160966786686259932691742081055),(547,7158160955549053804682),(548,1504246261309063182),(549,1504246261309030414),(550,1504245711217672206),(553,12765664863547799822362),(555,1932092624492707862),(564,69823362090945329506803735),(570,544997682688041007),(572,27649572944),(573,1121528814205788361),(577,8892357580805304238225),(578,74962256293718162583183510),(579,8523364149785433104498),(580,117112015798416),(581,1117024664419754118),(582,1080978823225868465),(584,102266662354989),(585,9150666051479267565703),(587,100948737442090797922213902),(589,100948589850123809736286222),(590,138552827641936),(592,12470404365078758055954),(593,118211795902578),(595,117112149532786),(596,111230473212143908065959984),(597,117661972979827),(598,117661972979858),(599,116562393710707),(600,117661905338483),(601,9187564043225508741272),(602,62129386946608),(603,2028471242300489109506482273075206),(607,544997683157803064),(608,16617236399593237087901235419493253126),(614,16711917781),(616,7464543298711831151550780046180406),(617,1121528812326477993),(618,100617059246215),(622,1288131758478581782),(624,12618036865563303231567),(625,1540279456911474710),(626,103372307846721725492936726),(627,1540278906820018198),(648,2434136767347830231678982132613144),(653,9187505488733100589209),(654,136905372786904),(656,8633940996796946661425),(660,1558296054712647754),(661,103367400792108542871592982),(662,1558296054712582170),(663,1558295504352788506),(668,15052993575241854238749),(669,15975704609030874193934),(670,247616118703174372530829410332),(671,9335079443521531822237),(672,33853944681719847509622818),(673,16913244361),(674,7637794315864481456267),(675,16913244316),(676,414379548592275504),(677,968387729405567091),(678,12987642871350889152599),(679,138549068480526),(680,35738154893343),(681,118207097659507),(682,544999332492271641),(683,76473745672688416541237442),(684,34760565381070958293868591),(685,9298239990322833907856),(686,886437612163876186140134916160),(688,139104932995265),(689,23623073880),(690,23623073872),(691,23623041104),(694,194621209362531),(695,1058472919313989746),(696,15705358563),(697,76171182131349388753494155),(698,15705333875),(705,1085497265052057756),(706,4362567736),(715,8892371099300633370793),(716,1121523314097250473),(723,13208413748962376736809),(724,277330306866150144393750085666),(725,13282196222757367775272),(726,13282196226605859799080),(728,12323560077000763899918),(729,15828441458702160167056),(732,3506368),(734,1441218405574606903),(735,12766281869340864757786),(736,1080992019110232232),(737,75264524642111064458494120),(738,9150666051479267508390),(741,1540278906014588953),(744,1712216),(745,1099002567986659442),(748,3800277003555106447377),(749,1810520),(750,1040455770481967273),(751,100617193595030),(753,59485062437019639940397353020015870024),(757,32947139713123221101887532),(758,8523368657784785199298),(759,1139543212648169648),(761,9187564045425672847533),(765,72846304045475188767637681),(766,75264524664630714949877933),(768,2028401911008496067500131263725596),(769,7637740263871517638790),(775,1657386792527921232),(776,1657386792527921200),(777,1657386792527724592),(778,1657386792259289136),(787,927828394523099279),(788,950359589014364275),(793,100953939941889616323723278),(795,138554169221195),(796,571997215260460429914624344232),(797,62265066808017147323080719),(798,15235440754),(799,932352336927637648),(800,69520835506133846053937167),(801,347),(802,1135043461982617715),(804,8338887703498350567538),(806,1504253408134668358),(807,1675405039931916340),(808,544997684231733304),(809,136905641074802),(810,8855364976076176875535),(811,4462655056206179551408873255616652),(816,1135041810500321395),(817,1693419988130136120),(819,571993285735001815661434486886),(820,1085468127255666827),(821,206716307021912),(822,1693419988130267192),(823,1693419987324829752),(824,138554170097779),(831,13208990271837422796838),(834,481935193277063238),(837,13872496542212319518776),(838,7600743172037384085561),(839,70730646882074903283318943),(840,9187577558973267255464),(844,424),(845,70730646814484068185931814),(846,753752),(848,30790016974870),(849,4169432579004432842799),(850,5276061572045281157142),(851,14351864145614343323654),(852,8486466158039661658246),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3449143),(860,126458401448087),(861,3514655),(862,3547439),(863,413),(864,138551418413149),(866,13960339651),(867,3514641),(870,968374537346556018),(872,3514649),(873,3547417),(874,842273746773524594),(875,3383583),(878,2914918868503522131982),(879,136905573982361),(880,119310837670039),(881,414381199403401242),(882,14794739135668052885538),(883,14499591248083033849922),(884,432),(885,76473745596106880903749746),(886,3186983),(887,3350823),(888,3186987),(890,1819512526527094794),(891,396364600662482975),(892,972895731240714355),(893,463901001343385614),(894,66528238829624),(895,12323560080301178339342),(897,3186995),(899,420),(900,4685771473527907809369992995946598),(901,416),(902,409871548636438542),(904,3547447),(905,69823804974949733793915039),(906,851283145722814606),(907,3350841),(908,30225396227354094496661532),(909,3350845),(910,80273610948675),(912,38386042712949807095311728490096812174),(913,113812741693515),(915,3547457),(916,3187043),(917,19109822912281631034617071769791774734),(918,3187015),(919,428),(920,14942313105852063088706),(921,80273610948709),(922,15052993570294320398402),(923,711649014735487006),(926,827030392408698227366784393233),(927,481935743771099215),(928,1753174),(929,3481935),(930,3514703),(932,544997681681326127),(933,3187027),(935,3383639),(936,34760011924705551143452694),(937,623996742093032377856596467912),(938,2080587798),(939,3514711),(941,75264524556531677361733805),(942,1040450275608436851),(943,13825957966),(944,3514715),(945,7584022607),(946,1035908187906162790),(948,203417369329699),(950,508963938672181296),(951,8670902060383414247575),(953,1080944184179867760),(955,3449191),(956,3481959),(957,75264524642109965081100456),(958,4243215057748501389391),(962,3416427),(963,3481963),(965,14315123812294747291714),(967,118761684885575),(968,842260551895662620),(970,1117024663345430617),(971,103915594293390),(972,1657386792527921231),(974,1117019163908825222),(975,3449203),(976,596756014607177867081553363110),(977,66524816007216),(980,1116972981198831736),(985,1053922586415644778),(986,35737886384145),(987,132502963167313),(988,753744),(989,1121514518608420979),(990,132505044328562),(991,569508639874179046496250413171),(992,1288077325875011610),(993,720976),(994,8412584596256037658792),(996,1585352840405983320),(997,8855301933380122673182),(999,64685206127272410331078795),(1000,91280983714334314741415950),(1004,3948067152569081397327),(1006,1630431714076123171),(1011,623997044287575771271648575603),(1012,8892199941072236175528),(1015,623996742093032377856596476104),(1016,9150296712868308394014),(1018,684627416971264024),(1023,1135041810500395123),(1027,15052993574142812373017),(1028,9187564043222958579827),(1032,50032745373715),(1036,72845455256518530608226440),(1037,544997681681334297),(1040,1035945575932190859),(1041,69823436044572409723961478),(1046,1053968769125081187),(1047,579425459516324614718828396678),(1051,1540278906819895321),(1064,10604134430),(1069,819735405792378934),(1071,102264380407942),(1073,864778550032515136),(1075,517972787932479526),(1076,76171514195260711850270835),(1078,927821796849270862),(1079,12322933995829930942478),(1080,9150548929847785488473),(1082,80273610948698),(1083,569516195771272647961903939699),(1084,118761685672083),(1086,8486466157489234174016),(1087,1040432130981879961),(1088,10551947485560401289245),(1091,1121528813870080169),(1094,1053956675907190982),(1096,138550546104488),(1097,6715398548333900587023),(1099,63779392733266),(1100,139098019938438),(1101,963870386419859479),(1102,6174662673),(1103,69521130482871455388450832),(1104,7932964743439480709264),(1105,579424854020289055635369484460),(1106,1053956125547126926),(1107,16617155269953007911884985071055224838),(1108,1425454),(1111,463901001410535438),(1113,4464621021529241034769),(1116,819754099772031030),(1120,623997044324487282064853688491),(1130,616564870211096046638890344652),(1134,9150449851754554531870),(1142,1135044010798555251),(1146,2072690),(1150,8523238035801190350995),(1151,1035946125621125267),(1152,100617059360889),(1153,139104932921458),(1154,9150512907648506642489),(1155,9298244509318241714380),(1156,203424013377637),(1157,72845455409661261185933454),(1158,75264524642109966758838415),(1159,170976138706966),(1160,571996610354648598304380805254),(1161,134704335569011),(1162,1135039061318402192),(1163,9335169526511208890573),(1164,38823902697361039916030325054208784787661100802088),(1165,136901748514982),(1171,927840490828922958),(1175,409871001766641678),(1179,193522167382096),(1180,9150449851753615007760),(1184,64684246680382504472526987),(1188,4362567728),(1192,594282250333222840224126910603),(1195,69521167673662054769836182),(1196,1035926881885814886),(1197,1499200),(1198,1053941280395296874),(1200,517972787932512298),(1201,26391433527334),(1203,136347495669789),(1205,111829881547431942942285874),(1208,614090803558139176332473483398),(1212,1121499123834757255),(1215,43433863667734),(1218,6107537434),(1219,1441187618577784849),(1221,1639370194860736556),(1222,1504246261309063238),(1223,12322934004626561294410),(1224,12987624852546682282001),(1228,1612416773058781282),(1229,2629919),(1230,2398346971400487747601),(1231,1117019161626460249),(1232,43432789852177),(1233,1117024659184681049),(1234,932357836364963985),(1235,3449209),(1236,95662813470735),(1237,12987624852554333225052),(1238,1585315452715278367),(1239,105563586011200),(1240,113648177709826069249294392),(1241,12322888959833657188366),(1242,8412692695292820635790),(1243,15200662114419358572592),(1244,74962256293718162583183475),(1245,10552672604139849646127),(1246,75264524642109967430238414),(1247,1080990364070625361),(1248,1080950781651853342),(1249,16644530296),(1250,69520097640894297032425587),(1251,1932092074401251350),(1252,74962256293719262832951494),(1253,12987642871350889218192),(1254,8523422700980246069390),(1255,1085481323139833991),(1256,1116998273187889209),(1257,544997684231667760),(1258,8412670175645416308881),(1259,3547423),(1260,66527433523256),(1261,1058448728514674830),(1262,11142297321521979711530),(1263,1441214007528063023),(1264,131951865233501),(1265,837770147750289523),(1266,932341891634348167),(1267,114363101986887),(1268,193521630511121),(1270,1040433780786274419),(1271,9150666030035837517881),(1272,102265051635847),(1273,7637848342013284106256),(1275,968374535870169230),(1276,11437526296992653131814),(1277,1117024662808625240),(1278,1085481323408703627),(1279,118209782112370),(1280,1080966169512779823),(1281,11807033199947460124720),(1282,851280397144834163),(1283,1288059732078305294),(1284,1139543211440201929),(1286,1044962122311065775),(1287,50583642456090),(1288,136904768675993),(1289,1121528811319795827),(1290,193520154042445),(1291,963850593868234838),(1292,9297875165764312416302),(1293,3514721),(1294,118211594494102),(1295,517964540790104090),(1296,86322065752154),(1297,138548264124550),(1298,864771402066083904),(1299,1540340479806816278),(1300,1121528813870227632),(1301,3481903),(1302,34154552728566677006131222),(1303,3449175),(1304,1085494518957400233),(1305,2066283061724846432270),(1307,1117010367546597430),(1309,571993285550394749589646360710),(1310,14315123807345938333762),(1311,623997044324487282064853745838),(1312,7084265876919165763648),(1313,7158160941804285935750),(1314,842260551895662682),(1315,571996610391542082602971701303),(1316,842269348257251467),(1317,14430003350),(1318,8634112159971199967296),(1319,932341340804694166),(1320,1135035762783420430),(1321,3383631),(1322,4362534960),(1323,3416411),(1324,623968932149957641990610403354),(1325,69521204589671502015168627),(1326,1103481976277581939),(1327,1135041810433212531),(1328,1693419988129865753),(1330,517973337956999210),(1331,139104395731117),(1332,1035945575462789254),(1333,1080959577744744508),(1334,1040432130981970062),(1335,2170465435547780508135207559380998),(1336,62126769537041),(1337,70729761370768531268304922),(1338,1925306),(1339,15503745190),(1340,104580717400739001540280346),(1341,7932924192900087103622),(1342,8633787858466026315806),(1343,1441214007528095791),(1344,842269899086766219),(1345,932347939015483531),(1346,96723215973965195295293487),(1347,9334975834338937225364),(1348,972895731307700371),(1349,118211795427475),(1351,614090803521155593098198786095),(1352,463919145969901590),(1353,50029859676174),(1354,58830449360938),(1355,102816619421843),(1356,8855279415932480438384),(1357,1116992773347090480),(1358,138551350493232),(1359,3481969),(1360,131955691233424),(1361,927843785068339242),(1362,48384350666774),(1363,132502963200105),(1364,1035927975893524519),(1365,1135044010865754227),(1367,119311172780147),(1368,63779392602162),(1369,11807051246225968267311),(1370,13577938658613609168944),(1371,1058442130840871051),(1372,3416435),(1373,8633913992245169733770),(1374,1116998272919207993),(1375,12322934004626561294350),(1376,8892357580805304344770),(1377,96723216208178772049739824),(1378,13208332681418425950255),(1379,11878801464),(1380,1116999922856960055),(1381,62126769504303),(1382,96218677321870),(1383,1085481323139809415),(1384,1630433364417462346),(1385,70730646877534465519370282),(1386,684626314170916880),(1387,1080969473349263407),(1388,5906227217),(1389,932336942758183047),(1390,824250001945419890),(1391,118211594215559),(1392,1026942225639629000),(1393,936862535503962271),(1394,100617461899411),(1395,6107562013),(1396,9150670557827942711496),(1397,8412692695292820635663),(1398,193521630543889),(1399,8120885328),(1400,15772155968),(1401,16711876713),(1402,1288108112200589337),(1403,335),(1404,1914056233065988110),(1405,113812541137055),(1407,103371053648268698405306390),(1408,136349643145306),(1409,8486020247244350545962),(1410,8634008583782410600586),(1411,127007620407462),(1412,102265050619931),(1413,136345482371159),(1416,1040449725517127830),(1418,193522167308361),(1419,1035925232752582790),(1420,66497856869814173953056908),(1421,8486475169637500305608),(1422,932332544376094855),(1423,114363102478471),(1424,932356186828890247),(1425,193521630543951),(1426,13577312604387052888111),(1427,1035928531555958952),(1428,8486466158589753491595),(1429,13208413754460270772294),(1430,14161469587),(1431,136904701575337),(1432,1121523315976364201),(1434,1040455772629491847),(1435,1121530463808970968),(1436,972895730300936330),(1437,1080992019110232231),(1438,58034896418086111723847830),(1439,500915750973232424705161973518060919259202),(1440,76473745654659174557671600),(1441,1040450275608510671),(1442,1121528814205984976),(1443,76171514199765411928866988),(1444,103371643597287042329468950),(1445,11806425149669825175577),(1446,1777744),(1447,12618090910408166268998),(1448,7158129430352400441490),(1449,1666466560019808338),(1450,968387730009702535),(1451,1777756),(1453,2068998919981883390543564107759622),(1454,12766281934769792712730),(1455,100617059221639),(1456,901329760518984575619112189995),(1457,827042477460455760500823244872),(1462,1121523315976626377),(1464,1085495067505336465),(1465,8296332496021207130562548075782162),(1466,916177787583101432530488442964),(1467,193521630511183),(1468,118207567044679),(1469,13318999609771288756258),(1470,127008761258150),(1471,1040450275608019079),(1474,100615985520787),(1475,72846414644858892733243558),(1478,581901641568037319497951158406),(1479,118761684885527),(1480,1026919682631073959),(1482,8560329705972183711912),(1483,127005875232903),(1484,827009236169709322316370542671),(1487,1121523315976560841),(1489,8560329705974532849870),(1490,136905372664009),(1492,9187518998982964994201),(1493,139104932921525),(1494,30225064158939170161885194),(1497,1612416766616059942),(1498,108208048433055081739894822),(1500,136905372663977),(1503,1085497266461343889),(1504,106115422879917),(1507,8006819269330750095513),(1508,1044962122311327951),(1509,1747458235386396716),(1511,136903694917813),(1512,139104932790485),(1513,9187564041576375804108),(1514,9187564044322335940742),(1515,112443752355270242096283730),(1517,846849518089030855946956030024),(1520,1134993977180282895),(1521,64383048328715367900954771),(1522,8855432564711244300430),(1524,123616834470152191827386402),(1525,1288077325875011598),(1527,226506979254320),(1528,9298244509318241714379),(1529,9187564043225576104141),(1530,102265252978704),(1532,163424407602926079720237907974),(1533,28723126303),(1534,12765628834750780792858),(1540,1040449725315375251),(1545,12322906976431189925902),(1546,12618090910408166268950),(1547,1504264403250921486),(1548,7084265882965003411520),(1549,139104932790453),(1550,9335174027361385939125),(1551,1121528813870399686),(1553,1080977173152145472),(1555,136904768463029),(1556,96722588838731328396992572),(1557,103369872903525593663594566),(1558,116009685147786),(1559,972895730905047175),(1560,262473513392650549699564290058),(1563,1116992773347287094),(1564,102265252945936),(1565,70729872118832601561677962),(1566,8412683685340961161351),(1568,117269494144196338226946082),(1569,122407096840658888262115334),(1570,1639371844329545772),(1571,122105197422654854925770786),(1572,1121515067826962569),(1573,1085494517749383337),(1574,15772074038),(1575,131955220496465),(1576,1085463729074946190),(1577,932356186829086859),(1578,119311374639250),(1579,8486322025257252274310),(1581,8633913992795529773222),(1582,571997215260460432665081200814),(1583,1085463728604979342),(1584,1044962122311000233),(1585,936862535235526815),(1586,8634008583232654786698),(1587,6899902026121131114550),(1588,1040428282691272873),(1590,968388282986668167),(1591,15975704552955713871886),(1592,136904768684149),(1596,70428415436174596618125454),(1597,1950085030084952078),(1598,968374535332282392),(1600,873796744135131270),(1601,8634008580482332352650),(1602,8633913992245169840270),(1604,8486470663288824971398),(1605,9335174030110903435477),(1606,127005875363990),(1607,7158124910807975280774),(1608,87421577379930),(1609,968361341193633882),(1610,8523413684433464967302),(1611,968361341193633816),(1612,1040455773166624934),(1613,9187577558973267116213),(1614,69823804979453883109982342),(1616,968382784086392978),(1617,626472924402994984522079641788),(1621,8412692696942356586638),(1622,936862535705018507),(1623,29922832695026112912244742),(1625,8855486620552029077654),(1626,127008760782983),(1628,70730646913605591789731854),(1629,963870386017198219),(1630,873798944165191818),(1631,9298244509316563935374),(1632,1121528813870399654),(1633,128657693171850),(1634,12322906976431257542670),(1635,1035947225669755014),(1636,842269348727054478),(1637,886401642377635721902182555727),(1640,864774697379110967),(1643,12617969311018801094687),(1644,576949579437753854169768378502),(1645,7600923336362504347663),(1646,19948973322278186973741062),(1650,2072805),(1651,8412526042313250930856),(1652,56826413423925238221193362),(1654,864790096045736000),(1655,9298244509318241452204),(1657,842260551761551502),(1658,7261716727097430473952728799985743),(1660,886401642377635721902182293551),(1661,127008760971335),(1662,121510397894802),(1665,131955220938833),(1666,138548934844507),(1667,8634112154473641828406),(1668,102266662387880),(1669,1116978479696125980),(1670,136349643128921),(1671,824242854582894678),(1672,102265051127899),(1674,12322906976431257542726),(1677,7932942225441410998407),(1678,7932924197847889428614),(1679,968374537145409671),(1680,7932924197847889485967),(1681,968383331963191431),(1682,510083890325488161882828259462),(1683,623996742093032377854448730280),(1684,16912711773),(1685,136128400686889749762659555718424179056646),(1686,56826413423925238221193367),(1687,936862532618076299),(1688,6936818044362321772691),(1689,1044962120163614886),(1690,15053083657681976754216),(1691,8892141388779454971934),(1692,1121530463741853863),(1695,1294366),(1696,1932087675817869326),(1698,1121523315976298665),(1700,4746653366473609831164455358578822),(1702,626472924402904899882799308945),(1703,35737819283481),(1705,8486322008206566809616),(1706,136353804386393),(1707,74961333780837253702615104),(1708,614091105974070521880817033358),(1709,963883580156223566),(1710,9187564043223428407462),(1712,58639802126322834567553158),(1713,1053959970750283865),(1715,96768768655499),(1716,932345738851205255),(1717,136353804664921),(1718,963857189796782110),(1719,2031736),(1720,128104850071694),(1725,9298280541963685331113),(1726,842269899086880907),(1727,127557711364185),(1729,7158160953350030549130),(1730,119311374590104),(1731,596758131740044746872449204366),(1732,175926223011896),(1733,100954161428869262558674958),(1734,13208386729564038815782),(1739,1040455773166362759),(1740,7600900817820719300686),(1741,138555109851225),(1742,7158178974346951868550),(1743,96768767614991),(1744,9298244509314483322985),(1746,16175112368),(1747,1135033563759697991),(1749,8523413690482456576143),(1750,15705006186),(1751,138546183331923),(1753,9187577558970112794791),(1755,579425459516324627911827079302),(1757,136905372786883),(1758,1040450275608486038),(1761,1135043460975173737),(1762,127005875372207),(1763,297137347494716231541116469282),(1764,136905574195431),(1765,1085481323139948679),(1766,7158160955549053763722),(1769,100617462005907),(1770,1121523862846480534),(1772,8412584591307564245134),(1775,824246153319178382),(1777,7637776301465502171283),(1779,13355924648408021327914),(1780,106115355516952),(1781,9150427321111833264248),(1785,62871780364736984255660168),(1786,68915893012529460567990440),(1788,8486322025807343861928),(1791,124806650757288),(1792,74962256293718160435437736),(1793,8412557571359201657000),(1796,106115422871725),(1798,30225396227355194209665034),(1802,6899906541816393212043),(1803,1035937327380496551),(1806,8412557571358731853959),(1812,8120926288),(1814,7158178969948368552070),(1819,127005875388591),(1820,114363102224523),(1823,1040437628540108969),(1826,8671010152272834715817),(1827,1040449723704926367),(1831,1026919682631098536),(1833,702641815480746077),(1834,106115355582480),(1835,12483526749),(1837,136351925338201),(1839,8120893520),(1840,70729023428980979902242951),(1843,9150620988537844391975),(1844,1085495067438227601),(1845,11437373169657520111647),(1846,3367548648892260790728930442054176270729756678),(1850,1085463728873529489),(1854,837770148085809267),(1855,74962256293718159898493070),(1856,8855473083357954695207),(1857,1040445877024596103),(1859,932341891634380939),(1860,8523413693231168536719),(1864,792729753094307879),(1865,132504104697902),(1866,117570471175457090184601610),(1867,1085473625216540847),(1868,2064619),(1869,8597218666330316988586),(1870,112443752355270242096021554),(1871,891425031574052344718489354278),(1873,122406174417886809864421391),(1879,62126769537071),(1881,10552375358860546007062),(1882,1010267275345448851108805279782),(1883,487304290122605574901487157182466651111458),(1886,9150404801458388541468),(1887,6973711533059362496566),(1889,96768164479022),(1891,30225396222850494869291036),(1892,138554572406865),(1893,932341341543014539),(1894,1121528813870096557),(1895,1040445325121503367),(1897,1035907085978181711),(1900,10552465453942837600278),(1903,1121528812259319953),(1904,842269349196734606),(1906,79170877661263),(1911,8855473062466562695215),(1914,873798942822842502),(1915,7600923328665922953231),(1917,995410430440046736),(1918,1080949679992332315),(1923,963870381855465495),(1931,13208332681419566997542),(1932,6973711525362110013470),(1934,584378731421040985658298343599),(1935,1288072926217814033),(1936,9298244509318241558704),(1939,104580717310647218387673119),(1942,108203104088588605979025455),(1943,15052993573043099418649),(1946,1288131758478581774),(1948,1080963428250927248),(1949,927843788423290895),(1951,98967590600794),(1952,1040455771018895529),(1953,138552827387993),(1954,1117005967486820430),(1956,138555109343321),(1958,138552827641945),(1960,936862535235281035),(1961,1035911484024758359),(1962,118209782390931),(1964,75264672153005564112576664),(1966,1134992874111492123),(1967,138548934336539),(1970,12322785372643577421855),(1972,8117436682278578372756),(1974,1080981568514555993),(1976,117660227666009),(1978,72846414748457629229113520),(1979,963856092365529116),(1980,1134986274088935439),(1981,963857191877664907),(1982,11142090152090762821673),(1983,69521167655635011272597638),(1985,59822521210098784730594229708680224808),(1989,1121523864994111639),(1991,8523269560997508169866),(1992,932332544376094859),(1994,846779546229489707),(1995,864778549360853016),(2000,1053956125546889354),(2002,1040455772025577647),(2003,6899870504772298784910),(2004,8634008563437687357575),(2005,7932964730244871307328),(2007,15827824379233628250182),(2008,12765664862997775466522),(2009,9150638968851158327395),(2013,8560329705974331457736),(2014,75264524642109967228846280),(2017,936862535235395729),(2018,68915745429563624255717533),(2019,1288055334031802385),(2020,856725236946808882765188481050),(2022,15052993573043837698114),(2030,3408064),(2031,1966192),(2034,475403735097492709566803607574),(2035,1085494515534741673),(2040,12322780866295170981919),(2041,11437274089914821189654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee457789671061 0xa6454d88c68bff 0xdfc2fb8583062e 0xb1e53382c70d06) (w 0x3a722c1c2411d0d 0x1ad43d287831f06 0x185e19a83390dca 0x2b1c311845f15cd)) (q (w 0x1c1c3bb879f0c2e 0x217446888d7105a 0x17f4463881f11a6 0x1a042ba82c70cca) (w 0xc5c302868311ea 0x299c1bf85f704a6 0xdfe14e8eb6858f 0x79e0f3823f1bf1))) (q (q (w 0x17f64728ef71971 0x18662fa84770c45 0x1c6230dc49917b5 0x984114861f8602) (w 0x2c944ef8a7f0142 0x2a7c3b8872708ca 0x7ca32fcb770ed6 0x131425546879ae2)) (q (w 0xec42c08fba8d27 0x1ee405e869c8763 0xea61d488b0817b 0x1a5608e843712a9) (w 0x216a34fc2490ae9 0x15d23b5c1e51592 0x15fc1d8477593b6 0x2bc10982968aff)))) (q (q (q (w 0x1ebe1a487b48f5b 0x1ff622f83fb1a05 0x20da05ecd290179 0x244473f48038932) (w 0x1ecc205886c901b 0x5a40c08a451f62 0xf5c64146438c86 0x1c9c50148299bd6)) (q (w 0x38b42738cf30eb2 0x254c1dd83d70932 0x694089839d1906 0x334446244e79052) (w 0x1d466948a550ea2 0x10143a88d291fc9 0xb540d480d115c6 0x139c47b47518532))) (q (q (w 0x69408987510b5e 0x8c41dd818119e6 0x16542cd8c8f0532 0x2bec2a28297052a) (w 0x139e2ba8b35016a 0x1d4633e84fb1549 0x1d423acc9c70e5d 0x2d40c081a50226)) (q (w 0x19f23a8c5910776 0x29240c18cbb178e 0x16444e187510c06 0x139e2738575166a) (w 0x35f430e80d100d9 0x16043438fa118c6 0x2d42ba84e70b26 0x23f471644e78d12))))) (q (q (q (q (w 0xfc53685451b06 0x160605a8afb0422 0x320c1dd81bd09c9 0x1a24089866519e6) (w 0x2d40c081a5001a 0x6f62c0874109ce 0x1396767869f1669 0x10542278591120d)) (q (w 0x15d416a807904f6 0x32ec34481ad034e 0x35f45248183159a 0x13943018e2d0a8a) (w 0x2bec2738665037a 0x1e62c08741016a 0x6f652481af1975 0x113e1dd8f4d1549))) (q (q (w 0x44c6798741114a 0x180c0c081a50d12 0x1e42c081bd09ca 0xe3c1ad44e7816a) (w 0x69464084e70526 0x6f427286030302 0x2bec05a858100f2 0x84c3908fa680f3)) (q (w 0x139634485750016 0x54a273c6430349 0xa1c273819f1a62 0x6f42bf83db1722) (w 0x6bc15b806b0e82 0xe3c34484e50aea 0x12720cfc68300f2 0x1e40d781b11a06)))) (q (q (q (w 0x67c14a82090fd2 0x34c1ad419f8d06 0x15d41bd8ce71d2e 0x2bc03c81a10d12) (w 0xfda069c2bf1b4a 0x36940698df51c8a 0x15d440640d3857e 0x2bc4768e450412)) (q (w 0x339c6ff83b08343 0xd9406980790342 0x34e341819f071e 0xe420d0c6890ae9) (w 0x2bc0d083db0516 0x1a0c03c819f01a6 0x1e40d083da81a7 0x28620cfc0af0d06))) (q (q (w 0x1a24321835b05d2 0x1d0414680a9015e 0xc8c21b8cd08343 0x73c07c8113025a) (w 0x134427d8693123e 0x1adc54f8c270cf2 0x7d432187070d32 0xc44184830f0e82)) (q (w 0xade2de88c4837b 0xc2647c86e90e4e 0xd7434481bd058a 0x8442bf8b910342) (w 0x2a4051819f0412 0x34c3418079015e 0x2af4679876a833f 0x1c5414c8a9c8343)))))) (q (q (q (q (q (w 0xb9442d41bd86ba 0xc8c46142c583ea 0x1c1c4d386b70cda 0x19141d78fbb0b3a) (w 0xba407383150c8e 0x139c0d08113058a 0x7d434485750e82 0x1d9c2a641a18426)) (q (w 0x292465d81ad0d7e 0x288a0d0c7410342 0x2a92162ccf30266 0x1d041628d5519f6) (w 0xa5c12386890aea 0x24cc2058952858b 0x3f2456187a30b7e 0x295c0d2816914e6))) (q (q (w 0xdee37487270e16 0x1d041bd81130589 0x68414a82990d12 0x22446b88c608343) (w 0x6f434485750342 0x1a0c069819f00f2 0x6b40d480bc8343 0x1e414a8cc105aa)) (q (w 0x139a05ec5751a8a 0x20520dec2131492 0x23e4162c8c51fe6 0x58c28e82d486f7) (w 0xe3e6be8cbb035a 0xec67de89bd1749 0x1adc0e78cf30589 0x23e448f81f50e0e)))) (q (q (q (w 0x84c0de8113071e 0x1d042ba8d45017a 0x1a0c0d0868900f2 0x1c4a05ec19f01a6) (w 0x67c05e82110eea 0x1e6454868300f2 0x12fa05ec45f0f71 0x52c5af40d3867a)) (q (w 0x1ee20d0c48b033f 0x52c2a541bd83a2 0x11cc156861283a3 0x7ac6728890858b) (w 0x17620f5c1f103de 0x1ac45041ef8546 0xa8e258838883e3 0x206a1c7c0f11076))) (q (q (w 0x213c33c88530fe2 0x4f40358c7d107a 0x12fe1c784eb0992 0x3d42272c1f1071d) (w 0x1cdc27784e508fe 0x3c41c784eb185e 0x12bc428438f897e 0x11721c7c0f1071e)) (q (w 0xe3c257c11303fa 0xf745838708897f 0x2b2c46343dd8b0e 0x167417644e591b6) (w 0x1a45e8867b11b6 0x22a435f87930916 0xe8414b83dd0656 0x117c2758c2f00d6))))) (q (q (q (q (w 0x19ec1d342ed8992 0x26e21eecb3b0657 0x30bc17683dd0cf2 0x128c2ba84c909d6) (w 0x116c4ea847f08fa 0x105c0f8809b0742 0x26e0f584bf00ca 0x3bd20f8cb090ea9)) (q (w 0xe842758c2f0136 0x3554271409b81e2 0xfc4678707145e 0x123c089814f0012) (w 0x19ea0a7c09b01e2 0x11f443884c90b82 0x116c27189d508fe 0x89403d8a2f002e))) (q (q (w 0x256c24782f70e0e 0x1c740e2873303c2 0x7ac1d081e503c6 0xf760fe8c8e85db) (w 0xbb417b84c515d5 0x4e468783dd1152 0x3c41d08113029e 0x53e0f5809b071e)) (q (w 0x12c41d9856f1609 0x166c0ea802f095a 0x30b404d80f1029e 0x3b2c63c832a829f) (w 0x315400287cf14da 0x26c25684c9075e 0x53c02f806501e2 0x295c29788d085db)))) (q (q (q (w 0xcae26e8b090db2 0xd743ea899d118d 0x22a419581910366 0x101402c806305da) (w 0x3dec035848f0226 0x12b42658cfd071e 0x3c404d814f0546 0x33e06788a885db)) (q (w 0xbb40f881b318a6 0x53c7bd81130546 0x26e078838f0136 0x233a0a7c9ed1c01) (w 0x123c08982a30eb2 0xbb627780f10776 0x3cb43f2409b8136 0x23da195c7d30fc6))) (q (q (w 0xb6c20d438f95de 0xbc01b800508ba 0xecc258809b02ae 0x3a62017c0f1095a) (w 0x7f422d41578d02 0x11f6344885e87bb 0x3a1a25fc8a5052d 0x32742fd80ad114a)) (q (w 0x229462b44e78aea 0x139c10e80ad0a5f 0x327410e44e79672 0x82c36f89b88a8b) (w 0x6cc0f880350a8a 0x53444684e71542 0x26c0898b39006a 0x15d407889131a7e))))))) (q (q (q (q (q (q (w 0x13bc37c83b302ae 0x12fa01ac02f09d6 0x6cc26e41f1815a 0x22a439786bb1d66) (w 0x44c002814d03e2 0xd427780f11a7e 0x7c604d8157005e 0x7c420d8b2110bd)) (q (w 0x13bc37c83b301e2 0x7c60ab802f09d6 0xecc20d84af1a7d 0xbc27584ef0df2) (w 0x117c44644af82ae 0x13763418d290f72 0xc8c2ce867b1271 0x224c6a9832b036a))) (q (q (w 0xbdc03f84dd0366 0x1ba438387110eee 0x14105814d1152 0xd464c81f1095e) (w 0x1be448985750766 0x13ac04d80f10226 0x34fc0ab802f09de 0xf720f8c389006b)) (q (w 0x14bc454432b8226 0xbdc35d807b1d66 0x2f221eec0050e5e 0x2b433383ff0c7a) (w 0xe844ea83dd0b0e 0x275406781eb0946 0x55c08981f10656 0x13bc01a84a31a7e)))) (q (q (q (w 0x7ac04d83a1005e 0xbdc03d8fa0806b 0x7ac560832e8137 0x13bc089809a819f) (w 0xbc01a8d3f02ae 0xd62c288c6805f 0xa8c04dc8f511c1 0x12c401780f10292)) (q (w 0x7c601780f10292 0x5a151c74f08f1 0x117c151432b8f6a 0x355419784e30547) (w 0x123c089874102a6 0x342a1eec1f101e2 0xd7468685370322 0x1d9c6c485670aca))) (q (q (w 0x18c02c86bf0e3e 0x11dc26584c70836 0x7ac1d0845f1582 0x22a402f832a80c7) (w 0x17e631845b1f86 0x13bc0a380f100c6 0x2f4a031c02f07ba 0x13ac277805f08ee)) (q (w 0x18c01780f1028e 0xdc632405f83d6 0x17c0a98cbb0162 0x17e0f8802f01e2) (w 0x33c1cf84c517a5 0xe840a980b1006e 0x7ac0f8802f01e2 0x216c19d87f480c7))))) (q (q (q (q (w 0x13ac2778679042a 0x17c55e8063028e 0x17e0f8802f01e2 0x117c6ab818b11f1) (w 0x290427584ef08b6 0x17c01780f10882 0x20dc151832e80c7 0x18c3a081530a06)) (q (w 0x123c02f87fb115a 0xb6a02fc1f101e2 0x17c031c0f10962 0x33c0a3847c819f) (w 0xbc078805f082e 0x22a40ff8a2c80bf 0x325c301885b0eca 0x44c3b98fab1046))) (q (q (w 0x51c0f880f10742 0x23d2067c4eb005e 0xdec10ac0f102ca 0xa8e0898323157a) (w 0x3a044058b4b11dd 0x2312151c2a303fe 0x22fc5658abd042a 0x1c1c35b82a3115a)) (q (w 0x22a210ac6bf0e3e 0x7c410a82a398ae 0xbc06780ab028e 0xffc2468a3a842b) (w 0x17b40878bc9193a 0x7c407883a1042a 0x19401784eb028e 0x17c0678417082a)))) (q (q (q (w 0x7ac26289b480bf 0x43e1d984ac819f 0x12b4264867907b9 0x54c0588037019e) (w 0x7c401780f100be 0x43c031841a80bf 0x33e0f880f11976 0x22d440e853715d9)) (q (w 0x116a0f8c8bf0fa6 0x13bc01781a3017a 0x1be447a81ab1a52 0x17c06784eb09de) (w 0x14a45804215805e 0x343429b8d0a8657 0x117c33c832b0f86 0x6ac397876108b6))) (q (q (w 0xecc264841b0156 0x17c202848f042a 0x33c27784eb005e 0x17c20b847c80bf) (w 0xbc07880cf028e 0x17c09b806280bf 0x1bac2ff4063805e 0x2f40f58d290abe)) (q (w 0x1d5c1dd84e3111a 0x123c1d0872f0eb2 0x12c43a08113034e 0xbc02f8137021e) (w 0x117202fc06301e2 0xbc02f82ed0346 0x1ecc0ff8866805f 0x26d202fc85b0eca)))))) (q (q (q (q (q (w 0x18e0f584ed0a2a 0x2f616d85710ba5 0x258c374864118f5 0x205434a88c4819f) (w 0x43e0f583b881e3 0x26d210ac1eb1391 0x7ac00942ed83d6 0x3e0f5800e8027)) (q (w 0x14fa195c1eb0a35 0x7ac61e432f83d6 0xe860f589cc86f7 0x32aa0aac1eb02a9) (w 0x7ac56043b983d6 0xffe0f58ae087bb 0x380a20bc1eb1bb1 0x7ac70e447983d6))) (q (q (w 0x12360f58df488fb 0x393a0c2c1eb0309 0x7ac6c344a383d6 0x120e0f58482895b) (w 0x23520f9c1eb03e5 0x7ac7e244af83d6 0x131e0f589d4898b 0x2e42264c1eb1145)) (q (w 0x7ac3d044cb83d6 0x139e0f58c5c89bb 0x10ea0c4c1eb0311 0x7ac31c443b83d6) (w 0x13b60f585c289d7 0x3562277c1eb0f89 0x7ac194451583d6 0x7de0f581f68653)))) (q (q (q (w 0x8b21a6c1eb0699 0x34ac0b041eb83d6 0x246a116c42702be 0x295223ec1ed08fa) (w 0x1a0c464431b8636 0xbc6de451b923a 0x14fe1e7852f9686 0x1de434c454597e6)) (q (w 0x15fe059837a8adf 0x1ba22c0c1350659 0x25e425145bf8a76 0x5cc0cd447d88fa) (w 0x293454a45c3810e 0x123c27a45c78b8e 0x13d62c486350776 0x174e0cd899b0719))) (q (q (w 0x19bc331864b0b51 0x118623085648bb3 0x288a04ec09d0349 0x26a22f6c1470282) (w 0x1ec4368737191e 0x18f61e7867c8c73 0x31b2320c4a517c5 0x12dc271464388fe)) (q (w 0x1d9c7648566896f 0x11cc56a467b8d7e 0x1d9c33d82591eda 0x146c0de46878d7e) (w 0xa9c15587190a6e 0xf4c37b8740837b 0x6a469246958776 0x4fc0bb800d000e))))) (q (q (q (q (w 0x1f0c29b8c4e8d3f 0x27bc2c246df8d3a 0x1bae35f871f14fe 0x1bde49689051595) (w 0x230c45d846513a5 0x12ec48c47098542 0xce44fd84651646 0x2b2c18087090e92)) (q (w 0x1bac3978a1b0d32 0x1a9a384c3850dee 0x22628d808f0112 0x5ec6828bfd12f9) (w 0x253c344868302d2 0x3a52047c35d06b6 0x1c5628d836b009e 0x236c38a808f109d))) (q (q (w 0x31040448285046a 0x1e8c16b80dd05fa 0x26044f78323063e 0x257c44188bf1d02) (w 0x1c2c52b86f70e12 0x1a6451587070d6e 0x2d6a044c3850dd6 0x13fc02481710046)) (q (w 0x10dc17b87550eb2 0xc82047c51b0932 0x33745d681250852 0x149c54a85cd04b6) (w 0x1c2c3c2856b0c56 0x5cc38387770d6e 0x2342384c51b02e2 0x9fc454471d8932)))) (q (q (q (w 0x1c860d68d0284ff 0x71c0e68f1710f5 0x1d3e7a9893a839b 0x2b523a8c56f0b15) (w 0x127624e81bb08ce 0x24c23b5c501126d 0x140c2b3477595de 0x1e2a3e2c4670f43)) (q (w 0x1aec23185c31d2a 0x146c39787c30d3a 0x1e2c1f286848fd3 0x39f23fac51b0abe) (w 0x243c190480d9ba6 0x208e4f085629037 0x26e2414c1b91a05 0x16e2415c52f0a32))) (q (q (w 0x1f0a418cf650e8a 0x25da221caa50886 0x1afc3b348378ad6 0x214654c88da9093) (w 0x208a42bc21115b9 0x3e5414248659eda 0x1ba42c286bd06ba 0x102c5b08de690e3)) (q (w 0x221628d8a6e90f7 0xa356c51b0d59 0x146c35840038a36 0x1ace28d86b28d63) (w 0x14f2444c51b167d 0x146c1d2453d8a36 0x1cc628d8730874b 0x1cd2449c51b1479)))))))) (q (q (q (q (q (q (q (w 0x146c37347358a36 0x1a9e28d86a68dcf 0x2dca355c51b0d55 0x146c62148958a36) (w 0x228e28d8cdc9143 0x7e2181c51b0605 0x146c73641f98a36 0x232628d8ea2917b)) (q (w 0x17aa46ac51b1d29 0x146c29c45eb8a36 0x5d628d81748a73 0x92070c51b01c1) (w 0x146c79740258a36 0x130628d84c091fb 0x35a0b6c51b02d9 0x146c28840d78a36))) (q (q (w 0x241e28d8fcc8a23 0x89204ac51b0129 0x146c39542258a36 0x201e28d88068e57) (w 0x97a487c51b17f1 0x146c165425f8a36 0x1e2e28d878a8597 0x10f2453c51b114d)) (q (w 0x146c116443d8a36 0x22a474082e4845b 0x15840c442e5917e 0x146e7308c5a8313) (w 0x2c4210ec3810439 0x22a21c0c52f155e 0x278c16a491196be 0x3e2c6ea491380d6)))) (q (q (q (w 0x247614c89489233 0x1f4a48fc1290eb1 0x1f8a49bc8bf15da 0x25363f28d5310ce) (w 0x1cbc35d8fc70fa9 0xb7419249799152 0x2656089819c9327 0x16a2221cf4d0885)) (q (w 0x2954231830704ba 0x2bbc37e89d90aa2 0x1bf635388928b53 0x1a2e190868b05ba) (w 0x112a37fcaf70dfd 0x96c451499796f2 0x266e2058de70b9a 0xa0614f80830501))) (q (q (w 0x36324cec2111ab9 0x94374456f8ade 0x263434486369353 0x25141df846715ee) (w 0x1934483468991c2 0x48c26f8895136b 0x1cbc31584568247 0xcfc08e85550d42)) (q (w 0x198c3158320867f 0xb045c34457867a 0x27c62f45558422 0xdee0a5837a813f) (w 0xfb400d85350981 0x5840af85630ace 0x12438786d11436 0x46451983211036))))) (q (q (q (q (w 0x6c0b9822c8643 0x66450385630ace 0x1b4435d8a1b02c2 0x18ac371401b8232) (w 0xe9417081730a6a 0x1b2436587030d4e 0x7406c84c301fa 0xbfc0b0815f07e6)) (q (w 0xfac34580e081b3 0x159c0b980210a6a 0x1dc40cc8a070ac6 0x36436786d30dae) (w 0x2984337832305fe 0xc8400d87b10e1e 0x288a06cc50f0232 0x97c53240fd9132))) (q (q (w 0xefc6a0872e82bf 0x8b664688a882c3 0x2ddc18083ef1b8d 0x1c7c3b3838b071a) (w 0x28a41e78b3684bf 0x16bc4048b4685c3 0xf3c28e42ff9b76 0xfae6dd8a290643)) (q (w 0x127c39a84110d65 0x283c4c2852d003e 0x1d840b78a930eaa 0xb34625401f8e5e) (w 0x1c6c0ec8362859b 0x45c29a88fd114e 0x101c396889283b3 0x294c22584490792)))) (q (q (q (w 0xa9c0ec85650ece 0x45c0ad838d1b12 0x1c9c4eb85c3033a 0x1194386850d0a12) (w 0x16ac2f58798822f 0x97a0adc2ab054e 0x76630a861304c2 0x438f815b0716)) (q (w 0x1dfc0cd83c90dae 0x224c37385250e5a 0x11246628a150aca 0x1d1c3b8879b0896) (w 0x11942868509022e 0xd0417e8d888003 0x3714454411785be 0x2341e0844c82b7))) (q (q (w 0x362c627844a84bf 0xd8e24b8e2885bf 0x8c1f286a70f15 0x5c4292898d0892) (w 0x1aac09543ed8b86 0x224c283869c8257 0x1fa4283889287df 0x1cbc35d85c311aa)) (q (w 0x101e694869c87e7 0x14ba208c6ab0e71 0x13e2031c3a100c6 0x22a2226c4f7155e) (w 0x13ec29744979576 0x292c50e810e8983 0xa643118ad68987 0x17ae73a88a88b57)))))) (q (q (q (q (q (w 0x2f2147c28f1151 0x29c45440bd8ca6 0x194e16088a88c57 0x198e0898ff3192d) (w 0x239461189970ec5 0x26a2337c72f0e8a 0xee427c468b8542 0xf5c61d43b989ee)) (q (w 0x283a364c0051d06 0x2362365c755171e 0x1edc4ec46cf9b5a 0xeec33f46d38f86) (w 0x1d5233fc02f09e2 0x8c43346d782e2 0x14454a40218042 0x4a419246e3809e))) (q (q (w 0x88e1118f7c8dcf 0x1c0e09084df1129 0x22a2387c2b51151 0xef4454423f847e) (w 0x16662cc88a8877b 0x22ea38dcc1512a5 0x1d1e45888b50efa 0x22a23bfc3bb1f49)) (q (w 0x115c27144938926 0x115e4d386b7145e 0x10f65fd843d1f5d 0x12da271c6e30335) (w 0xf8c0118049084e 0x1d5417b869d0eae 0x251c3e1872f154a 0x147225bc43710e6)))) (q (q (q (w 0x1e2a3cdcdc91eb2 0x2d3c1f1861b0e5a 0x1cbc34e87c30eae 0x21043be88448c37) (w 0x248a3d8c8431096 0x28bc3dbc4371692 0x1d1e3a38707023a 0x22a2404cc511151)) (q (w 0x1440b044d389a6 0x13841cc80870336 0x28bc3a1864d08c6 0x1a743e1812713ae) (w 0x2a4437487070d32 0x115c38d4161877e 0x28bc57f8457945e 0x23741db884e88c7))) (q (q (w 0x1aca270c83d10a6 0x241c090871b824e 0x206e30d808f130a 0x79a44ac77d1dc9) (w 0x19341cc41e7856a 0x2c8c1df808d0eb2 0x1e54498888b12ca 0x1cbc3a286bf0ece)) (q (w 0x1d5402484ff0a02 0x1d8c4b742b585ee 0x26d459148999252 0x259423284df0e06) (w 0x1e5415a89311116 0x1cbc3a286bf0ece 0x191c44b42b58a02 0x220c21e894e8e07))))) (q (q (q (q (w 0x2fbc1cc479591e6 0x22c623787c2914f 0x23760e481c70509 0x1da44558129011d) (w 0x1d0424c870b1572 0xe661cc875891fb 0x22a24a3c1b300d9 0xb5c18f498d8526)) (q (w 0x269e5008282932f 0x1f52335c66b12c9 0x1a1422f84670aaa 0x44c646455591b2) (w 0x1dfc2aa49a98eaa 0x234447086810aea 0x141c04686fc8aab 0xa641f986d305ee))) (q (q (w 0x274446f8a55162a 0x22ac50a88d310ba 0x170c50d88c702e2 0xfca3bfc72f0d76) (w 0x234c46f88ab162a 0xfce3978a1b142a 0x1dfc34087dd0eaa 0x23842aa8fdd0f0a)) (q (w 0x1cf627d873c8aab 0x24ba2aac55511a1 0xbe4442877f804e 0x23646848aa30816) (w 0x17bc62585e50bee 0x238446984410c46 0xd8c14c829d08be 0x5c446988df004a)))) (q (q (q (w 0x11041b58ed9118e 0x237439787450d76 0x1af42aa88a90122 0x238447a88d10dd2) (w 0x155609e833086c7 0x2d3a2f7c3631199 0x233c39787571ad6 0x8447d28c990776)) (q (w 0x3dd4063827a925f 0x10f213dc47f07a6 0x9ec4dac8cf1ad6 0x231c46f82250faa) (w 0x22a451888d310ba 0x1a042ba85ef125e 0x13ec2e88f7484f7 0x161c47e852f0bf6))) (q (q (w 0x9ec34088cd0aea 0x233a13dc8e106c6 0x15547a243638982 0x15560e78c988983) (w 0x17be362847f0c7d 0x29b213dc27b11e9 0xec42f80ad114a 0x9ee13d88e08c7f)) (q (w 0x121e1e984870c7d 0x26a213dc27b11a1 0x1aec3a288a907da 0x1d8c39784750f72) (w 0x233446f88db08ca 0x18fe46888d310ba 0x24be1b589a91151 0x6f231fc27b0c7d))))))) (q (q (q (q (q (q (w 0xfcc2c286a105b2 0x274446d85070f46 0xeac46688df1156 0x1aba4dec8d310ba) (w 0x9ec4de46af91aa 0x26da31fc8d10c7e 0x35a46ac2ad08e6 0x18c3fc83731cb6)) (q (w 0xbdc047807b119e 0x217446984410b0e 0x1c9c39786bb0da2 0x1a2c11640638dd2) (w 0x5cc0318113032a 0x233a031c85d11a6 0x1ec04283a11036 0x1d540cd88a90226))) (q (q (w 0x1cbc35d80631352 0x217446984410b0e 0x13ec2978d6a80c7 0x18e03188da81af) (w 0x8446e2806d1cf9 0x234c3ea82251152 0x18c46846d190ba 0x233a031c63f04f6)) (q (w 0x26a627d85010a5e 0x9ec46d49bd876e 0x237c4e883b69387 0x23f429784fb138f) (w 0x18c31f84410b0e 0x35c4e349c99386 0xcf41b183b6939b 0x254c4a788b501a6)))) (q (q (q (w 0x18c31f827b1392 0x1e3c68a4063918e 0x275c3a283ec81a7 0x1ba439787630f72) (w 0x234c42e8465125e 0x4f46464363919a 0x11d468688cf1152 0x254c491876315de)) (q (w 0x6f21b1c363189e 0x1614350850705fa 0x234c3b183f30f46 0x274445588df10ba) (w 0x233413d89c306c6 0x95c2e7436391a2 0x1ca435a86070ada 0x224c39a83031852))) (q (q (w 0x14cc39387ab0f0a 0xd0c1a3846b08de 0x1a7437486bf1fba 0x35c46c83b70f86) (w 0x232c469885d11be 0x9ec46d82db0b0e 0x1842031c36300c6 0x234206bc5790af6)) (q (w 0x273446d406380c6 0xd1e35a89068607 0x18c1b1827b0605 0x1d1439e4063918e) (w 0x1ba439787c313ae 0x3bd426a880084f7 0x233a181c349101a 0xd8e49885010982))))) (q (q (q (q (w 0x39f44f181ed12a1 0x8441b183b70606 0x11d2181c931125a 0x53c454436388ca) (w 0x11ae048868a829f 0x130653680651575 0x236a13dc46704f5 0x237c1b1c8cd06c6)) (q (w 0x15e42bd879889ab 0x8444068ef48adb 0x676092819c8b9f 0x18fe0e3827d1105) (w 0x1f54040849b1341 0x126e3978745119a 0x233228ac5151151 0x1e22394c8d11e4e))) (q (q (w 0x21ec40880190d4e 0x285420585c3030e 0x237c46c88ab105a 0x1d9c468885d119a) (w 0x1cf639786bb0d7e 0x2b4a3c7c19f030d 0x1e1439e47999606 0x181403186811fba)) (q (w 0x1cbc3b087288e7b 0x1a8412a8ec68e53 0x1e8c2de83950b4e 0x274446b882d07e6) (w 0x217446688df11b2 0x1c7c18b88d111a6 0x1e1438387770d7e 0x1ca40c780631fba)))) (q (q (q (w 0x1cc429c84608d43 0x11861af81df0d6a 0x1c6432582fd0c61 0x1cf434086a08e53) (w 0xf7c48b841a8e7b 0x1f5423f8643139e 0x1401d88a9044a 0x237c42e88d3030e)) (q (w 0x395c00f881e8c87 0x2036468885d11a6 0x142c406818f0e51 0xa6412e86d30a0e) (w 0x27443d185a70b7a 0x234c39e86431156 0x20b446b88d910ba 0x1ddc46f86e90e4e))) (q (q (w 0x18c34087070f3e 0x1ca61bd81868c87 0x26d239ece911151 0x203646f885d11a6) (w 0x26c4283864b0379 0x27444e387a30b7a 0x21ac21e49179156 0x140462787950ec6)) (q (w 0x1e7c467890915de 0x14d439a47958e0e 0x2c5428388888a6b 0x15b423287631646) (w 0x1e3c1b188a89113 0x190c03188df0f2a 0x1a0435088aa86c7 0x2034468436386c6)))))) (q (q (q (q (q (w 0x18c321848b03a2 0x245c468436386c6 0x234c42e88df11b6 0x1a8635f87ab0e3e) (w 0x11420288110129 0x110413a8fa108ba 0xd8c350445d80f6 0x22a21b1c0630c86)) (q (w 0x1a243f644bf897e 0xd8e1b188e08c87 0x183e21085e70c1d 0x311428387310f19) (w 0x1ee434e842107d2 0xd8e1b188c687d3 0x116a210c2971151 0x6cc3fc46a187ba))) (q (q (w 0x52e0a581868f1f 0x2ba21b1c3630135 0x61c3b58acf08be 0x15fe2bf88a88ed7) (w 0x2efa01dc03b1151 0x2d3433e47958582 0x245e2d7845f101b 0x17c433e832b0381)) (q (w 0x16bc0c98917168a 0xc8248bc3631b76 0xc866dd8b450be2 0x19f408d832b0ff1) (w 0x17c446788a91db2 0xfec5a283210582 0x1cbc35d85af1b76 0x120c289851c8237)))) (q (q (q (w 0x18ba160c3631b76 0x1e7c59b86470e3a 0xe8c2b48b4d0e0e 0x46c22f82c1119e) (w 0x46e1b185af122e 0x16bc0c98a110381 0x46c2ba83b106c6 0x2eac27642c186c6)) (q (w 0xb362d7826d059a 0x120c1d185131915 0xb366dd85af059a 0x46c2ba82c10ce2) (w 0x43a08dc09b06c6 0x1a143ed42c18cb2 0x185415685210fbe 0x1be41dd86bf0f26))) (q (q (w 0x126c3e143218b3a 0x19e432c83208747 0x236c1d188cf06c6 0x46c68186810cfa) (w 0x2374012432186c6 0x2d3419043a38d7a 0xc86470811b1a06 0x126e46d84651199)) (q (w 0x84473e45218236 0x3fa30acc1b0ad3 0x432f40ff8422 0x234c42e88db0ff2) (w 0x161c332870d0122 0x23440488ba909b2 0x1db435a85348003 0x143428483450682))))) (q (q (q (q (w 0x28435182a104a6 0x24b44358801124e 0x2cbc0008923124a 0x22a45798ba91836) (w 0xe8a000cc1b0ad2 0xa8405085791e76 0x64c4d6877111b6 0x407f88a909f6)) (q (w 0x137c7b288cc8003 0x1aec76c87450f86 0x1852050c8cf0e5e 0x405088a901fe) (w 0x66408c878e8003 0x1aec3a28d1107da 0x22ac1d5872f0f72 0x4469885d11a2))) (q (q (w 0x46c1b183210a42 0xaac1c64001919a 0x26c00088e08143 0x28619c80a08003) (w 0x3fc207fc08d0339 0x1bc4353823b0782 0x173443d825b0f12 0x2a543c28a150b86)) (q (w 0x20443b386bb0e8a 0x1afc397840b1fba 0x235c466882d11b2 0x2384302868110ba) (w 0x46e46880010136 0xf0440885c30d4d 0x1ee420586bb0fea 0x236439787c30d0a)))) (q (q (q (w 0x217446b88cd0936 0x453a819d91a6 0x13ca000c8d10236 0x28a417083cf14be) (w 0x1a042ba83b08237 0x96e2ce856e8477 0x582155c5171749 0x21bc17b4161920e)) (q (w 0x19d2170c72f0e8a 0x15d4166432187f2 0x7644a442cd8d02 0x2d4a0ecc6bf0f26) (w 0xd0658d8679091e 0x1acc3ea88071bd1 0x217446986d71e3e 0xd1639786bb0b86))) (q (q (w 0x2dfc1bb80eb02c9 0x13ec1e88b2f09e6 0x4643f488cf0ff2 0x3fc1a281130252) (w 0x234c42e88d1119a 0xd1604d872f0d76 0x1b5c353878b07dd 0x285407f85c307e6)) (q (w 0x237c46888cd162a 0x1aec1a288d310ba 0x1ac35f872f0ece 0xd1403588aa868b) (w 0xdde2198190868b 0x5cc29984710df9 0x47c05388d10faa 0x1c1c3cf8769024a))))))))) (q (q (q (q (q (q (q (q (w 0x1a742138b11091e 0x1cbc35d819b0f86 0x13ec08983a100f6 0xd1409488cf0a5e) (w 0xe8c0db80b68747 0x1eac35d866b1e6a 0x152c35f872f001a 0x14bc27d81930702)) (q (w 0x4a446783a100f6 0x155205bc3450226 0x174422d43a183aa 0x14bc1e984fb0747) (w 0xbdc03d83a287db 0x14bc27d83d30747 0x1a541d143ef868a 0x2dc1f783451ad6))) (q (q (w 0x14bc28c87f8816f 0xfbe0948119119e 0x1ec1f688fd11a1 0x161c03583ef05ee) (w 0x2de05b83450882 0x161c29785130ccd 0x2dc4554345873a 0x151205bc09b00d6)) (q (w 0x12e425043ed9b76 0x178a1f7c6350c62 0x297c33c43f38a0e 0xfe65e784f317a2) (w 0x2992213c50b1161 0x29c4854471954e 0xeec1dc40a788fe 0xbdc6cf83248773)))) (q (q (q (w 0x14e2250c7070d6e 0x2c8c0ba844b07ca 0x23340ce849b0756 0x1d1435f876711a6) (w 0x1acc0ca88db0e5e 0x1b8c455811f024a 0x112e42e88d9105a 0x93c6c683e70789)) (q (w 0x2a5226fc8d911ae 0x1c2429381dd1146 0xc74318863507de 0x1ce4225844109be) (w 0x47c00186ab0e9a 0x21744698129024a 0x1e7c3bb88ab11ae 0x236441686e30e0e))) (q (q (w 0x67413888e083bb 0x142c5eb419d816e 0x2bb429185330f16 0x1e9c04a86a713d2) (w 0x110446888a10dae 0x77417b8021033a 0x2174469882d0dc6 0x1afc3b388d911ae)) (q (w 0x2dc03587070f3e 0x67604d827511b6 0x1fe446682f11ca9 0x22ac0ce87550232) (w 0xee412741dd80d6 0x2994358837885e3 0x105c11a804505f2 0x7ec14a82971576))))) (q (q (q (q (w 0x234c0ee82f103ea 0x236c46c88d710ba 0x1d5408f81250226 0x1ec45587c1119e) (w 0x1cbc35d819d0336 0x67604d80b700d6 0x49408f84110789 0xb6444241dd8252)) (q (w 0xbdc192808b05ba 0x1fe20fdc7070d6e 0x4a408c88cf1422 0x168c46f815f03f6) (w 0x94412780610b3a 0x1ddc46c885d11a6 0x1ac45581ff0e0e 0x37a214bc0b711ae))) (q (q (w 0x235c0f787d50232 0x22a403588ab016e 0x3820f7c8db033a 0xc8c045808505f6) (w 0x7bc3aa82f7064a 0x67445481ff052e 0x1c1c35b88ab11ae 0x38646d80b700d6)) (q (w 0x39a40ee817312f1 0x1ac455885d0882 0x1cac2af8cc4833b 0x6744668f3b0fd2) (w 0x236442e88d30326 0x9d4070872f0e8a 0x7fc12783e70b3a 0x1ddc12888d71156)))) (q (q (q (w 0x2dc04d806b0e0e 0x7743718978833b 0x236442e84411cd2 0xf9c2ce8275105a) (w 0x235c45581ff049e 0x1ac383877704a2 0x14e444e41ef816e 0x5d43598701055e)) (q (w 0x1b8c11b8715044e 0x3cec1b586fb115e 0xf9c0ce81ef119a 0xe140ff8251049e) (w 0x235c42e88d30326 0x1814383877711b2 0x2dc04d882d01c2 0x1ac455811f024a))) (q (q (w 0x316c16388e082eb 0x14e402986b2833b 0x17943dc8a650b9a 0x1674312862108be) (w 0x7d41278d8d07ce 0xafc0da881f033a 0x47c3fc81751152 0x217446981250232)) (q (w 0x1ddc46c88ab11ae 0x1ac38587850e0e 0x2dc04d882d01c2 0x167473487d480a7) (w 0x1ac1288f3b00fe 0x36320bac0b70326 0xa4c0fa823508e2 0x5d445482bf052a)))))) (q (q (q (q (q (w 0x26c02982f700f6 0x1c1c3bb88d911ae 0x1bd2029c0e1016e 0x22bc02782550d62) (w 0x47c09281950df6 0x66c0288c16809f 0x19fc1fc4051810e 0x14e53a8052810f)) (q (w 0x24e04986ab0d85 0x1d8a05bc1ff12e9 0x396c1d540e18a02 0x14043b1898282eb) (w 0x2f5a0cec9331312 0x7be3328321091e 0x191c44b80d316e9 0xe943a587a503de))) (q (q (w 0x108c1a083e11126 0x126c59184fb0976 0x234c46d882d0756 0x1e7c3978a1b0e8a) (w 0x136438587850e0e 0x103c010839881a7 0x2c8c27f81230c9a 0x126c1df898f157e)) (q (w 0x234c46b88db0756 0x7343978a1b0e8a 0x2d8a091c7070eee 0x9320e6c7f50e5a) (w 0x14c41d41ef9cb6 0xa4e3e4882280a7 0xa5627d852f133d 0x236c72b8aed0fa9)))) (q (q (q (w 0x6c43978a1b052f 0x2552157c0530356 0x356a178c8151006 0x7ba0ddc1bb093a) (w 0x6ac0d782af0ac2 0x2b62029c8e100a6 0xabe3ea88cd1cb6 0x22a217dc505067d)) (q (w 0x7544b842bd857a 0x81e10388a8863b 0x22a210bc275042d 0x924454424b8496) (w 0x83e10788a88493 0x22a2059c0b31151 0x2bc45442138426 0x2ee13a80ba815f))) (q (q (w 0x22a2148c2911151 0xafc45442bb8576 0xb4613a82d0857f 0x22a2123c2471151) (w 0x2a445442118422 0x28e05188a88153 0x22a2146c28d1151 0x2b4454428b8516)) (q (w 0x2d605a88a8815b 0x22a2144c2891151 0x82445440998132 0xae615c88a88413) (w 0x22a2159c2b31151 0xac44544287850e 0xb4e13a82d28563 0x22a2120c2411151))))) (q (q (q (q (w 0x9d410c43219506 0xcfe3e788a88433 0x22a21a0c7971151 0x2adc4544379934a) (w 0xe6656688a8870b 0x1efa1d2c2751729 0x320c45443b984ea 0xf8664788a8877f)) (q (w 0x32721f7c2751929 0x2bec45443f984ea 0x105e63488a8881f 0x22a2225ccc91151) (w 0x2d4445444719a6e 0x137e4ed88a8893b 0x22a2282cd1f1151 0x382445445099ace))) (q (q (w 0x145e52788a88a1b 0x2f52290cdcd1151 0x37cc454452384ea 0x14ce6be88a88a4f) (w 0x22a229aca6d1151 0x35c445445459b66 0x123624688a88aab 0x22a22afc82f1151)) (q (w 0x2834454456199b2 0x174672388a88ad3 0x2c9a28dc51b1151 0x9d43bd45e384ea) (w 0x188677088a88c2b 0x22a2312c2751e71 0x9d44e2464d9c02 0x197e78e88a88cb3)))) (q (q (q (w 0x22a2333c27510ed 0x15cc454467598a6 0x1a8e6f188a88ae7 0x22a2223c4471151) (w 0x292445446698cd2 0x1b0e13a8b168d57 0x22a2378c275147d 0x358445446f5967a)) (q (w 0x1c266a288a88e03 0x22a2386cd971151 0x3a6c45444ad895a 0x1cb613a8e168e2b) (w 0x22a20f9c1f31151 0x9d421c44c5898a 0x1ce67f388a88873 0x22a23a5cecf1151))) (q (q (w 0x16c454437d86fa 0x1d3674388a880b7 0x22a2264c4c91151 0x1374454476d9c6e) (w 0x139e13a84e689bb 0x22a23b7c76f1151 0x2e3445447719502 0x1e2613a8a6a8ef7)) (q (w 0x22a210ec2750439 0x9d411545dd8bba 0x13ae13a84ea8457 0xc122cbc5971151) (w 0x13bc454430584ea 0x1a3e34788a889df 0x22a2389c7131151 0x2794454420b8416))))))) (q (q (q (q (q (q (w 0x75e13a81d68f1f 0x22a21a6c34d1151 0xb9c45442438486 0x1e5e13a87d085cf) (w 0x22a23d2c9011151 0x11a445447bf9c5a 0x1f3e73f88a888d3 0x22a20f5c1eb1151)) (q (w 0x291c45447d1966a 0x79e0f388a88fd3 0x22a22c1c5831151 0x1eb445447f59182) (w 0x180e30188a88f5b 0x22a2201c4031151 0x316c4544803990a 0x1a7e13a869e9047))) (q (q (w 0x22a2417c8571151 0x9d417248579226 0x21be4ce88a885cb 0x22a243bc87f1151) (w 0x27c454487b9c7e 0x6860d088a8813f 0x22a213ac2750bdd 0x128445440a7814e)) (q (w 0x17be4f188a88943 0x22a222ec45d1151 0x173c45444c18982 0x121e24388a88b9f) (w 0x22a2181c3031151 0x1e54454419f833e 0xb0616086788f2b 0xd8c41d487f8b6a)))) (q (q (q (w 0x30e472d489380a6 0x235c35f865111aa 0x274446388df11b6 0x252244ec053062e) (w 0x14c46348a986ba 0x23060298af09163 0x14c47ec0011075 0x4740d687f89203)) (q (w 0x3b0c3ea81f50646 0x1c4452a8299055a 0xf3c160411d8dd2 0x15dc31842c18f76) (w 0x7fc3a845778afa 0xab405187d48ea3 0x31c208eca55023a 0x123c2c68ab10b3a))) (q (q (w 0x44c27b84f30776 0x1ddc3748711064a 0x197c311490b8e0e 0x104e2f884770826) (w 0x231a053c653014d 0x13822f8c05311fa 0x186a270c8530a02 0x23dc474865f8a02)) (q (w 0x5d44598c3891fb 0x14c46388df138e 0x23920bac49b11b6 0x38647b88f301c2) (w 0x19f2459c47f1f85 0x2cba43fc32b10fe 0x18422dbc5b71746 0x1c7444b46118542))))) (q (q (q (q (w 0x126c15081d88e3b 0x217446388db119a 0x3cfc1958bce9227 0xcac33c4917900a) (w 0x24be0d687ec924f 0x6a489c0531225 0x13ec28c87f90676 0x14c46388d310ba)) (q (w 0xd40de8a548037 0x225c18c82d9092a 0xeec32388670c62 0xecc00d86f90cf2) (w 0x1c1c3cf872f0582 0x235c46588d310ba 0x231c53a88d9105a 0x6e46888db00a6))) (q (q (w 0x8445087a70c9d 0x1f0416c8cd7097a 0x25ac24c871d17d6 0x1ba44eb801b0e82) (w 0x1c1c3cf872f0eae 0x20b446b885d0cca 0x23844688a7511b2 0x6e2f888931076)) (q (w 0x233409180d30e81 0x180201aca7511b2 0x181c4a48a5515ce 0xeec2f485890c12) (w 0x1a3c11a88a514ca 0xc5c01a80b511a2 0x234c42e87070eee 0x227446c882d11ae)))) (q (q (q (w 0x1c7c46d80a10036 0x14c4638a750d7e 0x24ac444896c8037 0x1e4c3b3897712f6) (w 0x20dc4b740358d7e 0x182c454869681a7 0x12c5fe84490a62 0x127c32382cb0dc6)) (q (w 0x1d1431a86310972 0x1c1c3cf872f0ec2 0x179c2f485e5072a 0x1c2c3c2840b0b9a) (w 0x21cc1ca886a8247 0xb7413342cb8392 0x84133c8850dca 0xcd44d3827d04ae))) (q (q (w 0x7fc2cf85a314fe 0x236446388db09ca 0x234c46b882d04a2 0x1c7c18b805310ba) (w 0x1ddc37486bd0d7e 0x6c53a87070f3e 0x1d044dc81748037 0x18c4e8883b023a)) (q (w 0x29d42ba831700a6 0x18e46d88b10036 0x20ac1a28af50ff1 0x6c2ba883b0be2) (w 0x5d653a86e913ae 0x233424d8b790d09 0x1fa40f582710756 0x22c42ba8b6d02ea)))))) (q (q (q (q (q (w 0x18c00d8a7511b2 0x1104047827082eb 0x161c41d85f10252 0x7ae3a0885d0036) (w 0xa5c294840506f1 0x76214bc1a71cae 0x233424d890717d2 0x21fc20f82970756)) (q (w 0xcec13887f90932 0x1d040f5811d066a 0x22c400d858702ea 0x1cbc3b086bf0ece) (w 0x236c46588d310ba 0x18e47080630cca 0x1ad208ec1c90c7d 0x241c60d8b2f0922))) (q (q (w 0x1d04468861b09f6 0x161c489844109ce 0x107c1d988d310ba 0x277c4e888cb10fe) (w 0x231c35f871f11b6 0xcd43fc88e100a6 0x2844ef87491696 0xc5c02988c711b6)) (q (w 0x1afc38f801b0aea 0x238447a8a7500c6 0x18e1e6810e8037 0x14e439a846d0f71) (w 0x1f5440f82a90d6a 0x27e40d681a705b2 0x7d472d85070a16 0xa6412e88230da6)))) (q (q (q (w 0x1e8c2c2871f0e22 0x22c416386bf0dd2 0x234c42e8a750036 0x20ec18b89d111be) (w 0x5d647a805306c6 0x5d43da8bf51125 0x29920f5c8b1067a 0x9c29c888507d2)) (q (w 0x37416c86b50b4a 0x20b440f8251049e 0x27e442e88d311b2 0xc5c46b81ff0646) (w 0xcf400d860514ea 0x1c1c3bb86e90e22 0xa7414d870b0f0a 0x118440f42518f46))) (q (q (w 0x26a4466885d11a6 0x94436985070a16 0x286c19e858503d6 0xa6400d80530b72) (w 0x5d43d1829d0536 0x5d646f88f51162 0x196c34b85f5095d 0x14c42698d0906e2)) (q (w 0x13ec3e1869d08be 0x29d402984410726 0x17c400d8175058e 0x94616c871883d7) (w 0x7d410d831f043e 0xa6412e88230a36 0x29d418b858514aa 0x231c469885d058e))))) (q (q (q (q (w 0x1ba4388801b00a6 0x69c3fc833b11ea 0x63c02988c703d6 0x1a5409483a283d7) (w 0xe4c1f684fb0e82 0x6c41d80010882 0x602988c702ea 0xeec1f585cb0e81)) (q (w 0x1cbc2c982990eae 0x23d43fc85751a9e 0x7ac2d78001034e 0x14c463817514ea) (w 0x13ec12640018036 0x2404220839303d7 0x400d8053118e 0x2dec2d6429782ea))) (q (q (w 0x363410f83e70633 0x146c0fa821b049e 0xd841af82991046 0xb1c302858514aa) (w 0x2364469885d0cca 0x1ddc46b8053118e 0x5d453a88f50e0e 0x1f5210dc3170036)) (q (w 0xd840d68949054a 0x86c19d86170ff2 0x1e7c47a882d052e 0x29d446b87070eee) (w 0x21740ba86650c0a 0x6c02988c711a6 0x2cda10dc001103e 0x1c2427d8d090cb6)))) (q (q (q (w 0x86c47a8575049a 0x6c1638a750002 0xa74128400182ea 0x161452a831f04ba) (w 0x277210dc6e90e22 0xdfa128c2370536 0x161452a821b06be 0x6c302882d0c2e)) (q (w 0x7fc469885d0cca 0x944383879f0eee 0x235c0ba86e90d7a 0x29d446c8053118e) (w 0xf3c259421b91ea 0x75c2fa8b2f10fe 0x75e2d7822b0c2a 0x16bc0eb85751205))) (q (q (w 0xc5c46580010436 0x23840ba801b14ea 0x275c03e84e28003 0x1c3c3ad401b8dd2) (w 0xeec5d98bf080fb 0x5d61ee86a108b2 0x7560ea81cf1981 0x180a10dc0011155)) (q (w 0x8ae28b81771222 0x145c11589f10915 0x20ec2b9821b0ede 0x94602983630d02) (w 0x8aa14bc03b0915 0xa5c10d422b8806 0x4e43bd425184a2 0x20f44de87f1045a)))))))) (q (q (q (q (q (q (w 0x20e44278853107e 0x94402983630002 0xa5e0008c4c8273 0xa5c163c76f0459) (w 0x22d209cc2510272 0x22dc3a08a370c36 0x4e42ba814f1372 0x9442c384410002)) (q (w 0x2bbc17389c08273 0x20e44298487119e 0xd8c128813905b6 0x23120a7c00100a6) (w 0xa5e000813911ea 0xe2c3928a1b0acd 0x2a84088819106ba 0x3440e18be500da))) (q (q (w 0x38e414c8d5508be 0x3b0c0a4813500ae 0x14d424b88030982 0x8440a1882f045a) (w 0xb6c0a780b5052e 0x15e02982510272 0xeec12781f51cf9 0x18ac0e04111873e)) (q (w 0x14c16080cb0222 0x86c08588cb14ea 0x151473e411180ae 0x233c24c862f0c8e) (w 0x9c4085882d0222 0x15c383879f0436 0x149a088c8e114ea 0x70c15984c700ea)))) (q (q (q (w 0x1eec11583b30086 0x14c0a482c10196 0x42c0f9840f0012 0x10da021c5ef016a) (w 0x158408981351afe 0x1aa441080650a2e 0x9c402188cf0abe 0x29d447080b50012)) (q (w 0x10e10d80570222 0x26a088c5830991 0x1b4441d40438086 0x173a09cc62b00a6) (w 0x84453b85350496 0x53c05685ce829f 0x86c1088a770012 0x215a0e0c0570086))) (q (q (w 0x3b0c1208e3901a2 0x84429a822b892e 0x86c0a181c10272 0x53c11541398086) (w 0x86c00482110a6a 0x15c0218139016a 0x14fc1d683448087 0x10e021809a80af)) (q (w 0x43a09ccdb71f41 0x53e15583cf179e 0xaac1e78a89021d 0x19f4267810e8383) (w 0x175c2b0847b0cee 0x12b40a786a90bc2 0x8ae2098009073a 0x1984119810302cd))))) (q (q (q (q (w 0x19e4572812f1556 0xcbc65141038656 0x117c12684af06e2 0x17bc53a88cb0f86) (w 0x14c1c98a0909f6 0x10c10d88930882 0x15845d584ca825f 0x331c03284bf1012)) (q (w 0x10c01d86a90272 0x10547aa8a7a80cb 0x1f422c86b903e6 0x6242898477073e) (w 0x19601d804300ca 0x4be53a812f0ce1 0x86c340803b074d 0x1940c5418991c2))) (q (q (w 0x6242f7822b0ce2 0x110409780b5081e 0x442032c21b0086 0x10c334800f0e1e) (w 0x4e44ff83e08223 0x129c05e412f873a 0x1f42698012817b 0x5417780bd07ba)) (q (w 0x44442f82db0212 0x224c00482db0212 0x1f610d804300ca 0x1b34201837d0385) (w 0x2f605a814913ee 0x1ef40178649021d 0x20843548517082a 0x15c40978111017a)))) (q (q (q (w 0x10c02982db0076 0x19403e840f016a 0xb1c449403b8436 0xcfa032c03b0436) (w 0x224a03ec5090c3a 0x2df403e8497016a 0x1942ba85691932 0x86c01d82110086)) (q (w 0x15d438785f280cb 0x21bc2f78cc109da 0xec108804300ca 0x86c01d834d0436) (w 0x6a44f8403b8086 0xee2021c145013a 0x5244fb832d01e6 0x235461c837280cb))) (q (q (w 0x1afc46d88df1596 0x1f601d88931162 0x86a05ec1ad0fed 0xa7c29d41098f3a) (w 0x1dac4168ad08223 0x23643978a1b11ea 0x2bbc22f8b1f080a 0x2c446f8729119e)) (q (w 0x86c38587851126 0x1d4c03e810914ea 0x233c577845f163e 0x1f46e588df0e52) (w 0x29d444981090162 0x2cb41c0407d8436 0x4261e9814909f2 0x424467861b11a1)))))) (q (q (q (q (q (w 0x19ac44985870882 0x26a410d86bf0f56 0x45203ec8df00fa 0x2ac697845b0226) (w 0x1f603e809a8213 0x232448787a71d39 0x18d208ac08b010a 0x45436b849f01ba)) (q (w 0x3abc3458ab90602 0x20b427288d11fba 0x217446988db1076 0x1f4332800100a6) (w 0x26c458803b14ea 0x206c0ca808e825f 0x21402b88cf11a2 0x232c46d868b00f6))) (q (q (w 0x4742c3844111a6 0x1f401d86e90d7a 0x23e09788b10136 0x131c22d806700c5) (w 0x23c41d40638022 0x17d460e8d08811f 0x9342578d4d06e2 0x14c43ea8edf1412)) (q (w 0x1f0c34e822508be 0x9d442e88d3118e 0xe4c27d803b14ea 0x110403e808f00a6) (w 0x155c34b412f91c2 0x132c2fb826d1d9a 0x15d46608b310313 0x2eac504843b0d02)))) (q (q (q (w 0x23842d784410726 0x14c10d803b04ea 0x26c03e808f025e 0x4be5f88458811f) (w 0xf7a047c08f1075 0x25842f2840508f6 0x394049419594ca 0x8c317863113d2)) (q (w 0x163c32384fb0472 0x34e433e827d134e 0x39f432c81f5045e 0x23c0c984410216) (w 0x1ba435e872f1436 0x1f4383879f0eee 0x236441688e10076 0x231c46d88d714ea))) (q (q (w 0x4029885d1156 0x2e146ef40238136 0x1602049c53b00f6 0x140c60d87fb05ea) (w 0x15c467861b09f6 0x14c47588e31482 0x9c447a85870882 0x1f404780230436)) (q (w 0x64e0a48b1081cb 0x76c11185c91315 0x1e341a586110c5e 0x1c5c2ce86470f02) (w 0x241c33e86790e62 0x13ec27f84fd0a06 0x64c46784990c36 0x2fbc06b830102ca))))) (q (q (q (q (w 0x41508acb1d5e 0x23c332803b0882 0x1af435f87930b0e 0x1f4383879f0dd2) (w 0x86c13888f511b6 0x8e47080e50046 0x1ba2072c9af143d 0x24e150813f0126)) (q (w 0x3f7c10d803b1162 0xb42011c08f0046 0x18640e18a870bbe 0x130c05280e901e6) (w 0x1941dc832d0cce 0x14c0a480cb0a26 0x11040c580090076 0x19604788f500fa))) (q (q (w 0x2d0459486c31979 0x1943e1845f0d8a 0x282427d80090076 0x86c04784410316) (w 0x62201dc02300fa 0x33045988bab0876 0x15d401d85af1b76 0x11040c588f51412)) (q (w 0x29d403e821b0046 0x36ec0ea402391c2 0x19601185f08077 0x2e64247816914f1) (w 0x23940cf81491912 0x1cbc3b087450046 0x14c00088ad0286 0x1bbc010820280fb)))) (q (q (q (w 0x241c55f869b0b12 0x108c03e88cf10fa 0x13ec46088f1149a 0x1ee43a287770f0a) (w 0x1cbc383870b0ec6 0x22b4611814311de 0x14c47588f311ca 0x1f603280230002)) (q (w 0x235428780bd0fa5 0x22fc46186bf0752 0x1f403280230002 0x2f62e881a0811f) (w 0x340c32881ad0d19 0xc0c3ba85011252 0x8c029893111f6 0x1f404780bd119e))) (w 0x7d80ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1805962143481282566),(4,136903090692231),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,481939038278918155),(15,19109822904851572910340543666798714909),(16,517972787932028935),(17,1695930),(18,1072086299564922611997169934350),(21,12987588797364873920576),(22,15906488491),(23,14161666199),(26,9150666053128803696746),(29,9187564043220945027206),(30,3033037474736217297269997036726999103628779534),(31,963884132261617799),(32,42041886221535592520729387290466631795),(33,837770146676351111),(39,262474420197709230964178378775),(40,12323713132859117264907),(41,1581242),(43,9187518998432672399502),(45,7896138809286270738478),(46,1941675),(47,4746653354684074017435684610555951),(48,108203325485551235583762470),(49,8523350638984000815243),(50,1523870),(51,936862535705043083),(52,1121499123834839191),(53,1581239),(54,1080969475833340048),(55,1135039060378001455),(57,1035934026898915352),(60,69823362131476081516896302),(62,614090803705532941504130695214),(67,7261719197536789449672214067339302),(68,74962256289203565623779375),(71,9150666026737302659118),(73,6752224484140136276015),(74,193132550029904561722414415878),(76,79724190720046),(77,1523826),(78,716157013214765191),(79,1085458779393286190),(80,1441214007528054825),(81,87420906364974),(83,1085481321864765486),(84,87420772114478),(86,113809051181102),(87,87420772081710),(89,113809051148334),(90,113810124955694),(91,1135033553625931815),(93,7600707155339020124207),(94,9150666042680288731182),(98,7969682573058819367055),(101,1121514517198987417),(102,62126769504273),(103,69520835506133846121111594),(105,8855491124144945102947),(107,202317723639856),(108,2454419177554837876638339708452889),(112,9150666037733089796160),(113,47832447049754),(114,58034195243617188531666970),(120,9297978751852397396055),(125,61146921975065661993044060364001869858),(126,9799024774),(127,1288072927828500487),(129,41875732692354334945289409482669998195),(132,103370832354918000979804247),(133,1139547611030405301),(134,66498779238556251163148428),(135,116561924391106),(136,130872972157190267245568014),(138,503637843795645456653947247261771200872463),(139,96725355269307110237872146),(141,41875732783973081597015271591294189683),(142,1360219033223684131),(145,2821200816280423372432863801561485233053122606),(149,212942008510136900825406062598),(151,76171219020335036124225678),(152,7932973744041330139274),(156,70730646913613842355404934),(157,75263233198863280224198671),(165,1035946124077359225),(167,9187564034428744777909),(168,963870386419859607),(170,98968060395688),(171,235),(173,127005875372078),(175,2332742054721878693805620354924578),(176,8275507875632446766181751873355807),(178,136903358824563),(182,123623216840922668260892686),(186,59488064575352934451744788000841457702),(194,6641602578040927518875),(195,126456119214201),(198,113260167823448),(202,41377109999037089874105318168368832554),(203,856757880895007686586643243027),(204,157232243359766),(205,157232243359758),(206,1135043461647024215),(207,118209782013998),(221,9298122896729770688599),(222,2292159900726657575965730523193378),(224,75264524570040277220647059),(226,80273610948643),(230,3724370105957341643801223475814954530979266632),(231,873790146729820294),(232,968387731620159603),(233,873796743799586950),(235,626472924403044529064843329583),(236,297139765346391501691985199138),(237,111234457600773039487164461),(238,193140409412957761349448032266),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(243,8892366574258851520558),(245,14564147356),(247,136351925371032),(248,12987588791868121546806),(249,810742502202130478),(251,9187564034978500591797),(252,255045873156951779398740230154),(253,19109822904840388723010964683852341270),(254,9596821526),(258,10847144912192706764806),(259,100616656707630),(260,127004935774254),(261,8486434621845811585070),(263,100616522227758),(264,127005875298350),(265,127004801294382),(266,9150666051479267770566),(267,819747502366441519),(268,1035920284480225327),(269,1523894),(270,76171219020307545581469743),(274,3689641574558494613521),(278,127005875159086),(281,128102769434758),(285,76473745654668520809152627),(286,1342130966025822218),(287,102815948431406),(289,1085496714423746606),(291,102815813951534),(292,129205167022126),(295,8634112156672664846374),(300,1585405617500774480),(301,1049401942277414950),(303,12322888955435275247623),(305,819738701105192983),(306,1135035762783535260),(307,276877832720684736982283334288412518613609320615788550),(310,1121528813870252205),(311,138552290451537),(313,7600927852614098739215),(317,118202801840145),(318,11142342363015744405542),(319,118210050646062),(320,11142189240628413808657),(323,97318256042030),(324,97318255845422),(325,97317987409966),(326,94019452526638),(327,792727004046802990),(328,96768433111086),(329,1585399020699910232),(330,9150553448289477115993),(337,8486322022506594091054),(340,1441218405574451217),(341,136905372655817),(343,1117005969769037968),(344,106114751766574),(346,5030631857609603173582487050444831),(347,11807051214343889231932),(348,97318121644078),(349,132503030800430),(350,106114751537198),(351,132504104607790),(354,1657386792527601681),(357,13356370514118053781539),(358,76473745654668520271782003),(360,7084346956007787855919),(361,8855234387083904811055),(367,100954161428932484477272078),(368,508954591950528526),(369,1859771),(370,72544035498868365467181078),(373,23624032348),(374,977397681265098894),(376,12618707937094032613431),(377,819754100241612915),(378,837768498751094899),(379,2080555022),(381,544998782669348889),(383,9298280541963484004467),(386,1080943079768653871),(388,1135012671428436028),(396,2434166482744992814041768730624034),(397,292764215570391063),(398,74962256293700565766062214),(400,932347939015188526),(404,6899906536868456743062),(416,103915459821614),(419,247614909666638251466359636002),(437,43433863667738),(442,118210050842771),(443,66498484158208914511577236),(445,968387731620216967),(448,8523364149783218503795),(450,1058437182568620078),(452,1532018),(453,175926223011888),(454,175926222979120),(455,1116998266543276096),(458,109412029908202684592807978),(459,2454456318477427859907135211257862),(460,93469830922286),(461,1085481322938507406),(464,69823399115048315239088262),(466,8560329705972183662639),(467,136354878382214),(472,9187564043226314358990),(474,74962293200719307437891782),(475,544997683224911928),(476,569508639874070957905364803631),(478,8892172917275247042606),(479,8634008580481258438702),(481,1085481319381712967),(482,12027664488512367419398),(483,12027736546106405347334),(484,12027736550504451858438),(487,1121515618656944322),(488,1121523315238314134),(493,8523413693231168536710),(494,1085484072456282306),(495,8486466158589753508040),(496,7157994304219489812526),(502,1121528813870309583),(503,8523413684433464639535),(504,34155438284886500071055374),(505,487304456113845771186758073423049683206216),(506,7932816104309470052406),(507,9298244509318174482601),(508,69823804979453883109654575),(509,1121528813870252208),(510,16711819465),(511,121510599155912),(512,1490998),(513,716158662482157614),(515,16912711768),(518,69521167655616869062197363),(520,1472695771055865862),(523,1040428282355720238),(524,93469628833838),(525,128656552321162),(526,128656686538890),(528,93469629595694),(531,8121098313),(532,1612345298024603689),(534,594281647309348241084620341390),(538,132505983885488),(540,1053939631060500527),(542,2454456318477390952912589036994591),(545,76170222526780163112484879),(547,7158160946752423804974),(548,1504246261309063182),(549,842264400186425390),(550,968382781603332211),(551,9298122892881479524374),(553,12765664863547799822362),(555,1042420470722253800027418189846),(558,38884117825748505494874529480107483142),(561,8539508526081454214167449569779734),(564,69823362090898597309833239),(565,34155844108748123940339743),(568,8892141388778313203742),(570,544997682688041007),(572,842273747646120104),(574,9187320822454533054599),(577,1085484072456175761),(578,74962256293718162583183510),(580,117112015798416),(581,1117024664419754118),(582,7121294495597609680942),(585,9150666051479267237934),(587,8633913987295756763182),(589,131955221282897),(590,7158129427602614665262),(592,6493501639416145502230),(593,98967590625448),(596,111230473212143908065959984),(597,117661972979827),(599,75264266383184387462783180),(600,117661905338483),(602,62129386946608),(603,517962341497954326),(610,6973711529760827613230),(613,98967590600871),(614,16711917781),(616,7464543298711831151550780046180406),(618,9150666037732686962735),(622,72844680538322124657705006),(623,1058448727910498350),(624,74962256118053584033734686),(629,69823804979453883109933103),(630,9187564043223227007144),(631,869298644482064430),(634,61484056442545548688442607980019204146),(642,968374537145081902),(646,106115422855214),(648,297135835857889432578000748568),(650,74962293209700666021363758),(651,932332544376094766),(654,136905372786904),(656,7158160946752088260654),(657,9187564044321865908271),(661,103367400792108542871592982),(662,1558296054712582170),(663,127008090284239),(665,842269898012975150),(666,1040432130646196270),(668,1837523629790265373),(669,15975704609030874193934),(670,30226576990133590396829724),(672,33853944681719847509622818),(673,16913244361),(675,16913244316),(676,414379548592275504),(677,968387729405567091),(678,12987642871350889152599),(679,138549068480526),(680,35738154893343),(681,118207097659507),(682,128104447197230),(684,34760565381070958293868591),(685,9298239990322833907856),(686,886437612163876186140134916160),(688,576949579437753851419110195246),(689,23623073880),(690,23623073872),(692,1044962122311065646),(694,202317723639887),(695,517972787999858726),(698,15705333875),(699,203417369485362),(703,968387729405567022),(706,4362567736),(715,8892371099300633321518),(716,1121523314097201198),(723,13208413748962376736809),(724,20106845318688829157095950734059651103),(725,8707800057076181770287),(728,12323560077000763899918),(729,15828441458702160167056),(731,9187519004480456212649),(732,3506368),(734,1441218405574606903),(735,824241198402494478),(736,1080992019110232232),(737,1288079526508879883),(738,9150666051479267508390),(739,69520318695538267999698986),(743,571986937915110026545426489390),(744,1040449723704795182),(745,2398328957551734112270),(748,511804786755282129721090455014657052999714),(749,1810520),(750,1040455770146414638),(753,1035928531555909679),(757,1085460979356147758),(758,1135025314268897418),(759,837770147347193902),(765,72846304045475188767637681),(766,579425459516320120464042623023),(767,136349911539792),(775,111234531356220838533414989),(776,13577312604388730609711),(777,1657386792527724592),(779,33801217360022313011377338762068873468206637219874),(783,30225396249872092633514012),(784,842268247806033966),(786,1080963428250681391),(787,927828394523099279),(788,950359589014364275),(789,113809185431598),(793,100953939941889616323723278),(795,138554169221195),(796,62266837758503016538882063),(797,62265066808017147323080719),(798,1121523864994152642),(799,11142914320168420458531),(800,64987621918987124745617555),(801,1135024763506057295),(802,1135043461982617715),(806,74962256293718160435380270),(809,132503030603822),(810,8855364976076176875535),(811,4462655056206179551408873255616652),(812,69520097640894296629338159),(815,36574249253901629412532302),(816,1135041810500321395),(817,767587809986484791609632677926),(822,1693419988130267192),(823,594276206220710150237466394638),(826,932356186828791854),(829,138554572406872),(831,886440331730565115065897115686),(834,481935193277063238),(835,9298239994718128832599),(836,1135024760754397201),(840,9187577558973267255464),(841,119311374639219),(844,424),(845,70730646814484068185931814),(846,753752),(847,7600882804521855770671),(849,7637776292669073547310),(850,5276061572045281157142),(851,1751918947952836614),(853,842260551560159278),(854,1787947744971800582),(855,2028377149487147582856308617043978),(856,1823976541990764550),(857,1841990940500246534),(859,3449143),(860,126458401448087),(861,3514655),(862,3547439),(863,413),(864,138551418413149),(867,3514641),(868,8634116671819178164359),(869,7969961764346052993050),(871,1917034),(873,1085464275340427320),(874,842273746773524594),(875,50029859618835),(878,2914918868503522131982),(879,131955220480029),(880,119310837670039),(881,58830448975883),(883,11437373169107428753439),(884,432),(885,74962256118053577792389167),(886,3186983),(888,623997044324487282064853745711),(890,58034306108763854490222638),(891,614090802635648843658031538223),(892,972895731240714355),(893,463901001343385614),(894,247613398103517339262421909510),(895,1135039063197859854),(896,58639802126312938828513326),(897,134697892724818),(899,420),(900,1121523315976249390),(902,1040455773166034990),(903,132503030833198),(904,3547447),(905,69823804974949733793783854),(906,8597218666330316947502),(907,3350841),(908,30225396227354094496661532),(909,123615874942204089880166410),(912,1080977170938142801),(913,113812741693515),(915,3547457),(917,2332742054721878788405404268511246),(918,1035937326977835055),(919,428),(921,80273610948709),(922,1837523629186318408),(923,711649014735487006),(924,1085494515199189038),(926,792727002435403815),(927,481935743771099215),(928,1753174),(929,3481935),(930,3514703),(931,69520835506117905887191065),(932,544997681681326127),(933,1040445324785672238),(934,932341891298582574),(935,1035945572240769113),(936,468430992672481327),(938,2080587798),(939,3514711),(940,47834259308566),(942,1040450275608436851),(943,13825957966),(944,3514715),(945,7584022607),(946,1035908187906162790),(948,203417369329699),(950,127005875388462),(952,842269897073451054),(953,1080944184179867760),(954,1117005963124670542),(955,3449191),(956,3481959),(958,4243215057748501389391),(959,3357663246469174509575),(963,3481963),(964,1080943079768686639),(965,1747451637243011144),(967,932341891030114350),(968,842260551895662620),(970,1085497266461089838),(971,91280983579209279060885518),(972,70730646877534465519607850),(973,75264524642103369219350680),(975,3449203),(976,193519885615129),(977,66524816007216),(978,100616522113070),(980,1116972981198831736),(982,1040424983082360878),(983,544971292194054161),(984,69521130762133117608853534),(985,1053922586415644778),(986,35737886384145),(987,103371644007129451894333462),(988,753744),(989,1121514518608420979),(991,7158178967747667476526),(992,1288077325875011610),(993,720976),(994,1585314902892027921),(996,1585352840405983320),(997,8855301933380122673182),(999,74962256293718159294316590),(1000,1040455772629164078),(1004,3948067152569081397327),(1006,1630431714076123171),(1011,623997044287575771271648575603),(1015,623996742093032377856596476104),(1018,623997044324487282064853655598),(1022,9187518993482789290065),(1023,1135041810500395123),(1027,1837523629656104985),(1028,1085462629361762350),(1030,16712007760),(1032,50032745373715),(1036,72845455256518530608226440),(1044,1080977173219844177),(1045,72544072590571531473723507),(1048,7083910055710064762911),(1060,353),(1064,1080951332146298992),(1069,819735405792378934),(1073,864778550032515136),(1074,12987588809460307656816),(1075,517972787932479526),(1076,76171514195260711850270835),(1078,927821796849270862),(1079,9187564043223428407342),(1080,463043377573595013278347870222),(1082,80273610948698),(1083,1040432129908088878),(1084,118761685672083),(1085,1040437628204556334),(1086,8486466157489234174016),(1088,10551947485560401289245),(1090,264949393471234821048244518918),(1091,1121528813870080169),(1094,1053956675907190982),(1096,138550546104488),(1098,43525572721182749456212047),(1100,1080990368231374936),(1101,963870386419859479),(1103,69521130482871455388450832),(1105,1697298636805591089158),(1106,1053956125547126926),(1107,560804450630305895471009239655048829550598),(1111,463901001410535438),(1112,1523776),(1113,1085481322938622097),(1116,819754099772031030),(1118,411077715827796721407849408258558233034758),(1124,14942074387581001416719),(1130,1855549574513958929),(1134,166029410197518),(1142,1135044010798555251),(1146,2072690),(1150,614076292168100677646960672832),(1151,1035946125621125267),(1154,9150512907648506642489),(1155,1837523629521952844),(1156,203424013377637),(1157,616559429490996489155993026598),(1158,75264524642109966758838415),(1160,100615381377070),(1161,8855364999166458380335),(1162,1135039061318402192),(1163,616558522391159230873798918168),(1164,9187523502031762809013),(1165,136901748514982),(1166,11878801468),(1167,391858252256043039),(1171,1121530461325639833),(1175,138549136662544),(1179,12987588791867315814454),(1180,9150449851753615007760),(1184,64684246680382504472526987),(1187,8855301946026721779865),(1188,4362567728),(1190,579425458335449234233570484240),(1195,69521167673662054769836182),(1196,1035926881885814886),(1197,1499200),(1198,1053941280395296874),(1201,26391433527334),(1203,136347495669789),(1215,43433863667734),(1218,6107537434),(1219,1441187618577784849),(1222,96768432914478),(1224,12987624852546682282001),(1225,11437499269896189689875),(1226,157240296464398),(1227,1396214294534086694),(1228,1612416773058781282),(1229,7342497225312352008637223834566662),(1233,1117024659184681049),(1237,12987624852554333225052),(1239,105563586011200),(1241,12322888959833657188366),(1243,15200662114419358572592),(1244,74962256293718162583183475),(1245,10552672604139849646127),(1247,1080990364070625361),(1253,12987642871350889218192),(1259,3547423),(1260,66527433523256),(1262,11142297321521979711530),(1263,1441214007528063023),(1264,131951865233501),(1267,114363101986887),(1268,193521630511121),(1271,9150666030035837517881),(1273,7637848342013284106256),(1275,968374535870169230),(1276,11437526296992653131814),(1278,1085481323408703627),(1281,11807033199947460124720),(1282,851280397144834163),(1283,1288059732078305294),(1287,50583642456090),(1289,1121528811319795827),(1290,193520154042445),(1291,963850593868234838),(1293,3514721),(1295,517964540790104090),(1296,86322065752154),(1297,138548264124550),(1298,864771402066083904),(1299,1540340479806816278),(1301,3481903),(1303,3449175),(1304,1085494518957400233),(1307,1117010367546597430),(1313,7158160941804285935750),(1318,8634112159971199967296),(1320,1135035762783420430),(1322,4362534960),(1323,3416411),(1324,623968932149957641990610403354),(1325,69521204589671502015168627),(1326,1103481976277581939),(1327,1135041810433212531),(1330,517973337956999210),(1332,1035945575462789254),(1336,62126769537041),(1342,8633787858466026315806),(1346,96723215973965195295293487),(1349,118211795427475),(1351,614090803521155593098198786095),(1353,50029859676174),(1354,58830449360938),(1355,102816619421843),(1357,1116992773347090480),(1358,138551350493232),(1364,1035927975893524519),(1365,1135044010865754227),(1367,119311172780147),(1368,63779392602162),(1369,11807051246225968267311),(1370,13577938658613609168944),(1374,1116998272919207993),(1377,96723216208178772049739824),(1378,13208332681418425950255),(1381,62126769504303),(1386,684626314170916880),(1387,1080969473349263407),(1389,932336942758183047),(1391,118211594215559),(1395,6107562013),(1398,193521630543889),(1399,8120885328),(1401,16711876713),(1404,1914056233065988110),(1409,8486020247244350545962),(1413,136345482371159),(1416,1040449725517127830),(1418,193522167308361),(1420,66497856869814173953056908),(1421,8486475169637500305608),(1422,932332544376094855),(1425,193521630543951),(1429,13208413754460270772294),(1436,972895730300936330),(1442,1121528814205984976),(1450,968387730009702535),(1451,1777756),(1454,12766281934769792712730),(1464,1085495067505336465),(1468,118207567044679),(1483,127005875232903),(1487,1121523315976560841),(1489,8560329705974532849870),(1490,136905372664009),(1498,108208048433055081739894822),(1500,136905372663977),(1504,106115422879917),(1508,1044962122311327951),(1509,1747458235386396716),(1520,1134993977180282895),(1522,8855432564711244300430),(1525,1288077325875011598),(1527,226506979254320),(1528,9298244509318241714379),(1534,12765628834750780792858),(1540,1040449725315375251),(1545,12322906976431189925902),(1546,12618090910408166268950),(1548,7084265882965003411520),(1551,1121528813870399686),(1553,1080977173152145472),(1555,136904768463029),(1557,103369872903525593663594566),(1560,262473513392650549699564290058),(1563,1116992773347287094),(1568,117269494144196338226946082),(1571,122105197422654854925770786),(1572,1121515067826962569),(1587,6899902026121131114550),(1591,15975704552955713871886),(1600,873796744135131270),(1604,8486470663288824971398),(1608,87421577379930),(1609,968361341193633882),(1612,1040455773166624934),(1613,9187577558973267116213),(1616,968382784086392978),(1622,936862535705018507),(1623,29922832695026112912244742),(1625,8855486620552029077654),(1626,127008760782983),(1629,963870386017198219),(1631,9298244509316563935374),(1633,128657693171850),(1634,12322906976431257542670),(1637,886401642377635721902182555727),(1645,7600923336362504347663),(1652,56826413423925238221193362),(1654,864790096045736000),(1655,9298244509318241452204),(1657,842260551761551502),(1658,7261716727097430473952728799985743),(1660,886401642377635721902182293551),(1661,127008760971335),(1665,131955220938833),(1666,138548934844507),(1667,8634112154473641828406),(1677,7932942225441410998407),(1678,7932924197847889428614),(1680,7932924197847889485967),(1681,968383331963191431),(1683,623996742093032377854448730280),(1684,16912711773),(1686,56826413423925238221193367),(1689,1044962120163614886),(1690,15053083657681976754216),(1692,1121530463741853863),(1695,1294366),(1700,4746653366473609831164455358578822),(1703,35737819283481),(1705,8486322008206566809616),(1706,136353804386393),(1713,1053959970750283865),(1716,932345738851205255),(1717,136353804664921),(1718,963857189796782110),(1719,2031736),(1725,9298280541963685331113),(1729,7158160953350030549130),(1730,119311374590104),(1733,100954161428869262558674958),(1740,7600900817820719300686),(1741,138555109851225),(1742,7158178974346951868550),(1744,9298244509314483322985),(1747,1135033563759697991),(1749,8523413690482456576143),(1751,138546183331923),(1761,1135043460975173737),(1764,136905574195431),(1770,1121523862846480534),(1781,9150427321111833264248),(1791,124806650757288),(1798,30225396227355194209665034),(1802,6899906541816393212043),(1820,114363102224523),(1833,702641815480746077),(1839,8120893520),(1843,9150620988537844391975),(1844,1085495067438227601),(1845,11437373169657520111647),(1854,837770148085809267),(1860,8523413693231168536719),(1865,132504104697902),(1871,891425031574052344718489354278),(1879,62126769537071),(1882,1010267275345448851108805279782),(1883,487304290122605574901487157182466651111458),(1886,9150404801458388541468),(1887,6973711533059362496566),(1889,96768164479022),(1894,1121528813870096557),(1897,1035907085978181711),(1903,1121528812259319953),(1911,8855473062466562695215),(1914,873798942822842502),(1915,7600923328665922953231),(1917,995410430440046736),(1918,1080949679992332315),(1923,963870381855465495),(1932,6973711525362110013470),(1936,9298244509318241558704),(1942,108203104088588605979025455),(1952,1040455771018895529),(1953,138552827387993),(1956,138555109343321),(1958,138552827641945),(1962,118209782390931),(1966,1134992874111492123),(1967,138548934336539),(1972,8117436682278578372756),(1976,117660227666009),(1979,963856092365529116),(1980,1134986274088935439),(1983,69521167655635011272597638),(1991,8523269560997508169866),(1992,932332544376094859),(1995,864778549360853016),(2000,1053956125546889354),(2004,8634008563437687357575),(2008,12765664862997775466522),(2009,9150638968851158327395),(2014,75264524642109967228846280),(2019,1288055334031802385),(2031,1966192),(2040,12322780866295170981919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f40a1cd6b0ec5 0x1f6032808f017a 0x1410780af092d 0x8c2ba87130916) (w 0x62403e88da8313 0x1f6032808f017a 0x1f42f78cb31019 0x8b410d80650292)) (q (w 0x9bc10d80650292 0x24ba047c6810046 0x2f64ba88150d12 0x1afc3b387a11266) (w 0x62e011849a8313 0x1f0c0c488771ee1 0x233c03280230316 0x23e10d8681011e))) (q (q (w 0x13ec27b83bb049d 0x28c68181490f86 0x7d420680f513ee 0x8c0478c890662) (w 0x86c0328149033e 0x62e10d80650ba2 0x4d419680411cf9 0x68601188cc8327)) (q (w 0x358c3a787d91009 0x15d4389810b0326 0x13ec2328023119e 0x11943b187a10312) (w 0x1c4c35f87670342 0x23c2ba818b119e 0x86c03e80650046 0xcc4108840c80fb)))) (q (q (q (w 0x23e011819f0292 0x3e5a03ec07d11b5 0x23dc3b18ef70a1e 0x1f402988e50cde) (w 0x86c03281490046 0x42c01184d48217 0x6a44d7410b80fa 0x23943378b231dee)) (q (w 0x286c10d80650292 0x8c03e80530b72 0x524396844c8313 0x161c489418b83d2) (w 0x27dc07982f50316 0x14ec03d8331065a 0x1f437481890542 0x19410d81490046))) (q (q (w 0x23e2079c10b0cca 0x4d419683310082 0x38427d85030ff6 0x8c02988e50ec6) (w 0x3cc46780650436 0x1dd43908a8e81c3 0x233c032802300fa 0x3cc0a180e101e6)) (q (w 0x11d444581d88217 0x6840a1c4650542 0x38403e810b0b0e 0x168c38b834a8217) (w 0x12d43d081d9120e 0xc045f784650ec6 0x1e4c06b8acb1d5e 0x47446682a10d7e))))) (q (q (q (q (w 0x16e43748a1b0d7a 0x233c070810b0cca 0x1f4000805301e6 0x1f604d88db0046) (w 0xcc204dc1451221 0x23fc226840d0072 0x27a070c0230292 0x37fa04fc1870f4a)) (q (w 0x8442f785750486 0x16bc10d856910de 0x143c36940f380fa 0x14c4618abd0fee) (w 0x1452000c07d0002 0x28c329807d00ba 0x4032807d0bd6 0x1f403281ad0ca6))) (q (q (w 0x42e0cf83a68003 0x1f940c4c46715dd 0x35aa0c5c97b1256 0x69c011818d0216) (w 0x8c157410b8436 0x603280010216 0xf2085c1a7055d 0xa041418e5f0686)) (q (w 0xa7c23387b50552 0x234c46687d50106 0x14c2dc86c70046 0x1ba435e86bf0e3e) (w 0x86c02183a6807b 0x233c340854c8087 0x16e450d821b01c2 0x64e02180530046)))) (q (q (q (w 0x67e01180530bf9 0x75640087af0fb5 0x752101c8951da5 0x6340cf8203034e) (w 0x64c46f850115de 0x86c07088cf0086 0x603280230002 0x1945cb83850b9d)) (q (w 0x174438940438422 0x8c10d80430aea 0x7ba000c00100ca 0x10e03281a9035a) (w 0x10c03280230215 0x237c287803c8217 0x4011810b031a 0x1f5a000c8b10086))) (q (q (w 0x14c47287fb0f8a 0x26cc405403d8046 0x23a021c8010f8e 0x3cc01181491efe) (w 0x194000821b0136 0x1e8410181a08217 0x69403d80430a06 0x8c2238a4302ee)) (q (w 0x86c04d81a70352 0x1d0c35f8767119e 0x403280f30d32 0x14ac40541778216) (w 0x1eda0c9c801100a 0x64c281872f0eae 0x1d5c0bb84030226 0x69c08588cf0e5e)))))) (q (q (q (q (q (w 0x403280f30046 0x122477d86568217 0x154276826d1d9a 0xf4410681a51baa) (w 0xee419881790b5e 0x1f40d481491a3a 0x227a02ac0230d3e 0x1e84021417795aa)) (q (w 0x6840bb808308ce 0x1d0c35f87670352 0x44c46780230d32 0x154011869f0772) (w 0x122428f867c8087 0x15d42ea8b4507fa 0x10c2d781a90762 0x403e81a700aa))) (q (q (w 0x42c03280230436 0x2b543be87de8087 0x20c08840558fc6 0x1d9c01e81a100aa) (w 0x38435f86e9119e 0x2e5c0a281a9034e 0x194085821b0086 0x13ec02080bc807b)) (q (w 0x6b40ac8023031a 0x4d419681a10662 0xf410d88770196 0x1bd2020c0650002) (w 0x5240478c8901ea 0x10e04d802300a6 0x17ac329802d0c45 0x140c3d0818d08be)))) (q (q (q (w 0x1d9c03e80230ff2 0x86c02188cf0d7e 0x3cc0208065007a 0xc3432c402d8002) (w 0x1f45dc86790bc6 0x25f46d388668083 0x7ac020404392ea 0x86c000802d007a)) (q (w 0x10602981c2805b 0x32c02082cd11c1 0xb410d807d0046 0x238201ec001007a) (w 0xf403e80230476 0x238447a8001005a 0x8e32189748003 0x1a0c000c8cb0001))) (q (q (w 0xe3c1f987c2805b 0xeec307845508be 0x1574213859f080a 0x23cc4778a4d0b8e) (w 0x1e4c47888f711d6 0x1a643c387790d7e 0x5b429c403d8882 0x21544478b23088a)) (q (w 0x2a54595857b118a 0x1d9c2b58a651266 0x1de437489d70d7e 0x260c4ba84270d32) (w 0x18ac14c84a88083 0x1840fa84210522 0x36c37188a280a7 0xa3c03d819b05ee))))) (q (q (q (q (w 0x7d4014829904aa 0x1845958855156a 0x1afc3c9856b0b3e 0x1a643bc86e913ae) (w 0xa64c1804112ea 0x202ac2b711f1 0xd94000406585d2 0x23e1b6800080fb)) (q (w 0x204dc2490001 0x60c00040bd86ae 0x3861a980008197 0x2079c17f0001) (w 0xd64000410b82f6 0x5660c080008223 0x20b6c3690001 0xd6c000417782fa))) (q (q (w 0x5ee1c4800082f3 0x20bec3510001 0x91c000417f847e 0x60e1b380008303) (w 0x20cfc3550001 0x91400041a1869e 0x7ae1b7800083ab 0x20f7c3210001)) (q (w 0x2f0400042038daa 0x86e6338000841b 0x2111c44b0001 0x33cc000422b9942) (w 0x8ee6968000845b 0x211fcce90001 0x34cc000424189be 0x91628680008487)))) (q (q (q (w 0x2123c4790001 0x123400042498a66 0x93617180008497 0x2127ce150001) (w 0x3c6400042518c42 0x9c61ba800084df 0x213ac6ab0001 0x37ac0004281952e)) (q (w 0xa5e3c88000851f 0x2154cd990001 0x221c00042af8e02 0xade68d80008567) (w 0x2160c4c50001 0x246c00042c79d7e 0x1a60348000859b 0x216dc4dd0001))) (q (q (w 0x1dc400042e38ebe 0xba6277800085cf 0x2105c20b0001 0xfc00042ef8652) (w 0xbd61de8000807f 0x2181c7bf0001 0x9fc00041e783ce 0x1e603c800084ff)) (q (w 0x2190cd9d0001 0x21c4000432988fa 0xcae1cc81f28003 0x22b445f8a710fa5) (w 0x184c4a48c22865f 0x1e4c2f4825504ae 0x341c31a43318d7e 0xcfe08f80dd01be))))))) (q (q (q (q (q (q (w 0x1cf2198c3311145 0x4a45f5832500f6 0xdea1a2c71113ae 0xb321a5c03f0166) (w 0x3ecc4b94207840e 0x1ec19e85d2869b 0xcac2388ced1172 0xcae15d82bf0532)) (q (w 0x1ea2011c0231265 0x3ea43c7434f830e 0x2abc56f40b38166 0x154c76180391672) (w 0x27e445d4351800e 0x12a44ba435380c2 0xe4414c82bd1306 0xd5635f87931312))) (q (q (w 0x3b0c0fa806112e9 0xd5e46a87ed0c56 0xd5c14c87a31189 0x25f401e89891306) (w 0x1de435f817d06aa 0xb40ab82350d32 0x14f41ca8974807b 0x109c58185070856)) (q (w 0x15dc49987631646 0x1e1c35f87671306 0x2624383879f0d32 0x6d40db89ca86ab) (w 0x1041acc83306af 0x1b3c4c486bf0ece 0x25a40de435b82ae 0x28438c41bd92aa)))) (q (q (q (w 0xbf40e585e9118a 0x10402a898306aa 0x262447c86e90e4e 0x1064be87990af6) (w 0x55c11a803d06b6 0x14c4ba403d805a 0x55c36780539306 0x1e4c34c87791ade)) (q (w 0xa41ac42fd8d7e 0xa66b786bf0ece 0xd5617e81570d9e 0x11940fa8419136d) (w 0x5e416b893306a6 0x1afc02a898306ba 0x1de437487110e4e 0x25f434c88f91ade))) (q (q (w 0xf417e835502ae 0x15b4492403d805a 0xf601e817a80ab 0xb402942fd8222) (w 0x1afc3c98d6f0d9e 0xbf40ab86990ef2 0xb4014405382f6 0x14c0ab82fd0d9e)) (q (w 0x20e43d1883c8053 0x95412b838a85fb 0x494025833f1146 0x10447c87550336) (w 0xa40168855118a 0x1c9c4eb879f02ae 0xf40b486e90e0e 0xcba014c17b00a6))))) (q (q (q (q (w 0x3c1a01ec2f70252 0x1cbc3aa87611f62 0x229c4a740418e82 0xa643ac849910e6) (w 0x3e8400c80b30776 0x1ec02484ff0272 0x1afc0948beb096e 0x1e7c48486e913ae)) (q (w 0x241c4f440538e0e 0x22fc04a86b3130a 0x3c1c090812710b2 0x6643e0819b009a) (w 0x1ba44eb87410082 0x1e7c48486bf0ece 0x1d8c41240418e0e 0x2a2c3f3404d8dbe))) (q (q (w 0x2ce40a8a230a32 0xbdc50381130afe 0x2bb212ac6e913ae 0x8454a80950a4a) (w 0x1d9c447897d0ad6 0xf5415182350d7e 0x110412a807b1f42 0x5c43dd81570416)) (q (w 0x25d4462895502e6 0x46405940959306 0x66408988c50afe 0x275c10587bb012a) (w 0x14c46240958dd2 0x110404a87410082 0xa442a81570416 0x266a014c17b005a)))) (q (q (q (w 0x14407f80419022 0x25f449986370ad6 0x55c4c1895512ea 0x1cbc3a286e913ae) (w 0x215446286990f0e 0xa6016802902f6 0x20ca029c2a51291 0x223c4aa8969003e)) (q (w 0x34a434e850b0a0e 0x1b3c749816d1ade 0x2a4c4478718803f 0x19b403d857d060e) (w 0x349c2ce8555043e 0x16f414c825d19de 0x1c9c47c833d0f46 0x255435f87ab0dd2))) (q (q (w 0x7e00f8d6f03ce 0x2560f3871519dd 0xb4014801f10a9 0x5ec01688c502ae) (w 0x35ec1258e92803f 0xbe444840b3857e 0x98414c85411af6 0x223c302855114aa)) (q (w 0x185c130805282e3 0x299454a840902e2 0x1a643bc86650c0a 0x25a444787070f3e) (w 0x1c9c4c3897d0ad6 0xcd470640538dd2 0x25414c894914aa 0x261c00d8053046a)))))) (q (q (q (q (q (w 0x25d44be87ed0ad6 0x1ba439381e712d2 0x23e44aa8855014e 0x55c016801f0166) (w 0x5ec01688c50052 0x7e16e86b28037 0x25f431b856b0081 0x170c34c878712ea)) (q (w 0x3fc014c6e913ae 0x5ec37489d71266 0xb442a88c512aa 0xe9a00dc1570036) (w 0x25600d80538696 0x141427d82d709e9 0x1d8c2b5859f0296 0x248c4a9894b19ea))) (q (q (w 0x1c1c3cf86990ef2 0x1132059c48b1fbe 0xad421e40ff8296 0xcc20a5c8e51242) (w 0x102c1ca80511022 0x2cac1dd80ff0296 0x275c035856b0596 0x1de439787450dd2)) (q (w 0x3f7c02a86990f0e 0x6400386bf0f26 0x14040e640ff8916 0x22642058b2308ca) (w 0x1d9c21380ff1252 0x3f7c02a872f0e8a 0x10207fc6bf0f26 0x24c41a6840b00a2)))) (q (q (q (w 0x1d1437489d701fe 0x3f7c34c87870e5e 0x106059848b0032 0x48c42182d70a09) (w 0x210453e883d1996 0x2cc020884b10a6 0x1a643bc806b006a 0x1e4c7ef80550916)) (q (w 0x1044be40358d7e 0x24f201ac03510aa 0x62449a40418316 0x10f2028c9230fbe) (w 0x239449080558a02 0x125439f40b390d6 0x1acc35387350f16 0x28542e18b151022))) (q (q (w 0x144059840b0fba 0x1ba44eb89090082 0x1a643c386bf0ece 0x91a028c7070f3e) (w 0x1428283510576 0x35b43d840b385ea 0x27c00c80b300a2 0x792028c06b030e)) (q (w 0x35ba04fc0f302ee 0x55c00d803500a2 0x1b3a01ac17b012a 0x205c22e405182ae) (w 0x1d541dd802102de 0x44c127886705ee 0xcb477a830303ea 0x7cc1238f55059a))))) (q (q (q (q (w 0x81c05f862b04a2 0x10a430f40958012 0x3344a48ae70bd2 0x1fb41568473058a) (w 0x1afc3c9888f11f2 0x2fe2b586990ef2 0x15ec47582c50fc1 0xb40358095017e)) (q (w 0x309a04ac6bf0f26 0x60402d81790ac2 0x9440f98139048e 0x2fc00482070c56) (w 0x1c1c3cf80951212 0x55c0168fdf12aa 0xb44ba805100d6 0x256315825080b7))) (q (q (w 0x16e016805b10a9 0x18ac3ca805d1319 0x11dc65640bf8ca6 0x108440484cb029e) (w 0xb32066c0ad040e 0x266422d40ff851a 0x3345114123825e 0x2423b81c10606)) (q (w 0x44c19640cd805a 0xc8403d82f70297 0xb400480ad10aa 0x48e2b5812282df) (w 0x1de4066816f12ea 0x16c01681570d32 0x1c3c3a68874819b 0x96448b810302fe)))) (q (q (q (w 0x117c23b83dd0f42 0x2fc0168009040e 0xbdc190814a817f 0x2fc091807b015a) (w 0xb40048845126a 0x1a643bc86bf0ece 0x19e424c8702817f 0x40e3e184fb128a)) (q (w 0x7d4145825b1e41 0x44c0b4833302f2 0x1ba44eb82f70336 0x2b4190885500f6) (w 0x117c0ca8123046a 0x55c2b580bf0206 0x1de402d802d0012 0xb44ba80cd0d32))) (q (q (w 0x14600d803500a2 0x16e0bf83290605 0x119434283c10051 0x25d44be89551266) (w 0x1447ef802d10aa 0x10d421f402982ae 0x4c24085f900ea 0x107443a8f550382)) (q (w 0x9ec3ef865305ce 0x1d605982071246 0x102c2b5825f1335 0x2ce205881112ea) (w 0x1d417185c30d9e 0x1cbc3a286e913ae 0xb40ab86990f0e 0x65c38d816080eb)))))))) (q (q (q (q (q (q (q (w 0x170c4b6893d0a56 0x1f742e18a150166 0x1d448489551266 0x1d843c3879f10aa) (w 0x275c3b387450eae 0x1afc39786990e0e 0xa401681570dd2 0x5ec028801b006a)) (q (w 0xa629b8a1e8037 0xe401b82230a2d 0x2d410583bf0272 0xd600d827f02ae) (w 0xbc201cc1b11395 0x25f439f8d29034e 0x24cc4aa8499118a 0x1c1c5178741005a))) (q (q (w 0x6c01a827f02ae 0x14dc5fe403582f6 0x6b46aa869c80a3 0x2bc0d240759a52) (w 0x209a059c3a7028a 0x24f449a892100a2 0x248c014882480a3 0x3b0c15d82ee817f)) (q (w 0x2fc2328fdf05ea 0x1cbc3b080510bfe 0x2bc10782030482 0x32c0ac834f028a) (w 0x9fc05981690216 0x14601a801b00a6 0x64c029c5030e8d 0x2aaa057c1130266)))) (q (q (q (w 0x1a42b08179184e 0x1a8c28b802d00b6 0x1440bd80b50012 0x16e00d827f006a) (w 0x60407f8d830349 0x2fe14085208167 0xd744a4887d0d35 0x108414c817903ea)) (q (w 0x9d4054824900d2 0x2cc05f827f00d6 0xd40ab817b00b6 0x2fa028c01b00a2) (w 0x6c01a80510196 0xc5432086448037 0x4c4080835d00ca 0xaec50189490946))) (q (q (w 0x1c7c0c0817f0532 0x28141c840358d7e 0x1f3c143839080a3 0xa241c8405b8aea) (w 0x16e0ab817d00b6 0x2c2c51b8499123d 0x1cbc3ab87411856 0x2294146859a80d3)) (q (w 0x16c27080690776 0x55c2ba89b90e82 0x159202dc17b0036 0xd5c69489ab1052) (w 0xb402d872f1436 0x1c9c2de89888153 0xb8a059c8c50dd2 0x6c3e7807b05be))))) (q (q (q (q (w 0xbe40e581bc817f 0x7d410484cb13f2 0x1d7410a83bb017e 0x6c1db84fb0a0e) (w 0x1c4439787450aea 0x1e8c19e802d0dd2 0x26240168983017f 0x67446287410166)) (q (w 0x16c0bf802d11f2 0x16e0bd80a902ae 0x2a603e81830995 0x2ce2c2833d1add) (w 0x3360f5808f0995 0x171405480b311f1 0xb41ae85dd118a 0x6c02d8179049a))) (q (q (w 0x19ea059c19f00b7 0x14415e80ff8a02 0x26e43a08d6f00b6 0x6c01681570aea) (w 0x4c04a80fe8207 0x1d0408180ff80ca 0x55c2ba8d6f1372 0x2cc00d802d10f6)) (q (w 0xd5c694410380b6 0x4e615e8d030aca 0x1463978a1b00a2 0x14403282450025) (w 0xb443d805b0206 0xbf2028c0b30036 0xebc10a83bb00d2 0x2b414c806d00c6)))) (q (q (q (w 0x26e418e82f303de 0x177407f85750036 0x35bc4dc8741005a 0x2cc02d801b0e96) (w 0x1b60ab857500a2 0x27bc46280bf1311 0x1ba43938949071a 0x27e431940bf91f2)) (q (w 0xb9c03d8d6f1a06 0x23e405f8299131a 0x1ba4388872f0e8a 0x15d400d85c503ea) (w 0xb5c18e82f303da 0x2fe2ba801b0926 0x260c18f87631209 0x3bc27984fb0802))) (q (q (w 0x1c4416b80bf01ee 0x6c2e281f50dd2 0x6743a040bf8aea 0x14402d802d017e) (w 0x1460ab806d0166 0xbcc21082b90c4d 0x1440f48209082e 0x2cc02d801b00da)) (q (w 0xba41c8405182f6 0xb41fb805b857e 0x1b604d80510036 0xf4c64c828d1149) (w 0x164445240b38136 0x36aa05fc09b1d86 0x33bc31180bf051a 0x6fa07bc17f0136)))))) (q (q (q (q (q (w 0x106c219842f1632 0xa1c121861d08b2 0x1740be80f70512 0x29c0368181005a) (w 0xc0c0bf85970946 0x14404d85750fa2 0x2a2c24140a78036 0xd440a87ed0c46)) (q (w 0x24cc4aa80d904f6 0x1c34181888f12d2 0xcf404d85750036 0x17447c818f10aa) (w 0x1b40538051005a 0x99401688c51312 0xd604d80a7005a 0x23e4053c05512a9))) (q (q (w 0x366447896910aa 0xb401a89890e82 0xd74184403580da 0x6c39c82e91ade) (w 0x10843528cec80db 0x9bc04781290532 0xb1c0f582c1019a 0x1b40bc40cd86ba)) (q (w 0x1b601a8051005a 0x14402dc73900b5 0xa42028c0350036 0x1c4414c831f03ea) (w 0x262419e86e90f46 0xb5c01688f9118a 0xd601a806d00a2 0x22dc42c80550e81)))) (q (q (q (w 0x5ea028c8ad116a 0x1560888035806a 0x4a423480291039 0x2c2a014c7410eaa) (w 0x1b6c2318a5708a6 0x1b63e081290db2 0x34a403680511185 0x3644c440518e82)) (q (w 0x3b407a84f880db 0x215407188c481b3 0x6c4dc8741005a 0x55c2ba803502d2) (w 0x1cbc50d813881c7 0xe3419e898881ef 0xa6407b88c511f2 0x5a40cd807b131a))) (q (q (w 0x1cbc35d8055006a 0xb407186e90e4e 0xf82071c02d10aa 0x14442a40f78172) (w 0x30240708e9300a3 0x1d2c0b4849d055e 0x154071802d0036 0x27c02840e1806a)) (q (w 0xafc387832b0bf6 0x1d2c6b7802d01c2 0x154071803502d2 0x1460ab85750036) (w 0x1b4a070c0c916e1 0x13ec07088f9067a 0xa4406c84f30b22 0x127407a80ed131a))))) (q (q (q (q (w 0x16c03640d98036 0x189c46280d90e82 0x6c4c6849d1ade 0x1440718055006a) (w 0x1e8c4c44035805a 0xa6415f88c511f2 0x5ec071802d006a 0x19347a0815a806b)) (q (w 0x14600d8035049a 0x15d451882470ed9 0xd4028809b02fe 0xb6c3b640558036) (w 0xd4028821100aa 0x54201ac17b0036 0xc4c34980f902c6 0x2fc03286770cfa))) (q (q (w 0x2cc0bf87090946 0x26c2ba801b006a 0x3e432e84aa80a3 0x40402ac065062a) (w 0x1ec2a781131136 0x5f401680b300a2 0x26c2ba87090946 0x14601a817f0036)) (q (w 0x13e433980eb0629 0x19e202dc06509ee 0x404189810f1b0a 0x16d402d8055020e) (w 0x15d438484a30b26 0xd40be817f0136 0x13a407c405b8036 0x19dc33e83131746)))) (q (q (q (w 0x128c032805b0b22 0xd404d85750e12 0x24ca02dc17f0036 0x1b60d987ed0102) (w 0x77c0ed82a71539 0x23435986b10f06 0xce40368efd1266 0x72c02483231212)) (q (w 0xbdc38887930f3e 0x1c1c46284a10eaa 0x23e442a86e90d7e 0x164c33986f902a2) (w 0x35417c86650b0e 0x1440be8391005a 0x1c24251865d0226 0x5fc00d809b0aea))) (q (q (w 0x1b8433e4049806a 0x39c18a80490b22 0x128c0be806500b6 0x5fc00d85750e12) (w 0x7d404d8051006a 0x98c6c588008093 0x1aec3a288c5140e 0x26c42a872f05ee)) (q (w 0x19e418980c500b7 0x15d438484a3005a 0x6c01a817f0136 0x146402d406d80f6) (w 0x1b4098805a8103 0x20403d802d0302 0xf6c1dd807b0172 0x144024859b1d86))))))) (q (q (q (q (q (q (w 0x15d4181802d0302 0x12600d80350136 0x1540a881b5128d 0xa2028c17d020a) (w 0xb402888551ebe 0x1c24251830300ca 0x15c04d857502fe 0x6c0248289006a)) (q (w 0x1e4c55a898280a3 0x167402882990d7e 0xb402482870b2a 0x12600d809b0aea) (w 0x4a4028cdaf0eb1 0x1d041dd8855118a 0xb4109870d0b36 0x12404d85750036))) (q (q (w 0xa601488548093 0x532024c1110091 0x33202ac3811056 0x2b40f1405b82da) (w 0xb411f88910682 0x6c024824d0bba 0x1641ff810c80db 0x19e42c8867505da)) (q (w 0x16c0bc8a5d0cee 0x10841268b9f0bba 0x10b433c4059815a 0xaf40bc8a5d0cee) (w 0x1522040c42100fa 0xd7418784d709f6 0x135c27d84b6811b 0x23e404681790616)))) (q (q (q (w 0x1d042a38d2910aa 0x1974493889b0cba 0x20416a80630766 0x7bc056829900b2) (w 0x12c403681ed03ca 0x9342ee80550e82 0x12400d8035005a 0x8ec3148b1080b3)) (q (w 0x166400981eb02f2 0xd14462406387a6 0x4a4462406d8dd2 0x330c5f2807b05ee) (w 0x2154036826b0322 0x5e416b8095005a 0x55c2ba85dd00b6 0x16c0bc80e90e82))) (q (q (w 0x55c2ba85dd0026 0x6c01a80630e82 0x16e02c800d0092 0x14bc031cd2916ad) (w 0x1f2a040c01b005a 0xf61ae80a9007a 0x5e416b806d10a9 0xa444c6807b007a)) (q (w 0xf415881be807b 0x4c0408741012a 0xb402485750bba 0x16402d81570036) (w 0x13ec0168406807b 0x5e404783110cf2 0xd402c803d00ca 0x2474512403d8092))))) (q (q (q (q (w 0x7ac0b682c1001e 0x64202cc23f06ba 0x13ec03b805b8bb6 0x7ac01a84f3079e) (w 0x215437388c480db 0x7d4374871100ef 0x3a4036874107b6 0x5e411d82d70c52)) (q (w 0x177402c801303d6 0x6c01681570aea 0x3da02cc03d0092 0x92c15e8183001e) (w 0x2643fe87b880db 0xe0c0f182690682 0xd40168d2900da 0x1ec37f406d8036))) (q (q (w 0x1b400983410103 0x13ec2b14013805a 0x5e411d862909e6 0x1640168d290026) (w 0x12400d85750bba 0xf40ab872f1436 0x164009817880db 0x55c2ba85dd007a)) (q (w 0x1da009c0490036 0xf6c0fa801305ae 0x1ba403687110e82 0x6c01681570aea) (w 0x1c402d4013807a 0x13ec0bc81d3079e 0x1da02cc0350cf2 0x1643a083db03ea)))) (q (q (q (w 0xc2c18686e90e22 0x23c0bc82d700ca 0x4c126801b005a 0x19e201ec03d0092) (w 0x16e188805980c6 0x16c0bc830d00b1 0xd4009803d005a 0x4a40fe40138092)) (q (w 0x216c1f087370e82 0x6c0bb80f300aa 0xf600981570aea 0xa202acc0900a9) (w 0x15d401e8055017a 0x5a400d802d02ae 0x33ec36e40298026 0x1cdc3d986390816))) (q (q (w 0x3cc51082a9039e 0xf60b4801b02ee 0x1ec1288be11265 0x215439786bb0336) (w 0x15d42ee803d030a 0x5a400d802d02ae 0xf602480130052 0x1d8402acd2916b9)) (q (w 0x27c0ab81690e5e 0xb40098029007a 0x10841268cb48027 0x6c02480130426) (w 0x3b424e401382f6 0x24347de811b0476 0x3b34387880907fa 0x1fd415984ed04da)))))) (q (q (q (q (q (w 0x55c016817b0aea 0xc346e440298036 0x1d0452c8954807b 0x5a404f818d07da) (w 0x194c27d803d02f2 0x7b46138cef0a3a 0x1fd41dd82130052 0x55c2ba8c1f0486)) (q (w 0xb4009817b0b5e 0xb32009c01b006a 0x6c01a80130422 0x145c1a0823a8027) (w 0x1eb40f14029816a 0x564065801b02fe 0x69c12c40358026 0x1cbc50d81a91a06))) (q (q (w 0x94201ec27f0e82 0xf448a40498146 0x5fc01a8029005a 0x9fc03c804903da) (w 0xf60bd801b0026 0x1cbc3a2802d0b61 0x7b4014804902ae 0x1e40bf880900f6)) (q (w 0x6c03c803504fe 0xa601e801304fe 0x5ea01ac1ad0a99 0x15d474440298052) (w 0x5fc29a8157016a 0x844009827f00f2 0x4e0bd801b0052 0x6e6948f490d39)))) (q (q (q (w 0x231405b8f790509 0xa634c8a2b10aa 0x3dda01ecf5d0d95 0x13ec01e87411102) (w 0x6dc01ecd290d3a 0x1cbc35d88c50372 0x8d442a802912aa 0x3cb2014c02d0026)) (q (w 0x260c4ba897d1b86 0x1a643bc802d118a 0x16600981570093 0x231442a803d12a9) (w 0xe4201ec16d0372 0xb0c106405b8592 0xf40bc805b02aa 0xf639786bb005a))) (q (q (w 0x1cbc35d816d1375 0xe441188aaa80b7 0x1704330867680c7 0x26ec7b48543099a) (w 0x8fc074806302aa 0x1aec01e805b02f2 0xa401680590e5e 0x13c0cd40298026)) (q (w 0x33e4478403d85ee 0x13e47788f7115a 0x22f411a80d5047d 0x22c4ba81ff13ba) (w 0x35c012835d066a 0x3abc565811d0142 0x1c7c37488f90542 0x1a6451586bf0f26))))) (q (q (q (q (w 0xc7a02cc855118a 0x260a02dc2d9066a 0xa4009802d00b2 0x15bc2bc88848053) (w 0xf419f8125053a 0x1cbc35d82f7115e 0x1c1c35b805b0f3e 0x45c31840598392)) (q (w 0xc095864b0e0a 0x1a9c5e54003910a 0x299454a8201084a 0x18e34c8a2b050a) (w 0x1cbc35d88dd0079 0xc7a01ec6991456 0x7ea036c2d9066e 0x57c11c82370d5e))) (q (q (w 0x25f42b588670b4e 0x1a643bc888f12d2 0x1c1c35b81ff00da 0x169c2bc81de80e3) (w 0x8dc2b58f2d0d62 0xf419f81250472 0x28ac17b88dd0df6 0x1b43cf86990ef2)) (q (w 0x1b638386b703fe 0x1fbc03bc47f0fd9 0x1de40ba8cbf0766 0x24403f89330d32) (w 0x4c0ff806d00f6 0x8e43598eb480db 0x1bec19f8125044e 0x1c1c3cf82f7115e)))) (q (q (q (w 0x1a643bc81ff0b16 0x24c473487ea80f3 0x167403c809100fe 0x222c1a6897b0b16) (w 0x1de430281ff00da 0x1b64ba80130d32 0x1ec048839b1261 0x2b1403c87eb0776)) (q (w 0x23dc1a6897b044a 0x181403889651116 0x25d4038c6990ef2 0x1b642a801300da) (w 0xb40148157118a 0x1d041e7890a811b 0x1adc0ff83250252 0x39aa047c0130e0e))) (q (q (w 0x3a7c1f383c50452 0x2560ff8ac50b16 0x13dc52f83bb1769 0x4a43a083cf09e6) (w 0x26600981ff0226 0x1d642ce863d0e81 0x26e34c87790b1a 0x237401e856b00f1)) (q (w 0x26a01ec6991456 0x15ac31687e50786 0x1acc3c0873b012a 0x23c0e582dd1192) (w 0x18140ba83b30132 0x1adc34c87790cca 0x22c03d81ff0e0e 0x4c03f80850122))))))))) (q (q (q (q (q (q (q (q (w 0x181401e80911266 0x25d403cc0130cca 0x89c11b8318811f 0x215204cc8af0df6) (w 0x2340168157011e 0x1acc69a40298052 0xa0c01383e7044e 0x48a046c8670ade)) (q (w 0xa4462408f88fe 0x1844094029805a 0x4ea04dc6cf0372 0x7fc457886713ce) (w 0x27e03e83910532 0x31c06886cf12ea 0xb402483910c4a 0xf9c0ee404980fa))) (q (q (w 0x11ac0ee81fa8143 0x8e40e488f90b46 0x1de479683e70af2 0x28e0ff88670d32) (w 0x95c05180851861 0xce413e805901ae 0xa8475789df023a 0x1afc3c9871f11f2)) (q (w 0x1660ff86991456 0x28e17c802d1306 0x28c054c02d12e9 0x34404f40498092) (w 0x1f41c88625018e 0xc9406f8634813f 0x22bc010888505ba 0x27c41e82a104fa)))) (q (q (q (w 0x3cb403085a310a6 0x213c4268a7d03fe 0xbe402488471096 0x1adc34c87791456) (w 0x55c20087070f3e 0x258a024c0290026 0x2be434c409f83fe 0x2b608f89928147)) (q (w 0xb3c03ec07d0721 0x95c1c588f08167 0x15ac3f2823d0166 0x1bcc39d8783012a) (w 0x24403f86ad0d66 0x7fc30280ad0116 0x12e02581c90cca 0xa404f88af10aa))) (q (q (w 0x1a643bc86bf0e3e 0x4c05487070d6e 0x256024815700da 0x336c478808f0fad) (w 0x36842c5408f80f6 0x23c14e829b195e 0xf4045808500fe 0x181417c81ed015a)) (q (w 0x1c1c35b86990ef2 0x3ada01ec29903fe 0x29f441e829d0536 0x1f401e8835108e) (w 0x1b433280950532 0x124302802905f2 0x7fc0ab86990ef2 0x100401680130152))))) (q (q (q (q (w 0x46403987e28053 0x1cbc35d87551f8e 0x772024c1690026 0x219c3e687eb0b4a) (w 0x1fbc367847f1e5a 0x1e2036ccbf03fe 0x5d41d9806d029e 0x4c0ff86990ef2)) (q (w 0x219c2d081dc80db 0x7fc3f287cd1e5a 0x2b14050858a80e7 0x1a643bc888301a6) (w 0x14643f9408f83fe 0x16841dd81dd09ee 0x44c3678f2d10ce 0x1cc04d81ff0232))) (q (q (w 0x1a643bc806d011e 0x1d5408c8fc706d6 0x1d040cd808500f6 0x5a439786bb0f82) (w 0xa40ab804903fe 0x284433406d8026 0x1b4495886b1e5a 0x1a643bc804903fe)) (q (w 0x66c042875506d6 0x5a40ab872f0d76 0x27a024c0130052 0x199403c803d0096) (w 0x1de435f871f00e2 0x25d40cd86b70d32 0x5a439786bb0092 0xa400981570e0e)))) (q (q (q (w 0x23e402d8058807b 0x25d40ff803d011e 0x1d540cd80850092 0x1aec014816906d6) (w 0x55c38386b70e5e 0x219a014c8550026 0x18fc430403d82be 0x8a413340498392)) (q (w 0x8413c87a314aa 0x1c1c3bb8f2d0f3e 0x7fc02d803d046e 0x1ac2010c6e90e22) (w 0x27e419182dd004e 0xa846238099067a 0x1af402d80210506 0xf411c86e90e22))) (q (q (w 0x1c1c3bb8f2d07ce 0xa2010c1ff10ce 0x26e2013c401005a 0x32d41fc402980ae) (w 0xa0a014c0130052 0x244499403d8636 0xf8c20883c88097 0x25547f884490b86)) (q (w 0x1d142c380598c6e 0x1af400988dd17d6 0xbdc092811f0dd2 0xa1202dc72f0d76) (w 0x16c499406d910a 0x4c01680270096 0x12e016885502ae 0x1b2424c8a2707dd)))))) (q (q (q (q (q (w 0x1fc3f6857512aa 0x1d040948beb00f6 0x1d5c0ab85750052 0xa6009872f0d76) (w 0x1b5c1e387690821 0x1a458583e509b6 0x1d04383879f096e 0xb4014804a80b7)) (q (w 0x366c60a4029804e 0x8bc275406992aa 0x16a038cc991792 0x2143a081290882) (w 0x1bc42c382f70116 0x1d04094802d0052 0x12c0ab857500e2 0xb442a8013004e))) (q (q (w 0x2de2013c02d118a 0x25fc3b188310226 0x31bc4bf402988ca 0xa84025c0910dd2) (w 0x23cc01488e480b7 0x336c17088e68053 0x23e2039c8f311ca 0xa4039407980d6)) (q (w 0xa402d89328053 0xb4009802700d6 0x14ea014c02d1306 0x34fa02dc9d7132a) (w 0x246455540298052 0xb42d78c1f0762 0xa401381570aea 0x2340fa82cc80e7)))) (q (q (q (w 0xdac35e80db0dc6 0x23bc52686e912fe 0x239466d886111e2 0x232042c66500d6) (w 0x15ac371806304ee 0x1ba435e88dd01b6 0x199414d897d011b 0x244025836b12fe)) (q (w 0x23e0ab860512ea 0x3104376820500d9 0x23c499406d853a 0xb40ab8605010a) (w 0xa4013801300e6 0x25543bf805880e7 0xb42c380910c6e 0x36c39787450d76))) (q (q (w 0x1af446e897f06d6 0x136400980910dd2 0xd0c036405982ae 0x25147a185a9024e) (w 0x23744b4898912fa 0x16404886e90d7a 0xdac06d80790096 0x181418b815712fe)) (q (w 0xa4016858700e6 0x2ac2025c013004e 0x24ca02cc0dd01be 0x9a025c02d0096) (w 0xa6c046406d92b6 0x25944bd8973004a 0x24446e836b12fe 0xa03cc6e90d7a))))) (q (q (q (q (w 0x9dc43380430782 0xa6c14e86e300c6 0x25a44be80250ad6 0x36c03c802d12ea) (w 0x2444bf836b11ba 0x1af43938605062e 0x4c383879f0dd2 0xa4013815705c6)) (q (w 0x34fc03680730096 0x25bc04689768007 0x66c02d829b0542 0x1aec374866505ee) (w 0x1643aa40258e5e 0x95c45e871902d6 0x86413e8647043e 0xc0416681f51a72))) (q (q (w 0x1245658eaf0542 0xa603586e90d7a 0x15e42bd861112bd 0x1ba4037805a8087) (w 0x1b5a025c01300d6 0x172408a89550242 0x7d413e823701f6 0x2b2c7578301059a)) (q (w 0x260c4be806f128a 0x1afc3c98665062e 0x1af402487070f3e 0x1ec02b806b0dd2) (w 0x12e2c380130096 0x16602d829905fd 0x1ec03f8077025d 0x4c02585af00b2)))) (q (q (q (w 0x9c00186e902ae 0x260a025c06d005a 0x1afc3c980430052 0x9600480250116) (w 0xb3410c81e910d1 0x9400940298026 0x25f40468974804b 0xbdc0cd805b0536)) (q (w 0x1cbc35d86650026 0xb3202cc6050dd2 0x1fc03b812f0a46 0x12c012805900f6) (w 0x24009802d00da 0x960ab80270006 0x2aaa025c47f1031 0xb34291821903d2))) (q (q (w 0x16e47e88e680b3 0x18e4c4888f014d 0x9c440a813d0701 0x14bc27d89d90692) (w 0x2f242ce88f91312 0x55c2ba802d00d6 0x1ac475805a80db 0x16e03685870882)) (q (w 0x1e7c48480631289 0xb4036805b0e0e 0x16e0018025004e 0x9402d81d1074d) (w 0xe9a031c0270006 0x9c02d8063007e 0xe69f80250006 0x9647289af1645))))))) (q (q (q (q (q (q (w 0x9e6488ae7052d 0x16e0d680971281 0x4c05d8c810349 0x9601288f280c7) (w 0x203a036cb231265 0x1ee4499833b08ca 0x23e46948ab3118a 0x4c3748727035a)) (q (w 0x1be00181a9005a 0x1ce1ed85b7042d 0x4c05d85ed0349 0x76449940778006) (w 0x258c32a8ef7038e 0x1e66818ad70146 0x19e411a8a5d02f1 0x1e633286e100f2))) (q (q (w 0xd7403c80810349 0x341f788f90f12 0x161c016800300ee 0x55c2ba806f0026) (w 0xf640a3822a80f3 0x1e60018079000e 0x55c03c857500e5 0x2ad440740738026)) (q (w 0x1674268833b0266 0x32d41d28a55034a 0x1e4c03988f90b6e 0x55c2ba80790d7e) (w 0xc009806f15ae 0x1b47ef406f805a 0x1b6694872f1436 0xbc446240738352)))) (q (q (q (w 0xa03cc7410eae 0x19e2039c02d00e6 0x8fc52e81e90d22 0x5e4031800d00ff) (w 0x33c3c4823506ba 0x1bc016800311f2 0x18e009807315ae 0x8d41ae807f02f1)) (q (w 0x1c47c80cf0f12 0x1bc0398ad700c6 0x1b2031c02d0026 0xc031806d8216) (w 0xa847ef4063805a 0x1be03d81490a76 0x1ec037866f11e5 0x1ce374814913ee))) (q (q (w 0xa0c49984431289 0x6b408988650542 0x4c0d48097034a 0x1af43978a1b0006) (w 0x20c499407f8dd2 0x1fc56b87ed0506 0x93447c83db03ea 0x1cc37486bd1f1e)) (q (w 0x4c0018063005a 0x2b5c03d853a80ff 0x2060a2809d034a 0x4c374828100fe) (w 0x18c01480630006 0x4c3748081005a 0xb403680630006 0x2ac1d040298006))))) (q (q (q (q (w 0x2bb43ef405780ae 0xeec4c187590932 0x69c1f78a1b1a52 0x44c65d85750e5e) (w 0x288c7c8815700b6 0xb400980570e82 0xfe202bc0030052 0xfba031c013049a)) (q (w 0x694089824d089e 0x1b63a081ad014a 0xd1a03fc6870e81 0xa0c3e482570442) (w 0x8b403d81a70146 0x1d047ef8bef00fe 0x1243978a1b0d7e 0x1fe18086e90d7a))) (q (q (w 0x252452a804300da 0x1afc3c988f90542 0x4c02b8fdf00c6 0x15e0018029005a) (w 0xf5c56d824d0b35 0x15e014800300ae 0x18e559833b1029 0x2312036c0b712c5)) (q (w 0x326a031c1ad00c6 0x2060bc823f14ba 0x20411a806d1189 0x18c56b878906ba) (w 0x1ba439388f90f76 0x15c01480030026 0x16c511406d805a 0x24dc57987508103)))) (q (q (q (w 0x25d44be8d290ad6 0x55c65d8163034e 0x286c04080fd1f22 0x4c016806d0e5e) (w 0x1b602b80290006 0x12ec00e80470df9 0x27a406180c107e2 0x354c5f7847315da)) (q (w 0x1e4c0e4879701ae 0x28c3638a1b0d7a 0x2b5c39786e90d7e 0x5040d2807b014a) (w 0x1fa00ecfdf01aa 0xa84565804300c6 0x1c9c3c988f91d5e 0x7401686e90d7e))) (q (q (w 0x3f7c02b80290026 0x3e8200ec00300da 0x2c401b804782ae 0x74002c005163a) (w 0x144200ec0290006 0x287c34e84951a9e 0x283c4c282a108de 0x214401387331ca6)) (q (w 0x5a410d8c9110c6 0x9e0ac810b0196 0x23a201bc1470a95 0x287c4aa405781ca) (w 0x18e3a0802d1a52 0x42c0b48029006e 0xc332801d004e 0x8d40bc401d8026)))))) (q (q (q (q (q (w 0x3e440fa832704fa 0x24c1ae80fd059a 0x1af400480131d5e 0xb447c89830dd2) (w 0x9e00e80290006 0x394c68e8a1f142d 0x32c08581591922 0x74004802702d2)) (q (w 0x1d8a004c0030052 0x23cc01288f71832 0x50c37b401d91ca 0x268a013c0890b0e) (w 0xa6c2ec8029835a 0x260458a8a5515ae 0x1bdc2c3802713de 0x286c001801d0112))) (q (q (w 0x12435f87ab0e5e 0x4c00486e90d7a 0x6b405d822c803b 0xfe4027406d801a) (w 0x1c1c3bb81570aea 0x23cc00e80090026 0x1fec0d6802a809f 0x140439782fb1436)) (q (w 0x22b447b804f0e82 0xb92015c0090006 0x15d455e83f91596 0x3e440ab8113026e) (w 0x7c424280b6809f 0x69c016824d0506 0x69454d807b014a 0x3f47ef81410542)))) (q (q (q (w 0x1ba450d86bd009e 0x2400180130e5e 0x2642027c02b003a 0x27bc49c874912ce) (w 0x69c52a81f11d7a 0x3e4402d8cbb15ae 0x2063978a1b0e82 0x2a6c01681ad00fd)) (q (w 0x3f47ef82a11596 0x1bac3c980430102 0x4c015804f0d7e 0x1400e80090006) (w 0xe5a00ec003003a 0x1dcc4a789e10032 0x9c37b80431302 0x1e4c3978a1b004a))) (q (q (w 0x1ba435e80490d7e 0x21443a48862804b 0x1d02013c28f0436 0x259a015c057006e) (w 0x2b2c75e856508ea 0x1592024c72f1436 0x1cbc50d804913c2 0x6b423989388093)) (q (w 0x13e1508acb1536 0x278418280290d39 0xac024804f13de 0x42c0ac8025004e) (w 0x4c00e81690196 0x256c00ec0090006 0x248c32f8920804b 0x122c2c381431262))))) (q (q (q (q (w 0x1cc35f87930086 0x7400480030026 0x27da013cfdf004a 0x24c07e402980de) (w 0xb4682402b8026 0x4244f989350352 0x122c22f858708b6 0x35543e1869d13d2)) (q (w 0xac7c880ab026a 0x1ba43ab8a1b0052 0x9c00480130e5e 0xae001801d004a) (w 0x24fc24585870cbd 0xa44af8981129e 0x9c22086e90056 0x240018013004a))) (q (q (w 0x1ec2df4025803a 0x5140d2809d15ae 0x740018013004a 0x308c4d787b8804b) (w 0x11d42ff8942804f 0x1346aa81ad1a06 0x56477a8013056e 0x42c013801d0196)) (q (w 0x9e0048003004a 0x26044a789e1072d 0x9c496895f1106 0x3bd400c810b02d2) (w 0x7401280cb02b2 0xfa004c0030012 0x56477a800903a2 0xc00e80250196)))) (q (q (q (w 0x7fc38886628013 0x28943b2840d0dd2 0x1bc200cc03b07ea 0x201a00ec01303ae) (w 0x1fec19283c1003e 0x23bc52681ff158a 0x1ba438387110eee 0x23ac45688e511d2)) (q (w 0x59458d401f90c2 0x96155869d09f6 0x1f0c662815d1009 0x119c04187b50186) (w 0x25f40d487ed053e 0x1d1436389331a52 0x7c01680250e5e 0x44c09b804502ae))) (q (q (w 0x55c2ba801d081a 0x2400180130032 0x55c2ac895c8033 0x78c436885b0eca) (w 0x4c01d81e503c2 0x1f1c2338258803f 0xb401140259002 0x16c0ab85750762)) (q (w 0xc00c8741003e 0x2d5c52d40198012 0x129401682ab1a52 0x6a406483fb12ae) (w 0x5040d280bb018e 0x14c40a401f801a 0x55c2ba801d005a 0x64036801f0e82)))))))) (q (q (q (q (w 0x6600480030026 0x286c4e581a90035 0x6b42d8401b8e5e 0x6c09b81a500f6) (w 0x1cbc3a28003005a 0xf6a00cc1570032 0x25d200dc02d043a 0x24cc4be88c50ab2)) (q (w 0x643a0802d0036 0x2400981570aea 0x1d046aa80f08033 0x7e3a080350037) (w 0x1c0a38d230899 0x2bc04e8022804f 0x2400e872f0eae 0x9c3a0802d0aea))) (q (q (w 0x8e001801902ae 0x9c0118849003d 0x6600c8003005a 0x294200fc1a900e9) (w 0x27dc138807b1a42 0x640ab802d0006 0x4c1d880588047 0x640ab802d0aea)) (q (w 0x272a014c0230012 0x286c0018135003e 0x7c528402b8e5e 0xa401581a500f6) (w 0x55c01680030046 0x34a4395401f8032 0x69c49089351276 0x286c4e5854d0082)))) (q (q (q (w 0x1ba435e88dd0e5e 0x32d4383879f1212 0xcc018844d059a 0x51404e81a500f6) (w 0x15d4016801f000e 0xc009801902ae 0x12c0a7800e800f 0x19c3f78edf1892)) (q (w 0xf2c35c814100be 0x11fc45981a50776 0xfe400180a5035a 0x53a00cc0130aea) (w 0x75471c84a308ee 0x19f452e85bb02f2 0xa7c4a4835d0cf2 0xeec35c805f129a))) (q (q (w 0x504009857507f2 0x27f42f6401f8006 0x23e400f84f1079e 0x55c004802d0032) (w 0x7e003802f0006 0x2af447c87b50fd9 0xb400c8137003e 0x55c00480130006)) (w 0x1f800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53802880862790466075410446),(1,13020414067),(2,113810125045895),(3,927848188752380019),(4,131954416025715),(7,98967590600843),(9,1589294),(11,657604719695413264),(12,343044673596295215802205745698240132595827),(13,9298276023517161128051),(14,75264524655623515695235254),(15,532372856879334291830775791731),(16,2332742054721878815412706771066914),(18,106394770212925612774580248),(19,968361341394935923),(22,253),(27,968387730009546867),(28,106394770402106487227015320),(30,91276297705358455870775310),(35,113812742193290),(40,1134970333855006742),(41,8486430115492908425241),(42,12766281934769793237018),(44,623997044324469241271890632751),(46,1941675),(47,4746653354684074017435684610555951),(48,108203325485551235583762470),(49,117658214096922),(50,12148170899),(52,103372455853074307101679638),(53,1581239),(56,8523413693780991590447),(59,5111699596603951400840432465264755),(60,15828441440008851882099),(62,12953493680),(67,7261719197536789449672214067339302),(81,26391433527310),(91,1135033553625931815),(93,7600707155339020124207),(101,10671579275),(103,69520835506133846121111594),(126,9799024774),(132,103370832354918000979804247),(133,10671595675),(145,59488064575352934304170806822050816103),(170,98968060395688),(171,235),(172,10671579283),(188,103366039781530),(189,114),(193,12953559213),(208,1548467),(221,9298122896729770688599),(226,80273610948643),(232,968387731620159603),(234,11611234443),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(248,12987588791868121546806),(251,9187564034978500591797),(252,255045873156951779398740230154),(269,819742553758810166),(270,76171219020307545581469743),(281,128102769434758),(287,6936795525814429106322),(300,1585405617500774480),(313,7600927852614098739215),(329,1585399020699910232),(330,9150553448289477115993),(360,7084346956007787855919),(361,8855234387083904811055),(373,23624032348),(400,873798945037435014),(443,66498484158208914511577236),(464,69823399115048315239088262),(472,9187564043226314358990),(474,74962293200719307437891782),(495,8486466158589753508040),(503,8523413684433464639535),(508,69823804979453883109654575),(512,1490998),(518,69521167655616869062197363),(540,1053939631060500527),(550,968382781603332211),(555,1042420470722253800027418189846),(593,98967590625448),(599,75264266383184387462783180),(662,1558296054712582170),(685,9298239990322833907856),(698,15705333875),(725,8707800057076181770287),(728,12323560077000763899918),(729,15828441458702160167056),(797,62265066808017147323080719),(815,36574249253901629412532302),(831,886440331730565115065897115686),(846,753752),(862,3547439),(863,413),(864,138551418413149),(871,1917034),(884,432),(899,420),(904,3547447),(913,113812741693515),(915,3547457),(919,428),(921,80273610948709),(928,1753174),(930,3514703),(939,3514711),(944,3514715),(946,1035908187906162790),(955,3449191),(973,75264524642103369219350680),(975,3449203),(985,1053922586415644778),(988,753744),(989,1121514518608420979),(993,720976),(1011,623997044287575771271648575603),(1023,1135041810500395123),(1069,819735405792378934),(1073,864778550032515136),(1078,927821796849270862),(1084,118761685672083),(1094,1053956675907190982),(1111,463901001410535438),(1113,1085481322938622097),(1142,1135044010798555251),(1150,614076292168100677646960672832),(1156,203424013377637),(1188,4362567728),(1196,1035926881885814886),(1227,1396214294534086694),(1233,1117024659184681049),(1247,1080990364070625361),(1253,12987642871350889218192),(1289,1121528811319795827),(1293,3514721),(1322,4362534960),(1332,1035945575462789254),(1346,96723215973965195295293487),(1357,1116992773347090480),(1364,1035927975893524519),(1365,1135044010865754227),(1377,96723216208178772049739824),(1378,13208332681418425950255),(1398,193521630543889),(1450,968387730009702535),(1487,1121523315976560841),(1490,136905372664009),(1528,9298244509318241714379),(1545,12322906976431189925902),(1563,1116992773347287094),(1608,87421577379930),(1609,968361341193633882),(1631,9298244509316563935374),(1665,131955220938833),(1678,7932924197847889428614),(1684,16912711773),(1700,4746653366473609831164455358578822),(1705,8486322008206566809616),(1706,136353804386393),(1716,932345738851205255),(1820,114363102224523),(1833,702641815480746077),(1843,9150620988537844391975),(1911,8855473062466562695215),(1942,108203104088588605979025455),(1958,138552827641945),(1992,932332544376094859),(2031,1966192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574537 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8e02f83bb0899 0xa620088af12e9 0x23e4014829f0fd9 0x69403d857507f2) (w 0x354c4cb80008053 0x1c4414f83870fa6 0x7c01440018dd2 0xc009802d0032)) (q (w 0x660ab8009000e 0xc45983bb00a1 0x116a00fc1130e82 0x69c5348d2905d6) (w 0x68c3978a1b197e 0x9a40bc402982a6 0x16ec311843905a2 0x22341ef8bf10862))) (q (q (w 0x12bc5d2402b94d2 0xc6015802f875a 0x4b4077825908be 0x4c00e8029001a) (w 0x1d043978a1b0aea 0x2400c802d003e 0x1a4001800702ae 0x1d0439787570226)) (q (w 0xdda00fc02d0032 0xac44681a101d2 0xbc53483df1a92 0x4c0e1825908be) (w 0x242ba801d0e82 0x25d411c81f88053 0xa0c129830112fa 0x55452a89490146)))) (q (q (q (w 0x2fc421885bb0b56 0x29a41ef8065111a 0x34a4175802f0062 0x7447c8029034e) (w 0x286c2ba80090026 0xb437486bd0e5e 0x1c1c3cf890900f6 0x69405280fd01aa)) (q (w 0x55c00c801f1f22 0x188a014c003000e 0x115a015c05d0872 0x59c46284fb007a) (w 0x3a43f6829f1536 0x1144119802b02f2 0xd7410e83ef0b2a 0x11042c388fd150a))) (q (q (w 0x1ba435e87270aea 0x29403d8f910e0e 0x7e432f402f834a 0x95c11c8aa91cce) (w 0x295405182830602 0x23e454280011586 0x3f406a8029005e 0x69403d80a51212)) (q (w 0x1e7c016801f1f22 0x1ba438387270d7a 0xc00980190e82 0x55c00384410012) (w 0x60038003000a 0x16001813f01f9 0x2e7c2d7879b1555 0x117c08489448033))))) (q (q (q (q (w 0x355439787570f86 0x7c00c8058803f 0x52409a8005005a 0x15d400480030026) (w 0x16000800702ae 0x147c883210659 0x35a400380010006 0x600180070002)) (q (w 0x152002c56b0041 0x55c3978761005a 0x4003c10b02d2 0x55c3d940098006) (w 0x7141d08959000a 0x1ccc0f081e503c6 0x32c009821b10c6 0x24001800102b2))) (q (q (w 0x2c41ea8046800b 0xc00080cb000a 0x74468e40058012 0x40ac80cb000a) (w 0x18a002c0090006 0xc000810b02d2 0x1f42514001800a 0x160ea88ed05a6)) (q (w 0x1ac0f68183047d 0xb4c03e800e8013 0x1647680050012 0x1dc00285b30e5d) (w 0x6bc009802d0362 0xe2002c0010006 0x74016872f1436 0x55c2ba806b000a)))) (q (q (q (w 0x160008003035e 0x400cc1b10005 0x4001802d0ab6 0x5c6098c92803b) (w 0x1f200bc86d0c76 0x75425180cf0532 0x16c200fc06b046a 0x24007807d04e6)) (q (w 0x284c2068017003e 0xb439787450d9e 0x140ab801d0362 0x272c00980030002) (w 0x1cbc50d802d0362 0x160008003035e 0x5040d281b10175 0xc0098005001a))) (q (q (w 0x6d469440058002 0x6c468180790f72 0x5e035872f005a 0xc1d881af0035) (w 0x4016857500d6 0x14c0d780248037 0xc00b80190036 0x1d0435f8767005a)) (q (w 0x40ab806b000a 0x140138002800b 0x6c40d781ba800b 0xc002802d0e82) (w 0x1600180070002 0x13ec4df80870fcd 0x1cbc50d82930f72 0x34a43dd87070eee)))))) (q (q (q (q (w 0x1cbc50d81f1016e 0x1843f5400780d6 0xa4c14a89a315da 0x34a40f880b7000e) (w 0x1c1c3bb872f1436 0xfe4016806b0d9e 0x6bc03580130aea 0x2d540d581b102ae)) (q (w 0x1e0018001000a 0x3c22c841503ed 0x7fc33f400f8156 0x1c1c3bb80230eca) (w 0x5e5aa857507f2 0x2671c8009001d 0x117c004801710b5 0x4c34e87b909f6))) (q (q (w 0x284c035800316aa 0x55c01681ab1a52 0x40038003000a 0xeec055805e8013) (w 0xa5422f83b50246 0x1c1c3bb869d0f72 0x1c004857507f2 0xb436781ab1a52)) (q (w 0x6bc5aa806b0026 0xc000800502ae 0x1ee43068f2c800f 0x7c405b82831dde) (w 0x1af43978a1b1fbe 0x34a438387770dd2 0x5e43ff86788013 0x13cc43c802b094a)))) (q (q (q (w 0x2b1461b400d801a 0xa541da856b0776 0x1ee427d845f001a 0x1b3c38387770d3a) (w 0x69403d800900d6 0x1c0d581411a52 0x1b3c1fc802d0362 0x6bc5aa81570aea)) (q (w 0x403580030026 0xeec3914007800a 0x394c02f852d0f72 0x42c06581691922) (w 0x1c4397876102b2 0x1c0ab80370aea 0x403580030026 0x3d3434e4005800a))) (q (w 0xb40d786c1005a 0x5ec0018001000a 0x2001c00b0003 0x5400040058022) (w 0x2800301fa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h29 h31 h48 h55 h59 h62 h80 h92 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3928,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,(R u98 Z1839 98),Z2804⟩,⟨⟨Z309,Z4008,Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),Z2053,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z488,(R Z4083 u109 109),Z488,Z488⟩,(R u18 Z1299 18),(R u48 Z2229 48),Z3545⟩,⟨⟨Z656,Z4163,Z656,Z656⟩,Z1551,(R u98 (R u82 Z2583 82) 98),Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,Z1191,Z2086,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,(R (R Z1364 u31 31) u59 59),(R Z2275 u112 112),Z3616⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1694 65) 98),Z2653,Z3839⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3969,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z1958,(R u125 Z2957 125)⟩,⟨⟨(R Z377 u16 16),Z4047,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1218,(R u34 Z2135 34),Z3357⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,Z1406,Z2375,Z3683⟩,⟨(R (R u80 Z828 80) u112 112),Z1765,Z2696,Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3987,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u48 Z2013 48),Z3015⟩,⟨⟨(R u1 Z423 1),(R (R Z4064 u29 29) u62 62),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1260 u29 29),(R Z2191 u59 59),Z3467⟩,⟨⟨(R Z590 u16 16),Z4147,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1514,(R u48 (R Z2457 u16 16) 48),Z3739⟩,⟨(R u82 Z901 82),Z1799,(R u125 Z2746 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1860,Z2872⟩,⟨⟨Z316,Z4012,Z316,Z316⟩,Z1158,(R Z2061 u112 112),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,(R u82 Z1319 82),(R u48 Z2236 48),Z3561⟩,⟨⟨(R Z668 u109 109),(R Z4167 u62 62),(R Z668 u109 109),(R Z668 u109 109)⟩,(R (R Z1629 u16 16) u31 31),(R (R Z2615 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),Z2912⟩,⟨⟨Z340,(R Z4033 u62 62),Z340,Z340⟩,Z1199,Z2106,Z3318⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,(R (R Z1388 u92 92) u95 95),(R Z2297 u61 61),Z3620⟩,⟨(R u80 Z805 80),(R u98 Z1731 98),Z2670,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,(R Z1982 u55 55),Z2968⟩,⟨⟨(R u80 Z388 80),(R Z4051 u29 29),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1225,(R u98 Z2151 98),Z3412⟩,⟨⟨Z557,(R Z4126 u109 109),Z557,Z557⟩,Z1413,(R (R Z2379 u109 109) u112 112),Z3691⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,Z2707,Z3896⟩⟩,⟨⟨⟨Z275,Z3992,Z275,Z275⟩,(R u82 Z1113 82),Z2021,Z3091⟩,⟨⟨(R u65 Z440 65),(R Z4069 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,Z2198,Z3495⟩,⟨⟨Z618,(R Z4151 u62 62),Z618,Z618⟩,Z1529,Z2488,Z3760⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2757,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3937,(R u65 Z30 65),(R u65 Z30 65)⟩,Z961,Z1872,(R Z2881 u55 55)⟩,⟨⟨Z320,(R Z4016 u62 62),Z320,Z320⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R u125 Z3210 125)⟩,⟨⟨(R Z509 u66 66),Z4095,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),Z2247,Z3579⟩,⟨Z722,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2630,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z344,Z4038,Z344,Z344⟩,Z1210,(R Z2116 u109 109),Z3325⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2329,Z3637⟩,⟨(R u80 Z811 80),(R u98 Z1737 98),Z2679,Z3863⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1074,Z1991,Z2992⟩,⟨⟨(R u80 Z399 80),(R (R Z4055 u29 29) u109 109),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1229,(R u98 Z2158 98),Z3437⟩,⟨⟨Z561,(R Z4130 u109 109),Z561,Z561⟩,(R u125 Z1482 125),(R u63 (R u48 Z2392 48) 63),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z282,Z3996,Z282,Z282⟩,(R u82 Z1120 82),(R u48 Z2029 48),(R Z3096 u59 59)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨⟨Z631,Z4155,Z631,Z631⟩,Z1536,Z2537,Z3764⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),Z2782,Z3919⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,Z966,(R Z1899 u109 109),Z2898⟩,⟨⟨Z329,Z4021,Z329,Z329⟩,Z1182,Z2076,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,Z1343,Z2259,Z3602⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u98 Z1944 98),Z2946⟩,⟨⟨Z348,Z4043,Z348,Z348⟩,Z1214,(R u34 Z2125 34),Z3335⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,Z1399,(R u48 Z2342 48),Z3644⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),Z2690,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3983,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1082 18),(R (R Z2008 u111 111) u119 119),Z3003⟩,⟨⟨(R u1 Z414 1),(R Z4060 u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1239,Z2170,Z3462⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,(R u125 Z1493 125),(R u63 Z2399 63),Z3724⟩,⟨(R u18 Z887 18),Z1792,(R u125 Z2735 125),Z3905⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4004,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1132,Z2041,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z455,(R Z4078 u62 62),Z455,Z455⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨⟨Z646,Z4159,Z646,Z646⟩,Z1541,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z924,(R u98 Z1828 98),Z2795,(R Z3924 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3929,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z938,(R u98 Z1841 98),Z2805⟩,⟨⟨Z310,Z4009,Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),Z2056,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z489,(R Z4084 u109 109),Z489,Z489⟩,(R u18 Z1303 18),(R u48 Z2230 48),Z3553⟩,⟨⟨Z658,(R Z4164 u62 62),Z658,Z658⟩,Z1552,(R u98 (R u82 Z2586 82) 98),Z3800⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3948,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,Z1192,Z2093,(R u63 Z3273 63)⟩,⟨⟨Z528,(R Z4104 u109 109),Z528,Z528⟩,(R (R Z1366 u31 31) u59 59),Z2283,Z3617⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1695 65) 98),Z2654,Z3840⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3970,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,Z1965,Z2958⟩,⟨⟨(R Z378 u16 16),Z4048,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1222,(R u34 Z2137 34),Z3384⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1407,(R (R Z2376 u109 109) u112 112),Z3684⟩,⟨(R (R u80 Z829 80) u112 112),Z1766,Z2697,Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3988,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),(R u48 Z2016 48),Z3016⟩,⟨⟨(R u1 Z424 1),Z4066,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,(R Z2193 u59 59),Z3488⟩,⟨⟨(R u80 Z598 80),Z4148,(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R Z1525 u29 29) u62 62),(R u48 (R Z2458 u16 16) 48),Z3745⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),(R Z2749 u119 119),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z951,Z1866,Z2875⟩,⟨⟨Z317,Z4013,Z317,Z317⟩,Z1161,(R Z2062 u112 112),(R u125 (R Z3175 u109 109) 125)⟩,⟨⟨Z498,Z4092,Z498,Z498⟩,(R u82 Z1322 82),(R u48 Z2240 48),Z3572⟩,⟨(R Z669 u109 109),(R (R Z1630 u16 16) u31 31),(R (R Z2616 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),(R u34 Z1922 34),Z2922⟩,⟨⟨Z341,(R Z4034 u29 29),Z341,Z341⟩,Z1200,(R Z2111 u109 109),Z3319⟩,⟨⟨Z536,Z4109,Z536,Z536⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2299 u61 61),Z3632⟩,⟨(R u80 Z806 80),(R u98 Z1732 98),Z2671,Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3975,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1065,(R Z1983 u55 55),Z2969⟩,⟨⟨(R u80 Z396 80),(R Z4052 u29 29),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1226,(R u98 Z2152 98),Z3417⟩,⟨⟨Z558,(R Z4127 u109 109),Z558,Z558⟩,Z1418,(R u63 (R u48 Z2385 48) 63),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2710,Z3897⟩⟩,⟨⟨⟨Z276,Z3993,Z276,Z276⟩,(R u82 Z1114 82),(R u48 Z2025 48),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1273,Z2200,Z3496⟩,⟨⟨Z619,(R Z4152 u62 62),Z619,Z619⟩,Z1530,Z2499,Z3761⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R Z2778 u62 62),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1881,(R Z2883 u55 55)⟩,⟨⟨Z322,Z4017,Z322,Z322⟩,(R (R Z1179 u95 95) u119 119),Z2067,(R u125 Z3211 125)⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,(R u82 Z1334 82),Z2252,Z3582⟩,⟨Z724,Z1659,(R (R Z2641 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3960 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z345,Z4039,Z345,Z345⟩,Z1211,Z2117,Z3327⟩,⟨⟨Z543,(R Z4113 u62 62),Z543,Z543⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2330 48),Z3639⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),Z2680,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3979,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,Z1997,Z2994⟩,⟨⟨Z402,(R Z4057 u29 29),Z402,Z402⟩,Z1231,(R u98 Z2160 98),Z3439⟩,⟨⟨Z562,(R Z4131 u109 109),Z562,Z562⟩,(R u125 Z1483 125),(R u63 Z2394 63),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,(R (R Z2726 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z283,(R Z3997 u109 109),Z283,Z283⟩,Z1126,(R u48 Z2031 48),Z3111⟩,⟨⟨(R u65 Z449 65),Z4075,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R (R Z2219 u111 111) u123 123),Z3521⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1538,Z2538,Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),Z2783,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3943,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,(R Z1903 u109 109),Z2901⟩,⟨⟨Z330,Z4022,Z330,Z330⟩,Z1184,Z2077,(R u63 Z3269 63)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,Z1349,Z2265,Z3604⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨Z139,(R Z3965 u29 29),Z139,Z139⟩,(R Z1044 u29 29),(R u98 Z1948 98),Z2948⟩,⟨⟨Z349,Z4044,Z349,Z349⟩,Z1215,(R u34 Z2128 34),Z3337⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,Z1400,(R u48 Z2344 48),Z3651⟩,⟨(R (R u80 Z825 80) u112 112),Z1746,Z2691,Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z3004⟩,⟨⟨(R u1 Z417 1),(R Z4061 u29 29),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1245,Z2172,Z3463⟩,⟨⟨Z575,Z4143,Z575,Z575⟩,(R Z1494 u95 95),(R u63 Z2401 63),Z3726⟩,⟨(R u18 Z890 18),Z1794,Z2736,Z3906⟩⟩,⟨⟨⟨Z300,Z4005,Z300,Z300⟩,Z1135,Z2043,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,(R u18 Z1290 18),Z2223,Z3540⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,Z1542,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨Z926,(R u98 Z1829 98),Z2800,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3930 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z941,Z1852,Z2859⟩,⟨⟨Z314,Z4010,Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),(R Z2058 u112 112),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z491,Z4089,Z491,Z491⟩,(R u18 Z1305 18),Z2233,Z3559⟩,⟨⟨(R Z666 u109 109),Z4165,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1606,(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z982 18),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z335,Z4030,Z335,Z335⟩,Z1196,Z2094,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R (R Z1367 u31 31) u59 59),Z2285,Z3618⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2655,Z3847⟩⟩,⟨⟨⟨Z194,(R Z3971 u109 109),Z194,Z194⟩,Z1057,Z1971,(R Z2962 u123 123)⟩,⟨⟨(R u80 Z384 80),(R Z4049 u62 62),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1223,(R u98 Z2145 98),Z3385⟩,⟨⟨Z555,(R Z4123 u62 62),Z555,Z555⟩,Z1411,(R (R Z2377 u109 109) u112 112),Z3686⟩,⟨Z830,Z1768,Z2699,Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3990,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),(R u48 Z2019 48),Z3071⟩,⟨⟨(R u1 Z426 1),Z4067,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,(R Z2195 u59 59),Z3489⟩,⟨⟨(R u80 Z604 80),Z4149,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1527,(R u48 (R Z2459 u16 16) 48),Z3756⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),Z2753,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,Z1867,Z2878⟩,⟨⟨Z318,Z4014,Z318,Z318⟩,Z1167,(R Z2063 u112 112),(R u125 Z3208 125)⟩,⟨⟨Z504,Z4093,Z504,Z504⟩,(R u82 Z1323 82),(R u48 Z2241 48),Z3575⟩,⟨(R Z670 u109 109),(R (R Z1631 u16 16) u31 31),(R (R Z2619 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u98 Z1932 98),Z2932⟩,⟨⟨Z342,Z4035,Z342,Z342⟩,Z1202,(R Z2112 u109 109),Z3321⟩,⟨⟨Z539,Z4110,Z539,Z539⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2300 u61 61),Z3633⟩,⟨(R u80 Z808 80),(R u98 Z1735 98),Z2673,Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1071,(R Z1984 u55 55),(R Z2990 u62 62)⟩,⟨⟨(R u80 Z397 80),(R Z4053 u29 29),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1227,(R u98 Z2154 98),Z3424⟩,⟨⟨Z559,(R Z4128 u109 109),Z559,Z559⟩,Z1478,(R u63 (R u48 Z2388 48) 63),Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2721 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨Z277,Z3994,Z277,Z277⟩,(R u82 Z1115 82),(R u48 Z2026 48),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1274,Z2205,Z3498⟩,⟨⟨Z620,Z4153,Z620,Z620⟩,Z1532,Z2512,Z3762⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R Z2779 u62 62),(R Z3917 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3939 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,Z1882,(R Z2884 u55 55)⟩,⟨⟨Z323,(R Z4018 u29 29),Z323,Z323⟩,(R (R Z1180 u95 95) u119 119),Z2070,(R u125 Z3212 125)⟩,⟨⟨Z513,Z4097,Z513,Z513⟩,(R Z1337 u92 92),Z2253,Z3585⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z346,(R Z4040 u109 109),Z346,Z346⟩,Z1212,(R u34 Z2119 34),Z3328⟩,⟨⟨Z544,(R Z4114 u109 109),Z544,Z544⟩,Z1395,(R u48 Z2331 48),Z3641⟩,⟨(R u80 Z815 80),(R u98 Z1740 98),Z2681,Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3980 u62 62),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨⟨Z406,(R Z4058 u29 29),Z406,Z406⟩,Z1234,(R u98 Z2163 98),Z3445⟩,⟨⟨Z563,(R (R Z4132 u62 62) u109 109),Z563,Z563⟩,(R u125 Z1491 125),(R u63 Z2396 63),Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,(R u125 Z2731 125),(R Z3902 u29 29)⟩⟩,⟨⟨⟨Z289,(R Z3998 u109 109),Z289,Z289⟩,Z1129,Z2034,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R Z2220 u123 123),Z3524⟩,⟨⟨(R Z643 u29 29),(R Z4157 u62 62),(R Z643 u29 29),(R Z643 u29 29)⟩,Z1539,Z2539,Z3786⟩,⟨Z917,(R u98 Z1826 98),Z2793,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,(R Z1904 u109 109),Z2904⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,Z1187,Z2080,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z522,(R Z4101 u62 62),Z522,Z522⟩,Z1355,Z2269,Z3613⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R u65 Z1689 65) 98),Z2647,Z3835⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3966,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1048 u29 29),(R u98 Z1950 98),(R u125 Z2955 125)⟩,⟨⟨Z352,Z4045,Z352,Z352⟩,Z1216,(R u34 Z2131 34),Z3339⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,Z1401,(R Z2354 u62 62),Z3680⟩,⟨(R (R u80 Z826 80) u112 112),Z1754,Z2693,Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3985 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),Z3007⟩,⟨⟨(R u1 Z420 1),(R Z4062 u29 29),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,Z2174,Z3464⟩,⟨⟨Z585,Z4144,Z585,Z585⟩,Z1500,(R u63 Z2402 63),Z3733⟩,⟨(R u18 Z894 18),Z1795,(R u125 Z2743 125),Z3907⟩⟩,⟨⟨⟨Z302,Z4006,Z302,Z302⟩,(R (R Z1151 u31 31) u55 55),Z2044,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4081,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1293 18),(R u48 Z2224 48),Z3542⟩,⟨⟨Z650,(R Z4161 u62 62),Z650,Z650⟩,Z1545,(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨Z934,(R u98 Z1836 98),Z2801,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1854,Z2871⟩,⟨⟨Z315,Z4011,Z315,Z315⟩,Z1156,(R Z2059 u112 112),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z495,Z4090,Z495,Z495⟩,(R u18 Z1306 18),(R u48 Z2235 48),Z3560⟩,⟨⟨(R Z667 u109 109),(R Z4166 u62 62),(R Z667 u109 109),(R Z667 u109 109)⟩,Z1617,Z2594,Z3806⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),(R u34 Z1916 34),(R Z2911 u128 128)⟩,⟨⟨Z336,Z4031,Z336,Z336⟩,Z1197,Z2100,Z3317⟩,⟨⟨Z530,Z4107,Z530,Z530⟩,Z1381,Z2294,Z3619⟩,⟨(R u80 Z804 80),(R u98 Z1730 98),Z2656,Z3848⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3973,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1063,(R Z1979 u55 55),Z2965⟩,⟨⟨(R u80 Z387 80),(R Z4050 u29 29),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1224,(R u98 Z2148 98),Z3397⟩,⟨⟨Z556,(R Z4125 u109 109),Z556,Z556⟩,Z1412,(R (R Z2378 u109 109) u112 112),Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,Z2700,Z3895⟩⟩,⟨⟨⟨Z244,Z3991,Z244,Z244⟩,(R u82 Z1109 82),(R u48 Z2020 48),Z3087⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1265,(R Z2196 u59 59),Z3493⟩,⟨⟨(R Z615 u92 92),Z4150,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1528,(R u48 (R Z2460 u16 16) 48),Z3758⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2756,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,Z1868,(R Z2880 u55 55)⟩,⟨⟨Z319,(R Z4015 u62 62),Z319,Z319⟩,(R Z1176 u95 95),Z2064,(R u125 Z3209 125)⟩,⟨⟨(R Z507 u66 66),Z4094,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1331 82),(R u48 Z2242 48),Z3578⟩,⟨Z671,(R u80 Z1646 80),(R (R Z2620 u55 55) u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z343,Z4037,Z343,Z343⟩,Z1208,(R Z2115 u109 109),Z3323⟩,⟨⟨Z541,Z4111,Z541,Z541⟩,(R (R Z1391 u92 92) u123 123),(R Z2302 u61 61),Z3635⟩,⟨(R u80 Z809 80),(R u98 Z1736 98),Z2678,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3977,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1072,Z1985,(R Z2991 u62 62)⟩,⟨⟨Z398,(R Z4054 u29 29),Z398,Z398⟩,Z1228,(R u98 Z2157 98),Z3432⟩,⟨⟨Z560,(R Z4129 u109 109),Z560,Z560⟩,(R u125 Z1480 125),(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1779,(R (R Z2722 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z281,Z3995,Z281,Z281⟩,(R u82 Z1119 82),(R u48 Z2028 48),(R Z3094 u59 59)⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1277,Z2211,Z3506⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1534,Z2525,Z3763⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2781,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3941,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z964,Z1894,Z2897⟩,⟨⟨Z328,Z4019,Z328,Z328⟩,(R (R Z1181 u95 95) u119 119),Z2074,(R Z3229 u128 128)⟩,⟨⟨Z517,Z4098,Z517,Z517⟩,Z1341,Z2257,Z3587⟩,⟨(R Z746 u16 16),(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u98 Z1943 98),(R u125 Z2945 125)⟩,⟨⟨Z347,Z4042,Z347,Z347⟩,Z1213,(R u34 Z2122 34),Z3333⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,Z1398,(R u48 Z2333 48),Z3642⟩,⟨(R u80 Z817 80),(R u98 Z1742 98),Z2682,Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3982,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R Z2006 u111 111),Z3001⟩,⟨⟨(R u1 Z411 1),(R Z4059 u29 29),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2166,Z3460⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,(R u125 Z1492 125),(R u63 Z2398 63),Z3722⟩,⟨(R u18 Z885 18),Z1791,(R u125 Z2734 125),Z3903⟩⟩,⟨⟨⟨Z293,Z4003,Z293,Z293⟩,Z1130,Z2040,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4077,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1287,(R (R Z2221 u111 111) u123 123),Z3538⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1540,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨Z922,(R u98 Z1827 98),Z2794,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3945 u29 29),(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1905,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z332,(R Z4024 u109 109),Z332,Z332⟩,Z1190,Z2083,(R u63 Z3271 63)⟩,⟨⟨Z524,(R Z4102 u62 62),Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),(R Z2271 u112 112),Z3614⟩,⟨(R u80 Z751 80),(R u98 (R u65 Z1692 65) 98),Z2652,Z3837⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,Z1051,Z1955,(R u125 Z2956 125)⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,Z1217,(R u34 Z2134 34),Z3341⟩,⟨⟨Z550,Z4120,Z550,Z550⟩,Z1404,Z2374,Z3682⟩,⟨(R (R u80 Z827 80) u112 112),Z1763,Z2694,Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3986 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),Z2011,Z3012⟩,⟨⟨(R u1 Z421 1),(R Z4063 u29 29),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1256 u29 29),Z2179,Z3465⟩,⟨⟨(R Z588 u16 16),Z4145,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1512,(R u48 Z2446 48),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,(R u125 Z2744 125),(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z308,Z4007,Z308,Z308⟩,(R Z1152 u55 55),Z2047,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z486,Z4082,Z486,Z486⟩,(R u18 Z1297 18),(R u48 Z2228 48),Z3543⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,Z1546,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z935,(R u98 Z1837 98),Z2802,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
