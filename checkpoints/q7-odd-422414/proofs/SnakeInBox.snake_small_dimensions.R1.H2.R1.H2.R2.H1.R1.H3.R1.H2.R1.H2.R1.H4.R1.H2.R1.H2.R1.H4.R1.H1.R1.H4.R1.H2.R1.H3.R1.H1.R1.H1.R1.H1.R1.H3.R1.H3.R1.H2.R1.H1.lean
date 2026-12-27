import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15033213024) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106115288719529) (lf 68725987057693) (lf 3162439)) (node (lf 101165338624136) (lf 35738222010417) (lf 1612345848116068390) (lf 3342709)) (node (lf 3288670247) (lf 129207314784459) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 92484965266054652776169490) (lf 1089988771796639890) (lf 1139544861982818492) (lf 136351656640566))) (node (node (node (lf 92919001325703) (lf 16913309820) (lf 92919001325703) (lf 92919001325703)) (lf 9150449853405299277976) (lf 139103053717661) (lf 3211609)) (node (lf 12684861589) (lf 680003) (lf 136904835915945) (lf 3383707)) (node (lf 58827831861259) (lf 15906611405) (lf 66528306159669) (lf 12886237248)) (node (lf 3557187605) (lf 48934106587207) (lf 3187075) (lf 113262583201856))) (node (node (lf 1187857) (lf 68723570860085) (lf 53332555735073) (lf 3162467)) (node (lf 319523) (lf 56630151012359) (lf 8389501035) (lf 119856431841296)) (node (lf 12684992683) (lf 53331750412305) (lf 9298276040563618513076) (lf 16241680498)) (node (lf 34638441930803) (lf 53332287348809) (lf 3260709) (lf 15435874371))) (node (node (lf 46731190542357) (lf 139100906021037) (lf 1089997568963535010) (lf 3285391)) (node (lf 1876141) (lf 7047159881) (lf 1892527) (lf 113259898847256)) (node (lf 3288670225) (lf 63227623530515) (lf 16712106168) (lf 15704899690)) (node (lf 35737953558581) (lf 14832853203) (lf 3522875) (lf 123159664394326)))) (node (node (node (node (lf 10872832134) (lf 133055940280416) (lf 10872832134) (lf 10872832134)) (lf 136901614297257) (lf 123709890978005) (lf 3408207)) (node (lf 101165338624136) (lf 96718788228421268288241696) (lf 15638257863) (lf 3424633)) (node (lf 7046832169) (lf 1679437) (lf 134706483716307) (lf 126454307012636)) (node (lf 133602945179827) (lf 6241820755) (lf 210015311609918) (lf 113262180548666))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 11584834534455804051498) (lf 9298167940976811344028) (lf 3473755)) (node (lf 18143888220177) (lf 1745097) (lf 59930565173323) (lf 3506559)) (node (lf 129205167038635) (lf 1504253957957607498) (lf 68727597867061) (lf 14362001443)) (node (lf 7852236853) (lf 12617996333166656897046) (lf 3350935) (lf 12885729344))) (node (node (lf 1204243) (lf 35738221977629) (lf 106390194929471083827036192) (lf 3408231)) (node (lf 1368227) (lf 127008023060679) (lf 8389501005) (lf 126453501706256)) (node (lf 15906349229) (lf 5436416017) (lf 2039929) (lf 16912769148)) (node (lf 30239992635415) (lf 48934106505241) (lf 3211559) (lf 16912449603))) (node (node (lf 47830433718291) (lf 106115557073053) (lf 860261) (lf 3457393)) (node (lf 56628540153895) (lf 15638077641) (lf 7315726417) (lf 15369175064)) (node (lf 106114751783057) (lf 63228026183699) (lf 2072701) (lf 102266795671606)) (node (lf 66524816023607) (lf 53332555817037) (lf 3408193) (lf 128657222615126)))) (node (node (node (node (lf 9666409167489918369799) (lf 15436914790) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 136901614280857) (lf 139103053766869) (lf 3539279)) (node (lf 12550643859) (lf 106115557171377) (lf 1908841) (lf 3187075)) (node (lf 15637749927) (lf 6241787981) (lf 134156727894194) (lf 138548935098396)) (node (lf 133602945163411) (lf 7852499029) (lf 8658067521) (lf 12483076154))) (node (node (node (lf 1187975) (lf 136355683172466) (lf 1187975) (lf 1187975)) (lf 12685107371) (lf 6510338135) (lf 3318163)) (node (lf 53328528777233) (lf 1876181) (lf 1630362445917274154) (lf 9663963152)) (node (lf 1417261) (lf 1712335) (lf 112434676557187076642734132) (lf 15033172003)) (node (lf 12148170901) (lf 14430126278) (lf 3383707) (lf 133053792796736))) (node (node (lf 5570453523) (lf 68723570810909) (lf 1843408) (lf 3309929)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 139104127639725) (lf 138548129792016)) (node (lf 1450159) (lf 123709085573265) (lf 66527500640313) (lf 1425475)) (node (lf 101717107957927) (lf 66526963769369) (lf 3162419) (lf 13825253454))) (node (node (lf 47832446984199) (lf 139100905906333) (lf 1908965) (lf 3359091)) (node (lf 100617059377319) (lf 50033081294923) (lf 1657395038865129552) (lf 136349643374616)) (node (lf 864788446912544912) (lf 120410953392339) (lf 14020102025498824769596) (lf 117659958689846)) (node (lf 66524816023605) (lf 51133398294557) (lf 3522881) (lf 123159932829786)))) (node (node (node (node (lf 1630343) (lf 16242221170) (lf 1630343) (lf 1630343)) (lf 136901614182553) (lf 123709890928797) (lf 3424599)) (node (lf 119859250954386) (lf 12953518256) (lf 8121032777) (lf 3416479)) (node (lf 12416524425) (lf 15906480331) (lf 133605831098546) (lf 12215148598)) (node (lf 8929061900174174208146) (lf 16443482325) (lf 1056865) (lf 133053390143546))) (node (node (lf 1433735) (lf 35738222026797) (lf 6376054863) (lf 3473761)) (node (lf 53330676293657) (lf 56630151028807) (lf 15772442827) (lf 102264245534736)) (node (lf 4094042157) (lf 5436465229) (lf 139104664576213) (lf 15436374118)) (node (lf 16443187381) (lf 14430126278) (lf 3178785) (lf 14362001475))) (node (node (lf 1728659) (lf 106115557187757) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1417385) (lf 7047028807) (lf 1925351) (lf 100065759117336)) (node (lf 1450033) (lf 1728595) (lf 13872528070709319761976) (lf 15033811040)) (node (lf 101167352135846) (lf 12765570287955625001034) (lf 3522871) (lf 133054732320846))) (node (node (lf 48930482233367) (lf 4362592311) (lf 57731273482311) (lf 3506547)) (node (lf 127005875364007) (lf 58829174300683) (lf 1990771) (lf 100066027552796)) (node (lf 63225610018867) (lf 120410953375891) (lf 139104597410012) (lf 15369420854)) (node (lf 66524279021593) (lf 68725987057749) (lf 3227973) (lf 128657491050586))))) (node (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 106115288719513) (lf 68725718556701) (lf 3211591)) (node (lf 10268868744) (lf 35738221944865) (lf 1612345298024710182) (lf 3252619)) (node (lf 3825541159) (lf 129207314800843) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 92487031301390908245950482) (lf 1089990970819895442) (lf 1056863) (lf 138550679928886))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 1531963) (lf 139103053652125) (lf 3359067)) (node (lf 14832345237) (lf 811075) (lf 136904835670185) (lf 3408255)) (node (lf 10994520700901422022666) (lf 1695823) (lf 68727329415253) (lf 1335363)) (node (lf 7852171315) (lf 48934106587159) (lf 3195139) (lf 117660629778496))) (node (node (lf 11879456905) (lf 33539064438813) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 352291) (lf 56630687883271) (lf 7315742797) (lf 123154966773776)) (node (lf 15906218155) (lf 5436465169) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 31339772796967) (lf 66526963769431) (lf 3309861) (lf 15704342595))) (node (node (lf 86321931657363) (lf 139100906021021) (lf 1089999767986790562) (lf 3375473)) (node (lf 1876149) (lf 14027399367) (lf 1695919) (lf 117657945423896)) (node (lf 4362477585) (lf 63228026216531) (lf 136905574121656) (lf 16241770610)) (node (lf 66524279136309) (lf 120960977617098) (lf 3244349) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 136901614297241) (lf 123709890977997) (lf 3440975)) (node (lf 1286291) (lf 96718788228421268288176160) (lf 15504007367) (lf 3449251)) (node (lf 7046897705) (lf 5436448843) (lf 134706483716275) (lf 128653330300956)) (node (lf 133603213615283) (lf 7852433491) (lf 8658067577) (lf 117660227125306))) (node (node (node (lf 900812294115631238) (lf 133056611369066) (lf 900812294115631238) (lf 900812294115631238)) (lf 1414164371881812018) (lf 9298167940976811278492) (lf 3490139)) (node (lf 35736342732825) (lf 1876169) (lf 59930564976683) (lf 3539327)) (node (lf 129205167055019) (lf 1504253957957607494) (lf 66528305913909) (lf 14362632278)) (node (lf 93091568025198314593337364) (lf 12617996333166656798742) (lf 3449251) (lf 15369502784))) (node (node (lf 3422724115) (lf 68723839311925) (lf 15101296848) (lf 3424615)) (node (lf 1400995) (lf 118210990497927) (lf 8389500973) (lf 128652524994576)) (node (lf 8707709976289488486540) (lf 6510223377) (lf 66528306077785) (lf 12215238710)) (node (lf 11437260579666835947558) (lf 66526426882073) (lf 3309863) (lf 117661569302606))) (node (node (lf 47830433718279) (lf 139101174472877) (lf 893029) (lf 3482023)) (node (lf 56628540137479) (lf 14027399305) (lf 7315726385) (lf 126454038577176)) (node (lf 106114751766673) (lf 102157552558725185994768402) (lf 68727329366109) (lf 105565330604086)) (node (lf 66524279136297) (lf 68725987057755) (lf 3440961) (lf 133055269191766)))) (node (node (node (node (lf 1122439) (lf 15704342629) (lf 1122439) (lf 1122439)) (lf 106115288604825) (lf 139103053766861) (lf 3162451)) (node (lf 1532051) (lf 106115490054320) (lf 8121032807) (lf 3219847)) (node (lf 12416589993) (lf 7315529805) (lf 134156727763122) (lf 1425443)) (node (lf 133603213598867) (lf 14832804051) (lf 1056889) (lf 15369453626))) (node (node (node (lf 13892722823) (lf 138554706460786) (lf 13892722823) (lf 13892722823)) (lf 103366643826858) (lf 6510338127) (lf 3375457)) (node (lf 53330676293661) (lf 125358554317000) (lf 1630361895557480490) (lf 10939924496)) (node (lf 3288703019) (lf 13893198023) (lf 139104933028083) (lf 15033720928)) (node (lf 16443154611) (lf 1761490) (lf 3522823) (lf 136352327729216))) (node (node (lf 1220755) (lf 68723570745373) (lf 1859683) (lf 3342697)) (node (lf 1384611) (lf 1035941177416278150) (lf 130307900154029) (lf 85772107743256)) (node (lf 11745452199) (lf 123709085556881) (lf 13872528070710125199448) (lf 13825851470)) (node (lf 101167352135846) (lf 103972048106303450790821912) (lf 3391797) (lf 15369617486))) (node (node (lf 1253401) (lf 7084401006900703232156) (lf 1941733) (lf 3391859)) (node (lf 100616656707719) (lf 58829174317131) (lf 1657395038865129520) (lf 138548666662936)) (node (lf 864788446912512144) (lf 133605092925651) (lf 14020102025498287898684) (lf 119858981978166)) (node (lf 66524279119897) (lf 68725718605901) (lf 3547567) (lf 14630559834)))) (node (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 7084382990303170461848) (lf 139103322218701) (lf 3473751)) (node (lf 1286173) (lf 106115490054320) (lf 8121032745) (lf 3441021)) (node (lf 15637881001) (lf 14832771277) (lf 2007157) (lf 12482723875)) (node (lf 1482805) (lf 14832803989) (lf 1056833) (lf 136351925076026))) (node (node (lf 1695879) (lf 35738222026781) (lf 1843297) (lf 3490145)) (node (lf 53330676293649) (lf 56630687899719) (lf 15772442795) (lf 105562780467216)) (node (lf 7315267629) (lf 53331750412361) (lf 139104664576181) (lf 15704342563)) (node (lf 12685058197) (lf 53332287348821) (lf 3293473) (lf 14630469699))) (node (node (lf 14161436819) (lf 106115557187741) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 1482921) (lf 4899528713) (lf 1925327) (lf 102264782405656)) (node (lf 4362477613) (lf 50033618231379) (lf 136905641238713) (lf 1425509)) (node (lf 12349530278) (lf 1558297154291458130) (lf 3359035) (lf 136353267253326))) (node (node (lf 48932092911641) (lf 4228341815) (lf 57731273482279) (lf 3539315)) (node (lf 127005875298439) (lf 58829979607051) (lf 64329148555347) (lf 102265050841116)) (node (lf 32439150206995) (lf 133605092909203) (lf 139104597409980) (lf 126456051843126)) (node (lf 106115288719541) (lf 53332555767837) (lf 3260741) (lf 133055537627226))))) (node (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 136902151184567) (lf 68725718491165) (lf 3162443)) (node (lf 12349284500) (lf 35737953509409) (lf 15638257891) (lf 3375481)) (node (lf 7046766631) (lf 119860593524939) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 102816619602099) (lf 1744981) (lf 1056831) (lf 105565599039546))) (node (node (node (lf 92919001391241) (lf 133056342933606) (lf 92919001391241) (lf 92919001391241)) (lf 34638710399019) (lf 9298167940976811344076) (lf 3391835)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 3441023)) (node (lf 10994736873683535806474) (lf 44535523139655) (lf 68727329415221) (lf 13825064995)) (node (lf 4094107701) (lf 48934106488855) (lf 3293443) (lf 119859653066816))) (node (node (lf 14026940553) (lf 68723570860077) (lf 106390194929471084095537184) (lf 3342691)) (node (lf 417827) (lf 98530627489893313900199942) (lf 7315742765) (lf 9664503824)) (node (lf 12685025453) (lf 6510223437) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 31339772796951) (lf 53332287348761) (lf 3326245) (lf 16241279043))) (node (node (lf 954862087250813074) (lf 106115557138589) (lf 1876069) (lf 3408241)) (node (lf 1026919682631073954) (lf 15638012103) (lf 128658297176238) (lf 119856968712216)) (node (lf 106114751783085) (lf 50033618214931) (lf 16712007864) (lf 16644423800)) (node (lf 35737953558569) (lf 1810525) (lf 3350935) (lf 15369683030)))) (node (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 106115288703129) (lf 139103322218715) (lf 3457359)) (node (lf 1532061) (lf 96718788228421268019740704) (lf 15504007335) (lf 3473785)) (node (lf 11879653543) (lf 6241755211) (lf 134706483585203) (lf 133051376877596)) (node (lf 102816619585683) (lf 6241853525) (lf 1056893) (lf 119859250413626))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 1414164371881812010) (lf 9298154428528259072156) (lf 3539291)) (node (lf 53328528777241) (lf 1745101) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 837765199746654370) (lf 1504253957890457670) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 12416622771) (lf 12617996332616565440534) (lf 3482023) (lf 126456722931776))) (node (node (lf 3422740499) (lf 68723839311917) (lf 1843420) (lf 3457383)) (node (lf 1466531) (lf 127007083520135) (lf 110016824868412175078228012) (lf 133050571571216)) (node (lf 97318524510375) (lf 123709085573325) (lf 66528306077753) (lf 12483674170)) (node (lf 11437260579666835947542) (lf 66526963769429) (lf 3162411) (lf 119860592590926))) (node (node (lf 47832447000599) (lf 139101174472861) (lf 958565) (lf 3506545)) (node (lf 10846928731713944436742) (lf 1044949476249747592) (lf 7315529777) (lf 128653061865496)) (node (lf 106114751733905) (lf 102158438002440724053245970) (lf 14020102025498824900700) (lf 12214362166)) (node (lf 66524279136281) (lf 53332555816989) (lf 3473729) (lf 136353804124246)))) (node (node (node (node (lf 13355786375) (lf 15705350250) (lf 13355786375) (lf 13355786375)) (lf 136902151184553) (lf 139103053766813) (lf 3359063)) (node (lf 1794195) (lf 12953551032) (lf 7047274569) (lf 3375485)) (node (lf 11879653513) (lf 7315628109) (lf 1099011914909499570) (lf 1425571)) (node (lf 6863008549520194945170) (lf 16443416787) (lf 8658034785) (lf 126456320278586))) (node (node (node (lf 1433745) (lf 138555109113976) (lf 1433745) (lf 1433745)) (lf 1548349) (lf 6376087639) (lf 3408225)) (node (lf 35736342700049) (lf 1630279) (lf 15906726115) (lf 11678122000)) (node (lf 4094009387) (lf 1712209) (lf 136905641320661) (lf 1876003)) (node (lf 12685090997) (lf 14430126278) (lf 3522841) (lf 138551351017536))) (node (node (lf 12013707411) (lf 95507501207548606221221916) (lf 63229100089443) (lf 3359083)) (node (lf 1417379) (lf 1646665) (lf 139104127393965) (lf 10939990040)) (node (lf 1433771) (lf 123709085524113) (lf 13872528070710125199416) (lf 14362722390)) (node (lf 101167352135846) (lf 1794139) (lf 3408183) (lf 126457662455886))) (node (node (lf 48929945346069) (lf 9298010295745849426076) (lf 2007269) (lf 3424627)) (node (lf 127005875314855) (lf 58829979639883) (lf 1657395038864932912) (lf 10940022812)) (node (lf 1466419) (lf 133605361361107) (lf 139104664527069) (lf 123157516910646)) (node (lf 66524816023593) (lf 51133398229021) (lf 3178821) (lf 15369715802)))) (node (node (node (node (lf 13745036271623) (lf 16644874360) (lf 13745036271623) (lf 13745036271623)) (lf 9150449853405433594024) (lf 123709890863261) (lf 3490135)) (node (lf 10478164998020239958036) (lf 581699) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 1400875) (lf 15906513101) (lf 68727597867123) (lf 12483584058)) (node (lf 3825639475) (lf 16443416725) (lf 8657838145) (lf 138550948364346))) (node (node (lf 1695919) (lf 68723839311931) (lf 53332555800657) (lf 3514795)) (node (lf 10625756950164750401552) (lf 56630687948871) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 7315365933) (lf 5436465225) (lf 139104933028053) (lf 15704809578)) (node (lf 16443220149) (lf 66526426882133) (lf 3178789) (lf 15033172035))) (node (node (lf 15944596496403) (lf 139101174472891) (lf 133606435250403) (lf 3178861)) (node (lf 1876137) (lf 5973352521) (lf 1925295) (lf 105563317338136)) (node (lf 35737416572945) (lf 63227757764691) (lf 16712106216) (lf 1876142)) (node (lf 12282380454) (lf 1558297154291458122) (lf 3391803) (lf 138552290541646))) (node (node (lf 84628054252200188107210772) (lf 1581121) (lf 1612345848116297798) (lf 3277173)) (node (lf 8486285992611741450374) (lf 99739700883462732043010058) (lf 64329148555315) (lf 105563585773596)) (node (lf 63225878454323) (lf 133605361344659) (lf 139104597278908) (lf 128655075131446)) (node (lf 101717107974297) (lf 68725987057741) (lf 3293509) (lf 136354072559706))))) (node (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 101717107875993) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 12349284488) (lf 96718788228421268288241712) (lf 128108608643271) (lf 3408249)) (node (lf 3825606697) (lf 128656686547147) (lf 1666395090623021106) (lf 15369207836)) (node (lf 100617462112403) (lf 5973385299) (lf 778303) (lf 12482797626))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 33539064487979) (lf 8265136760400524181660) (lf 3440987)) (node (lf 990895282651824268) (lf 1679561) (lf 1925227) (lf 3473791)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 68727597867093) (lf 13825761358)) (node (lf 7852204085) (lf 12617996333166656897094) (lf 3326211) (lf 123158187999296))) (node (node (lf 114910844559497) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3359079)) (node (lf 811043) (lf 118211393167559) (lf 68726792478765) (lf 15369109520)) (node (lf 15906250925) (lf 6510223433) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 34638307680279) (lf 66526426882121) (lf 3162407) (lf 16643981379))) (node (node (lf 954862087519248530) (lf 139101174472885) (lf 827491) (lf 3441009)) (node (lf 1368103) (lf 13490512009) (lf 8657936489) (lf 123155503644696)) (node (lf 106114751783081) (lf 63227757748243) (lf 136905574121656) (lf 16912859260)) (node (lf 35737953558553) (lf 53332555817045) (lf 3375425) (lf 126458199326806)))) (node (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 136902151184565) (lf 123709890977949) (lf 3490127)) (node (lf 1794205) (lf 96718788228420168508112928) (lf 1044962122311188646) (lf 3506553)) (node (lf 12416524455) (lf 7315497035) (lf 134156727894226) (lf 136349911810076)) (node (lf 133603213631667) (lf 7852466261) (lf 8658067553) (lf 123157785346106))) (node (node (node (lf 112160656195725) (lf 138554169589866) (lf 112160656195725) (lf 112160656195725)) (lf 12685107379) (lf 6510338139) (lf 3244381)) (node (lf 35736342732817) (lf 1876173) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 1053937981860438178) (lf 14027448519) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 12685058227) (lf 14430126278) (lf 3547567) (lf 128655746220096))) (node (node (lf 5570224147) (lf 68723839311901) (lf 15101296848) (lf 3506535)) (node (lf 1859747) (lf 127008023109831) (lf 139104127639757) (lf 136349106503696)) (node (lf 11879702695) (lf 123709085573321) (lf 66528305946681) (lf 12886327360)) (node (lf 11437260579666835849238) (lf 66526963769417) (lf 3244331) (lf 123159127523406))) (node (node (lf 47832446984211) (lf 139100905971869) (lf 1876195) (lf 3539313)) (node (lf 10847144904496058220550) (lf 1663051) (lf 7047094321) (lf 133051108442136)) (node (lf 797232803100295312) (lf 102158438020455122562727954) (lf 14020102025498824900668) (lf 113261912113206)) (node (lf 35737953542169) (lf 68725718605909) (lf 3506497) (lf 138552827412566)))) (node (node (node (node (lf 1368199) (lf 16241279077) (lf 1368199) (lf 1368199)) (lf 136902151184537) (lf 139103322218709) (lf 3408215)) (node (lf 1794235) (lf 12953551024) (lf 7047274537) (lf 3391869)) (node (lf 15637815465) (lf 14832738507) (lf 1099011914909499570) (lf 12214255651)) (node (lf 8929043885775664726162) (lf 14295916693) (lf 8658034753) (lf 128655343566906))) (node (node (lf 1695889) (lf 35738222026805) (lf 6376087631) (lf 3440993)) (node (lf 53328528744465) (lf 47834058006599) (lf 15906726091) (lf 100065222246416)) (node (lf 3020251149) (lf 53331750412365) (lf 136905641320629) (lf 15435874339)) (node (lf 12416622741) (lf 1761478) (lf 3522845) (lf 13825065027))) (node (node (lf 1466515) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 1482915) (lf 5973286983) (lf 1067481769849749676) (lf 11678187544)) (node (lf 1433767) (lf 941365585509941392) (lf 13872528070710125068344) (lf 14631157850)) (node (lf 12349530290) (lf 51133398278219) (lf 3424567) (lf 128656685744206))) (node (node (lf 31338296188951) (lf 4362592315) (lf 1892455) (lf 3473779)) (node (lf 100617059360903) (lf 50033081278475) (lf 1657395038596497456) (lf 11678220316)) (node (lf 32439284441139) (lf 133605361377491) (lf 139104664395965) (lf 12214640694)) (node (lf 66524816023577) (lf 68725718605853) (lf 3195205) (lf 126458467762266)))) (node (node (node (node (lf 40133852274697) (lf 16912449637) (lf 40133852274697) (lf 40133852274697)) (lf 9150418326558640242840) (lf 139103322218653) (lf 3539287)) (node (lf 10478164998020239958028) (lf 614467) (lf 136904835915977) (lf 3359103)) (node (lf 58827831877675) (lf 14027432077) (lf 66528306159701) (lf 12885426211)) (node (lf 4094074931) (lf 1761367) (lf 3162371) (lf 12885450816))) (node (node (lf 113261375783046) (lf 33539064504349) (lf 53332555800609) (lf 3539297)) (node (lf 10625756967207516176400) (lf 47834057990151) (lf 1941613) (lf 117657408552976)) (node (lf 11879686315) (lf 6510223439) (lf 139104933028021) (lf 16241279011)) (node (lf 1499191) (lf 48934106603545) (lf 3195173) (lf 1876035))) (node (node (lf 46732801122323) (lf 139100906021045) (lf 1053968771944571042) (lf 3244397)) (node (lf 1482925) (lf 7047094345) (lf 1892559) (lf 10201096216)) (node (lf 4362477609) (lf 63228026200147) (lf 136905574121656) (lf 15436464230)) (node (lf 1515577) (lf 1558297154224275530) (lf 3440955) (lf 119861129461846))) (node (node (lf 84628054252200188107210760) (lf 35738356228145) (lf 1612345848116297766) (lf 3309941)) (node (lf 1384489) (lf 120410416455883) (lf 64329148424243) (lf 113260167282716)) (node (lf 63225878470707) (lf 981902380739747986) (lf 139104060407996) (lf 133053121708086)) (node (lf 136901614297269) (lf 53332555702301) (lf 3342661) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133241bc377075d 0x58c3a7483988d6 0x10cc193483b8d6a 0xa8c23e483d867e) (w 0x31c23f483f853a 0x20ec27b48418182 0x211635086469087 0x211e40284931015)) (q (w 0x179a424c3d10dd5 0x16bc2f8484b8d42 0x209c42488048be3 0x213634586889093) (w 0x213e344868b0ccd 0x1d2a428c4930ebd 0x1a2c31b485384f2 0x215e22488558d12))) (q (q (w 0x162242cc4930aa5 0x1a1242dc5b10d3e 0x1a84319485d8d42 0x2186350869e90bf) (w 0x1124431c5890c66 0x219e422868490cb 0x21a6249885908fa 0x1b222edc6a10bb5)) (q (w 0x18c42e1486b8696 0x21b615280d10bfa 0x120c437c5ad0c99 0x21ce08781d690e3) (w 0x1624430c8610d09 0x75a43bc85910eb 0x1a84331487983be 0x197a43ec69f10f7)))) (q (q (q (w 0xa9426685f90d06 0x2206354858890ff 0x1122441c23b0e1d 0x1da2442c34b016e) (w 0x210a443c27704f2 0x9dc3a648438926 0x15462a884f69113 0x18cc331828d0892)) (q (w 0x64c004488b8bce 0x1a442e8488d819a 0x3440c185bd0ba3 0x224611e8286911f) (w 0x15ba449c1b90a8d 0x22562c585290482 0x191a44bc2e3076d 0x13ca44cc4f110f6))) (q (q (w 0x13042498559109e 0x6b40ca489b8b16 0x5040a1857a913b 0x22862ed85e6913f) (w 0x1e943d3840d0f69 0x229610680e49147 0x229e34b86990c69 0x1dba454c72b0011)) (q (w 0x22b63a588ab807a 0x22457c7190011 0x16c434a48b18e92 0x22d613b828a9167) (w 0x183245bc63d0c75 0x85c2b348b98cd6 0x22ee2388475103a 0x175a307c63d0c1d))))) (q (q (q (q (w 0x1a642f445d78b56 0x1a8431148bd8d2e 0x1772460c633117f 0x16743c745dd8d32) (w 0x1cbc00448c38f0a 0x231645f86948e5f 0x22463c7210011 0x1c7400448c98e66)) (q (w 0x9d2466c08b1197 0x233e14a8299028a 0x106c20b834f0565 0x1622468c44d08a2) (w 0x105c15948d38d4a 0x51c14b48d58836 0x229246bc26b0afe 0x10e43ef48a58426))) (q (q (w 0x23443e548d9886e 0x11d4139857a91b7 0x237607080e308e6 0x1e8446fc4e30e9d) (w 0xd361a682b291c3 0x1f7c471c0950011 0x239621b84390e56 0x239e23984750af1)) (q (w 0x1852474c68b0c31 0x23ae34286158d42 0x182a476c66b0d4d 0x59414b48ef91d2) (w 0x1fb2479c26b11e3 0x23d63d1877103d2 0xaca47bc0f903b9 0xf0c3c048f98826)))) (q (q (q (w 0x18ca47dc7750ee2 0x1a6434b48fd8c2a 0x240608880e491ff 0x1dd43d381e91015) (w 0x95c0b380e49207 0x1e2c3f2872b0eaa 0x1d244524905828a 0x241e12c825d1042)) (q (w 0x1d9c484c16501c9 0x2292485c8210e92 0x1da43bc871904b2 0x22940b2874c921b) (w 0x1d9a487c71d0f26 0x392485c90b02ce 0xa92395c7e50e56 0x33411949118bea))) (q (q (w 0x11d42bd49138196 0x244c452891588e6 0x20843a480e4914b 0x83410988a50e93) (w 0x244e1358296914b 0x1e4c487879d01ca 0x1c7610682130e3a 0x16a606885a90b89)) (q (w 0x1e142e2c093118d 0x24662998560922f 0x2402484c1671211 0x15842b284750a6e) (w 0x11d428849018192 0x24c004491b88de 0x3340ee47198e32 0x24c397491d8192)))))) (q (q (q (q (q (w 0x17742ea491f812e 0x248e29985109243 0x181a492c8b30c0d 0x24a631989278d42) (w 0x1a64312492b8656 0xf6c497c617125b 0x24ce10b80889263 0x1eca49ac5330ab9)) (q (w 0x202a49bc5930b36 0x1eca49cc5930b32 0x202a49dc7a70b2a 0x24ee49d859d0b2e) (w 0x1d6407289091225 0x1cce3998803101a 0x15940de811701c9 0x1bca49ec1450ac2))) (q (q (w 0x3340ea493f8b1a 0x22ec49e89418192 0x80c14a82990a92 0x53c0d781d49177) (w 0x182a484c9411212 0x80c043493d8d16 0x250e1b187f69283 0x8ec3884945904a)) (q (w 0x212c34f4947847a 0x1c22425c5890516 0x1e624a4c7950476 0x1d9a4a5c70d0476) (w 0x12024a6c6f7049e 0x1c54004494f8926 0x247648e800892a3 0x14c1cd80a300cd)))) (q (q (q (w 0x1c9e393800892a7 0x143a4aac455100d 0x3f24abc46f08ea 0x18f435440fd8192) (w 0x95c0c282328d53 0x11c423a855e92b3 0x25760c681d692b7 0x1d924afc5ad0cd1)) (q (w 0x1fc24b0c7550786 0x258e382880d07ee 0x19d232ac6a10ca9 0x177e2ef86758d16) (w 0x1d4a4b2c6a10ce1 0xa224b3c7270072 0x1a642ea4969917a 0x19c6459867092d7))) (q (q (w 0x1a6a459c6850ab1 0x16ae34485710b56 0x15b44b6c8ff0d0d 0x2284115496f8aaa) (w 0x10dc3f848a18512 0x1a442cf49718f9e 0x25d628f855692e7 0x1a124bbc6990ce5)) (q (w 0x19224bcc50312ca 0x1eba339c6730d32 0x74a4bdc82d03d2 0x167c00041d382ea) (w 0x23fc332459f8b42 0x25f628e85048b43 0x1d3a4bfc0951191 0x1f324c0c74b03d2))))) (q (q (q (q (w 0x25c64b8842f0866 0x11822d7c5af0bc1 0x1a52230c0cf08de 0x10042b645e18bb6) (w 0x11ee23d81ca9307 0x15624c2c1e90519 0x21ec30349878926 0x19a42d685ec90f7)) (q (w 0x146c11a857c8b5b 0x124c1a584f69313 0x23e620888f89317 0x146c2be498d87c6) (w 0xf8c16388f8931f 0x196633586589323 0x15fc2bc81bd0a85 0x26560bf822a9327))) (q (q (w 0x1c9a32bc6990cad 0x8a24cbc8c90866 0xe642bf49998b5e 0x184e34886129337) (w 0x1a44302499d8bea 0xbf615282fd0bea 0x2542302c51d0fb9 0x13d24cfc03b007a)) (q (w 0x13042b949a182b2 0x269630a86629347 0x192a4d3c4c109e9 0x21cc07e49a98d16) (w 0x26ae20582b290e7 0x1bf24d6c40b07c5 0x1c8447149af848e 0x181e42e86069363)))) (q (q (q (w 0x1d3a312c96b0c49 0xde442ec8c70072 0x1e8c21b87a50772 0x25ae46f87a10872) (w 0x1c844b5801911c5 0x237c3d084370f4a 0x15940dc85448e43 0x6bc13948df8aba)) (q (w 0x25ae20489aa91c7 0x5c24d5c3cb0aad 0x1d3a0b8c17301b2 0x11543d7417389ba) (w 0x12442b249b38f5a 0x12924dbc1df136b 0x26e62ae85610236 0xd324ddc1170ac9))) (q (q (w 0x2544a8434d869e 0x26fe01d803d137b 0x224e0c10f01f9 0xcbc1d746d58daa) (w 0x10dc3fa432f88a2 0x6d414b49c38fa6 0x37c0b789c58532 0x199c27b49c781b6)) (q (w 0x16c434a85729393 0x44b985f48b63 0x7c00e85f5854a 0x1f403f806100ba) (w 0x6bc14a401f8152 0x117a02ec89d032a 0x151a030c4e109ba 0x144203ec577037a))))))) (q (q (q (q (q (q (w 0x25ce4e381af00c2 0x271e12e825b0859 0xecc4e5c3930899 0x34c00449cd8566) (w 0x273e18d844c81a7 0xcc444b89c3139a 0x54414b433188a2 0x27361f0844c9387)) (q (w 0xa5c14a8113043d 0x157423a88de93a3 0xecc4e6833093a7 0x273600c83b68663) (w 0x11424eac18f03b9 0x10d43e549cf939e 0x1d5246cc8d90f9a 0xcc44ebc8d909c6))) (q (q (w 0x10d4271875693b3 0x276619888d913b2 0x1d524edc4910abd 0x27624eec7530872) (w 0x51414a49df812a 0x278e01c875493c3 0x277c19889e59152 0xcc421c89668663)) (q (w 0xcc64ec89bf13be 0x259e3aa84350ead 0x10aa22fc46f08bd 0x1122214c429055a) (w 0x18f4336442b8696 0x277e1bb83b293b3 0x25424f3c3990a1d 0x15824f4c057002e)))) (q (q (q (w 0x1d9a4f5c55d0236 0x63c28c49ed8afa 0x27c60c381d693df 0x21862c488610aad) (w 0x218c22249f38a3a 0x27de49686a293eb 0x7324fcc58907b2 0xd8c0bf83db0c4a)) (q (w 0xbdc2fa462584f6 0xc1c1f149fb85e2 0x6cc2868542860f 0x214c2cd858893fb) (w 0xf642d8862293ff 0x188e26084ac8b63 0x17d61b2835b0be9 0x124c1e888570ab1))) (q (q (w 0xd740bc886c90af 0x280e1f583dc9403 0x28161ed88c10889 0x14424ecc9d90c75) (w 0xa0c2b94a07831e 0xd1c2784a09888e 0xcfc2784a0b892a 0x283e19d8448941b)) (q (w 0x1872508c26d0529 0x1622354c5890d52 0x10044fa4a138d46 0x1d9c13186f6942b) (w 0x27b450bc3eb07da 0x1a8a4f6c3e507d6 0x162450cc6970d32 0xa9250ec56d1437))))) (q (q (q (q (w 0x21436b45ff8bfe 0xeac0ef8077143f 0x18d430b8557088a 0x15b434b86990d0e) (w 0x14e41ce876707d6 0x23b432640778a36 0x1936249847d0b12 0x11f2476c3350895)) (q (w 0x12d428748999132 0x282650484f49443 0x217e34f885f0885 0x15ca30ec63d0c39) (w 0x288250cc5891432 0x12fc21b82bd00ee 0x288e1cc844c80ef 0x1aaa512c335064d))) (q (q (w 0x213c2784a278b5e 0x28a63af849310b2 0x1d3c13d825d0e99 0x28ae3a589ff0b12) (w 0x1aac2ecc5f30bb1 0x1bda516c589039a 0x91c50c4a2f848e 0x28ce26d87529463)) (q (w 0x1de29a876500ee 0x1d7c03b8a230eb1 0x1d5c1d987551442 0x28d63ae89b880ef) (w 0xecc4b08a378a6a 0x1d645118a209473 0x8aa03bc0771472 0xe645104a39848e)))) (q (q (q (w 0x28a203bc07707c6 0x12dc03b4a21867e 0x13c44ec844280ef 0x28a6429874e896f) (w 0xf74344868b0c4d 0x28f6119874c9477 0x28d203bc4d900ed 0x1d9429a850f08ba)) (q (w 0x13c203bc0770b26 0x136c3a9833f136a 0x14d64ff874f042a 0x28fe15e833f0655) (w 0xecc3aa84db0ea6 0x15b434b86990c12 0x1d9c2c6850f0a36 0xdc35a4a418ebe))) (q (q (w 0x12fc25a8a409487 0x133c3b383eb085e 0x29063ae80770566 0xc74520844f0eb1) (w 0x1dc3ae82b30642 0x226624888989483 0xc6452083e30ead 0x1d7403b82b30642)) (q (w 0x143451a407789b2 0x1a8c3328534946b 0x15b407286970d32 0x1d7438a851b0a6e) (w 0x28d428845358b32 0x1dc25f8535096a 0x1a5e28689b88a6b 0x394104890103a9)))))) (q (q (q (q (q (w 0x12d434b85110a6e 0x1a5e03b875d0e2a 0x14d2351c8c1088d 0x134c3b383eb0d2e) (w 0x26e229ac42f099e 0x1d7429a82b3072a 0x18a41ed453580ee 0xcfc27886690cd6)) (q (w 0x166421784db0ea6 0x12fc267876707d6 0x1d94249807706b2 0x19a63af87590a6a) (w 0xaf427889a5074d 0x1a5e5198599067e 0xacc1b9875512c2 0x14d43b284930cd2))) (q (q (w 0x1dc1ac84bf0eba 0x14d63ac842f0ebe 0x1864345860b0655 0x19a619f8431074e) (w 0x190c2b2845b1131 0x17f407286310432 0x26e436b82a50a6e 0x19a41e083c50776)) (q (w 0x136c3a9833f057a 0x1d6c38a87130ea2 0x12fc25384f90eba 0x1d543af807706b2) (w 0x163c269830906ee 0xdd415984cf0ece 0x1d7403b85350eae 0x124c34b43758eb2)))) (q (q (q (w 0x10c41ba876512c2 0x14d43ab83770eaa 0x1dc1ac84bf0eb2 0xc7422543758ebe) (w 0x25c3a644d38642 0x19a643e85888a6b 0xaca34bc4d306e9 0x1dc3ae86971396)) (q (w 0x124c23e407786ea 0x1a5e10081d486eb 0x21f629b81890a21 0x1da2fcc5f90549) (w 0x641dc407789b2 0xee244cc7150012 0x136c44c800305a6 0x240629985789133))) (q (q (w 0x1d3a29ac27b0a69 0x235448049a59112 0x16342cc87670eb2 0x24ac2214a358eba) (w 0x27ec03783ac9483 0x116c24180eb0bea 0xa942fe86310c86 0x20f41e083bb05ee)) (q (w 0x1864325860d0886 0x1a84345866b0c66 0x10c434f86a50d4e 0x290230cc33f057a) (w 0x1a7e19f82bd0862 0x159414c81170949 0x1a7c1e286d7042e 0x1d4c30c89ff0e9e))))) (q (q (q (q (w 0x1d6c389875109b6 0x1d741598309094e 0x1d54218874b0ebe 0x183419546a587d6) (w 0x183621886a70cd6 0x19ae15e833f0b12 0x1d5c29a84db0ea6 0x1d7c3aa84310d4a)) (q (w 0xcd422846a58e96 0x29061f2844c93ff 0x1142522c2bd0655 0x273c1594a478636) (w 0x1a94525c7591493 0x28d444c875d09f2 0xc044d646a580ee 0x1d4c30c8a2a935b))) (q (q (w 0x136c3ab89670eb2 0x15ec1f288f90836 0x1a943b385331202 0x1d6c38987510e96) (w 0xacc18484a709f2 0x28d444c87550eba 0x183230cc75f00ee 0x1292306c33f057a)) (q (w 0x82c0ed85650222 0x1d4c34f83c50dae 0x1dc51a875d09b6 0x4461f587550ebe) (w 0x8140eb89e903b5 0x162404b88890e9e 0x1d4c30687550862 0x1d54088875709b6)))) (q (q (q (w 0x1d7c03b8a351132 0x4340ed41118c32 0x292a30cc16f0c1b 0x26e2088c75d0222) (w 0x1d7408887670a66 0x17f62fe82a48223 0x170c23e86310572 0x41c28780d108a6)) (q (w 0x13dc28d85270a52 0x193c33688590ab2 0x132c31d863d0d1e 0x124c2c984b70886) (w 0x114c28744b7867e 0x14640d985468c77 0xad41dc468f8a1e 0xfac25b8a328d4b))) (q (q (w 0x1d6c389875112c2 0x10d43af87650612 0x273c3ac48998eaa 0x444159889913d3) (w 0x12da44cc3b30eba 0x1d643a989dd12c2 0xf8c1f2840b09b6 0xecc44c87570602)) (q (w 0x1d7c3ad87130ea2 0x1d943ae82b30612 0x4ec4e444b78222 0x197434484cd0d16) (w 0x146c34885531442 0x114c22d850f0c82 0x13e43ad87130ea2 0x1d7c2498593094e)))))))) (q (q (q (q (q (q (q (w 0xf942bc44cd867e 0x146c35086330886 0x164c23e88690c8e 0xcfc217875f0926) (w 0x21a600c82d28d13 0x263244cc4db0772 0x1334344498d8602 0x258426d8753057a)) (q (w 0x1d94184875f00ee 0x1d9c4c687550eae 0x12dc44c89e90eba 0x446088875d0566) (w 0x290a25bc13b10fd 0x217c2c444cd8176 0x22c018800890bf 0x2cc05d86f70d6a))) (q (q (w 0x267415247158e2a 0x2266495844890ff 0x1d3a34fc3eb0d3d 0x18f4315492b8516) (w 0x18f651b81108c57 0x1d4a4c6ca270b11 0x1d544b084db0d3e 0x1d9c3af863d0766)) (q (w 0x1d7a4cec1110a72 0x21dc3af464d8c9a 0x20f430388589393 0xecc3aa8961057a) (w 0xf8c17783030ea6 0x18f43b2899d0eae 0x4441cc851b0ebe 0x181e22687588607)))) (q (q (q (w 0xc0e08883990606 0x1a7e3aa89610d3d 0x1d2c4cec27b0e99 0x114419a832a93d3) (w 0x1a2c305869f0eb2 0xaf4249847d0c96 0x1a2e3b2875f0eaa 0x105c3ac89610d11)) (q (w 0x1d9434587670af2 0x1d5415e850f08a6 0x1a263af84db0ea6 0x1d644b0833f0885) (w 0x1d5c1f183e50812 0x191c35086330d12 0x1d5424982bd08fa 0x136c25c87530766))) (q (q (w 0x1d94088875f00ee 0xc0c28784530c7a 0x12e61d989dc8607 0x214a181c30309b6) (w 0x8aa323c889031e 0x25c4444689931a 0x192e49e864a8d17 0x14e434fc4170af1)) (q (w 0x162c2ca87670eb2 0x24f62bc87668d43 0xa4a4c6c3e507d6 0x1a8418149dd846a) (w 0x1dc088863d0eca 0x16244fb83da8223 0x18f646a85788607 0x20f2350c2bd064d))))) (q (q (q (q (w 0xb3c1d749f7857a 0x44626c8110859f 0x1641bf4a219396 0x288452382b2944f) (w 0x39c23f4a218eba 0x2886510844c9457 0x1d3a51ac1d70e95 0x14d43a582050d16)) (q (w 0x23ae47583a68d17 0x158251bc5930ec9 0xd444214a47840a 0x33c22f4a4b866a) (w 0x666066819888bf 0x15122a1c4750a85 0x33c231454588ea 0x65e066819688c7))) (q (q (w 0x4ba096c0cb0259 0x11d42a0412f8196 0x65606681948a83 0x151a449c4751125) (w 0x11cc26b454788ea 0x129623884a489af 0x18244ec0cd1139 0x11d44fe4061819e)) (q (w 0x1f61cc807c93fb 0x2162092c0c30249 0x11b429748598b26 0x1276234849c8a5f) (w 0x14b2298c46d0a61 0x3140c1452d88da 0x60606281808307 0xdba076c0c101d9)))) (q (q (q (w 0xa841b5436f8542 0xdb6150836c86d7 0x3ba091c0c30245 0xa7416240ef8182) (w 0x11660638458858b 0x116a22bc0c708ad 0x80c486445b818e 0x280e2178a02921b)) (q (w 0x2242442c5991109 0x241c452489184ee 0x176066805c914b 0x223a215c5990855) (w 0x1064226488f818a 0x27ee14f89fa920f 0x28122fac2a10be9 0x165442b4a05885e))) (q (q (w 0x222e2cb888a90af 0x28024b9c0d712e5 0x16940004a018542 0x169e2d380008b4b) (w 0x42000c5a30001 0x16f406840118b66 0x16ce2df80d08b47 0x3422dec5c101a1)) (q (w 0x174c0d540d18b86 0x16fe2fb82a48357 0x1622152c5fb0549 0x1a9c2c445c18d56) (w 0x6ae34c81aa8b13 0x16da2dac5f30b69 0x17cc00845b78be6 0x170e34886408023)))))) (q (q (q (q (q (w 0x171a2e9c6910c01 0x1a442e645c78d22 0x634980008b9b 0x16fa2d9c6930b65) (w 0x1a0c2fc45bf8d26 0x16f633085bc8be7 0x16ea152c6610549 0x18c42d245bb8c62)) (q (w 0x17de31885fc8b4b 0x222d3c5e50b4d 0x35c00440c98192 0x33e067800881af) (w 0x22065c0cb0011 0x35400440cd819a 0x1796391800881ab 0x222fcc7390011))) (q (q (w 0x1bd400445fb8e82 0x18063a280088bfb 0x22318c73d0011 0x1407240098d66) (w 0x1e00380e4800b 0x115a072c2a308b1 0xa8c22d44578546 0x39623380e488b3)) (q (w 0x116222bc46708ad 0x11bc231445988ce 0x186237806088b7 0x1f2231c39513f9) (w 0xc7426b407d88ea 0x19062c88890863b 0x210a330c2911211 0x10d431246838b26)))) (q (q (q (w 0x1a460de89728c4b 0x17da062c0c51401 0x1d2a349c3c7077a 0x23ac42c41d983b2) (w 0x1a9e32184588d33 0x143a350c2f50d41 0x272c510845f1446 0x1d2a355c75d0566)) (q (w 0x1ace13d874f040a 0x13cc2b782810aa9 0x216c4af88ff0d0a 0x144237ac5891426) (w 0x14066472380b6 0x143c391837e8e73 0x216c34289868e47 0x1d0611d82888e7b))) (q (q (w 0x27e23a2c92d1425 0x273c355484385ea 0x224616e886c8d57 0x179a475ca2f0ae1) (w 0x19a427a490990b6 0x284c49683de92e7 0x27e62c687669397 0x279a4fec8ef0659)) (q (w 0xe5428c49e78726 0x183c1944a018a22 0x1d4c17a86230cb6 0x288e22884df066a) (w 0x1624517c8b90651 0x137c3a94a4d85ea 0x1d5c5118760949f 0x1d4a511c4530ece))))) (q (q (q (q (w 0x294621b8967059e 0xe4c4f387571446 0xacc2268409082e 0x1aae3558a210eba) (w 0x1d8431186590b11 0x288e0a484d69443 0x1a7e34f8a538afa 0xa2a126c24d0b51)) (q (w 0xf7252ac83b129a 0x91c1fb8573118a 0x2966134829694af 0x18ea334c66909e1) (w 0x273c355463b86b2 0x296e17a83dc8d57 0xfdc1ee4a5d8ec2 0x298607d81da94bf))) (q (q (w 0xa32531c5a10add 0x41c44749099212 0x1c002895094cb 0x29a61ac851294cf) (w 0x29ae26f83430ea5 0x21b2536c9270651 0x130450c4a6f823e 0x6440eb4a198ec2)) (q (w 0x21e60ba887894e3 0x25ca539c4c114ad 0x23c37b49738982 0xa64023808894eb) (w 0xeb40e3850494ef 0x1d2c342861512ca 0x29dc0ef82030aaa 0xaf434c83cb0dae)))) (q (q (q (w 0x71e249875306ae 0x130428086710ad9 0x29da34cc51d08aa 0xf2c2aa86d703be) (w 0x71c42d89c90d0a 0x1d7c24984db06ae 0x14741b186990ec2 0xecc3aa41c78ebe)) (q (w 0xe4c1cd83e5038e 0x10243ab84170ece 0x1aac3b1875d0566 0x12e41978966838f) (w 0xacc2048393038e 0x9fc42d41c78eba 0x13dc52585550972 0x1a7434d895f109a))) (q (q (w 0x1d3c4a685710d2a 0xe4c20c83e5038e 0x1d9c35587630a3a 0xcd43ae82b3082e) (w 0xa5a0e3c75f0926 0x12e60ac827f846a 0x1d9234cc8ff0ae1 0x23fc32441c7838e)) (q (w 0x292e2f8828892cf 0x29de1ed892f0751 0xf620e3c1c708a1 0x130417a856d118a) (w 0x136426f87610ea6 0x15b4492832694f3 0x1d82492c4c105ea 0xad44928a7b89b2))))))) (q (q (q (q (q (q (w 0x1d5416783af0ea6 0x1d9c1f28a7906c6 0x10243ab8393066a 0x1aac3b187650a3a) (w 0x1d7415984170ece 0x22f42b842cf838e 0xb3e1678450917b 0xb3c492ca510ead)) (q (w 0xacc2048393038e 0xe644dc41c78eba 0xb3e0e3875d0566 0x13c41ec862b0cd9) (w 0x1d843a984c105ea 0xcd41f284d909be 0xbd42d8466d86c6 0x19b43b345b18982))) (q (q (w 0x1d5424483ae8cdb 0x157422884910cda 0xe641c98417059e 0x1d7415984090eae) (w 0xb3e0e386ab0ec6 0x102416789251371 0x1d7415983990726 0x85453341c7838e)) (q (w 0x1aca167c75d041e 0xf6a244c74d1112 0x13fe2b88a3909fe 0x287a336c8a50529) (w 0x1ace3a781df03ee 0x21b20e3c1c70899 0x225424c849b0272 0x1a5427884f50ade)))) (q (q (q (w 0x214427849258cc6 0x16ac2ab485189b2 0x287e28d85008b57 0xeda328c5f70ca1) (w 0x13643af4a51856a 0x147426c89c894f3 0x28be517862894fb 0x29fe26584c910d9)) (q (w 0x153414c815909ed 0x5140b74a8183be 0x1562541c299052a 0x154c33186851502) (w 0x8d414a4a818d0a 0x2a1e26084f0950b 0x14f4529ca530af1 0x2a2e28d85609513))) (q (q (w 0x13fa546c23d1095 0x16b427b44ff87ee 0x147449e4a8f851a 0x273c0e3493d8a36) (w 0x2a4e0de85429523 0x189a54ac6a50901 0x80c14a4a978cea 0x51408a816e9533)) (q (w 0x250410182950532 0x2a761f283029537 0x2a4e2bc8a930afd 0x26342be80771445) (w 0x1d74159853907ca 0x1de19f876310be 0x29ec511c33f1499 0x1d5c3b289c90ea6))))) (q (q (q (q (w 0x2a8617a8328953f 0x110c4c684cf0ec2 0xcfc440860f116e 0x1d4c03b8a9f0a36) (w 0x1d7453340778eae 0xdb643f836c94cf 0x15fa03bc0770ecd 0xf7a43fc3e5142e)) (q (w 0xcfc1944a1785ea 0x2a8e099822c953f 0x15f4068874d046a 0x1d6c28d852113da) (w 0x1402552c3e50e26 0xbd422b8aa507ae 0x12642fb8643153e 0x13c427a84930936))) (q (q (w 0xf9c1f487510eb6 0x19d42e085af067e 0x198c440860f11a6 0x9b43594aa590b6) (w 0x24f42bf839d10c2 0x2a9425f898d1526 0x1bdc1f2876509f2 0x2a9e3a9875907da)) (q (w 0x2a9c42fc33f10bd 0x1dc3b387530eb2 0x1d3a03bc7570eb2 0x8d413686b30512) (w 0x2634549857f073a 0xfb437b83e50eca 0xe7425f8aa4873b 0x1d9427c85c10be2)))) (q (q (q (w 0x24b452d439d887e 0xd641d946b39426 0x115c552c501131b 0xf7417885f70c86) (w 0x13c42a584930d66 0xf341e787510eb6 0x284c49688d30cea 0x2a9e19f885b0cc6)) (q (w 0x108e21084230565 0xecc554c35907b5 0x2ab6509892d1557 0x99c14c821314cd) (w 0x5643a7829704d6 0x124c22384f70e2a 0xe745564aaf867e 0xe764b087570ea6))) (q (q (w 0x1d5a558c98d1085 0x1d82559c961155a 0x29443264a239446 0x129c22c84d9156b) (w 0xfa42fb86431446 0xf3c1e687510eb6 0x1dc4b0839d1566 0x1d5c3a987650eb2)) (q (w 0xbd453d40778ece 0x288e21e8328873b 0x1552559c0b90511 0x2ade24d84f7020e) (w 0x140c2aa849308ad 0x2adc068819f034a 0x132c26485f70c86 0xf3c1e6856d0ae2)))))) (q (q (q (q (q (w 0x19d442688ff12be 0x234c509858910be 0x15b255cc33f0a3a 0x147455c8abb8982) (w 0x2af650988ff07d6 0x140443083d71445 0x34422b852103e2 0x12640ad85f70c86)) (q (w 0x13c427a84930936 0x19d4440860f067e 0xfa42c4895f11a6 0xc8c03b4abf87ce) (w 0x1d9455e83d50876 0x2b063ad87510e26 0x1404561c359075d 0x152c3af84570592))) (q (q (w 0x20e409d84f70926 0x17cc2fb865f0c86 0x197e16a87510eb6 0xf64562c2b51585) (w 0x197c1788ac7907a 0x1d944b083cd067e 0x19d4315860f1562 0x1d443898abd11a6)) (q (w 0x2a9c4408ac10eb6 0x16244af885f12c2 0x9b414b465f8eca 0x13d455f81590e9e) (w 0x257c27c8a93097e 0xcfc56082a90b12 0x197c1f686f707ca 0x1c4c3b28abd0ece)))) (q (q (q (w 0x183c550875b0ea2 0x29e232fc33f1102 0x21443b04aa78926 0xcfc2c48ab112be) (w 0x2abe557875e90a3 0x257c3b08abd89b2 0x22042c48ab1116e 0x25843b383d10dae)) (q (w 0x78c2aa4abf8eca 0x40407680d10a52 0x124c160847f09ee 0x1c4c3ad875f0c9a) (w 0x257c469884d1352 0x190c22c84d90b12 0x13242df85f70b92 0x2ac43b088510996))) (q (q (w 0xf341e787510eb6 0xcfc3b2865f12c2 0xbd43b04851957e 0x84c1068a669563) (w 0x2b0616883b6957f 0x1d3a428c85110bd 0xafc1964ac98e2a 0x1d7c1ce8a22857f)) (q (w 0x183c4af84f10926 0x12fc21e88810b12 0x7c455180d09447 0x17c42d782890516) (w 0x1d3c53380ff0b82 0x9c4136826f0e9a 0x288c2bf887f046a 0xfb437b83e50e26))))) (q (q (q (q (w 0x17dc21f83eb0ece 0x1d443ad8765079e 0x288e42883e707d2 0xcfc3af839d0651) (w 0x15640d3852e873b 0xe7424988591547 0x1dc16a82a50cfa 0x234c440884d0c1e)) (q (w 0x1d9419187510eb6 0xf9c1f483d50876 0x288c32f885107d6 0x14e41b9850e80ef) (w 0x197e5518552873b 0x1442428c26d0535 0x13c1b74a238a76 0xcaa1b7c3a70756))) (q (q (w 0x18bc2f98aa3856e 0xcec5514acb880e 0x13c42b585528677 0x69409c8254959b) (w 0x27cc2b78925050a 0x225409142558a3a 0x12bc17c813301a2 0x13d412a80e51442)) (q (w 0x1d6c53c87610982 0x195c42d87130ea2 0x16244af8a1311fe 0x173c2f184930c86) (w 0x126c24c85f30bee 0x10041fe83f9159a 0x234c42687510eb6 0x22dc224858912be)))) (q (q (q (w 0x299a12ac33f1102 0xa6413385cf82da 0x1d3c35a88d7052a 0x1d3a2f1c0b30162) (w 0x13d40ac828510a2 0x2b2c492c31510a3 0x1d6c0ef85e30dee 0x1d9c19f83e50ea2)) (q (w 0x1b5c0988abe94f3 0x2b42f180d10e9e 0x1d6c56585f70166 0x1d9c1f287130ea2) (w 0x2b361378a669597 0x2b2c567c30d0651 0x1564290849b0932 0x234c4268a7910c2))) (q (q (w 0x11242c4895f0c1e 0x29e619f8881116e 0x101e2f9862f080d 0x17ce2f186f7124a) (w 0xf943a8875b03be 0x235c533462f8ece 0x1d3c36b819b0426 0x2cc05685e30a5e)) (q (w 0x1d6c2fb84070cfe 0x2b3c3b383e50ea2 0x29e419d862f10c2 0x11242c4895f0c1e) (w 0x95419f8881116e 0x1dc3b2875512c2 0x5d40e28a348337 0x26f20e2c1df0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x26040ed898101f6 0x21840ef8a1103be 0xfec1c886f71392 0x258412a87670336) (w 0x66e03b87570eca 0x140c280805106d5 0xf8c1bc895084ab 0x18be2008a7486d7)) (q (w 0x260603b89258eae 0x154c0ef84990be5 0xf943a8875b10c2 0x16244af88d3109a) (w 0x220445b84490ece 0x1d3c55f86d68be7 0x178e05980ad0bc6 0x12642f18acf080d))) (q (q (w 0x15f425f814909e2 0x1d6c2f9851b127a 0x257c30783e50ea2 0xcfc22487670b12) (w 0x2142203c881116e 0x2a4c37b81df097e 0x101c1c283fb12ea 0x1d9427c833f0892)) (q (w 0x22dc469884d07ca 0x1d9c2c4895f1102 0xc9a1fdc0771302 0xf8c177833f0d4a) (w 0x183c1fd876306ee 0x1d5c0cd83e51102 0x294419543fb80ee 0x2204307843d080f)))) (q (q (q (w 0x13dc18a84b68be7 0x1a9624984b789e2 0xc3618a830d0959 0x66e1fd85f30335) (w 0x194a0e2c1c50751 0x66c42f43158b52 0x15c4453844487f7 0x2ae455e87668be7)) (q (w 0x1c4c3a8875b094e 0x1d941fd83d10dae 0x220445b858912be 0x2aea329c7630336) (w 0xbbc1b548518a3a 0xb44164883d11f2 0x25841db875d056a 0x183c1fd80770eae))) (q (q (w 0x1d8442887671102 0x284c47f87630ca6 0x1d9c55787650336 0x1d8c329876110a2) (w 0x1d941fd83d10dae 0x16244af8a1311fe 0x277c0cd8881116e 0xfec03b875712c2)) (q (w 0x254407d81dc80ef 0xdae16583b68337 0xe021fdc5e70519 0xab44d6838180b2) (w 0x24f653e87648ca7 0x15ba4c0c05703ad 0x1a4c2d484c9048a 0x115c0be86430c8a))))) (q (q (q (q (w 0xaf41d085010a0a 0x1d6c4768327156e 0x24f428e87130ea2 0x213447f860f12be) (w 0x284c44085890cea 0x1d541f182ef11a6 0x1dc3ac84a70eca 0x91c50d8570927b)) (q (w 0x14741f2840f0dee 0x26b603b87590eca 0xaa44d683811279 0x1dc3ac8653038e) (w 0x1d62329c7670ec6 0x181a49ec0771522 0xd8c54e89ad80ee 0x1d8c3aa86530eae))) (q (q (w 0xd740e289748ca7 0xf9420788ea838b 0x147403b8759135a 0x284c47f87650ec6) (w 0xd8c17a89ca91d7 0x194c3b088eb0eae 0x194e3b387630eaa 0x1d32475c9a1052d)) (q (w 0x7d432046538ca6 0xaf4326497582be 0x116426c89a18ebe 0x132429385f70c86) (w 0x284c47f85730ae2 0x1bdc1238a19094e 0x1d6c4d683e5081e 0x1d543b387650ea2)))) (q (q (q (w 0x1aac16a84f90e9a 0x272e03b87590ca6 0xe9c1ec82f10d25 0x1164321868f06b2) (w 0x1d7c4d082bd08a6 0x1d6c3ae84a709b2 0x13e43aa87650ea2 0x1d6432986ab0552)) (q (w 0x23a44e5875700ee 0x2974509892d11a6 0x284c49689cb0eae 0x194e03b87591482) (w 0x7124e5c2bd074d 0x13240688a7f0d26 0x15b437b813d04a2 0x11341f2840f0ae2))) (q (q (w 0x1d6c2288335156e 0x23a43aa87130ea2 0x23fc469884d0cea 0x14742c4895f1426) (w 0x71616a87670ec6 0x113451ac3e507b5 0x24f40e2875706c6 0x24b43aa80770eb2)) (q (w 0x7163b287631426 0x1d6252aca550e9d 0x295252ec07708a2 0x1ad437b874f015e) (w 0x130411a88ea94ab 0x16244af87611432 0x190c187869291d7 0x116419384f11502)))))) (q (q (q (q (q (w 0x1d7c4d082bd0926 0x295447584a709b2 0x1d6c52e833506aa 0x1d543b387650ea2) (w 0x183c2e085f110b6 0x13e42c4895f1102 0x103c1f281c50d56 0xc3e03b8759135a)) (q (w 0x1d8252ac5c301c9 0x13d426c8a5d8982 0xd54341883b0ebe 0x1d9c3b28451066a) (w 0x1d64355858912be 0x2a9c27b468380ee 0x564228833511d6 0x1d94341825b052e))) (q (q (w 0x16244af86530ece 0xaa44d6842d07ca 0x1d640e286ab054e 0x3420e2c30f00ee) (w 0x57c143430f82b6 0x14a42938a7f03ea 0x13c2329c5730ae2 0x20ee19c86838992)) (q (w 0x1142164c2c9076d 0xd6428249ad912e 0x7144d6893c94f3 0x1d5a0e2c0770eb2) (w 0xd8c181493d953a 0x29f44d6875494fb 0xf9446a840d0eae 0x1d640e2875d089a)))) (q (q (q (w 0xc1a553c76300ee 0x197441c4aaf8702 0x116419385c305e2 0x15a43b289a1057a) (w 0x1d7c55384f9038a 0x1d54561893c9343 0x13c427b813b1342 0x1d8426c875f0926)) (q (w 0x114419a82e3149a 0x113420687570eca 0x1dc3ac8aa70d56 0x16244af88b9038a) (w 0x7160c781d480ef 0x1a0249ec26114cd 0x29143af49a18b52 0x162445c8a4d89b2))) (q (q (w 0x111a553c759067e 0xcfc44088b70c5e 0x2ade43184468c5f 0x101c3aa4ab9867e) (w 0x162445c833f147e 0x21a51fc4d90ebe 0x1ad436b8027042e 0x2cc05880ad0e9e)) (q (w 0x220445b833f088e 0x9e47c84150dee 0x127251fca3f0eb1 0x77c54546518ca2) (w 0x111a55fc571157b 0x18bc3ab4acb867e 0x229c2b9462f8ece 0x229e2008247088e))))) (q (q (q (q (w 0x1d3a317c62f0eb1 0x10040598a1904fe 0x13d40ac808f0dee 0x1d84260858912be) (w 0x1d5c317833f0ece 0x66213fca3f0eb2 0x18be0ee81db035a 0xb844364acf81f6)) (q (w 0x12fc27884f50212 0x8d4121823f0afe 0x2b3c3a5817f0456 0x23c3a686f707fe) (w 0xe3404b89bd012a 0x257c45b84470892 0x284c2c488810bba 0x1d8c38987510eb6))) (q (q (w 0xaf43aa423f8eae 0x6c2418243876e 0x5fc3a581dd01ce 0x262428143ff82ea) (w 0x26f43a683ff0456 0x26a433a85dd012e 0x1d7c22a88d31426 0x1d843b1833f047e)) (q (w 0x235c3a7423f8eae 0x1bdc1ffc5e30166 0x1d6413f823f011e 0x1d3a11fca3f0eae) (w 0x22dc47584c11412 0x162444088ff12be 0xf9419f87611426 0x85c36b427f8ece)))) (q (q (q (w 0x9fa2f1c5650e9e 0x28fc11f83e5004e 0x1d5c3ac80770eba 0x8fe1ac83e2804f) (w 0x9fe1fc83bb0885 0xf8a475c2170531 0x6d453343818702 0x14fc10c8a669313)) (q (w 0x12dc248855d0aca 0xe341e283c10dae 0x1d443ad84470892 0x85c2b249bd8ad2) (w 0x28fe11e82889413 0x22d2328c1090ca1 0x7fc2af4ad1847a 0x16942e54ad38a7e))) (q (q (w 0xbbc1c045a581da 0x15fc11884bc8b97 0x65a118c301099e 0x13c256ac23300ae) (w 0x13642304ad78922 0xaa417488de95b3 0x2b76226802695b7 0x71c3ae8adb08a1)) (q (w 0x9c3ab8add0816 0x1734091440b80ee 0x103422641238b46 0x9c3ab840b15bb) (w 0x234c33a8500804f 0x9c1f58a7c8817 0x2b7e3ac87670ec6 0x1d6401383eb1559))))))) (q (q (q (q (q (q (w 0x2b7e56f87550ece 0x1512570c18d03b9 0x9c42bf4ae3837a 0x27ac5664ae589a2) (w 0x8245334acd8afa 0x13c4248856515a6 0x140a573c4bf09a2 0xa24068819f08f6)) (q (w 0x1b5c3a780b902b6 0x15940ef8219042a 0x13c43a585f70922 0x12fc5738a0b09ea) (w 0x3fc38987510eb6 0x1734092822c88f7 0x20e441e865d05ee 0x124425b84f10572))) (q (q (w 0xa2c0ef815b0aca 0xfa43a8875b0512 0x21a092c33f07ce 0x1b5c35a8219004a) (w 0x1d3c09280b90176 0x15fc3a6823504da 0x299c19f847b10fe 0x2b94566851b0a7e)) (q (w 0xfa41f383ed0dee 0x15a43ac84a707ca 0x198c2f38adf00ee 0x175c440860f10b6) (w 0x284c2ee88d30cea 0x13643af8763004e 0x4961b183da804b 0x11ee3b18a7d004d)))) (q (q (q (w 0xeda25bcaad004d 0x12dc3aa45cd85ca 0x71a012c02508f6 0x17da23dc2a9055a) (w 0x169225bc6431546 0x40400681c905ee 0xeb42408327009a 0x141425b8457057a)) (q (w 0x13dc278856b0a02 0x1d6c1f283ef11da 0x20ec1b187130ea2 0x18ac4d4867507b6) (w 0x234c331860f0c3a 0x237c248885b1102 0x11ec03b84a70eba 0x1d8c1b18767004a))) (q (q (w 0x36c2a2404d804e 0x136406dc9b9094a 0x1d5446f83b705ca 0x11ec03b875d009a) (w 0x1b43a5404d804a 0x8440ff83ef8dae 0x299a25bc53f0ac2 0x133c26881c70946)) (q (w 0x5d40e481d88a8b 0x39c28d855b0a0a 0x227c17784bc83b3 0x27ac1f28a6707b2) (w 0x12dc2a281d90af2 0x766248848106c6 0xfbe104821907dd 0x50425e82ef07bd))))) (q (q (q (q (w 0x299c51a84d10afe 0xd8c25b856507de 0x26a433a83ad03b2 0x2204469861d0c56) (w 0x13643af8461057a 0x943b1802706c6 0x2a42026c04d00ee 0x940268755135a)) (q (w 0x157428d8aba804b 0x9bc1388a66809b 0xfb437b857f0283 0x12fc1ee81d987ca) (w 0x1dc250833f09e2 0x124456f875905ea 0x2204315885b0cc6 0xfbe01380250ec2))) (q (q (w 0xf7c09083690b4d 0xf9c43f85ff0e9a 0x1c4c3a8875b07d2 0x12de25684bf0966) (w 0x1d5425b8ac31085 0xad415e82c10572 0xfbc3af845508fa 0x284c31589a90cae)) (q (w 0xbd43b1888111a6 0x1d6401380250ec2 0x1942160c49115be 0x20f427a84f105b2) (w 0x1d443ad84bf067e 0x123a16cc4770a92 0x20f415a81d9021e 0xf9c1f4856505b2)))) (q (q (q (w 0x1b5c559874e83b3 0x5fc3a5820b040a 0x146c0ef8503044e 0x21fc3a6855d0aca) (w 0x115425684b3097e 0x19d432b81d90ebe 0x284c2f386630c1e 0x1d8c42d888111a6)) (q (w 0x943b082f508b6 0x1dc56f8759004e 0x2b1c3aa41d98582 0x210c307862b06c6) (w 0x1d8417a87631102 0x7643ac8027004a 0x89e1f288ec83b3 0x89c42184fb0ad9))) (q (q (w 0x2884331869509e2 0x9c17a876310b6 0x943b084c103b2 0x1dc3ae88df0922) (w 0xb063b381d908f6 0x1132121c2b50485 0x290442142d991aa 0x9c0ec876306c6)) (q (w 0x112a1f7c0250ec2 0xedc46a82b5144a 0x183c1f787550592 0x1d8417a875d1102) (w 0x7641608027004a 0x11f427484ac83b3 0x183c4d48657064e 0x90c44088d31426)))))) (q (q (q (q (q (w 0xbd40ec875f08aa 0x1d8c01380250ec2 0xfb457286f6804b 0xd8c4e5402787ca) (w 0xed2160c6a903b3 0x15c21f7c11105ca 0x4a411944fb92d2 0x8f43a68545831e)) (q (w 0x1b5c05c84fb046a 0x824105874f14ce 0x146227dc1df040a 0x5242be45a586fa) (w 0x1aa64ec84468cbb 0x1d3a41cc4bf0af5 0x299c37b826b0166 0xf8a4b4c1b50282))) (q (q (w 0x112218cc3210632 0x1b5c3a783c50172 0x2a1a4e5c20b040a 0x2a9c3aa4a25867e) (w 0xff419d8650946b 0x19ac42f827f09ea 0x18cc19f84c1144a 0x2204307885b0cc6)) (q (w 0x198c5128a7a8677 0x19463ac849110b6 0x92335c2f51405 0x28943b08aa907de) (w 0x198c3aa875907d6 0x1d9c440862b10b6 0xa6c3a743ef8922 0x13dc22381590506)))) (q (q (q (w 0x156c2b88235067e 0x18ac55442838a36 0xa6e3ac83eb1102 0xdb4028804f1459) (w 0x44416a83db070e 0x1d8427d874b0536 0x1d6c42f84c10992 0x220431584f90ea2)) (q (w 0x15b42b281df0a6e 0x941f7855d0a36 0x1a543ac83eb00ee 0x17da088c76710b6) (w 0xf641e083bb05e2 0x143c3218359074e 0x114c27c84a708b2 0x2204315866a8537))) (q (q (w 0x1d84141829a85e3 0x26a415e847d05e2 0x198c34a861d0c56 0x2204469875f0c66) (w 0x1d6c248865110b6 0xfac03b80250ea2 0x157403b42838eb2 0x92c24b8a7e8537)) (q (w 0x85c22c874f08fa 0xf142fb86d70c86 0x217c264827f0782 0x1d443ad8565067e) (w 0x18cc03b84f90e26 0x129c2b888d31352 0x9426c875f057a 0xa0c14d851b0ada))))) (q (q (q (q (w 0x1d641f5885b0d2a 0xa6c28d856d14ba 0x1d641f5885b0d2a 0x4463b381110506) (w 0x9408889df0ead 0x28943b0427f946a 0x1d9c3ac849104fe 0x1da141c85b0cc6)) (q (w 0x216c34a8767009a 0x13613f87610506 0x1d3c09c824b0b51 0x159428d82170ade) (w 0x17fc08486d70aba 0xcec17084f5078a 0x29343b08a250982 0x1c4c3a8875b067e))) (q (q (w 0x216c34a86630a92 0xff41fc88810c1e 0x277c3aa87590ece 0x4443ab8077009a) (w 0x20e2026c283004a 0x198c22384f112d2 0xcfc42d81098c66 0x12442b089eb0eb2)) (q (w 0x13401285330aba 0x6d449e411180ee 0x15f40a4898884ff 0x158408883e51202) (w 0x94026853313d6 0xba4228404d80ee 0x9402686ab0223 0xa6e12c82928507)))) (q (q (q (w 0x1aaa178c18f03ad 0xcee0268025135a 0x1d8419d8a4d0ea9 0x1a54307856d0982) (w 0x146c3b3885b1102 0x27fc03b82830aba 0xa0e0268a41009a 0x14cc19dc1110ab9)) (q (w 0x13403b80250d56 0x91c27f40258506 0x1de0128a32809b 0x29d2141c08d0ded) (w 0x2dc521436d815a 0x148c01682fc8777 0x27d217ec56d095e 0xfbe01287530776))) (q (q (w 0x148c292810110d9 0x282c278830b026a 0x11fc257856d09e6 0x286422a84c11442) (w 0x136c26f87610ebe 0x198c34a89a90cae 0x1d6c42d88d31426 0x943a987130ea2)) (q (w 0x13ee3b384910ec6 0x1a542b684db14b9 0x1d9c012875310b6 0x13ee27d855d0a36) (w 0x13fe154853d1371 0x27d41f787150bc5 0x169c075874a87df 0x12b43a782fb040a)))))))) (q (q (q (q (q (q (q (w 0x111c27784e9051a 0x18841f783d30776 0xd7c1b485ff0b7e 0x146c2b2850103be) (w 0x26e424884950612 0xb1c23e84830566 0x115427f83b7056a 0x136c26f87610ebe)) (q (w 0x18cc4d486750cae 0x216c4698a130bce 0x1c4c3a8875b0eba 0x1d8c2a480250ea6) (w 0x2b22163c4fb073e 0xb1c3ac435f9412 0xd7e248835e858f 0x14c2019c03312a1))) (q (q (w 0x68e28085070346 0x1d321b4ca7d0ec5 0x1d3c0bf80b30506 0x15844e582170e96) (w 0xa0e28085070a36 0x1d521ddc4d10af5 0xaca163c2c706d2 0x9452743699512)) (q (w 0x13ee174855c87df 0x169e3aa8a5108f9 0x111c1b686d706be 0x288426082fc86bf) (w 0x1a5401287510eb6 0x1d84509865710b6 0x234c4d485a685fb 0xd644c883ae8b4f)))) (q (q (q (w 0x12b428d82ef0a02 0x169c24884e90aba 0xd141a382fd0ece 0x26a433a865706be) (w 0x216c4698a130c66 0x1d5426d876108aa 0x1d5c01287530eba 0x25a4495435f8ec6)) (q (w 0x15ec10b84ed046a 0x12fc2f385610212 0x15741858ad68b4f 0x15b4505851b05fa) (w 0x198c22a8a210982 0x1d843af885b0d2a 0xd2c058844685fb 0x1bdc01b86b50bc7))) (q (q (w 0x943a98381082a 0x190e42d8633073e 0x1b5c4b483c513e9 0x216c2b085a70af6) (w 0x3a406245a7897e 0x140c0ba81d50e96 0x169c28d855b0a02 0xacc26184c50946)) (q (w 0x190c17782ff095a 0x11f423f82bb01ce 0x1d4c3ad875d0922 0x19d44d48455004a) (w 0x1d8c509865711a6 0x4844b48a3c8577 0xb0c1d0859f13ea 0x47608e87130ea2))))) (q (q (q (q (w 0x13a406289cb0e95 0x244408e847d092e 0x130c26282d50232 0x12b425982b305da) (w 0x190c17782ff0666 0x140c1ae836702ea 0x15742b2851b0a02 0xbf43b384ff0576)) (q (w 0x11543a8875b0eba 0x19d44d4885b0c66 0x1d84509865711a6 0x1d5c3af835f09b6) (w 0x3163b180250ea6 0x282408cc4cd0e9d 0xa0c1d0847d0922 0x111c221836d0dae))) (q (q (w 0x26a433a80c5066a 0x115442d88d30c66 0x1d7c1af84db0ec2 0x1d4c163875707de) (w 0x3163b18759004a 0x47628d81df0ac5 0x13d2141c51b0acd 0x133c54942bb93b2)) (q (w 0x14742b842c78566 0xbf642a844485db 0x1d8c3af84551569 0x4cc25742ff8eca) (w 0x40c06884c509e6 0x14842ac847f0bee 0x124c1a383450a3e 0x1c4c3a8875b1392)))) (q (q (q (w 0x216c342866308aa 0x284c32b88d31352 0x258422181338ebe 0x1d9442d863305fe) (w 0x180a17fc7630ec2 0xfbc17f43338b7e 0x316062875900ee 0xbfe135826714cd)) (q (w 0xd7e0ad815f0b51 0xa521b6c25d0cd9 0x19fc29643a1840a 0x2aac3ab44cd8bee) (w 0x110c1a58a428a3f 0x1d64012875310c6 0x156e4d0852c8a43 0x158e0d4838f0999))) (q (q (w 0xeca2b3c4db0ec1 0x158c2b645a786f6 0x4e42de45638ae6 0x13c427a867d092e) (w 0xe3c0d483450a5a 0x1a54505856d0ac6 0x130442d8a190cc6 0xfbc3af80770ec2)) (q (w 0x1c4c3a8875b0ece 0x148406284f90eb2 0xd2c01986b48c07 0x943a9885b0212) (w 0x143c288805b0a66 0x124403b83ef08be 0x14cc2b0855d13d6 0x3143ac87650c06)))))) (q (q (q (q (q (w 0x11fc00782c48067 0x152455689608213 0x15244b089df0eae 0x3143ac85210066) (w 0x3162fb867e8067 0x148627889d90891 0x2492301c1210965 0xcc3b3864387d6)) (q (w 0x3c23e46518eb2 0x12b425b84e908fe 0x115409981a307ae 0x2204315875f0ad2) (w 0x26a450989770cae 0xd1c2fb867f11a6 0xfa41f387510eb6 0x11242b380330eb2))) (q (q (w 0x1d64328885b0c66 0x1d8c1f780250ea6 0xf3c35241338eae 0x146c55243d7887a) (w 0x11f43b284910aba 0x284c4bb84550c9a 0x12de3af88d31352 0x11fc2498ac30345)) (q (w 0x174c33f82c5001e 0xad416b89110bee 0x15a43a8875b096e 0xcc1f383e90ca2) (w 0x115401287550eb2 0x234c4d48a1312ee 0x1dc3b084df0ebe 0x1d8c01287530266)))) (q (q (q (w 0x198c4de44b78eae 0x129c013885b0c66 0x9e01987590ca2 0x115450989770345) (w 0xfbc3af80270ec2 0x25841e085f70cfe 0xd8c099843d0786 0xfa41f384b7073e)) (q (w 0x1d643a8875b0eae 0x1d8c32885690066 0x426084847c804f 0x943a989bf004d) (w 0x14cc4e48764804f 0x211408441338a36 0xf0c1eb84590cc6 0x16a2084c493079e))) (q (q (w 0x3fc3a7855503e2 0x15e40a0826d0a36 0x13c425f84c50afe 0x234c42d884d0cc6) (w 0x9438984930212 0x9c27c856907ca 0x10f41f686f70ca2 0x174c2e1875f0bfe)) (q (w 0x1d6c3a883cf1222 0xcc3ac83e907ce 0x1d340ba86888213 0x15f44f68511046a) (w 0xcc328802707ca 0x1d921ebc45f0eb2 0x194429981330212 0xab426b4109804e))))) (q (q (q (q (w 0x137c08483d6896f 0x1d5c012875309b6 0x1564277828c8213 0x22dc42685e70892) (w 0xf5e44088d310b6 0x42608489df004d 0x10ac277c9d909ed 0x52413945678696)) (q (w 0x504108821704fe 0x27ac2b086d70afa 0x25841e285331202 0x1a243a641418eaa) (w 0x144411a8175045e 0x1dc22f81330afa 0x9c08483ef0282 0xcc1f287590ca2))) (q (q (w 0x1de1b183a8804f 0xa5414b821302dd 0x1b5c3a788d704da 0x42635a80b70176) (w 0x173a099c363074d 0xa5414b857d0372 0x1bdc08c826d11ae 0xffc37b810907fe)) (q (w 0xcc1f280270ca2 0x9e01287530eb2 0xce1ec892f0759 0x1142084c8d5058d) (w 0x1d4c23d8119869a 0x96013875d004a 0x1582013c2ff0529 0xe6415941418a7e)))) (q (q (q (w 0xb1e2cc875884ff 0x921f7c60f0cb5 0x114416343ff8b1a 0x16bc11645cf804a) (w 0x1aac29984fa8c9b 0x9422682c68ca3 0x12f417780328cd7 0x13643af84610486)) (q (w 0x90e3ab876306c6 0x39c31685d9039d 0x139417a848f07b2 0x1b4121876108b6) (w 0xd8c14b874b027e 0x77c10282cf0dae 0x28243aa85750aee 0xba444b855d0aca))) (q (q (w 0x19ac1f288d505c6 0x166c3a786510ec6 0x173c1ff87670eba 0x1d5c3a98025058e) (w 0x1892121c025146e 0x166401242c780da 0x964fc802487ff 0x1d643ae88d10485)) (q (w 0x113a121c02507fe 0x10242264575881a 0x173e10a85648813 0x921ffc3ff0eb1) (w 0x961ff824315ba 0x15ea121c1b90529 0xe6457143ff828e 0x10aa312c561052a))))))) (q (q (q (q (w 0x17ca15dc34b0576 0x1a2c3ab45f38802 0x7040c0465187d6 0x115c280850306c2) (w 0x16a42d186450ba2 0xcfc527418194fe 0x161431c895f09ea 0x70644d875f0982)) (q (w 0xd2c1b0ca430ea5 0x19ae27b8457867e 0x299c13d82010e95 0x6d412d82690e9a) (w 0x161428e85aa8cdb 0x115e22b84428e2b 0x20e62b984eb0ab1 0x2156294852714fd))) (q (q (w 0x91c24d84990301 0x154c42c825304a2 0x15c4428856d0aae 0x18cc4b285850a3a) (w 0x18dc426863511fe 0x41c2c2866a8303 0x9462c2849b0ab2 0x161424d81f90ab1)) (q (w 0xd1c24c84f683f3 0x94442a42538b0a 0x146c2b0876504a6 0x23fc42685710ae6) (w 0x18e431a863712be 0x161438987510eb6 0xa5411a829902b2 0x942c28457004a)))) (q (q (q (w 0x6f44dd8a6684a3 0xa5414c81450ac2 0x4540218a8284a7 0x1d941e886d7010e) (w 0xa64321825104a6 0x94651987608087 0x1d9a129c3c50ea9 0x12f2021c7590086)) (q (w 0xf74177855d0a16 0x1a2c0498757032e 0x1d8427b84910466 0x18e426088bf12be) (w 0xd2c44282bb0c66 0x4fc36b86b5016e 0x83c10b814702d6 0x16142448205059e))) (q (q (w 0x1d8215dc159004a 0x124c3af84d90382 0x161431b884d0ab2 0x1d9422b81c1804a) (w 0x161414b81590576 0xb3a15dc1df004a 0x20e222bc48904b2 0x18dc0e088ff109a)) (q (w 0x70601285850c6a 0x110c058833f06c1 0x115c3b281c1088a 0xaec11a866d0dee) (w 0x190c0ef80250b0a 0x383 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(3,1026919682631073939),(4,80274013601808),(8,15975195640698585022471),(15,3122240455364105195389349438561857214248787978),(18,11677712446),(19,1139516820946272424),(25,232760536037201907819716591638),(33,9298167925581366542430),(38,517286693199637728055689100903967705489437),(46,869296994879168658),(48,1859759),(59,103367400751576146292432918),(62,136355885326525),(98,13761721485134651785282),(100,11208376454),(101,11476811910),(102,12013682822),(103,15234908294),(104,14905419600110310195234),(105,11342594182),(106,11611029638),(107,12147900550),(109,623997044361376266063024128200),(114,194621209362531),(118,1324087979945549830),(119,1324114368224616454),(126,1035923583082487942),(132,626472622208501129055070486728),(136,15638208713),(140,125359426797775),(142,136904767873081),(145,247605539200120032794440384522),(146,12765664864647378591831),(150,102266259734699),(151,128654538801323),(153,103367400751576146292432966),(160,139104932528309),(184,105564995960976),(185,15772155968),(192,480499473734255568198226914068165044748317),(193,11289920813158069854226),(202,837769598330101906),(203,1089971177462849682),(204,1089973376486105234),(205,1040432131183329426),(209,921139219441970303187357958226),(213,126034796609696959604080660),(224,58337496875408191363203160),(226,1094477526137757862),(227,1013422079767593088),(233,101167352037427),(236,846785747288966696202599587919),(252,13872496527367234461721),(275,15100256337),(280,76473229078274415552733371),(287,120960977551443),(289,134703127953589),(294,1012672734756945604285477224482),(296,11677810766),(297,963865984279191577),(298,916177787583101432530488442964),(319,1103507267864068296),(321,136904768422005),(333,869297544769175725),(338,14794739153262386675778),(351,12322848427437011320839),(352,2596433186609757704566984049025086),(354,12027664488512367419398),(355,284754017687187866719888007193),(356,15503909065),(359,1121502422503899308),(364,139103523578056),(374,114852675792889122835365948),(376,133603213639863),(382,113945981302062516437450784),(383,1139516821281816744),(385,4722789871818260496446),(387,8634067138824709456076),(390,1630361895557636173),(391,122105197422654854925713442),(394,13318999609771288756258),(396,130306826453197),(398,130307833077932),(407,123709488251087),(408,1843295),(409,12064621030353373036610),(413,136905574064329),(422,1026944424327389391),(431,15089887047994768236578),(436,76473745623141674552754376),(437,14430052487),(438,9334921798840996798588),(439,6937420966373282454330931436748870),(442,1612355193965133894),(448,8929215044004330766538),(462,1139544311555875029),(464,136902151209143),(477,1139544861915447469),(491,2596448040076840386184894132715552),(503,2974031),(509,124524082079557739037982752),(511,1139544858761240749),(515,1504320479350620239),(516,15101288661),(517,38689906390261073732845630),(529,1139536064882999453),(532,1135030266232520860),(533,12986944728738331623441),(555,9187347847351704600639),(556,194621209395299),(557,16242262243),(559,15705358563),(560,16242229475),(561,136355885244595),(573,123709353738368),(580,1121498574213201983),(590,13282196222757367775272),(594,128108541313192),(603,130307833110700),(604,12952510513),(614,2434178864865468816033824912195636),(617,15906644173),(619,130307833036972),(631,1589841044185940016),(637,136905573933257),(639,1139547610359300309),(655,12766128801934954184796),(656,316945294891546613540287283232),(662,13724918087124272185396),(663,13724936101522781667380),(664,13724936103172250435636),(666,120408200699959),(672,1135043461982863540),(673,1117027414004367540),(674,8966176069101918019757),(675,1135043461982617780),(680,111225898316013242266624048),(685,2434178864865468816020628893401122),(689,4237315833064303522959802078134545244209348674),(691,316944085707459067779077111825),(698,139103322202320),(708,233105055793214),(719,14351864145614343323654),(720,3121521),(721,14315123789751604543522),(722,1094498968963268755),(723,16309215379),(724,15089887040847405711394),(725,316950433453554841513812787256),(726,3023169),(727,3547451),(728,2596457946619469236292359765483580),(729,14499591230488700059682),(730,3547417),(731,3547421),(733,3318049),(734,14794739135668052885538),(735,14499591248083033849922),(736,237503102304318),(737,3187043),(738,105565666721856),(739,3186983),(741,8929215044004330766411),(742,15638126793),(743,136904768495785),(744,3186995),(745,3187015),(747,3449143),(748,3547447),(749,3383611),(750,3416379),(751,3039547),(752,3121467),(753,106390194929471084095053841),(754,9798991939),(760,3547457),(761,2596457949339663019895266176401437),(762,2028466291749516060052333485178886),(763,14942313105852063088706),(764,126453636186214),(765,133050705952882),(766,85771705958428),(767,15052993570294320398402),(768,136349240836216),(769,13355924648406880313355),(770,9298086821201158496334),(771,14765375584),(774,101167352127657),(775,3514703),(777,3187027),(778,3383639),(780,6789226075175381205136),(782,3514711),(785,1630371791766306890),(786,9298280542512568869048),(789,3514715),(791,1089973376687325330),(792,128652659441770),(797,134156726853715),(798,9335151509363786260680),(800,11806479192865622130736),(803,1094473127419191359),(805,2941263),(806,1950092727538901034),(808,75262458350012999809081407),(809,34714232180086052712413970953356943354047679135778),(810,3383659),(811,3416427),(812,3481963),(814,1139544862049927341),(815,7627107077052457967525339046019156),(816,8412584596255769239727),(820,4722852928810314760254),(824,3121523),(825,3039591),(826,3449203),(833,13577380167728990126157),(836,4722789855323505516594),(837,1121516716155060287),(839,76171477315282266889027794),(840,8966144546653439697040),(841,122408203798455938494070850),(843,869295345343209638),(844,15385161086953331589180),(847,76473561155699288189870284),(848,826976288808761382545797021775),(849,104879037654952797627088928),(850,4103511361706986547238525150220001306152075330),(851,222109000089699),(852,111528129662833258087972896),(853,133605763907758),(857,38689574254288856049901630),(874,83572682702872),(890,2596457950851521333747546765926462),(906,309521584070553927758970847288),(908,102816552108086),(910,7121280983697672077370),(912,12885680192),(913,9003105606939157643476),(915,113259496652878),(917,963869287847886934),(919,119856566419546),(921,8265010638717283434592),(924,8412526043962317013138),(926,38690090803656415873843256),(928,792320313167227029267520159773),(930,190773858123838),(932,1135006073687965820),(1051,133605361377478),(1053,13577380167728990117965),(1054,1504255607157899334),(1055,196819561537603),(1056,196819561537571),(1057,316944992291134308760995618878),(1058,3383655),(1059,1117019166458323040),(1060,9150621011629736509529),(1061,38689094508322055652769824),(1062,3449209),(1063,3088753),(1064,114852675792889122835488860),(1065,100067235602495),(1066,2535600817311067929355453626384418),(1067,299612622926008835875686055961),(1068,1693419988130259032),(1069,227057741840446),(1070,12886097984),(1071,38689205319407381657542718),(1072,38690090862203211029659704),(1074,38689205319405182097276960),(1075,3088743),(1076,126457663258823),(1077,1035907085978312785),(1078,2028448957264014187371642338213922),(1079,3481959),(1080,1914086473058533414),(1081,8486326530506415726726),(1082,207266532540478),(1083,38690090862208159234850878),(1084,12281389107),(1085,3023183),(1086,1121529913046130869),(1087,76473265796096880548749403),(1088,235304079048766),(1089,9150287688076867641403),(1090,12986944728738331566097),(1091,102266795728959),(1092,102266258858047),(1093,8356652367513914750557116478914592),(1094,133603213598854),(1095,282280554095039643588122443794),(1096,16617155289764583561958767352223170594),(1097,1135043461982617785),(1098,14020088512500382261301),(1099,14430118089),(1100,316941969976567251742034018336),(1101,37783396456964790304571440),(1102,837771247731761298),(1103,139104596893867),(1104,316932297389292601655242932256),(1105,8154325639884241059904),(1106,7121285487298574753916),(1107,2596457946921811380661609713369117),(1108,117657543163990),(1109,100067302817846),(1110,12214452278),(1111,100065357119542),(1112,138548264091772),(1113,15200693644016407478328),(1114,96718788228420168709439520),(1115,3514721),(1116,3481935),(1117,136902151168153),(1118,11843386224801097678908),(1119,3383643),(1120,2892123),(1121,1008911882130563130),(1122,3121499),(1123,105562915258432),(1124,123155101302880),(1125,102264380375098),(1126,102265118572602),(1127,9298028310144627409052),(1128,139103523578063),(1129,230906032537662),(1130,1139536065151606984),(1131,139102986444973),(1132,119861130412127),(1133,9335079445721493717070),(1134,1139536612692541596),(1135,9298280542513307353300),(1136,12885540928),(1137,7084401006900636123292),(1138,117656737538127),(1139,16980418780),(1140,3449175),(1141,136902151110809),(1142,15101296721),(1143,2810191),(1144,106115489980589),(1145,139101174358189),(1146,9150548936445525671993),(1147,127005875388591),(1148,1139536064883155144),(1149,9150593984536427307062),(1150,2892119),(1151,3416445),(1152,1139547611231781084),(1153,9150593972441799458873),(1154,7896075762191498395706),(1155,15101239453),(1156,38689094508322055384334368),(1157,1135013221050491004),(1158,7121294494496553648182),(1159,7121280983699282927674),(1160,14315123807345938333762),(1161,139101174366381),(1162,16980418748),(1163,105562109378618),(1164,139104933011640),(1165,16309330098),(1166,12282118278),(1167,12550455386),(1168,2580791),(1169,1139547611231699122),(1171,3383631),(1172,2892111),(1174,3416411),(1175,2842967),(1176,1544786355409346642),(1177,1121502420356202632),(1178,139104933011688),(1179,16644571265),(1180,16644833409),(1181,136354475802753),(1183,138548666703896),(1184,106115154256008),(1185,8486484121853924925523),(1186,8929260079443331440723),(1187,1134992872366907451),(1188,8486340029205837258813),(1189,8929061886975671803965),(1190,1135002774078496829),(1191,1612355193964904486),(1192,11678138502),(1193,14832533653),(1194,8634085096041432768608),(1195,16309330130),(1196,869297544702107818),(1197,16711983288),(1198,102816686727315),(1199,3481969),(1200,1117010367009792089),(1201,9298167939323382202461),(1202,3383667),(1203,3121511),(1205,1026944424931451080),(1206,3121529),(1207,316950433453554850310979813432),(1208,123159933730911),(1209,38690238395623403522867248),(1210,11806479223652350386217),(1211,3416435),(1212,1697920838911410226),(1213,9150639008432972570679),(1214,13651153631026661179442),(1215,123160000249952),(1216,12349530259),(1217,114852675792886373586575389),(1218,792320315233275877971072516128),(1219,13872528070709252653112),(1221,111225898316020939988795409),(1222,1761363),(1223,139102986403957),(1225,76473708765686722736128212),(1226,11585073226335633498167),(1227,1008919576027643999),(1228,15975159623998677336106),(1229,1139545411738575036),(1230,102266258841655),(1231,1695890),(1233,14020102025498220789820),(1234,105565599940671),(1235,13577380167729191452720),(1236,3449191),(1237,113643749955257344492765209),(1238,15101255881),(1239,7084252354570109820987),(1240,120409409241152),(1241,8634112159971199967296),(1242,16711614569),(1243,16710967353),(1244,1121530463070748872),(1245,136901547139241),(1247,1794255),(1248,1035929630799093894),(1249,12953551023),(1250,12953493680),(1251,66801195268999683409158331),(1254,1761415),(1255,1843405),(1256,9150454358654328406168),(1257,1135044011537268948),(1258,133603213631654),(1259,119861129502806),(1260,3023201),(1261,136905573728361),(1262,106115221553213),(1263,16309248215),(1264,106115221561517),(1265,14362402902),(1266,14362493014),(1267,133605831188693),(1268,102266796621887),(1269,16712106153),(1271,1094498968359362743),(1272,101167352160403),(1273,316950433453550339013697060920),(1274,38689205319407381657403424),(1275,12322888965331752706122),(1277,2028466290842674116885172300431366),(1278,1544786354536792134),(1279,1843281),(1280,133605831123122),(1282,38689205310399632647012384),(1283,1099011914909311159),(1285,13577380158383074320457),(1286,13577380158383141429327),(1287,871548476862227118711013711904),(1288,139101174431901),(1289,228707009282110),(1290,316950432568012044583183843357),(1291,12765628835850292445263),(1293,209465555796030),(1294,38690238436163497690366014),(1295,1666466560019808338),(1297,1139544311555596466),(1298,111225898334037537991696463),(1299,119861130461395),(1300,105565331505215),(1301,1612380482799722594),(1302,38689094494807957900247062),(1303,1562800753113423946),(1304,316950432973840416403817455645),(1308,11585118262331840020509),(1309,1697908742739943498),(1311,792320315380849830561017430048),(1312,1843293),(1314,12322888963682485272655),(1315,136905573802167),(1316,125359426797768),(1317,130870942632534542473691168),(1319,15503573070),(1320,1761351),(1321,1139544861848600780),(1322,213862662848611),(1323,316950432973840415854866948125),(1324,106114684657821),(1325,12765628835850359627855),(1327,12765709900643585048605),(1328,127005942538375),(1329,13614273655877214765116),(1330,2312442300053332916468614301057042),(1331,98967724851368),(1332,134156727500883),(1333,127005270614033),(1334,1860038328519876682),(1335,145657470096019569166547312004427082432546),(1336,133603012305043),(1337,316950432936946927707447844893),(1339,28413151371729298604572694),(1340,1666447868389384242),(1341,15503573098),(1343,2535571101611267883558907536539682),(1344,124526480440046536618606672),(1345,869295894830579856),(1346,12953518141),(1349,16711614581),(1350,316950432457200961457880432672),(1351,316944085080139150590644453408),(1354,13208837146151624695846),(1355,3039579),(1356,106115490046105),(1357,869295345074643088),(1358,8154037393015079321662),(1359,1504255608164573258),(1360,12322906978081263190095),(1365,1558363674879164507),(1367,599233709292125307270466224332),(1368,1053937976423866443),(1371,38689205319407381120532512),(1372,38689205319407381053423648),(1373,14020102025498824892508),(1374,16711065657),(1375,114857139918467956908458041),(1376,15503908999),(1378,14429085767),(1379,7018540731793062496734947968671818),(1381,106390194929471084095463456),(1383,8929264565456209068167),(1384,96718788498638895130738720),(1385,1139547610493149365),(1386,8929070911221921120426),(1388,16242270435),(1389,9298280542513038762185),(1390,16980386011),(1392,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc45f868b0a3d 0xd2c05b8755088e 0x5ac36b86b5078a 0x942c282cf042e) (w 0x20c1cb80668577 0x254400c80130762 0x9ec3a68093011a 0x1b5c10682030e96)) (q (w 0xb3e3b2896107a2 0x115c14b86510575 0x10c01281c1059e 0x1d2a021c7590ece) (w 0x22c45741c1806a 0xb3e12385728577 0xd8624c849b14fd 0xa221cbc5ad134d))) (q (q (w 0x15c21d8c1f10496 0x115e1258289034e 0x142e20e84190565 0x7be11b81ef0511) (w 0x147e3bc8007115d 0x147a2d6c3ed1409 0xd8c4984643800a 0x14444746518266)) (q (w 0x19b630a88b28cd7 0x1a2e15e89fd03b1 0x20e61ef892f074d 0x190a062c0c50cbd) (w 0x84c14c46438ef2 0x147a431c16d0cbf 0xa5228fc26904ca 0x2496132888f841a)))) (q (q (q (w 0x1d2a495c16b14b1 0x99414a493182d2 0x9a41328642927b 0x1564433848092d3) (w 0x2162240c1f70926 0x14dc2884867909a 0x18ec311418b8316 0x262602b82328c77)) (q (w 0x190a4c8c3430d6d 0x237a4d0c20d0426 0x19cc28040db81b6 0x140a4dec48311bf) (w 0x188c40646738ce6 0x143c0d981949393 0x2544cb49cb8a32 0xeca4b8c9710072))) (q (q (w 0xddc28c437986f2 0x143c0d98518932f 0x65428c49ed86ee 0x25c24f6c37713da) (w 0xe5c568497189c6 0x25c43ab439782c6 0x27e4217875893f3 0x25c43ac49f992e2)) (q (w 0x1d4c4df89f893fb 0x25c64fe843312e2 0x109a4dfc19903ad 0x8bc2be857b0642) (w 0x5fc282422f8a22 0x27f64ad881c93f3 0xcce14e83330589 0x72a501c9770a09))))) (q (q (q (q (w 0x14cc2874a0982fe 0x25b64b6856e9433 0x9ec0bb82410451 0x114420c834c8453) (w 0x288626a857e8483 0x140a519c4c10add 0x14cc5034a3588aa 0x28f619f86bc946f)) (q (w 0x1482521c34309ed 0x1c12290c599067e 0x16645064a4d849e 0x8f44cc85c0941b) (w 0xfb435183dc9333 0x17ea351c5870b0a 0x1252ec819000a 0x1ce253ac16702ca))) (q (q (w 0x1e4a53ec16702ca 0x1c1a543c0070126 0x2a2612d858714be 0x161c0028a5f0bf9) (w 0xa5c452825b1512 0x232a52fc213041a 0x18c2544c793000a 0xfdc26e85730982)) (q (w 0x2a462c280050bfa 0xabc15889c70899 0x297c45f86951522 0x2294533823507aa) (w 0x9ec5438a8904b6 0x83410982030c86 0x25c3fa48a5852e 0x1404b872e94bf)))) (q (q (q (w 0x2a1c54488a514be 0x834101864304f6 0x9ec46548a58426 0x9ec3b94a91915e) (w 0xe45484a938f1a 0x80c551c0951523 0x27a610189e8954b 0x2a9e2c38a2f07b9)) (q (w 0x13743be82f514e5 0x243437c8783115a 0x9ac13485870b0a 0xa5c12c89e90406) (w 0xbd41a18aa694e7 0xfdc554c4dd0f2e 0x1c7437d87890d72 0xf401a8a7304f6))) (q (q (w 0x9a44f48aa51526 0x2a9614b820304b2 0x247a556c0390c61 0xe4559c72705ea) (w 0x2a2426e84e3155a 0x229413d8a67150e 0x8341018aa50c86 0x2c435148a58426)) (q (w 0x17f419f891f1566 0x96c39380090c62 0xa5c01e803509ba 0x1a8e04980391192) (w 0xc1a502c3c31409 0x2294351430789c6 0x2a9612c8a668d47 0x84c10686a3052e)))))) (q (q (q (q (q (w 0x2a444f4c9e90d47 0x2a4a559c2030d46 0x2684559809514e6 0x1ae2539c2030d46) (w 0xf401a87891552 0x2a4420080951526 0x2aa614b82690df6 0x2aa4559c0071511)) (q (w 0x9ec3c9878f0e3a 0x229435189e914e6 0x1a8e109820d0406 0x9ec4d081650e95) (w 0x334119471d8406 0xa4404980390196 0x2296351871d121e 0x19c4f4c0130105))) (q (q (w 0xecc4b04a7388f6 0x118c31b884d0aae 0x2c42bd84470a36 0x1d64021887f0696) (w 0x254437b823314e6 0x161404b808d0eae 0x1ad404987650b0e 0x299c09f814702d6)) (q (w 0xa4438e890f114a 0x85c10681df0d46 0xe4c1c146a38426 0x21ec194471d87c2) (w 0x21fe1a182f5134e 0x1552452c9790aa9 0x231a487c58512da 0x49c4bcc005000e)))) (q (q (q (w 0x1eac4bc4a738f56 0x161c2c2887e92f3 0x1304249890e90ff 0x14445008892921f) (w 0x1eba55ac7b11553 0xe44634ac389ba 0x7740c8885c9593 0x1ec428e890e959b)) (q (w 0x8d43d68acd15af 0x2aa456b4acd8f66 0x15a40ef8acd03a2 0x8d4253845f0f5a) (w 0x245a566c6a30f66 0x1dac13d89178072 0x1a8c5668ad79452 0x2b7e01c85c4959b))) (q (q (w 0x1a8c566820b15ad 0x28a44c48ac8959b 0x2b5e3b5827b0f0a 0x9ec3c28a2914e6) (w 0x55456b4ae38ed6 0x5563518a29159a 0x1bf428e83f712dd 0x1ec426084930f4a)) (q (w 0x16145548097011a 0x117c3d6856903be 0x25be35187b3094e 0x155256bc03901ad) (w 0x25943428ae58926 0x1ec428e84550a06 0x77c2c281750322 0x55410587b30f5a))))) (q (q (q (q (w 0x5560aa81dd0d46 0x2172573c05703b9 0x2b220aac6a302aa 0x7445544ae980b2) (w 0x14743d885490ad2 0x6b45544aeb8d46 0x14743d88aeb043a 0x129c22f86a30ad2)) (q (w 0x2bae2a48155021e 0x9ec0d6896f0f09 0x43c351876b043a 0x26f24b7c54902aa) (w 0x188a4dec2bd06c6 0x263428086770cb2 0x1eb422a89bd0f46 0x152455a82f501ce))) (q (q (w 0x2bac0aa896f03a2 0x15a435184a708be 0xbf617e855692df 0x26f601d803d01f9) (w 0x554087896f0f42 0x254564496f8d46 0x25bc3d2801701fa 0x25be0aa810f0d46)) (q (w 0x1ecc105821115c5 0x2b340aa810f12de 0x13843a741558d46 0x5560aa86a30423) (w 0x1d3a4b7c4e11451 0xaf43d14ab58d46 0x137455a4acd8f5a 0x1a8c0aa87af156b)))) (q (q (q (w 0x2b8e0da823282ab 0x28162c283631409 0x8ca575c8710c51 0x98456a4aed832e) (w 0x2bc61c9837e95df 0x50c4cdc99b0a85 0x137c3d64af3913e 0x155417a84930f42)) (q (w 0x2594315868507be 0x1e8c1b185050cf2 0x161428d84630766 0x1ecc0ba87b10b0e) (w 0x1e8c0588a0488c7 0xf9420b83b30f4e 0xacc011808292cb 0x254c38e84d512ca))) (q (q (w 0x25e4231857d0af6 0x65c10582070f66 0x5543da87ab03be 0x1e943d88ab50f5e) (w 0x1a8c01886bb0dfa 0x15ec19084d68047 0x118e44f81978afa 0xe642bf814309ad)) (q (w 0x28a226ac463055a 0x150c105821914e6 0x8c119846309aa 0x171404b8093011a) (w 0x2ad435181550f6a 0x6e423182328047 0x5543da8023035a 0x28a2011cab50d46))))))) (q (q (q (q (q (q (w 0x9844bc820715be 0x5543da8023036a 0x5c4ea40238d46 0x171401c8a2902ab) (w 0x15e2011c6a30046 0x55c57344d58cba 0x1dac3a78039118e 0x8c3c285c584f6)) (q (w 0x13843ca40238d46 0x1a8e26e87968cbb 0x116e24784d908b5 0x18dc42685590922) (w 0x161456089610892 0x2262247c7650b0e 0x16143aa8961057a 0x123c3af83b70b0e))) (q (q (w 0x6600b801913aa 0x1c62247c1ad15c5 0x9dc42987690072 0x150238cc02304f2) (w 0xfb438845419336 0x24c464485387d6 0x1aa427b48998f1e 0x124c1a580bb07da)) (q (w 0x1e5435c86fb0f1a 0x24c04580950f36 0x1aa613b85870b0a 0x1aa635482771195) (w 0xcb430589a9129d 0x1e541d9878b057a 0x1e6c2c380e701f2 0xf43c487190416)))) (q (q (q (w 0xbd40ee802304ee 0x1e243c684dd0f2e 0x24c02b809500b2 0x8c13b8719007a) (w 0x20a44fc03901aa 0x259623d896180ce 0x25943ac83410031 0xc43a986b5015e)) (q (w 0x77c2c2803b0026 0x254438c820b03fa 0x222404686f70126 0x247200cc89f0046) (w 0xe4533489f8072 0x64543891d12cb 0x81c0fe802304ee 0x1641d940198e32))) (q (q (w 0x1b5a0fec91d0047 0x1bea38cc6f7015a 0x14424cdc6db015a 0x16142d64a0580c2) (w 0x1c3c1e886d28b5b 0x1ff41e886e494e7 0x2b7e1a58856956b 0x88407b81ad03b9)) (q (w 0x2692571c019134a 0x2b7a57ac2010072 0x1d7c3ac8adf816e 0x2bde3b286d70d6a) (w 0x1daa57cc9cd03f9 0x2bee443878504f6 0x2a26544827b0c85 0x1e4a57ecaf91521))))) (q (q (q (q (w 0x2bfe003864304f6 0x2bf6244802315f9 0x1d2c01c8023115d 0x392580c27b15f2) (w 0xc9a581c5a90c8a 0xc7c0534b0585ea 0xd5a053c41d089e 0x273c228831f912e)) (q (w 0x26742718041160f 0x2c2657c8b010ed2 0x1e545848adf0f1d 0x1b6c0ef858709c2) (w 0x267457e879b0032 0x2b7e57c8b010ed2 0x267456f80350d71 0x2b7e57c8b010ed2))) (q (q (w 0x2bf601c80350011 0x772580cadf0126 0x8540024b0981ee 0x9e44574b0b841e) (w 0x24c586c0391592 0x2a9c1fb88b0961f 0x54414b834304ba 0x13743188b1185ea)) (q (w 0x2c04046891f0bfa 0x24c01c803d0e4e 0x227c5874b0195be 0x227e56f80931602) (w 0x2542580c0311239 0x2b7c44f8093139a 0x1c0c20087fe961f 0x18143ec485390a6)))) (q (q (q (w 0x2c5628e882a9627 0x2c5e368851d0d99 0xbf62c3858505f9 0x113458cc9cf0859) (w 0x29de2c38a769637 0x11ec1ea808d1635 0x11ec58d4b1d8b0a 0x28a42c385850086)) (q (w 0xffa590c3d5163f 0x44c10f8a670a66 0x28a400c8b21052e 0x2c8e299857a9643) (w 0x2bb2592c4550ef5 0x2bb6585820f027e 0xb6c4fd803b0ea5 0x22fc03f83ab07ba))) (q (q (w 0x18fc31985b50c2a 0x29dc222836506b6 0x161c2c283c50e32 0x1b4389875b03be) (w 0x2c3c3aa80190dae 0x2c29a8757011a 0x1fe049874b12a2 0xc459080df02dd)) (q (w 0x11344e382970226 0x254404686ab054e 0x28a429a87570126 0xb6e3a5858508f6) (w 0xf2c14b8aed0ec9 0xd8c58e8a7704ba 0x1b43ae82db0ec6 0x2c3c3aa80190dae)))))) (q (q (q (q (q (w 0x14d43ab809312a2 0x1fc3ac8a290e96 0xf941f6860680ff 0x2343ab86f700fe) (w 0x2a9203fc74b0a6a 0x23458f42db84ae 0xa54514825d012e 0xa5203fca2900fe)) (q (w 0xe403f435b84ae 0x14d608a808086cb 0x181e4bc82790c85 0x29a2355cb0d00fd) (w 0x137455647198a36 0x2c4439349c780fe 0x25c397803d15fa 0x1aac4e383650bfa))) (q (q (w 0x1e9203fc07f011a 0x1aea1b2c77304f2 0x10b2355c6b704f2 0x1fa4e3c2a70552) (w 0x214c4b1407f8126 0x29a64e3844c92c7 0xaca53bc2150531 0x109a1a9c35306aa)) (q (w 0x108c18d88d511f2 0xc44448431b8732 0x13c409c8107034a 0x1634279856f0ada) (w 0x224624984f2820f 0x23e61d388ef064d 0xc6e2bd831b0afd 0x11f2552c6750a0d)))) (q (q (q (w 0x237c23e464b8c96 0x1634260866891bf 0x2ab61f2857e8cd3 0x752576c49f0565) (w 0x79c4844b0d840a 0x1622588c0b90b3a 0xca438c45510e2 0x64042403386c6)) (q (w 0x1e6c1e586da963b 0x1e041e586d8963f 0x249c522877a9643 0x1e0c2b8869509c2) (w 0x59414b82350aee 0x83c28d87710c86 0x15942ae8b0f042a 0x16141a782e90ede))) (q (q (w 0x11341f283350b0e 0x13844dc4b2788a2 0xf401a83569653 0xacc1cc8b289657) (w 0x1de44e7844d164e 0x45c0a28642964f 0x159414a8299037a 0xf143b88adf0ac2)) (q (w 0x9dc3b58b270eea 0x2ca613d82230e96 0x5a444b84e306ad 0x2b7c4e784510532) (w 0x2c841e887710eea 0x1d2c36c8b290f02 0x9ec13b82230ed6 0x1b541e5860095bf))))) (q (q (q (q (w 0x273c59584509653 0x2cb633082949657 0x1592597c2ab03f6 0x1c5944b31840a) (w 0x5145978a750e56 0x2cbe15582950532 0x2540b2891314d1 0x244e15580070116)) (q (w 0xe44898b291151 0x2be45988b2f03f6 0x2b7c2288b2b05d2 0x2cae06481da9227) (w 0x6f40a28a75000e 0x256c2b082950532 0xf0c4fe4b2f840a 0xf2c3734b339006))) (q (q (w 0xf144054b358786 0x1fb259bcb350de2 0xf443714b3995f2 0x2ce457c8b3b8fc2) (w 0x2b7c4898b2f166e 0x2cbe10082989227 0x2b7c4898b3982ce 0x1e8c1e587b29227)) (q (w 0x3c40ed889f0412 0x2cfe5738ac8967b 0x1844035801d0021 0xaf4553832b13f6) (w 0x1e8402486bb0f4a 0x26f45648035012a 0x2cfc07380f90f5a 0x1144226833507ca)))) (q (q (q (w 0xefc1e283c90f4e 0x1c7c2c3889f0f46 0xba413f40118f52 0x7622889cf089a) (w 0x1592024cae90765 0x1ecc3d38561003a 0x1243d183cb078a 0x1eac36e8b3d0022)) (q (w 0x4656f82771226 0x6cc286805b0331 0xaa415683568093 0x2cdc59d87ec80d7) (w 0xefe17a882e84ff 0xf2637083c50f95 0x1261d9804903ad 0x11fa286c6710add))) (q (q (w 0xf14376461192ce 0x55c0ed4671900e 0x59413582928e3f 0x244e0a781d4913f) (w 0x1d941e588970ea9 0x114415982e91662 0x259e3ae847b139e 0x1d542448049148d)) (q (w 0x1d641e883c50eca 0x444d286d712ce 0x462c2822315be 0x5140dd811514cd) (w 0x2c7404382950532 0x322024c019134a 0x75c07b8b1d00aa 0x259e00c8afb03b6)))))))) (q (q (q (q (q (q (q (w 0x1543958b3314f9 0x2be458e81d70362 0x6414c816502ce 0x190c0dd8b1c8363) (w 0x5940b382950362 0x1244b380190532 0x126008827b0446 0x5a40d8c2eb0055)) (q (w 0x259e14c808702ce 0x26f658e80531591 0xe44de896708a1 0xbac22849678032) (w 0x11ec4e789410566 0x259c4d2875d0e96 0x9dc2c282230092 0xa52008c01104f6))) (q (q (w 0xb942b24049842e 0x24c06442e5875e 0x115457583de92cf 0x1dba4dec58705ea) (w 0x5b43214a7d867e 0xd4c0b74aa782d6 0xc760a3831c95bf 0x1c72198c33112e1)) (q (w 0x80c4d0471d80b2 0x2ba659a8b3a9343 0x269a568c59115a1 0x1c39c49a78b1a) (w 0xbb62c582ec8e73 0x1da575c58d1345 0x2bfc5444077886a 0x1a8621b86a09513)))) (q (q (q (w 0x10a0ecc43703b1 0x162c1d8404392e2 0x7be13b81ee8763 0x2b2a290c4330a41) (w 0x255c3474acb8b32 0x13fe15884fe8d1f 0x1332567c003159d 0x166451244cd88da)) (q (w 0xb0621b82c0944b 0x16aa1cbc59b072d 0x11c400e45ab8b0a 0xc1e26e8306803b) (w 0x1a4243bc59310ed 0x162c4f9469181c6 0xafe21c82be93e7 0x29fa42fc59910bd))) (q (q (w 0x10dc3454a7f88d6 0x20e621a88388d17 0x115a1b0c46906c1 0x11ac42a44578b22) (w 0x2a3613b8a8c90ab 0x12024ccc2771331 0x25c457b44818b2e 0x23e621c88f895ef)) (q (w 0x2a0257cc2791621 0x162c37a4a818b26 0x282e2cc8a0a8deb 0x4ca41dc58d1075) (w 0x10cc54f4133886a 0x2b2e2198aca953f 0x8c2428c59310a1 0x10cc42f42318826))))) (q (q (q (q (w 0x210e21b88428827 0x194242fc58f114d 0x16445464651886a 0x26662c88998914f) (w 0x1a92019c4350065 0x8ec42546a58b26 0x2ace3c98ab2951b 0x151e50085470a21)) (q (w 0x2a4a57fc0f70c5d 0x182c4748133012a 0x1dea588c5870656 0x2c44599c2bd09c2) (w 0x9ec593874a9623 0xbb2593c22315f6 0x1be4133878307ee 0x59c11a82bb000e))) (q (q (w 0xa6414a877302ca 0x2cd63bc8b0f012a 0x1e0459a8b110ee1 0x2bec34a8011164e) (w 0x88c01c8a91115a 0x147a588c27b0e96 0x6414c829502ce 0x2dc05886d90df2)) (q (w 0x442c385850892 0xd435b803915f6 0x147e13d82230e96 0x23e41ac80570a31) (w 0x25415e877305ea 0x1374030877b0efa 0x9ec3a5801109c2 0x54414c8b0f0ee2)))) (q (q (q (w 0x147c3ba8b110efe 0x9ec3a588ad1522 0x147e1118afb0c66 0x1d2a2d6c3630b59) (w 0xcaa588c27b02a2 0x147c49385871666 0xa645878771115a 0x1d2c1118afb1622)) (q (w 0x13643be451f84f6 0x2c9e26e874a9623 0x2642599c45508fd 0x1d2c28f88ad006a) (w 0x3c076427b84f6 0x1f741a086d08a3f 0x1abc1a086fe915b 0x2cd617a8a569323))) (q (q (w 0x1d9259bc2f50d15 0x2cee0ef82050ab2 0x2cf610081fb14cd 0x2cfe14c829704d2) (w 0x2d063ee82bd1051 0x17ca5a1c2d3076d 0xa622f9c5870b0a 0x2b225a2c27b040a)) (q (w 0x2d142e24b4780ae 0x2bd457145c584ee 0x25446380f703b6 0x9ec17a87a515c7) (w 0x269426e87af11c2 0x2b8a57ac2770446 0x88c4d2827b04ee 0xd645a3851895c7)))))) (q (q (q (q (q (w 0x1e9434588390f62 0xaf4030801115c6 0x88c4d284e10f5a 0x20e657a827711c2) (w 0x20e43d18b0f0e3d 0x9dc11189a504f6 0x2b8e05686fc9073 0xeaa41cc5c51071)) (q (w 0x161415e84930cda 0xe4066466d8b0e 0x2bd613d8ae703ba 0x1a5a2c4a906e9) (w 0x124c41a49f193e2 0x55c57a4b479052 0xe4c1ab844a95eb 0xdba5a4c2a9055a))) (q (q (w 0x136c3098753057a 0x149c26487611222 0xbb42d5857315d6 0x29a422683d507ca) (w 0x1d544e781c705aa 0xa5c59f8b0f046a 0x20e413d85870532 0x18542b487510eb6)) (q (w 0x156434388ff0d0a 0x171457a87650926 0x20e402180110b0a 0x20e21b7c56915ea) (w 0x185657a85690086 0x17fc07282f30959 0x7e42d185a90b86 0x1a5434d8655109a)))) (q (q (q (w 0x137c2608aeb0ea6 0x14a429384d90ec2 0x11341f285ab0e2a 0x4c44e781c705aa) (w 0x6459e82350dae 0x1d7c30a8299052e 0x9ec008858506de 0x1d443ad87131072)) (q (w 0x3962e28af50eca 0xa6414b826b1679 0x20e413d80e50ece 0x172407640e595ea) (w 0x3940ef829883f3 0x269c53d40e59072 0x2a121b7c0e502b2 0x183417f45ab83be))) (q (q (w 0x1d3c0ef82950b87 0xdbc3b3827b04ee 0x110c072863912be 0xdbe00885850b0e) (w 0x171625f85c30af5 0x9ec2e282910af5 0x21543b3851b097e 0x13d431b884d0aae)) (q (w 0x161c221863912be 0x161407281590022 0x9dc3a787510e26 0xdbe24d849906de) (w 0x9a18ac3150939 0x122402181db01ea 0x1d3c111836f0eca 0x9e21d827b04ee))))) (q (q (q (q (w 0x5ac17f8b3d0529 0xdbe02182ff82da 0x122621d834b0d6a 0x18621b7c43b06dd) (w 0x39413b874f167a 0x2ab4021449d84f6 0xdbc24e8145028e 0x9ec21d8489004e)) (q (w 0x9e13b874f01ca 0x8942d18a55095d 0x23fc2b9889510a2 0x269c33186650caa) (w 0x3940ac85850982 0x1d84535875b0e26 0xf943b2847709b2 0x1d3c13d8205089a))) (q (q (w 0xbd451d422584ee 0x137c28d87530aae 0x161c26c87610af6 0xf943b281df0022) (w 0x814226840d0eae 0x1d3c2c2827b052a 0x126c112876704ee 0xa5435a82050eca)) (q (w 0x4c40a2816b028e 0x9dc3a7827b01ca 0x392112c0270eb2 0x1d3c14a827b0b86) (w 0x27fc27a436f84ee 0x1304575869d12be 0x161407281590ec2 0xdbc3b38295046a)))) (q (q (q (w 0x9ec13b874f167a 0x183456f448989b2 0x2cf424483e5089e 0x9c3ac847b044a) (w 0x9dc3a780e50b0a 0x9d2013c27b0eba 0x39414a814506de 0x89613b874f0446)) (q (w 0x9ec00885851675 0x75a1b7c2770e9e 0x127614a8489835e 0x9ec13b874f044a) (w 0x257c5218a4e844b 0xdbc0b5868d0d6a 0x161411285c3967a 0x9dc3a780e502b2))) (q (q (w 0x299a112c02704f6 0x24f414a81450c1a 0x1d3c112827b01ca 0x9ec2c285c304ee) (w 0x1d3c01380e502b2 0x7ec24e402784ee 0x9ec30680e4844b 0x12744f08a66893b)) (q (w 0x39413b874f044a 0x6444cf449d84f6 0x15041ed83590a32 0x117c26087670af6) (w 0xf943a984db0ec2 0x257c22684f31486 0xdbc342868d117e 0x51c24986b515ee))))))) (q (q (q (q (q (q (w 0x81459e876502d6 0x12740ef80190522 0x9ec2c38585044a 0x9dc3a780e502b2) (w 0x12763ab80270ebe 0x77c00c820515ed 0x9c13b874f04f6 0x3f400189be8b87)) (q (w 0x14cc2e2c1db021a 0x124c3b28ad30abe 0x18e44af84f70922 0x284437b80b10856) (w 0xbfc35a834b0b86 0x161c2c287590086 0x3940ac827b0022 0x1d7c13b874f0446))) (q (q (w 0x23c13a42ff804e 0xa5456e8225028a 0x226c5218250844b 0x1034346876712be) (w 0x124c35a844d06de 0x81459e876502d6 0x127417f822503be 0x56413d80110b0a)) (q (w 0x9dc3a7822301ca 0x322008c0270ebe 0x3960ed802781ee 0x89636183430f9d) (w 0x244a128c24705d9 0x124c41842778312 0x124c416427b904a 0x49445142ff9046)))) (q (q (q (w 0x1c2fc412587ca 0xdbe0b3816514ea 0x10ae40887ad03f6 0x207400280070c01) (w 0x5940fd8205093b 0x2bd400845c38226 0x183627187da8023 0x18563f880770fc1)) (q (w 0x18663f5851d0fdd 0x75a259c2f50965 0x4bc4ac4715961e 0x63c554483981be) (w 0x22561b1850090a3 0xbf61e8840105f9 0x130422a86110add 0x147441046118b0a))) (q (q (w 0x2972489c81d1032 0x1c30088b10a3a 0x33a4cfc913000a 0x26fe2378005000e) (w 0x3224f0c1850e71 0x59414d4a3b800e 0x1b341a187d88537 0x1c3c1fb87fc949f)) (q (w 0x25640a6829294ab 0x4d4091414d84ae 0x8540b38292826b 0x29ae270845e92b3) (w 0x36a53dcb210ee1 0xddc28740db8732 0x178a569c51b150b 0x269a2f1c5870b0a))))) (q (q (q (q (w 0x12f22d0caeb0b42 0x63c1194ad995b2 0x3cc4f081d695bf 0x27664ec89a695eb) (w 0x15ea57bc35f0bfd 0x161445245418a82 0x150425b8542914b 0x14f42b044b7832e)) (q (w 0x2c8600b81da8a7b 0x11fa59dc2e90ac9 0xd0c2d046738ce6 0x147424986108b43) (w 0x12dc0a385408c23 0x7e62d981f8896f 0x75c0ed80f513c1 0x2d2e1e58876967f))) (q (q (w 0x2d362c58a1b05d9 0x1c661ed87190ae1 0x220442d862b0d2a 0xa6408a8086969f) (w 0x2d4e10a855e96a3 0x140a5aac17f0399 0x83c4df450d8a1a 0x26fa5a9c55f16a6)) (q (w 0x14325abc1ff0412 0x2d662c8823d02fe 0x2d6e008807f0db5 0x1437480070da9) (w 0x143184b5d8dd2 0x32a5afc815000e 0x151a5b0c007000a 0x2d8e1028201137e)))) (q (q (q (w 0x1f4c00380050e4d 0x94008874c96cb 0x157e299855e96cf 0x1e543c68b370f15) (w 0x1fc259bc7970f32 0x8ca5b4c7cf05ea 0x165455b4b6b84ba 0x23241f6872e96db)) (q (w 0x144644b6f8bfa 0x2c40044b71800e 0x2b43564b738bfa 0x16544324b758162) (w 0x28260088a0896ef 0x2a863be8aa10edd 0x17e25b8c80316e1 0x20445bcc007000a))) (q (q (w 0x2df6133829496f7 0x20da52ec00714b9 0x16342c4483785c6 0x443444b7f8022) (w 0x173e25085ce8d13 0x15924fcc36313f1 0x2e062b0801d803a 0x11617580450055)) (q (w 0x11c623a84710ab9 0xca415e82f51045 0x19043d74b838656 0x166c1434b85905e) (w 0x24260f48908970f 0x4b25c4c169052d 0x4b625e823109ba 0x8c6008807f0f11)))))) (q (q (q (q (q (w 0x4ba25ec18f0a25 0xa5a5c5c0610976 0xd0c4b94b8d82d6 0x21d42aa4b8f8b1a) (w 0x2e461fc85f690eb 0x1a0a126c24b0499 0xf3c2fb4683868a 0xd7c3404b93879a)) (q (w 0xf340d4852f172b 0x6a614485590aaa 0x13c45bb84c31725 0x17fa5c9c58912be) (w 0x14b21fcc3fd07f2 0x283a5cac1a7172a 0xff45c84a0f879e 0x14742948b0287fb))) (q (q (w 0x3600680ee9607 0x3be279854d0add 0x124c1ba851f08fd 0x153632c84ae8a3f) (w 0x17ca5c8c3eb088d 0x15345bf45f3815a 0x19342e04b978982 0x2e661a884508c9b)) (q (w 0x2e6e226841906a5 0x176c1154b9d88a2 0x290a2edc17f0022 0x22c3804b9f82c6) (w 0xe435f88a9015e 0x146c5194ba1806a 0x17a450288ff1747 0x8f42c880110512)))) (q (q (q (w 0x13743f4878b0f46 0x25c22f4c7a31742 0x15bc34a885b003a 0x28143f4851b0982) (w 0x17a40ef88f509ba 0x1e8c11e85910022 0x28041bf401d8f16 0x44450437f8a32)) (q (w 0x1fac0bf823d0b22 0x2a2c5ac45e98ee2 0x13743f484c108aa 0x1e8c2f481df11ea) (w 0x1f9c3c587710fd6 0x7427087a31742 0x15cc25583dc803b 0x23fc49687188957))) (q (q (w 0x1c66134872a8bd3 0x13745028ba30fd1 0x5a44c586be9143 0x84c395498b82b2) (w 0x249414b829904d2 0x284c47f88a09403 0x59c0b2872a9143 0x1c62500ca01124a)) (q (w 0x100455b471984ca 0x2a2e4b887e10696 0x22862c683311141 0x2dfa5acc78b0022) (w 0x22c56b4ba392be 0x2d64123870115af 0x59c0b2872b0f16 0x83c2b04b59803a))))) (q (q (q (q (w 0xd2c5c84ba58a6e 0x16345454b918b1a 0x2e9e107893c9517 0x1a2256bcad70e55) (w 0x91c0bf8ba98b1a 0x59456b83310e02 0x2d643f5801d02ce 0x228256bc78b0ee2)) (q (w 0x1e2c0088297046a 0x2ea2450cad7003a 0x5fc14b82350662 0x1e2c3b888a10fd6) (w 0x1fa200ecad7003a 0x228626e834b072e 0x7401c80571151 0x9bc138872a803b))) (q (q (w 0x111c25f8aac84df 0x17bc4af88b709ea 0x13843f342718bda 0x212556c4930bdf) (w 0x2d660da8ad78376 0x216a5d4c27f10c1 0xfb41ed4bab8022 0x14c61c58530975b)) (q (w 0x17ba5d7c5c70b45 0x6cc2be4bb188aa 0x52447141b3835e 0x29e628d8a7891c7) (w 0x8aa5d9c5331409 0xd435f4bb58022 0x2ee604588a8976f 0x25c45d44bbb8072)))) (q (q (q (w 0x265600889949753 0x17025dec1631519 0x24025dfc01112e2 0x2efa471cbb311c6) (w 0x23d414485f1089a 0x743f7801111c6 0x1e2c5dd87010476 0x239446d4bb38f46)) (q (w 0x1f9401c868912e2 0x2ecc46dc7eb02fe 0x8ec00e87ef0ee2 0x1e8c3c58bbb0e02) (w 0x17ac4268ae491cb 0x14cc3f688f50512 0x13842be87e70a36 0x8ec00e87ef0022))) (q (q (w 0x1e8c3c58bbb0e02 0x176c2f345eb91ca 0x1dc42f588da8bb7 0x1c0411d801d0fde) (w 0x17ae3d1878b1776 0x1e8a46dc5330af9 0x2e842f548e58b36 0x1f2a2f5c7a311ca)) (q (w 0x1f8405984e31572 0x23d63d1801112e2 0x23d255cc8d910b5 0x2eec38085eb07ca) (w 0x23645de48f58f16 0xd435f80af09c6 0x2eec38088f5081a 0x743f7878b0022))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c2cd85eb0f46 0x99c121857c8bd7 0x1b8c05b8b6c91b3 0x1afc1a580111402) (w 0x262c2f748f587ca 0x2c4223863912be 0x23641f288f50e02 0x1cac4b887e10696)) (q (w 0x5a435f816502ce 0x135a2f7c7ed0b26 0x273c0dc857b09ba 0x1cac13385ef052a) (w 0x1fbc3c5816702ca 0x15f22f7c5eb003a 0x99c14988d98372 0x1f2c19f885691eb))) (q (q (w 0x25c427084e30fce 0x1b8c05687ed03da 0x23d4135872b0cbe 0x9b438085ef0ee2) (w 0x1f842f5801d0fde 0x23d62f785eb052e 0x23d24c5c59315c9 0x2ab42ac48f5889a)) (q (w 0x2b42228637109a 0x197c371827f03da 0x9ac136872b0e02 0x16544b883e504ce) (w 0x1dc414b87ed0fc2 0x17bc2f5801d0fde 0x5fc3f54aad91ea 0x1dc403086890e46)))) (q (q (q (w 0x15dc2c98331046a 0x1e2c20684170fda 0x23d400e87ef155a 0x17be2f585ef052e) (w 0x1dc600883ed156d 0x99c1358a770e55 0x2ab6135872a91eb 0x9ac47a81670e55)) (q (w 0x83c14a48f584ce 0xa5c4ac81650e56 0x1fbc2f585ef11ea 0x116423f401d803a) (w 0x7600e875488b3 0x17ae24881df0abd 0x14c628185310a0d 0xda22f7c2671559))) (q (q (w 0x23d615482ad13ce 0x1132556c05b0329 0x8ec3808bb3883e 0x2aa655481d6977b) (w 0x2efe0ff82090e55 0xf4e2df862107a5 0x2eda310c0110459 0x1e2c3f787e11142)) (q (w 0x1d52450c7a30eaa 0x2f0635f8bb7806a 0x1e8c4508bc38176 0x115428348a18fc2) (w 0x2f1e11a884a978b 0x179c34281a90519 0x2ebc28f41a98b3a 0x11540af815b046e))))) (q (q (q (q (w 0x6a44d4828d0512 0x124c42d88d30bce 0x4439487e30fce 0x1fb42ce801d037e) (w 0x26d423f41a98f16 0x26a400e81db01ce 0x1e2c00887e711a6 0x2f2e0c48a229793)) (q (w 0x15542ac838f0a5d 0x2f3634085308a5f 0x23d446d84150e45 0x13743aa4bcf8a66) (w 0x7c45c9830e97a3 0xcfc249884b03ea 0x138c3f387cb0352 0x1f8c3dc875509c2))) (q (q (w 0x1e2c2ce80110e52 0xa04445430f8fda 0x1f2c0d4833f10b6 0x443aa84e109c6) (w 0xc3c3f6878b0b3a 0x1f845e887e90ad2 0x445e341a992e2 0x2f22187c59d0f16)) (q (w 0x24645c9c7eb1762 0xc3c138828d03be 0xcfc3c5859d0022 0x82407881da84e3) (w 0x9be00e826f061f 0x238c5c9c1df1725 0x2adc2f383e50512 0x1fa42ce801110b6)))) (q (q (q (w 0x8d419f84e10f16 0x6a427187cb04de 0x22843d1897117a2 0x236c5c9426f8fc2) (w 0x2adc2f383e50512 0x1e2c2ce801110b6 0x2e4e3f28bce91c7 0xd7c25f8a0b0bfd)) (q (w 0xe3411b830d0afe 0x238c331865707ca 0x2ec45098ab710ca 0x1f8c3dc87eb10b6) (w 0x1e2c2ce80110e52 0x17ac50648e38fce 0x18e42f8895f0512 0x1c04565823b0c7e))) (q (q (w 0x236c5c984bf07ca 0x9c413788e31646 0x138427187cb067e 0x16743c5801100c2) (w 0x25c43f08bd10fd2 0x1d543d188a10352 0x6a63d187e11786 0x19aa137ca411699)) (q (w 0x8b4115811f033a 0x2bfc454422b8022 0x1c02116c01d012a 0x6442d242719776) (w 0x1f9447a87228b4b 0x2e7435f45eb8a66 0x295c38088a702c6 0x1f2c3f482f50982)))))) (q (q (q (q (q (w 0x16443f284e309ba 0x1fbc0d487df0eaa 0xd4a335c7a30f16 0x1e8a204c4510812) (w 0x22863f7878b114e 0x238e0b184090d7d 0x1e8c3f2866b1142 0x27fc4d3466b8352)) (q (w 0x257c3aa84dd0fd2 0x275c4718ad10bda 0x1e2c3f287ef0cd6 0x15fa335c1a90f46) (w 0x1c043f2c4bf083e 0x198c54684f3046a 0x1f9c55c84931096 0x165c00884e109c6))) (q (q (w 0x6a43d187550fda 0x12b2450c78b0cd6 0x195c11a87010fca 0x2ec4509884b151a) (w 0x1fa42cd87eb05ea 0x138c26e85eb0f96 0x1f963ef801100c2 0x238e226835511a9)) (q (w 0x1f943aa48f588a2 0x6a43d1878b1142 0x8ac1ef47e58cd6 0x168c2e3851f08aa) (w 0x1ca43f1828903e2 0x56c0af801d037e 0x18ac2e085af0fca 0x1f7c46989a91102)))) (q (q (q (w 0x1e8c2cb878b0022 0x155420f898e8457 0x8d411d82810e02 0xbd42f386850456) (w 0x1f2c55c87e90926 0x138427184dd0fce 0x1f7c33581a90022 0x1fb42cb87e50f16)) (q (w 0xca2115c7550f46 0x183c32b84ad09da 0xbd45d888811426 0x1f2c3f4859b0fd6) (w 0x18427184dd0bd6 0x1f9411587550fbe 0x19ac3d1878b0022 0x8ae33581a915ba))) (q (q (w 0x9c228fc8ed09ed 0x19bc2f8828b0476 0x13843f384930a3e 0x10343aa85830022) (w 0x1e2c3d1822b13ae 0x2efa138c66b0352 0x1356299855f09aa 0x124426a822d0ea9)) (q (w 0x22d42f6895f0a3e 0x103413887ed177a 0x1e8c00e878b13ae 0x8ac2c1866b0352) (w 0x6a40b18bc08353 0x2e843aa41a98f46 0x6a63d181a90457 0x1ff2116ca290049))))) (q (q (q (q (w 0xa32138c83507d6 0x146c34c415d82ba 0x128c2b244d59426 0xd2c51e451f8566) (w 0x160e15e8b648abf 0x178a2e3c34b088d 0x1c8a0c0c4010302 0x255c40c45e38a66)) (q (w 0x17b640c8a5c8bd7 0x19ae36781e90d6d 0x13be19f84ef1595 0x19be36883eb0d81) (w 0x1a2234cc1df0ac9 0x11a42a9472982ea 0x19c04247e588da 0x24b418583dc9143))) (q (q (w 0x25c61f48a13156e 0x224c7c24d07f1 0x13324ebc005000e 0x5fc34444cd85be) (w 0x2cc05d86ae947b 0x2ae61cd808294bb 0x1f5a5c9c2bd0905 0x7a424e4ba18982)) (q (w 0x1c2fe4bb18c86 0x2cc5654bbb800a 0x2efe05986fe977b 0x2f060bf83630a0d) (w 0x2f0e2ce80b31519 0x1fcc39687bb10d9 0x20bc1f587f8978f 0x147e27f851e9793)))) (q (q (q (w 0x188a5e7c3ed0df9 0x23142b643ef87de 0x2f4e09f8b6097a3 0x2b963ca8ae50f35) (w 0x2f561358267137d 0x2f5e06f8267032d 0xdfa1dac5090769 0x99c44745098e72)) (q (w 0x2f6603f8b66911f 0x142600389bf0a11 0x2f6e00380050e5d 0x2f7637083d10fb5) (w 0x1ab25edc7f517b5 0x2f741a086cf07a2 0x5025efc445088e 0x2d845b54be183fe))) (q (q (w 0x2f9648a89e117c7 0x1aba4ebc6c713ad 0x2dd65ba86d3016e 0x20d25c6c26b1719) (w 0x1c3a5f3c6f307a2 0x10043ee4be98802 0xf143f74beb8dfe 0x2fa441a4bed8de6)) (q (w 0x2cc608b8b3097d3 0x1bfa5f7c3c50dd5 0x1bca5f8c6e1015a 0x19bc05b86e507d6) (w 0x2fd64f985ec97e7 0x1fbc3f686190ae1 0x2fde4fe87388c33 0x3125fcc7391245))))))) (q (q (q (q (q (q (w 0x9642a240c58722 0x2ff619f886497f7 0x12725b1c1fb16c5 0x21625fac74917ea) (w 0x21ae367886b162e 0x22ca51dc0051475 0xffc0cb48b390b6 0xeee13583ba87ff)) (q (w 0x2f2c5b0820105e1 0x24542728bfb0976 0x31225dc25d15be 0x21dc3428345068e) (w 0x124c42d8b7713ea 0x24941348b5e818b 0x5be0a3816e962f 0x28ca58ac4c11629))) (q (q (w 0x20a441288230a3a 0x28762608a1c9467 0x21aa5ddc7071775 0x216c34288650696) (w 0x1c0454587ee90d7 0x10ec43583c30d7e 0x10044c8486b8a92 0x22b64fa8865115a)) (q (w 0x2f7c5f3840114e5 0x216c3198b75115a 0x26461a586ae915b 0x1e2a338c6710fd1) (w 0x1c02545c6db078a 0x26425efc6d3078a 0x2caa4c8c8650802 0x26444fa4bff9642)))) (q (q (q (w 0x30065388bfe9323 0x21da530ca611655 0x444594c038a3a 0x18044658c058926) (w 0x147417e4c078bf2 0x1e743cc879b0df6 0x444cd80110db6 0x4e00980449337)) (q (w 0xdba022c0111471 0x10e4522436f9022 0x28e621b8b048873 0x2eb2522c59b173d) (w 0x84c5a84b05885e 0x1a0e2c6868296a3 0x260a219c433141d 0x164c44849838b1e))) (q (q (w 0x10be2178b909123 0x2b6a34fc4170d3d 0x11a418a4a0f8556 0x48e0618122862b) (w 0xbf209ac0c30269 0x31c58142fd815a 0x2c0e0088b8695b7 0x2e0a2b3c5990acd)) (q (w 0x9e44844435886a 0x1936008864c9213 0x132218c4310b8d 0x44546404d8022) (w 0x49639081248b8f 0x2f62329c59b0ca5 0x445aa45878b0e 0x10ce2ca84328e43))))) (q (q (q (q (w 0x1a7a21bc43714b5 0x11b456d469f8a72 0x13be2cc84ee94b7 0x24220a6c1fb0299) (w 0x16344b949098b2e 0x4b6267812c92e7 0x267c5dd84c11305 0x1b2a267cb5f0e92)) (q (w 0x13dc279834b0982 0x2a360a18b609307 0x159a56dc73917c5 0x2dc36d4b558926) (w 0x12d422f4b618d72 0x2cbe0b68b2e896b 0x2ffa5bec1fb16f9 0x5bc14b4b839302))) (q (q (w 0x2e46260880682df 0x100c2a983610add 0x2d340f9884d11fe 0x91c4f988d31426) (w 0x1bca0f9c51d0022 0x7ec1ad43618796 0x273c1ab845086b7 0x2b6426d83048807)) (q (w 0x2eb658f878a973f 0x1bea3a2c0110e89 0xf6a5ecc78d07ee 0xf2c43047458e8a) (w 0x267c24e872b0022 0x301a5f1cab316ba 0x27cc5a34b299652 0x8045f14c099166)))) (q (q (q (w 0x5ac24e4c0b83be 0x2cbc14a829703f6 0x96412b849c981b 0x3046132849c981f) (w 0x324586492b9256 0x2cc45fb8005000e 0x8144ad854904ae 0xaf43fb40c9828a)) (q (w 0x2a344f08b6a961b 0x24542a084b709a2 0x2b7c09f8b62951b 0x13044484b31831e) (w 0x30561a184389827 0x305e0c7825916c5 0x2ba657488471165 0x306606884050bed))) (q (q (w 0x306e3f483cb0dd9 0x2b7c14b813f17c9 0x2ca260ecb7d04ba 0x2ca63958005000e) (w 0x115407381d30a19 0x1436308851d0982 0x1d943b087670ebe 0x2162308c763004a)) (q (w 0x2162427c891109e 0xd2c4ec496d92da 0x20d441686cf0862 0x213a218c80b0fda) (w 0x201c40284c10a3a 0x2eea427c80d1012 0x267c3a48b5d05fa 0x1ae45aa878e85fb)))))) (q (q (q (q (q (w 0x20124ecc0110f2a 0x2d5640688091806 0x300e3c583c30f1d 0x9ea60fcc1306dd) (w 0x1baa604c8b31812 0x28ca610c7e70796 0x1fba611c829048e 0x138c3c4436186c2)) (q (w 0x1bbc12886f2984b 0x13745b342518da6 0x2d742f9886a984f 0x2dc45dd899f0e92) (w 0x9fc11a825704b2 0x1ae40c086fa8be7 0x1e443c3871b0f1e 0x606008879d0f32))) (q (q (w 0x1b9c38281f30f1d 0x1ef4398880d1012 0x9fc2f9818110d6 0x2b2c26d87da83e7) (w 0x4442d863317d2 0x21645bd45f38f36 0xf2c2b7869b109a 0x267c3a48b5d0982)) (q (w 0x95c12c8b5f0e56 0x14744b64859846a 0x1e643ca84c1163e 0x25b63cb878b0f3a) (w 0x1e3a16dc2db16cd 0x1b4a4cdc0111336 0x30a658f83cb048e 0x30a438082470f15)))) (q (q (q (w 0x2fd417e8b708f17 0xa540ef81fb0b86 0x303a614c16502ce 0x30a4615c4dd10b2) (w 0x2fd2614c27f02ce 0x8045b8849d05fa 0xa5c14c825903be 0xbf613f8c29138a)) (q (w 0xdbc34d83c310cd 0x2dc4267849d133e 0x59c12b84dd120a 0x80c14c82950536) (w 0xbf6111804305fa 0x242c26e889b16bd 0x5640b2842b04fe 0x77c0fd81130b86))) (q (q (w 0x96c14a82971532 0x10c13e84e105fa 0x77c0fd8be285fb 0x213a267c16502ce) (w 0x7ce13f81f316ea 0x1c3c37880ad0861 0x7ce0f9880b17d2 0x6045aa8b7510d5)) (q (w 0x202c5ba85f28303 0x133c14a81f30302 0x9fc0b4816702b2 0xa545ac82748303) (w 0x59427081810406 0x20b45f489a28303 0x1a54604880b106a 0x266c11a84dd10b6))))) (q (q (q (q (w 0x77c10184e104fe 0x6060c082970532 0x267c1b7801110ed 0xa541328ab3093a) (w 0x59c0c0827f099e 0x21da0f9c4e102ca 0x267c1b780110786 0x24945598b71093a)) (q (w 0x59427081f31402 0x302a0f9c18102ce 0xa6413484318406 0x6040f989c5052e) (w 0x29a20c0c04305fa 0x273c0e3c1c7012e 0xf2c44d41f38302 0x2d7c4858b5d0e56))) (q (q (w 0x77c0fd85c30856 0x56413e829509ba 0x59c615816502ce 0x13840e341f383e6) (w 0x71e0c089cf03e6 0xa5416d8b2f1535 0x298c44841f38406 0xdbc26e8b5f0982)) (q (w 0x95c0b3823502b2 0x303c4cf84e1028a 0x95c48581f302ce 0x71c1018295028a) (w 0x137442c41c7811a 0x80459e849d09c2 0xa5c14c82590406 0x19820e3c1c7138a)))) (q (q (q (w 0x59413a81f381c6 0x2d9c2678257852a 0x445a542fd838e 0xdbc5ae849d133e) (w 0xbf413287191566 0x5940b384cf052a 0xbf60e38b6709c2 0x6c622881b10111)) (q (w 0x9ba12bc20304ad 0x242c55985ed0022 0x59c0c0825704ca 0x8d40e38b6702ca) (w 0x95e17e8203052a 0xa5412b8b590939 0x59c0b282fd0406 0x25b212bc1c716ce))) (q (q (w 0x942137c01109ba 0x286c30c8b1f0796 0x9bc604844d07ca 0x29045754251846a) (w 0x1a5426e882d04df 0x20d43cd801110b6 0x604218826904a2 0x8d44e281c716ce)) (q (w 0xa6410181df052e 0x71c5b384e104ae 0xa5459882968303 0x71c60b82f0838f) (w 0x151c0a681c4838f 0x242c4c88b70829b 0x2d9c0b2816902ce 0x2d9c0b489d904ee)))))))) (q (q (q (q (q (q (q (w 0x5640c081c704fe 0x19a41138aea838b 0x124c60d83610f16 0x148461242518e7a) (w 0x95e26e87970982 0x9de3c98b2d0531 0x8d4575822709e1 0x1a3414b88ff12be)) (q (w 0x226c2ac81590d0e 0x9da178c4930982 0x1e743cd82f103be 0x1e5426e8797175a) (w 0x9a455942778022 0x2cbc14b86fb138a 0x95c5b080ad02d2 0x1e5424982770f1e))) (q (q (w 0x1b6c3ce879b16ce 0x6040e38011175a 0x6040e38b6709c2 0x7160e2829884af) (w 0x1cf45748a150e11 0x9fc12b81c503be 0x202c5f489f4838b 0x71613f8257038a)) (q (w 0x2dc41b784931305 0x59c0b4816504ca 0x9de14c829502b2 0xff4594813101a1) (w 0x1cdc3e0881113ea 0x2ba4294849b0932 0x8045d485590e7a 0x1f9413b81df03f6)))) (q (q (q (w 0x9fc42d86850cc6 0x219419f860c85e3 0x13740e282f11016 0x95c0c081c716ce) (w 0x31441441c584fe 0x1f2440f8835101a 0x95c0c084f9038a 0xd45ba41c584fe)) (q (w 0x202c0ef8ae885e3 0x130427981590532 0x216c3318807108e 0xd8652c8b2885fb) (w 0x1cf41b7c8110856 0x9dc0ef81fb0402 0x9fc42d866304fa 0x3034597892a84ef))) (q (q (w 0x9dc37888850d9e 0x18cc5b382fd05e2 0x300213bc27f10b6 0x20d4414873d03be) (w 0x71c5b384dd04ee 0x71413f82570302 0x5943488274838b 0x2d9c14c829502d2)) (q (w 0x306213bc181038e 0x215459482cf0262 0x1f0440887950e12 0x126429485270e6e) (w 0x15642ab873d0936 0x9dc0ef81fb0402 0x216c34a86850fca 0xbc612b8181038e))))) (q (q (q (q (w 0x1c3c2608a41059d 0x308217ec79b105a 0x9dc17881df04a2 0x216c34a84dd05fa) (w 0x6040e38b6704ae 0x77c12842f1838a 0xbc441a882904ee 0x2d9c42d869509ba)) (q (w 0x71412b8181038e 0x9de60f8b5e84a3 0x5640b3816504ca 0xdba178c299052a) (w 0x8040fd81df04fa 0x114419a866885fb 0xbf4249873d1836 0x198c5b382f103be))) (q (q (w 0x59460842fd90b6 0xdbe14c829502ce 0x7ec10085c306c1 0xd8640e836f03be) (w 0xa6414a82651215 0x2d1c1e588b303be 0xd8417e87ef0de6 0x71c5b384dd04a2)) (q (w 0x7160e282570302 0xa52128c26911e1 0x7ce101829903e6 0x2acc5bf895f05e1) (w 0x7cc485849d04ea 0xa6414a816702ca 0x137427081c50406 0x6060c081c716ce)))) (q (q (q (w 0x4d20e2ca2b03a9 0x1554081802d034a 0x11fc25684af0ade 0x211432a88ff109a) (w 0x13cc33186650cce 0x124c26084550a3a 0x1d9c3af87630ec2 0x2052081c75b0eca)) (q (w 0xacc4898821143a 0x11341f28419112e 0x40a0e3c9cf08a2 0x7ce111810382b2) (w 0x3e23f800f0665 0x2c3c12bc9dd0c21 0x7ce0c081f3004a 0x203428e884710e9))) (q (q (w 0xe0a178c8091016 0x2c041d980971692 0x60458782f10126 0x10ec5c182fd83be) (w 0x10e0f984db0086 0x63c22f88390a8d 0x2fec5b181d683e7 0x10e021818f03e6)) (q (w 0x1c54587818d01c9 0x23445682fc83e7 0x2e0c0498b01007a 0xbf6021818103e6) (w 0x5940b3815904ed 0x21440c7814c84ef 0x10c26e845f05fa 0x88c0c781028087)))))) (q (q (q (q (q (w 0x80c0eb818f04ae 0x115433941038086 0x267c4f088110926 0x3c424e8b5f0bda) (w 0x6140ba81030536 0x75c0c781db01ce 0xeda081c0430406 0x76c08680fd0036)) (q (w 0x40c26e82990406 0x6e0c080430406 0x95c14a84890b89 0x242c5d182768087) (w 0x3f60b281671566 0x40e3ca8c230e11 0x3f40c3814f0c5d 0x6c02181d70036))) (q (q (w 0x445c7860c821b 0x20d43cd882d0d9e 0x10c0ac8169021a 0x14343ca40438036) (w 0x43600887990f2e 0x664073805b1529 0x75c0a6c1af03b6 0x43446989a90926)) (q (w 0x216c34a8a33046a 0x712086c235021a 0x4446989a9029a 0x20a45a3879d08aa) (w 0x21b20a6c833105e 0x39c23f8497092a 0x148c186811f03b6 0x15bc2b984af0a4a)))) (q (q (q (w 0x115434a886f0cb2 0x20b45d58b7f0982 0x1f1c40d88270f36 0x53408688310e86) (w 0x60400d8293046a 0x3f45b340438086 0x10c086c1fb0036 0x5342e18764829b)) (q (w 0xb4091414d8086 0x12b425788910202 0x211432a895f08fe 0x2294342868d033e) (w 0x1154487813115ca 0x2acc28e84930982 0x1e643c887970f2a 0xbc20a7c0110f3a))) (q (q (w 0x13c41e8833508a2 0x198c28e8b150dde 0x216c34285551812 0x11545288374830b) (w 0x614419882f030f 0x26a410181810926 0x7ec100814f11a6 0x61602181df0036)) (q (w 0x1a5442481c70205 0x53c604818510b6 0x7ec0ef801b0302 0x40e02182010406) (w 0xc341c8852510d9 0x53e12382cf0ade 0x12540a78a590e1d 0x206c3e38743092e))))) (q (q (q (q (w 0x1a5409884550982 0x6165bf86591756 0x19a423e83250c19 0x21bc32c84ad030a) (w 0x445bf84c108aa 0x1e6c4168765093a 0x40c4188835104e 0x10c0fd8201029a)) (q (w 0x2a145ec40438036 0x40e2b785730a36 0x6c5b380fd0531 0x5340c48714829b) (w 0x75a0a6c1810086 0xa6407e81858312 0x10c00d814d004a 0x15bc56987f681fb))) (q (q (w 0x53612382cf07ee 0x40a086c10d01f9 0x60414b823504d2 0x1304086804308be) (w 0x3f410081fb1566 0x11443c741038036 0x13c42ac833507a2 0x1a7434d895f109a)) (q (w 0x77c00d86db0206 0x130424980fd0406 0x10f41348b708207 0x114411a8aeb12c6) (w 0x155428d8a85052e 0x19a43428695066a 0x40c008885b0e7a 0x77c021845f0302)))) (q (q (q (w 0x43407e820103f6 0x5d428a41038926 0x10b43858373008a 0xa5c4e7844d04d2) (w 0x1554403851b150a 0x1cf42d7868507a2 0x2d7c00885c110b6 0x60408187970dda)) (q (w 0x77c021801b08be 0x3f4100820303f6 0xeca081c493021a 0x9a4216818986e6) (w 0x2a1414b89cf089a 0x2f9c2aa880d0a36 0x4442d873d0d0a 0x124c081879d0e92))) (q (q (w 0x10c00d845f0302 0x80410181fb03be 0x2de2081c10d01fa 0x534384829704d2) (w 0x44260885b0d2a 0x20a440887951046 0x6c22f81810206 0x3f410081fb0086)) (q (w 0x5945b340fd821a 0x2952081c269052e 0x91c167856f15a6 0xdbc5b3410d8e1e) (w 0x804081849c829b 0x1a54086814d03f6 0x1e6c008818110b6 0x3f441a882d0982))))))) (q (q (q (q (w 0x309c00d845f0086 0x594149401b8036 0x29fc083404384d2 0x41e587802481fb) (w 0x2cfa086c4e116cd 0xa640a28a8301ba 0xa5416d816d052a 0x5365b3801b0532)) (q (w 0x13840a681070301 0x804546401b8036 0x97414b835b052a 0x36460e41078036) (w 0x2b7c25d84db025e 0x41e00d825d020e 0x97414b835b096d 0x4be00d810709ba))) (q (q (w 0x54c093869717c9 0x63c56f845f1446 0x974083812f09ba 0x1ce428841078036) (w 0xeec2bd89bf08e6 0x5360838b66825f 0x5b60a681510531 0x12745bd83cb1809)) (q (w 0x23cc5ae872b1566 0x77c0fd82030402 0x534083801b02da 0x12741e18b7082db) (w 0x300c3cd41818e56 0x7160b38298833f 0x216c5b2833f1501 0xfb43fe41c789c6)))) (q (q (q (w 0x4424981c683f7 0x2acc3998b7b093a 0x15a45be88f31672 0x71e00d814d020e) (w 0x95e15a80e7129d 0x80e10183b703b6 0xfb456588c1086d 0x234c4d4820284ef)) (q (w 0x12741e8801116ba 0x2ce43998ab316f6 0x15a40e38b7d11e6 0x6c0a6816d020e) (w 0x80e27187d4838f 0x26a45af81870bd9 0x61e559801111a6 0x277c1f2843717b5))) (q (w 0x61c2718b65089a 0x127400888810c56 0x2ce45bd8b5f1566 0x13740838b7d11e6) (w 0x71c00d814d02da 0x20f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(3,1026919682631073939),(4,80274013601808),(6,1324114368224616471),(7,487301631484064890391735115939970007236679),(8,516155),(9,14027128969),(12,12416393279),(13,9298276011972355948638),(14,117660227911766),(15,3122240455364105195389349438561857214248787978),(17,1761427),(18,11677712446),(19,100617059360914),(25,34760011924705551143452694),(33,869295894897729693),(34,1414199006430904349),(36,136902151209113),(38,63145348290971402350547985950191345693),(46,869296994879168658),(48,1859759),(53,117112015798416),(59,12618090910408166268950),(62,136355885326525),(63,12550848575),(83,1013422628717961364),(98,1427416492866838552523707488723632472956846112),(100,9187347847351838892209),(101,11476811910),(102,12013682822),(103,15234908294),(104,14905419600110310195234),(105,11342594182),(106,11611029638),(107,12147900550),(109,623997044472097262901927846088),(114,101167352111250),(118,1324087979945549830),(119,7708226811946787259663774789345328),(126,284383374490713565741235274140450503101979439223078946),(129,869296994275008606),(131,9150620994589386866782),(132,626472622208501129055070486728),(134,15503671390),(136,15638208713),(140,125359426797775),(142,136904767873081),(145,30225285546889652440727562),(146,856721307421125092378720002112),(150,76473229078273864857370796),(151,626471413319574983329378107560),(153,12618090910408166268998),(154,30225396254380090508771338),(160,139104932528309),(167,19084608424911073897227272737965378333444705984738815713230877),(170,133603213631623),(174,792320313167227027617246085137),(183,8744625989032181301392),(184,105564995960976),(185,15772155968),(192,74961665921321318558793817),(193,11289920813158069854226),(194,133603012305077),(196,16309215445),(197,1121529913046163637),(202,837769598330101906),(203,1139544861848338604),(204,1089973376486105234),(205,1040432131183329426),(207,9150593984536695742522),(209,921139219441970303187357958226),(212,117660630597718),(213,126034796609696959604080660),(216,68008866511830876163276934),(217,139102986346675),(224,12215001142),(226,106115221545129),(233,101167352037427),(236,103367400792108542938767439),(247,96718788228419618550841369),(249,968376736504209471),(252,247604330274300416515931127814),(253,9150566911255912357917),(254,14429905030),(257,126455582081102),(264,15503720512),(274,1008919575893114961),(275,15100256337),(276,11585118260682304167978),(277,117653516066849),(278,105565331505246),(279,5132053817913626361669021955743900),(280,113261912113215),(287,120960977551443),(288,1026944424931352733),(289,134703127953589),(294,123617277192009961460531234),(296,106114617548957),(297,963865984279191577),(298,916177787583101432530488442964),(299,1612398079213772903),(311,1711491561848397884),(312,9298276025712023183453),(315,3948040130970779910173),(317,1117025763930816617),(319,1117015867252736089),(321,136904768422005),(338,14794739153262386675778),(349,100066095317046),(351,1504250109599760391),(352,316947410474810426097557692478),(354,12027664488512367419398),(355,284754017687187866719888007193),(356,15503909065),(359,114852675792881974466011165),(364,139103523578056),(370,1121514518809747640),(374,14020088512500852293692),(383,1117021365884239977),(385,4722789871818260496446),(387,990912328639283375),(390,1630361895557636173),(391,136901480013993),(394,297137347494716228791800496162),(396,130306826453197),(397,9335115476167445512380),(398,130307833077937),(399,968388832675856528),(407,123709488251087),(408,95),(413,136905574064329),(422,1026944424327389391),(425,1026944424327389329),(429,106115422937269),(431,15089887047994768236578),(434,981890284097585215),(436,76473745623141674552754376),(437,14430052487),(438,9334921798840996798588),(442,1612355193965133894),(444,14698602643),(447,8966135553199758000274),(448,8929215044004330766538),(459,37782879826512643830841361),(462,1139544311555875029),(464,136902151209143),(472,96718677800160054565314592),(474,1103515514604019910),(477,1139544861915488429),(479,9298212923638247186507),(484,7896134288640320413774),(489,2434136767347830231678982132613144),(491,2596448040076840386184894132715552),(503,1508774601827303498),(508,123315045737123898500644930),(509,124524082079557739037982752),(510,122408351372412926619615298),(511,1139544861848338609),(513,123708884189328),(515,1504320479350620239),(516,125359426855057),(517,38689906390261073732845630),(521,436899747296043070),(529,1139536064882999453),(532,1135030266232520860),(535,12987070831177366765585),(537,12987052816778052313120),(538,100953940049925980071526479),(539,1558304301117038671),(540,1504258906229702735),(555,940931148534558564588705980448),(556,108211921663782136115421222),(557,1089998668676251814),(559,15705358563),(560,16242229475),(561,1139544861848338603),(568,2040037),(573,123709353738368),(576,36573806468976971180458009),(583,102816753819818),(590,1116991675178483832),(594,128108541313192),(597,63145347830456800377844449370605846571),(601,13355924648408021327914),(602,15906685155),(603,76473708765685620539818161),(604,12952510513),(605,626471110608374129366375260334),(606,1099011913835569335),(614,2434178864865653283477311055216692),(617,15906644173),(618,74051429380880543238307900),(619,130307833036972),(631,3837359667078278545440),(637,136905573933257),(639,139104932905173),(644,73450656238788712510881960),(645,1026944424931295389),(655,76473745605127274969366697),(662,13724918087124272185396),(663,7627107077052457967525339045756980),(664,921139219441970303187357696050),(666,828759649557880980),(670,139104932765880),(672,9335169527061367193780),(673,1117027414004367540),(674,8966176069101918019757),(678,1914089222441812010),(680,111225898316013242266624048),(685,2434178864865468816020628893401122),(687,113259362132049),(689,4237315833064303522959802078134545244209348674),(691,31435650401717404901310481),(698,139103322202320),(705,62266321312731439733334087),(707,12215238719),(708,233105055793214),(719,14351864145614343323654),(720,37782879880563536007921681),(721,14315123789751604543522),(722,1094498968963309715),(723,16309215379),(724,15089887040847405711394),(725,12952510521),(726,284755528844466903999616122909),(727,3547451),(728,2596457946619469236292359765483580),(729,14499591230488700059682),(730,3547417),(731,3547421),(733,3318049),(734,14794739135668052885538),(735,14499591248083033849922),(736,237503102304318),(739,38689094508320405579890717),(741,8929215044004330766411),(742,15638126793),(743,136904701386921),(744,3186995),(745,3187015),(747,3449143),(748,3547447),(749,1445718706331541559),(750,3416379),(751,3039547),(752,3121467),(753,76473745663672971553325268),(754,9798991939),(756,8458366497383761163935109322858556),(757,15369650290),(758,1089970077414260850),(759,9335016377732847435862),(760,3547457),(762,2028466291749516060052333485178886),(763,14942313105852063088706),(764,126453636186214),(765,133050705952882),(766,85771705958428),(767,15052993570294320398402),(768,136349240836216),(769,13355924648406880313355),(770,9298086821201158496334),(771,7084369478404239851583),(775,3514703),(777,3187027),(778,846818694760842776950768074774),(782,3514711),(784,172627352576042),(785,1630371791766306890),(786,9298280542512568869048),(789,3514715),(791,1089973376687325330),(792,128652659441770),(797,109416789780675346681192522),(798,9335151509363786260680),(800,11806479192865622130736),(801,819754099772031030),(803,1094473127419191359),(805,1508763056686776390),(806,576512433376944170),(808,4243165518152600313926),(809,4237577169922119051442187765099595662447050786),(810,3383659),(811,3416427),(812,3481963),(814,102266326270010),(815,106114684625049),(820,4612167960768430080062),(821,9150404794861318774800),(822,299612622593935916802236678166),(823,9298140877039728304144),(824,8634085150470546735193),(826,3449203),(833,1657393389329195085),(836,576512433376944178),(837,34760417753075723381891146),(839,9298276039463033012434),(841,122408203798455938494070850),(844,16712007737),(847,9335147004664445837516),(848,100949254004974105169363023),(849,102266326302778),(850,500916249595990120877827675837286534676546),(851,222109000089699),(852,5030607090344049417974537634963504),(853,864791193677455376),(857,38689574254288856049901630),(874,83572682702872),(890,309521584107519482298601316414),(906,118209782366271),(908,7896075762190894997590),(910,16242155731),(911,12349530287),(912,11437499272096421175318),(913,9003105606939157643476),(915,113259496652878),(916,806214708352221243),(917,963869287847886934),(919,119856566419546),(921,8265010638717283434592),(924,1026919683100868776),(926,38690090803656415873843256),(928,792320313167227029267520159773),(930,4722789871818260496443),(932,1135006073687965820),(952,316941969976580762539573641245),(1010,1693423836756484184),(1051,1094495120404390089),(1053,1657393389329047629),(1054,1504255607157899334),(1055,196819561537603),(1056,196819561537571),(1057,38689574245281106435366974),(1059,1117019166458323040),(1061,38689094508322055652769824),(1062,3449209),(1065,1135026963334570077),(1066,309521584144417456451582492706),(1067,299612622926008835875686055961),(1069,227057741840446),(1070,12886097984),(1071,309517654397566396361548759069),(1072,38690090862203211029659704),(1073,106114214731921),(1074,38689205319405182097276960),(1076,126457663258823),(1079,3481959),(1080,316947410622438425180156444710),(1081,8486326530506415726726),(1083,4464634540025644253246),(1084,12281389107),(1085,3023183),(1086,1121529913046130869),(1087,37782879876059936581877777),(1088,235304079048766),(1089,9150287688076867641403),(1091,102266795728959),(1092,102266258858047),(1093,8356652367513914750557116478914592),(1094,133603213598854),(1095,139101174407321),(1096,1657391190574424112),(1097,1135043461982617785),(1098,13651113095330339184727),(1099,14430118089),(1100,123154295685178),(1102,837771247731761298),(1103,1139516820946280621),(1104,7822248248550802792594),(1105,8154325639884241059904),(1107,4612109392530448449568),(1108,117657543163990),(1109,100067302817846),(1111,100065357119542),(1112,138548264091772),(1113,38690090808160015501213752),(1114,96718788228420168709439520),(1115,3514721),(1116,3481935),(1117,136902151168153),(1118,11843386224801097678908),(1119,3383643),(1120,2892123),(1121,1008911882130563130),(1122,3121499),(1123,105562915258432),(1124,123155101302880),(1125,102264380375098),(1126,102265118572602),(1127,9298028310144627409052),(1128,139103523578063),(1129,230906032537662),(1130,1139536065151606984),(1131,139102986444973),(1132,1139531664621772981),(1133,1139547611231649980),(1134,1139536612692541596),(1135,35063091988392191936053318),(1136,12885540928),(1137,1139536065151508625),(1138,117660630130774),(1139,16980418780),(1140,3449175),(1141,136902151110809),(1142,15101296721),(1143,2810191),(1145,139101174358189),(1146,139103523578001),(1147,127005875388591),(1148,26599578134329822517215302),(1149,9150593984536427307062),(1150,2892119),(1151,3416445),(1152,1139547611231781084),(1153,9150593972441799458873),(1155,15101239453),(1156,4464535439940503601184),(1158,7121294494496553648182),(1160,14315123807345938333762),(1162,16980418748),(1163,105564860842042),(1164,139104933011640),(1165,16309330098),(1166,12282118278),(1167,12550455386),(1168,2580791),(1169,1139547611231699122),(1170,106115020071065),(1171,3383631),(1172,2892111),(1174,3416411),(1175,2842967),(1176,869294795520090166),(1177,1121502420356202632),(1178,139104933011688),(1179,16644571265),(1180,16644833409),(1181,136354475802753),(1182,106115221594269),(1183,138548666703896),(1184,106115154256008),(1185,8486484121853924925523),(1186,8929260079443331440723),(1187,1134992872366907451),(1188,8486340029205837258813),(1189,8929061886975671803965),(1190,1135002774078496829),(1191,1612355193964904486),(1192,11678138502),(1193,14832533653),(1194,8634085096041432768608),(1195,16309330130),(1196,1121502422705234089),(1197,16711983288),(1198,102816686727315),(1199,3481969),(1200,7822230220957952393352),(1201,1135030266030686301),(1202,98967590600839),(1203,12550725766),(1204,7121294492848293650486),(1205,1026944424931451080),(1207,127006479401023),(1208,38689205319406831163392032),(1209,4612167955269932269616),(1210,11806479223652350386217),(1211,3416435),(1212,864790096045736000),(1213,9150639008432972570679),(1214,13651153631026661179442),(1215,123160000249952),(1216,12349530259),(1218,792320315233275877971072516128),(1219,13872528070709252653112),(1220,103366643761299),(1221,1693419988130259000),(1222,1761363),(1223,20771215915288153484462613428554760226),(1225,76473708765686722736128212),(1226,1414193508939948087),(1227,1094498968963571890),(1228,4612109392530448465962),(1230,102266258841655),(1231,76171477310752275358351477),(1232,869296444452053046),(1234,105565599940671),(1235,1657393389530382384),(1236,3449191),(1237,113643749955257344492765209),(1238,15101255881),(1239,7084252354570109820987),(1240,120409409241152),(1241,8634112159971199967296),(1242,16711614569),(1243,16710967353),(1244,1121530463070748872),(1245,136901547139241),(1246,2332742054721546701969483549368358),(1247,124806650757288),(1248,1035929630799093894),(1249,12953551023),(1250,12953493680),(1251,1135028616763613340),(1252,109417084843002236905455690),(1253,8966135548799832473746),(1254,1761415),(1255,1843405),(1256,9150454358654328406168),(1257,1135044011537268948),(1258,133603213631654),(1259,810742502202146832),(1261,136905573728361),(1263,16309248215),(1264,8412557571359201657000),(1265,14362402902),(1266,14362493014),(1267,133605831188693),(1268,10268868743),(1269,16712106153),(1270,73450582456316567458594962),(1271,1094498968359362743),(1272,8412544060559849750675),(1273,37783396492988639521259576),(1274,38689205319407381657403424),(1275,12322888965331752706122),(1276,111829918476942290041921591),(1277,2028466290842674116885172300431366),(1278,15369437304),(1279,1843281),(1281,1878064824006098994),(1282,134156727500975),(1283,1099011914909311159),(1284,11437499272096421175334),(1285,1657384043413250121),(1286,1657384043480358991),(1287,1135044011537080521),(1288,139101174431901),(1289,228707009282110),(1291,12765628835850292445263),(1292,1139547611231699154),(1293,209465555796030),(1294,38690238436162947934552126),(1295,1666466560019808338),(1296,1139531665762648237),(1298,13577366647034503503951),(1299,119861130461395),(1300,105565331505215),(1302,38689094494807957900247062),(1303,1562800753113423946),(1304,316950432973840416403817455645),(1306,13651113095330943262770),(1307,9335174031210079281335),(1308,12322906976431257542726),(1309,1026919682631073959),(1310,4722884448507866341431),(1311,792320315380849830561017430048),(1313,13577380156182440050705),(1314,1657381842779119633),(1315,136905573802167),(1316,125359426797768),(1317,130870942632534542473691168),(1318,8264843975289668640829),(1319,1089984369185931345),(1320,1761351),(1321,1139544861848600780),(1323,316950432973840415854866948125),(1325,37783396502000237560561704),(1326,702640713217089569),(1327,15369461850),(1328,127005942538386),(1330,2312442300053332916468614301057042),(1331,98967724851368),(1332,1135030815786868892),(1333,15705333935),(1334,1860038328519876682),(1335,145657470096019569166547312004427082432546),(1336,133603012305043),(1337,9150287705671201398812),(1338,8412584591307564245127),(1339,136902151110825),(1340,1666466566462398514),(1341,9150548930945954291766),(1342,927841585306673206),(1343,309517956149306867213540851746),(1344,15200986377992186560592),(1346,1099011914909573335),(1347,810742502202171450),(1348,6863008549519725232191),(1349,7896044216647773003834),(1351,316944085080139150590644453408),(1352,837769597994287167),(1353,981886985562701887),(1355,3039579),(1358,8154037393015079321662),(1359,183624952045642),(1360,827014676003959744623006056502),(1361,986390585190768703),(1362,1896078671618916402),(1363,7121262966551994310710),(1364,9298276039463032774834),(1365,1558363674879164507),(1366,950361788171845811),(1367,599233709292125307270466224332),(1368,1053937976423866443),(1369,837768498281513018),(1370,9150566928848098377817),(1371,38689205319407381120532512),(1372,121510330310792),(1373,14020102025498824892508),(1374,16711065657),(1375,114857139918467956908458041),(1376,15503908999),(1377,105564861186112),(1378,14429085767),(1379,7018540731793062496734947968671818),(1380,105564861513792),(1381,1585320401323024416),(1382,8486466149785069477952),(1383,1089998115900416135),(1384,11806479192865622065184),(1386,8929070911221921120426),(1387,103916198338713),(1388,1090000867967975594),(1389,76472970675220451356410024),(1390,16980386011),(1391,1094478076094898346),(1392,102816619479187),(1393,7084252339176946802713),(1395,12282282131),(1397,1711436585058926652),(1398,9187528014429429596364),(1399,76473487157030168680571050),(1400,995415378779332754),(1401,76473708765660331235451051),(1402,68915671629080378624761991),(1403,2028448957264014187378789700739106),(1404,3579091724402445123609),(1405,105565600006207),(1406,11745247248),(1407,8929061901823173083271),(1408,12282118289),(1409,11806208974139200831536),(1410,1558298803491717149),(1411,123709488218256),(1412,100617260753031),(1413,9187505475537685807239),(1414,8486484108109022879815),(1415,14429921343),(1416,127005807689782),(1417,9298248997517256466510),(1419,70729281741940957694337130),(1420,9298172444576438714524),(1421,1135030815786959004),(1422,10268868671),(1424,12349530247),(1425,1139547611231781052),(1426,8486321992267675230262),(1427,15772074038),(1429,101167351873670),(1433,13208386729564038815782),(1434,2596457946922180315549132560752669),(1435,4908922549543368172693783256358970),(1436,106115154436265),(1437,136903225057464),(1439,8523422685585540047020),(1440,9298194954321929101383),(1441,1035946125621264518),(1442,108203325458526339015991366),(1443,1135043460975263849),(1444,1013427028308377744),(1446,37783396492988639789695036),(1447,4929066279031579845472555744346172),(1448,12953395353),(1449,9187577554575019221164),(1451,1121521114201645228),(1453,100065759191064),(1454,810742502202212376),(1455,1053941280395296874),(1456,6862873421734660751393),(1458,927840490828922958),(1459,12483674206),(1460,8265123242997524987979),(1461,1139516821147631786),(1462,36573585135081780064796704),(1463,8265123215512351850589),(1464,1008905284121591904),(1465,5756041755716806778913),(1466,702645114417979425),(1467,36573585135079581041541152),(1469,1035926881885814886),(1470,139101174423733),(1471,233104854466619),(1472,16711950520),(1473,1507511),(1474,792357796103220073476047437872),(1475,11806208975238779568176),(1476,106115489980561),(1477,15235121323),(1478,139101174341777),(1479,37782879889570735396880401),(1480,1053965466496508000),(1481,13208332681419566997542),(1482,2434178864865468816027776591470626),(1483,4612167957469895024682),(1484,15101190289),(1485,1026944424125636753),(1486,125359426347153),(1487,8929287110394730086570),(1488,1053955570891857998),(1490,136905506693301),(1491,136902151151773),(1493,227057741840443),(1494,9150548933144977547322),(1495,10884029392041627942946),(1496,74960116241692341310070841),(1497,16980385949),(1498,172627352576050),(1499,14362484822),(1500,117658281361494),(1501,810742502202245148),(1502,12986944727638216286237),(1503,7600761173241754034209),(1504,111829881506892948957519927),(1505,29319919406308679481688093),(1506,13651108587333000773682),(1507,539769061058762446553242501160),(1508,9298212975316300472413),(1509,1139544311555612853),(1510,1010270902270517682980094640178),(1511,7084252339178893434944),(1512,12802616916633994494044),(1513,1026919682966642856),(1514,1139535513248047272),(1515,1139544861848379573),(1516,8043618171438351753274),(1517,981883686357368922),(1518,9150512885652569923662),(1519,7895909108658951888924),(1520,139104932520117),(1524,9298275991627162722397),(1525,9298086840441269624910),(1526,9298122867041077305433),(1527,8486186877131357364311),(1528,7600761203479598972961),(1529,76170370100764090078830625),(1531,6789212565475876470904),(1532,626472924476817994559859818664),(1534,38689205319405182030168096),(1535,12349530258),(1539,5030607090344123204967876849762360),(1545,13577366654731286274096),(1546,1504258906229694481),(1550,9335146982121907085480),(1552,8486466127797655748697),(1555,15772106846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5425b82011839 0x2d9c5be825d052e 0x138400d810709b2 0x2c3c5c14107820e) (w 0x5b619f8438829b 0x61e46381f70da9 0x2bf20e3c0b70d75 0x24c0fbcac90176)) (q (w 0x1e1405c86da8527 0x29c44e089d48537 0x58c35442db92a2 0xbc63c280350d72) (w 0xbf60ee805b0c5d 0x2b82192c0350abd 0x2542199c18d10e6 0x54c24743618126))) (q (q (w 0x2b840eb80f10442 0x3c608388c7031a 0x3c400c895d118d 0x138c39340f1820e) (w 0x61c2fc8857067e 0x159a0a9c0930daa 0x17e4004849302c6 0x54c00c895d006a)) (q (w 0x644ae88a882a7 0x7cc21d83c304fe 0x61c1498152830f 0x3c6083836101e2) (w 0x41c07882f11349 0x54e01280f18022 0x61e049808d0bf9 0x6a20e3c1c70db9)))) (q (q (q (w 0x2472110c3c30766 0x4f444842f1812a 0x17fc1af85a91096 0x21dc0fa81f10722) (w 0x124c41f88410e7a 0x1f9446989a90cc6 0xd141a3885b0d0a 0x144a1a2cb7713ea)) (q (w 0x2ff4470436f86e6 0xedc12b82fc86e7 0x6a412bc5a70442 0x26a446383730786) (w 0x95c48e437391a6 0xdcc1a283c30352 0x80a12bc8d31352 0x2f3c3d2420397fa))) (q (q (w 0xdce049891c868b 0x247402c82210405 0x3c40a9837304ae 0x285c3d04203820e) (w 0x54a110c7af0f4a 0x2dd212bc10703ee 0x14c0458035010a 0xf0c39e81df04ae)) (q (w 0x3c607881530406 0x1c220fec1fd0351 0x1eb42fc80b30116 0x80c14981fd01e2) (w 0x2bda078c10702a6 0x1a241a38387033a 0x2c1414489f512e2 0x8ec1f68bc30ee2))))) (q (q (q (q (w 0x2204315885b0bce 0x24c30041538022 0x22c387419d81e2 0x206c3e3874302a6) (w 0x41c3d987fd0f36 0x254078819d0c02 0x18020cec0f10c02 0x2cc38781fd8116)) (q (w 0x41c07887b3033a 0xe0c1548b4281e3 0x80e1b18bc4833b 0x1eb43d888710f5d) (w 0x6760ce83b284af 0x1e820aec1f502b9 0x100437e4293959a 0x16428c43738f6a))) (q (q (w 0x2e4356438780ae 0x14c04143d18176 0x10b622a84b28857 0x297437e80b10d75) (w 0x10f6001862e8863 0x14621b7c53906dd 0x1d720c8c19106f6 0x283c1ab447f89c6)) (q (w 0x1e241fb82ce8913 0x125e5d087cd0dfe 0x26e2259c5df0a0d 0x2bc35640db81b6) (w 0x133e1e586e0896f 0x136e05580b50d5d 0x2baa25bc4b70da5 0x2914365450d849e)))) (q (q (q (w 0x1dbc52286b68a27 0x14861c983b28a2b 0x148e39089211329 0x1bea25bc4db096d) (w 0x1ffa29cc6db0156 0x151e41787dd086e 0x2cd22b3caeb0ff1 0x1e843da84c10b1a)) (q (w 0xcc437e87a50f5e 0x286c2c684968b87 0x210a24bc3310b1a 0x2ec36545c586b2) (w 0x17ce0088a3e8bbf 0x28c225cc4b915d5 0x163400887030982 0x44359460d8662))) (q (q (w 0x27d2308c3310b1a 0x269a30cc3310b32 0x257c47f84b98972 0x233231ac6390c6a) (w 0x1e1405d86b90062 0x443948b4e8c73 0xaa421246618662 0x177c4034665854e)) (q (w 0x1b9c05a86c28bbf 0xcc445343d187a2 0x1f3c35988068ccf 0x184438546738662) (w 0xd4c30888148d0f 0xcc4111810c8d1b 0x16c619885b08d23 0x142a169c9cd05a5)))))) (q (q (q (q (q (w 0x1f4c24b8697935a 0x198224bc0110446 0x1a3418f4661848e 0x1a1c20c89cf08a2) (w 0x16341f284970cc2 0x169c4e68726863f 0x201c19f8406892f 0x1634440860f0c22)) (q (w 0xc7c24b83310022 0xbcc311431f87ca 0x5842498bc714b6 0x1b04122866912e6) (w 0xb541aa8567066a 0x23fc294852708a2 0x284c50e850b0cae 0x163400883e50c1a))) (q (q (w 0xcc43fc87fd0fea 0x28742a5866882c3 0x1fc4198833f0826 0x1f343fe87f902c2) (w 0x163400883e5063e 0x9161aa845082c3 0x309a179c37b0329 0x58619881610446)) (q (w 0x73e0f580e9039d 0x284c49683e51555 0x10da18fc3310022 0xeda203c4c117a2) (w 0x82c0eb42d385a6 0x159e23889b8892f 0x183657588c5086d 0x2eaa18fc58d063d)))) (q (q (q (w 0x83c17946878662 0x291c2b0850f0a22 0x11c419d89b88d1b 0x8544dd8a768d37) (w 0x271c26a85668d3b 0x8f42c6801107ca 0x58418f86910f4a 0x22f458144d58662)) (q (w 0x15740ef81630a36 0xd4c1748b3b0d82 0x135420c850b08a2 0x16343fa816107ca) (w 0x106618f87a5047a 0x1064332869105a5 0x287461387f885a7 0xf94348869b0a36))) (q (q (w 0xc7c2c682230022 0x2f6a20cc33102c2 0x159c29b869d0206 0x106421486650d22) (w 0x88c0b0831f05a6 0xe4c52441038662 0x58641089c70766 0x1a5a169c5931069)) (q (w 0x58608181611042 0xcc418fc0111539 0x20341d9859906b2 0x40e08187ff02c2) (w 0x2c020b0c331156d 0x24b421b44198116 0x14de19886b289ab 0x1f32332c16714ed))))) (q (q (q (q (w 0xcc46134691867e 0x1a6e10981c48d2f 0xf6a354c2f50c45 0xcc43a243db8662) (w 0x1ca62498a448d5b 0x23743a2c9ad11a9 0x1e2e0818223083e 0x1e9438180b30fe1)) (q (w 0x1f3458286fe9073 0x2ef43f8483f8f9e 0x20fc35687a50e06 0x284c440892d116e) (w 0x441f283b306b2 0x1ab6198878b1276 0xc7a086c3310219 0xd643c583311276))) (q (q (w 0xb2c397431f8766 0xc7c3fa8423076e 0xb2e08185a70d5a 0x235218fc0af0d81) (w 0x14cc2ae84710222 0x88c2d380988223 0x1ab42e684228d5b 0xb2c299855d08e2)) (q (w 0x71c3d342cb8206 0x164c41641c787a2 0x2814179850e8f17 0x2d9c179c4e108be) (w 0x107c5eb8939020e 0x88c16581030d5a 0x28c041483f8662 0x108c4e883b705ce)))) (q (q (q (w 0x1ab429d807d0596 0x28e41f84750206 0x107c0518939020d 0xcc408182cb0d5a) (w 0xb9e2c988268147 0xcc41118c270145 0xacc1c983ae8147 0x117c190849f090e)) (q (w 0x26fc5ea83bb1646 0x15744f5868d041e 0x28c299891908e2 0x28e08182230596) (w 0x2052081cbbf0f41 0xb2e3e989570b8a 0xf94190c98d1085 0x2f5c52382f2875f))) (q (q (w 0x12845a942f38a66 0xbcc5b343bb88be 0x1286198822c890f 0x210c32b851b0c75) (w 0xcc417a8a13143a 0xb4e2c682d28b8b 0x148621485211631 0x18ca31dc33116cd)) (q (w 0xbd41a0844714da 0x3ec4ea468d8662 0x2b7c04880ca8d5b 0x21164218806907f) (w 0x1f743eb8ba1095d 0x24406582329093 0x2e444064091911a 0x1284356883e909f))))))) (q (q (q (q (q (q (w 0x92428c0a50c76 0x138442848578662 0x96c04848518a42 0x2144270863b1582) (w 0x27fc3c748518a42 0x18a44af8a2509e2 0xbd4260849307b2 0x1e5c3ce879b0f2a)) (q (w 0xcc416983e50f12 0x279c3478359011a 0x1484051885108be 0x1a3c046878c8d1f) (w 0x1572347c5210146 0x15b428d85cd8b9a 0xd641ec88bf0d2a 0xcc41f2850b0766))) (q (q (w 0x163444385c48adb 0x18e43468afc90b3 0x18ec42c819107ca 0x1e243cb83e50f0a) (w 0x18e63c7879d0b1a 0x10c14c81671565 0x1714587899d174e 0x2aca2e2c58d0ed2)) (q (w 0x21f45b380431672 0x15b431c85c5040a 0x1e7417a84c10b1a 0xf943c987890f2e) (w 0x28c046833108be 0x15b629088510d1e 0x17162c6859b0f69 0xdac31cc0a5107d)))) (q (q (q (w 0x63c58486388d1b 0x24453a82968c73 0x146c19d409184b6 0x142c3468365143a) (w 0x1ffc2c687f907ca 0x117c0c587f50122 0x28c2b6878d10a2 0x96e19885210d1e)) (q (w 0x19a447f84950ac5 0x1eec1b28a130826 0xcfc260858d0fe6 0x1fc418486390662) (w 0xf94048825b084a 0x15244f3852109f2 0x1fe43ff87cd0fea 0x15b43c6818b0fee))) (q (q (w 0x214422f868f0146 0x2d9c26e856d0eae 0x23429040918662 0x137411640918122) (w 0x16642c6880c8317 0x1e6c2cb8842845b 0xf943c28afb0222 0xecc1ac87970f1a)) (q (w 0x564587829884b7 0x164c24988431486 0xbcc3cd84e10f2a 0x96c12286b90c76) (w 0xbd41ec862912be 0xf941d9879706b2 0xcc43c988d50f1a 0x28c04887890d2e))))) (q (q (q (q (w 0x1e241d7879684b7 0x96c3c688c315f6 0x2a444ce42f38146 0xecc1ac837b1086) (w 0x1e243c6879707ca 0x1e3c3cd85950ed2 0x24212dc25b0146 0xbcc12d8331090e)) (q (w 0x1384012425b8d2e 0x1eac2cb82ca85e7 0xf943a287f5103a 0xcc448442cb8122) (w 0x96c03f82ca8677 0x2db419287528597 0xcc43e787db0206 0xbce19882f28207))) (q (q (w 0xc9619883e50d65 0xd9619f80b3156d 0xebe38580b30f5d 0x109649d898d1089) (w 0x940b180350d95 0x1ebc411849309de 0x24ec2128321105a 0xf345e343218662)) (q (w 0xa242ac8249079e 0x56c0af85f1109a 0x2b2c277863f0c6e 0x1fdc3f8849303d2) (w 0xc8438187fd0f4a 0xebc21243219276 0x20e449d83e5064a 0xe7421383090642)))) (q (q (q (w 0xbcc081809108be 0x1daa184c3e50596 0xc2437c877506ca 0xb2c49d83e50206) (w 0x40e12d807f0662 0x40c165c4dd0049 0x40c26e8a290662 0xb2e19882ca8207)) (q (w 0x40e081808d04b5 0x40c184c25d1385 0xcc4012809104b6 0xc0e19883028207) (w 0x40e12d807f0205 0x8ba190c1131231 0x96c270845f073a 0x24408181110a66))) (q (q (w 0x2fe2012c331004a 0x117c1174325937e 0x2c3c27081110a7a 0x14cc12d80251452) (w 0xcc40c580910206 0x4bc1ff8296804b 0x97448c89eb041e 0x40c299825b004a)) (q (w 0x14cc2e640258122 0x9413189150846 0x96048825b0206 0x23541b585a71195) (w 0x22fc56341038f26 0xf945658633124e 0x1e3c059878905ea 0x1bec08183310f0a)))))) (q (q (q (q (q (w 0x28c3cb878d0122 0xdac16480f08207 0xcc43cd87850b2e 0x40c20f84230f1e) (w 0x9404880a30f26 0x2b7c1b580ca8223 0x281c23a807d11aa 0x28bc1ec412f8322)) (q (w 0x24720c5c33105ea 0x8be01281110d5a 0x8bc2728b091239 0x169c0128111031e) (w 0x8be1988c270223 0x5e4ea801705b5 0x5a12dc2610a89 0x8bc08884d909ba))) (q (q (w 0x164c0834017804a 0x5c05183310f36 0x122c1da4111804a 0x118c49c812f08be) (w 0x940c78b6b020e 0x24400b811104ba 0x136425d412f8662 0x4bc0c78b6b0256)) (q (w 0x9404880170222 0x40c2e68422802f 0x1e4c04880170a66 0x28e1988c270146) (w 0xdec51b86ad019d 0x75a081c533097a 0x40c22f825b16ae 0x117a081ca37031e)))) (q (q (q (w 0x291c051411189ba 0x9400b85330206 0x2c4c3ed40178122 0x2ed42f082ec804b) (w 0x28e19883a68123 0x1112081c3310891 0xcc41ee412b8662 0x8be19883d8825f)) (q (w 0x110a131c331088d 0xcc41d543658662 0xe7619883ac86d7 0xf7a1d3c3310751) (w 0xcc444543a98662 0xca619883288757 0xc9a195c3310655 0xcc419643278662))) (q (q (w 0xeb619889f2865b 0x216a1d7c3311459 0xcc443043b58662 0xf7619886f487b3) (w 0x234a1efc3310b81 0xcc450944258662 0x111619888808887 0x132223c3310b11)) (q (w 0xcc452b404d8662 0x118e198885e8893 0x2662243c33110c9 0xcc4334448b8662) (w 0x12f619888708977 0x2be2205c3310815 0xcc42e344ef8662 0x14f619888768a43))))) (q (q (q (q (w 0x2d322a2c3311541 0xcc434445638662 0x16261988b8e8adb 0x2dfa2e0c33116d9) (w 0xcc45cb45c78662 0x12ae19884aa8b9b 0x212a2f0c33112e5 0xcc42f446378662)) (q (w 0x18e619887708bd3 0x28f231fc3310c99 0xcc4062464d8662 0x19a6198873c818b) (w 0x301a344c3311439 0xcc4459468d8662 0x41e19881068d1f 0x3c200dc3310035))) (q (q (w 0xcc412b40f18662 0x886198822084af 0xf5a356c33117f9 0xcc40a943d78662) (w 0xcc617a832c82a7 0x91c3ca46b3857a 0x10d43f446f58e12 0x16343a4443585ea)) (q (w 0x1dc610a820f0e7b 0x13dc27a813d0629 0x20fe01a88569073 0x1d8a10dc1b90435) (w 0x212e415884589ba 0x13ca428c0390ec5 0xfa41314859936a 0x93c3864337866e)))) (q (q (q (w 0x42c18a485b9066 0x111445b8364862b 0x17b242fc5950786 0x17ea430c213041a) (w 0x2196045885190a2 0x1b34433c0350ec5 0x21ae432870d0162 0x21b6008807f0f31)) (q (w 0x20ac438c4d90acd 0xed433186950972 0xd5419a8a4710da 0xd4c226839907ca) (w 0x219438680a90d9a 0x21ac40488190dde 0x1a5425c884a90e7 0x41c43683b50cc6))) (q (q (w 0xcd422683e510e6 0x2024228886b1012 0x1144404484b90d6 0x238c43ac86b10e7) (w 0x1b3443588091032 0x1bbc432870d0152 0x20ca425c84b1066 0x202440c858d11ea)) (q (w 0x2a4366884b10d6 0x212e37788650e1a 0x21de4358b1b1011 0x1ac43b809510a1) (w 0xec21585fa90ef 0x9a4425801310ee 0xd4a215c26b01b2 0x4c215844d1572)))))))) (q (q (q (q (q (q (q (w 0x364425881910ea 0x20a215c86b1012 0x1d8a43ac44d12a6 0x10ac14b887782ca) (w 0x21f600980868857 0x10ac430845116a2 0x10ae425886b1012 0x1c3405782450d99)) (q (w 0x202440c841f11aa 0x212e21587b110d6 0xed42f886950ca5 0x1644008823d07be) (w 0x194c04687988ca7 0xf9439f87c5102e 0x142c42582d51066 0x202440c80af0e1a))) (q (q (w 0x218621587b110d6 0xd3c43084891061 0x142c425841d08a2 0x202440c80af0e1a) (w 0x1b3421587b110d6 0x23fc221441d90ce 0x21ac22688088857 0x2194386441d883a)) (q (w 0x212e01a86cc8913 0xcaa430c4e30ec5 0x219619f81031252 0x39200dc8bb0035) (w 0x21ae00c886792ba 0x1e920b9c1730f5d 0x24b4117488180ee 0x21ec19446178c2e)))) (q (q (q (w 0x10e447781d890f7 0x1d3c0088916910b 0x222e28e89aa910f 0xc0a44dc14d00fd) (w 0xd8c1d448a586c6 0x15f60da857c914f 0x215a2fac1210be9 0xc5c18248ad89c6)) (q (w 0x182449683a8860b 0x166c3d3431785ea 0x138c0b848b38b32 0x22f62cd87b082e3) (w 0x2b5245fc5851159 0x139c256448f891e 0x1b43b544e788fa 0x166c3d648c38dba))) (q (q (w 0x234e1a9844e918b 0x237645f859b0f41 0x215a470c5850595 0x2b742e248e39586) (w 0x28e447148ef9166 0x115427348e38b0a 0x26a447087af05ea 0x238c304860b0cae)) (q (w 0x231435d82b50686 0xb2412288bd076e 0x22fc2e288d5002e 0x23bc3d287ab1166) (w 0x1a82273c8b3089a 0x231447087af062e 0x22f41b186bb0686 0x23bc3d284e711ca))))) (q (q (q (q (w 0x182e2c282f2862f 0x4960928a9713f1 0x192a18bc60b062d 0xa4c2f188e308a6) (w 0x1e9445f84ff118a 0x124435d834311de 0x182e2e28937126a 0x23541b484d30c79)) (q (w 0x14cc30584d9093e 0x24dc2e28317126a 0x23d427387ab1166 0x166c2e288b30f56) (w 0xb960ef82e4862f 0x5d42828a9707b5 0xc5e18b88dc89cf 0xf6a1fdc3b507f5))) (q (q (w 0xd8c1ce45c586c6 0x1e3c3a087048c17 0x111a31ec3170f4e 0x58c27a464b92be) (w 0xfec4af85509167 0xfdc3304551888e 0x17a61fb85e88cc3 0x15ba45ec61d0739)) (q (w 0x98451048bf8856 0x10d621a8328918b 0xf7a46eca030885 0x2ee438048e39496) (w 0x1fb42c9810691cb 0x2a447247ed8742 0x2edc35f89410dc6 0x80414c811513c6)))) (q (q (q (w 0x22ec169801a822b 0x17bc38080a90dc6 0x2edc35f81150e32 0x24c454401b8fda) (w 0x6c00ec01d13c6 0x6c11587a28037 0x4561da85e68037 0x1592115c2a912c1)) (q (w 0x22fa10dc55d0436 0x123a2f7c4c10b1a 0xcfc081448f95e6 0x37c29f81968dc7) (w 0x1fb630784448e33 0x22ee1c983e1144d 0x1daa45fc3eb02c1 0x10ac2b945158a2a))) (q (q (w 0x4403f87688857 0x23be1ba87ac91cb 0x1e042c989870ef5 0x24163f686a091e3) (w 0xce619e83390bfd 0xa5c14a811317a5 0x163c20081609213 0x8ec18b86369217)) (q (w 0x199a487c27d015e 0x44243491382c6 0x10ae11e842a922f 0x185a172c35905c9) (w 0x1e12099c13306c6 0x215a30bc79b03d2 0x32414c49218b0e 0x1f0a064c2050742)))))) (q (q (q (q (q (w 0x249e14f82a3095a 0x10ac2b783910a59 0x24a61da8695047a 0x178243dc87b09e9) (w 0x80c3e5492b867e 0x1f343ec87d70faa 0x24ee4aa8804926f 0x1e8a305c2bd0c15)) (q (w 0x106c46248819102 0x1fec51a87f8918b 0x1b5c12987589283 0x14141b1894084a7) (w 0x255652687a69283 0x1dba2afc55f0449 0x7fc0c241198232 0x255e1058564830b))) (q (q (w 0xdaa4aec1690531 0x6fc118496180da 0x1fc3a6423189c6 0x8c600881bf0462) (w 0x1d34049803b12a1 0x22aa01dc7530022 0xea118c03b0462 0x2b84393474d89c6)) (q (w 0x1e240abc03902ae 0x1d34118803b0022 0x8c629983fe8077 0x215a3a6c5930939) (w 0x14fc5eb47538076 0x22ae2c688328a7f 0xe1c030848d05b5 0xb6e0c7800303ba)))) (q (q (q (w 0x63c0ee80270ea5 0x80c3d2402785b6 0x1ebc3d687a30f62 0x25c606f8aee92db) (w 0x76a095c3c30255 0x18c2079c0f30412 0x1a7a4b9c0950062 0x16442f9469f855a)) (q (w 0x1dc63b883168be7 0x3c2371c5990dc5 0xc19945958b2a 0x162e2c5888a8667) (w 0x5723a0c0110e81 0x245418d415d8b2e 0x165e43f803a8637 0x4b2336c66d0075))) (q (q (w 0x221c12b412d8602 0xc062c685b084af 0x10aa2d8c011121d 0xbac115442b8022) (w 0x21fe4de803a8457 0x2a3a344c58d0d11 0x1de408c488b8b36 0x55e27181568233)) (q (w 0x36a1ebc59d07ad 0x98424740db88e2 0x54e0598152891f 0x243e13e83170515) (w 0x16523b8c77105a5 0x164c33445958a92 0x95e18b82568cd3 0x10aa432c59910c9))))) (q (q (q (q (w 0x1664356442b8b22 0x101e2c684068b23 0x54a247c0df091d 0x83400241538b3a) (w 0x97c4df40058426 0xb44067425f84c2 0xb461bb83b9012a 0x10d41958b0d0fbd)) (q (w 0x97448a8ada86ef 0x10d63a681068773 0x15042cec2d3020d 0x242414b8adf028e) (w 0x1ab61ad80e104b2 0x80414a825d0b39 0x8061ad86ad086a 0x1f7c3608c150fed))) (q (q (w 0x10d62c9879a86b7 0x8042cecb390c75 0x1d34479863a8d5b 0x41c1698b7d0d5a) (w 0x28ec0ea41078402 0x8142a489fd17ee 0x6f42b041d5820e 0xa640a281d50403)) (q (w 0x167408383a1040a 0x18ea064c1070192 0x1304231410782ca 0x242c5ef41d5867e) (w 0x3052102c48717da 0x25044a243a18fda 0x1b92231c8dd12ee 0x98c1e28bed07d6)))) (q (q (q (w 0x1e3a2cec39f0206 0x64c28c429b8536 0xefc3ff437b86f6 0x24040a48738877f) (w 0x1542356c92311b6 0x185c3b4455182c6 0x236c0a489008c2f 0x1ce60f485f28293)) (q (w 0x8961948a9f0449 0x1f72484c1630c6d 0x93c3ce491587d6 0x1f324a2c9470df6) (w 0xaf40514915922a 0x251e01480868147 0x6a60d480c90039 0xe9c3bd806d0dd5))) (q (q (w 0x2bc36143a78146 0x10c621887050f4e 0x28a4bbc33f0f41 0x2352051c6e311fa) (w 0x23f606e8213128e 0x20b2252c2e90949 0x251e3d7877d130a 0x15fe0a281470afd)) (q (w 0x106c20b80e115d9 0x129422849838afe 0x1faa4c1c0d91306 0x2b644154985876e) (w 0x1ec24c3c2ef05ea 0x5640b283170a42 0x107c386841d0ec6 0x5140a38b230afe))))))) (q (q (q (q (q (q (w 0x91452783269323 0xc8c09786291172 0x9e420e83fa9333 0x26624cdc7b1062e) (w 0xfec01d82bd130e 0x1dfc4ab86ef0156 0x77c18b87b11336 0x3244b846ef8aca)) (q (w 0x26443cc86ef1333 0xf9409f8159104a 0x2354386840d0ff6 0x3840a281471646) (w 0x1bbe2bf8983083e 0x3524c8c13f1331 0x8cc0e8845b059a 0x26444cd877f1312))) (q (q (w 0x51c591813f02b2 0xc5a166c1df028a 0x4bc496844310ee 0x261c16687990022) (w 0x1bbc26f85650fb2 0x4fc07087fb11aa 0x260c2bf840d07ca 0xb360a281471646)) (q (w 0xa1a26fc223020d 0x5642b281df022a 0x45611d80111306 0x4543b581251145) (w 0x15ec28d85690876 0x15fc0a28147062e 0xd8c0bf88dc822b 0x107c08a87030df2)))) (q (q (q (w 0x15ec28d857f081a 0xc5c0088145028e 0x23d426d83fa822b 0x3840ac86fd0da6) (w 0xc5c008857f083e 0x4542b281df12ae 0xf9445241259306 0x2ac1fd44db8022)) (q (w 0x49426d86e50f4a 0x4544ab856503be 0x56400884df062e 0x15fc20682cd1306) (w 0x92408281f8822b 0x21bc1478a450906 0x19ec33b85f112be 0x1fdc4a082bd08aa))) (q (q (w 0x2b643ab87f909c2 0x5c436087cd060a 0x5d448f88f50016 0x1b943d280ab0466) (w 0x56439687f30f1a 0x103409f813101c2 0x2c8c2bf857b0a36 0x255c0df8145028e)) (q (w 0x15940ef80c9062e 0x11543cb41059306 0x269427084dd1292 0x141428081750466) (w 0x14e2092c0c9110e 0x4940ba828f0466 0x189c2f886750a0a 0xc5c44383db0c5a))))) (q (q (q (q (w 0x32418b83030192 0x4fc0ac810506c6 0x15ec28d841f07ca 0x255c0a281470afe) (w 0x4164c1856503be 0x1c0c119836309cd 0xf9409f81050df6 0x15ec28d840d083e)) (q (w 0x4160a281470afe 0x25c2092c9710df5 0x5140a38b23027e 0x1ae405783fa82e3) (w 0x41c3c241f991ea 0x5c4070815903f2 0x107c0a38b23024a 0x4140a2813f0afe))) (q (q (w 0x4940838316824b 0x2bea083c10502e2 0x41a092c99d11e6 0x5c43b481250d32) (w 0xb3408a8983020a 0xc5c00d83fa820b 0x41e00e80c90f46 0x115421b8a970a05)) (q (w 0x138426e87e70fd2 0x5d4083803b0eaa 0x1fac2b2823303be 0x56408281a90fbe) (w 0x103459183e5027e 0x5144c1857b0a36 0x3843a2857f028e 0x11541ba41058afe)))) (q (q (q (w 0x6dc0414107857a 0x1eac46a4083810e 0x107c38388d4822b 0x4fe24f88d4824b) (w 0x1e820a3c53313d5 0x27420b8c6ff0476 0x1e920dbc0c904da 0x1b320fcc6e503ce)) (q (w 0x22ca119c7b1148a 0xec45642498686 0x4a45cf428f8646 0x113420688c509a2) (w 0xbc082814a8253 0x15042728127006a 0x107c13088c501be 0xbe1478129089a))) (q (q (w 0x18c439782f510f5 0x2bf401c81630686 0xc5c2728ac902ae 0x1fda082c9890192) (w 0x1ff43fc87df020e 0x12fc0a18104824f 0x11342068261005e 0x1f2a017c28f0252)) (q (w 0x1f6446a82c9114a 0xf94070803b0f9a 0xd0c0c54105881a 0xd8c47a87610d6a) (w 0x4a408284e107ca 0xbc0648317051e 0x13843aa844d01c2 0xbc2708763005e)))))) (q (q (q (q (q (w 0xbc270840d0eae 0xb2446a4105889a 0x1134070802f020a 0xb6c0aa80ca805f) (w 0xbe130802f15be 0x11f2082c0c900fd 0x6e42be400f801e 0x1f6c2c8880a8253)) (q (w 0x1dc49783da8287 0x684532414b86c6 0xa2414581370096 0x16dc2f8809f013a) (w 0x27e11d863e8097 0x1b34311845313dd 0x1a541ac83630caa 0x7cc35f850d0602))) (q (q (w 0x4435586b90d6a 0x1aec12783f705ea 0xfdc29b4137820a 0x4de09b81558b1a) (w 0x4dc35c82470c19 0xc4c256413787ee 0x6d419241578616 0x236c48c814708e2)) (q (w 0x62e0558704828f 0x52446d8a3704e5 0x11543ca41a19796 0x2c943be41b58f2e) (w 0xa2e1e1848684c3 0x51a164c60f0659 0x22c46341478292 0x24c01c85f8859b)))) (q (q (q (w 0xb6e00887950ebe 0x2722182c3eb10bd 0x1f8a185c8071276 0x119c3f98817112a) (w 0x118c221431388da 0x20cc609882a88c7 0x1b2a24fc8251062 0x2bfa268c6c90406)) (q (w 0x58c2d844db8006 0x27bc02c837e89bf 0x13b421544e7831e 0x4ba282c66702c2) (w 0xd437b412f8c56 0xa1c275856e8a6f 0x1a3c1d2894e8a73 0x124c0f581cf01d2))) (q (q (w 0x73e2c983df0bb2 0x150636581630f5d 0x15f62af83970d85 0x20122bfc8c1045d) (w 0x27544d2463f97de 0x195407d83608cab 0x25bc27089a50ec6 0x63c38a84e686c3)) (q (w 0x1d8232ac9a50ec6 0x1d541b184d90602 0xfdc443894d0076 0x15a41b084e10dee) (w 0xc0444d89a48603 0x2344d2430189c2 0xc0618084e106c3 0x22c00880391195))))) (q (q (q (q (w 0x3dc4b3467b811a 0xaf401941dd83ba 0x19e4315822e8067 0x18c4101836305ea) (w 0x6342fc88a90bf6 0x275426e81dd02ea 0x7cc180803b12ce 0xcb2117c03907ee)) (q (w 0xea42fdc6291172 0x1c34385836305ea 0x61c07b89d509ba 0x8bc3848701057a) (w 0x19ec180803b03e6 0x1834351422f80fe 0xe7233cc0110076 0x16dc474809d00ea))) (q (q (w 0x19441ed862d0c4e 0x2f6433c407586c6 0x15a433d894507aa 0x276008822f110e) (w 0x24c117cb2112a1 0x2744d280190942 0x1d543248b92873b 0x114c38a85e901ce)) (q (w 0x1d8c32a864713aa 0x1d7c01d858507aa 0x221c4a686f70602 0x2742508569134a) (w 0xec15e807488a7 0x16dc0a687548b6f 0xe7436b80ab08a6 0x15a437b894d07ee)))) (q (q (q (w 0xc043af84a1110e 0x27604e8361013a 0x274180c0c90b0d 0xea1cec4dd06c3) (w 0x2f641ce87970c1a 0x9440b28297046a 0x32410a820f1512 0x441ea809d06c2)) (q (w 0x37c02188ce842b 0x85404e83610ad2 0x3240e28a888087 0x56411a85a0838b) (w 0x257414c8295026e 0x1bec1ce87970076 0x85402181c5174e 0x2f64008809d06c2))) (q (q (w 0xf5402181c5174e 0x8541b0809d0022 0x4de14c809c8087 0x5640b485970d71) (w 0x1e5c1b0809d026e 0x197209bc011073a 0x2eb436d806d0cda 0x77c5878019003a)) (q (w 0x1da4021879b026e 0xd8404e80c90022 0x274064807f0087 0x4de2c788be813b) (w 0x13f40e2c6811251 0x8a4257848b06be 0x16bc2e386590982 0x4411e85ef07be))))))))) (q (q (q (q (q (q (q (q (w 0x441af81c4842b 0x13f426684f2838b 0x8a4257848b042a 0x16bc2e3865912be) (w 0x8f42f7839107be 0x130421583110022 0x85416f8a6e842b 0x178427981e50622)) (q (w 0x17c42e3895f0c82 0x8f42f7839107be 0x856260842b0022 0x1d0c10a89950389) (w 0xf7c2d7881b0f8e 0x1304008823d0b1a 0x15b2114c79b105a 0x8f42c6822902ee))) (q (q (w 0x2e6c22742298f36 0x32443642df883e 0xd8602b88508623 0x9e43b181dd0efd) (w 0xd8400887990f62 0x13843b143118622 0xe7627187d886c3 0x2582215c33f1215)) (q (w 0xa5c18b44538796 0xfec0b1884a8917 0x13362cd87630622 0xc440b083ed0911) (w 0xcaa244c41d0b32 0x111c45c84fd856a 0x1fac1db85990622 0x163e3b184e30fb2)))) (q (q (q (w 0x163c1cf85cb13ed 0x138c41284ff0fb2 0x111c45c876309c2 0x1074188816107ca) (w 0x163e24487fb0b32 0xbbc1f183711325 0x20f21b8c4bf1032 0x9ec506837114a2)) (q (w 0x111c45c83b50cc6 0x12243fd816107ca 0x121c41883c30fd6 0x138420e85990622) (w 0x1d8c1ce858f0ec6 0x17bc0d388e286e3 0xc1a1f1c35f049a 0x15744e982ad072a))) (q (q (w 0x12243fd83e50ec6 0x20cc25d81610922 0x10742cc882b06e2 0x138413d43078622) (w 0xdc441984bb060e 0x211418887631056 0x1d8c19f839c860f 0x128c2f64307860e)) (q (w 0x216a1b8c5650282 0x202440c88d50a16 0x18dc2268395860e 0x1074188827d062e) (w 0xc6a1cec3071012 0x17b42f0883304ce 0xe743d8816702ca 0x1d8c1888159063a))))) (q (q (q (q (w 0xb6218ec3351056 0xe7618388091032 0x22ac1da869504dd 0xa5c11a839d1066) (w 0x20ac18388090622 0x7942ad426f863a 0x238c1c284c703d2 0xacc22b85710ae6)) (q (w 0x11344e783e5072a 0x107440c88170e7e 0x1ec441583071012 0xc5c1da86950bce) (w 0x20ca137c26f0622 0x202440c826f05b2 0xc1c439426f860e 0x12e42718a4e85b3))) (q (q (w 0x143411a87b11712 0xed4331869515d6 0x142c41988ab0e1a 0xc4440c83e511aa) (w 0x20ac18388090ec6 0x9bc1838809089e 0x12ec507827a84df 0xd8441982d9066a)) (q (w 0xc76188826f1056 0x20943fd86a11309 0x20ac56e839586c2 0xc7418884450c1e) (w 0xd3c3ec82e3066a 0xb64183880904de 0xe5426a8608863b 0x11341f2840d0ff6)))) (q (q (q (w 0xcd41a782e30fb2 0x9bc18e88ab05b2 0x211418388091056 0x27c0258bb484df) (w 0x107440b87991296 0xc5c1ef85af0f62 0xc44137877f0192 0x2cec18d404b8e1a)) (q (w 0x13d40ef8235097e 0x1ec420e83fb0c6e 0xc5c1da8663066a 0xc44137877f0192) (w 0x1b3427f8352813f 0x202440c809f02c6 0x3243d88361060e 0x8ca04fc26f0efe))) (q (q (w 0x27c13d823391ea 0x20241da86631032 0x1dfc0648317060e 0x21843ec831104de) (w 0x1074266409f86c2 0x9bc3bf80c90f62 0x2064249823284f7 0xd8441283071012)) (q (w 0x1f64137877f0192 0xdc4418423390c2 0xbc13d81df0466 0xf9446a841f0096) (w 0xc1c40488190896 0xc5c1da8663013e 0xc44137877f0192 0x127c26088588097)))))) (q (q (q (q (q (w 0xfec0ef84dd1056 0x20cc3d8841d0ec6 0xd841da86630096 0x9bc3bf80c9062e) (w 0x1014286409f8622 0x241c24a870d0bfe 0xcd41a984bb070a 0x1b3441583e305b2)) (q (w 0x27c0b1815f09ba 0x12c41983b50d2a 0x1dfc06483170f62 0x20241b0882504de) (w 0xc443b1841d060e 0x1cfc3e288171032 0x27e06482108097 0x17ba108c2470ac5))) (q (q (w 0x41436e42338a3a 0x9be00886db04f2 0x24d213dc7ed1471 0x25aa09fc147027e) (w 0xd436b42d9906e 0xecc02c86d485c7 0x2afc2f94307939a 0x11543544311847a)) (q (w 0xb6616c80168637 0x225c18ec9cf06ad 0x1b5c01a83d086c3 0xe164cb804a86e3) (w 0x24821cac4d309ad 0x1e0a1cec3090192 0x107618b80c90b1a 0xc5c06485930f01)))) (q (q (q (w 0x5600a802a889f 0x96406480571139 0xc5c53b82990e7a 0x12a015c2d3035e) (w 0x8c402544578a32 0x127e2cc8b708913 0xc5c53b829704d6 0xeec19244a3845a)) (q (w 0x12c48d89230a66 0xeee29d8bd6864b 0xc5c13582670e99 0x134e2c6879c899b) (w 0xa5c2ee82351769 0x1dc40e6816b0baa 0x1894507835703be 0x161422689cf08a2))) (q (q (w 0x12c20e817f062e 0x13562c986f086af 0xc5c14c81df0a45 0x256c28f44d7889e) (w 0x137412183fe89eb 0x122c0b281670e9a 0x90e18b858510ae 0x28121ffc719093d)) (q (w 0x23cc42b451f82ea 0xffc291c3170b0a 0x90c2c2885712b2 0x11c446a43ff862e) (w 0x2f6c163801d112e 0x113422883e5081a 0x2d741dc86431566 0x8c40ef820f0096))))) (q (q (q (q (w 0x124291848b052a 0x215c4ac80c907fe 0x137418b82430b0a 0xc72118c58510ae) (w 0x127c27184511676 0x59c0b48291099a 0x99c135858510ae 0x12a121c3170462)) (q (w 0x16bc4ca8bb50a3e 0x10345ed84370c5a 0x2d7c11a83e50aee 0x215c2718b6511c2) (w 0x8c413582670b0a 0x29da148c44d062e 0xa4618b82910486 0xc7618b82430531))) (q (q (w 0x11321dcc4cd0461 0x2274502807d80fa 0x161442b825d0192 0xc7402c83170462) (w 0x1f4287431d8522 0x215c270845f0462 0xa4418e88e10b0a 0x1b41d9801c80fb)) (q (w 0x8d406484d509ae 0xa441dc865f0462 0x1f40258243062e 0x265422a84b2863b) (w 0x215c3c584e105ce 0x238411882350b0a 0x1f4025817f0522 0x24e403ec31d06b2)))) (q (q (q (w 0x8c4133807d0946 0x113a03ec243062e 0x1f4321816714ee 0x9ac2c288570192) (w 0x1f618b823104ce 0x99c13586651565 0x97403e858510ae 0x1f421a83170462)) (q (w 0x1f618b823104ba 0xc5c475823185a6 0x6ec01c81b08487 0x5a4116873d0092) (w 0x85c121816702ca 0x1f418b858510ae 0x54442b40498462 0x14641ab41518b0a))) (q (q (w 0xecc00e806d00c2 0x134c01c80d500b2 0x138c14c877104b2 0x24fc20e848b0056) (w 0x161442b80c9045a 0x124118807d062e 0x15ac205402b82a2 0x111c32c84ad1086)) (q (w 0x12601582f5013a 0x113203ec5a70095 0x5465cc8409002e 0xcf427b82850d1d) (w 0xac1da86630932 0x7d453f80ee8363 0xd7c015828703e2 0xdc446141bb8bfe))))))) (q (q (q (q (q (q (w 0xdc436e422d80da 0x90e05b86d48463 0x2a4c021c0430f39 0x5a447542598022) (w 0xa162e1878482d3 0x13da143c02b0889 0x2fc2148c02b0c96 0x13e40cc42d3974e)) (q (w 0xb9e288804a8333 0x12a18bc5170095 0x13e42a1431d88ba 0xd5e446804a867b) (w 0xe0a146c02b0519 0xac081438389f2 0xee6299804a8207 0x15621ffc02b0aad))) (q (q (w 0xac2a9441d8056 0x11160158554886b 0x13c21bec37d0095 0xac2b9444f8056) (w 0x122e01584f288bb 0x98a24fc02b0add 0xac1b242638056 0x128e015857086cb)) (q (w 0x12a0c7c18f0095 0xac14441938326 0x12ce01584f68513 0x1182266c02b1169) (w 0xac1d7446189f2 0x134e480804a875f 0x264a26ac9d50095 0x1a7c02544d789f2)))) (q (q (q (w 0xed601583b489e3 0xf7a1ecc02b07b1 0xac21243df8056 0x110e0158442884b) (w 0x210a223c02b088d 0x29c402544f38056 0x136015804c89ef 0x11ea224c02b0891)) (q (w 0x13e4557447b8056 0x144627c8ace8a1f 0x283a1c0c4f90701 0x1c8c025451789f2) (w 0xb0601582c08a33 0x1a1a084c4f90211 0xac0f7451f8056 0x148e4f6804a83df))) (q (q (w 0x121a299c4f90c5d 0x13e438e44878056 0x12f601584bc8a77 0x12a205c02b0815) (w 0x281402545439246 0x148601585208aa7 0x12a2aac9df0095 0xac0b04557950a)) (q (w 0x156627c899e82c3 0x12a2adca070095 0x2c8c025456595be 0x15c64e5804a8adf) (w 0x15b22b9c4f9166d 0xac255456d8056 0x15de01586368957 0x14ba1bfc37f0095))))) (q (q (q (q (w 0xac31c452f8056 0x1636554804a8b0b 0x19322c7c02b0fc9 0xac06245938056) (w 0x53e015814e818b 0x1a3a2cbc02b0d19 0xac16745998056 0x95e27c8256859f)) (q (w 0x12a078c02b01e1 0x169402541918322 0xdbe1b7804a8b37 0x67217ec4f905f9) (w 0xe1c025419d89f2 0x5e00b804a870f 0xc0a12dc25b0095 0xac33043038056))) (q (q (w 0x13e406d45a18096 0x9627c802481b7 0x10f2190c3210095 0xac19b443d89f2) (w 0x169601588a4866f 0x116a2d3c02b1071 0x1424025445b89f2 0x16de27c8ad48a13)) (q (w 0x12a1fdc02b07f5 0x286402545c78bc6 0x17565d2804a8b97 0x123a2f1c02b0e81) (w 0xac48b448f89f2 0x17b601589048bd3 0x1672095c02b0255 0x9c025459d8056)))) (q (q (q (w 0x182627c896c804f 0x812312c4f9126d 0xb4402542058056 0xe8601583a085a3) (w 0x12a313c91b0095 0x5240254185830a 0x18b6356804a8293 0x238a317c02b1211)) (q (w 0xac2a846378056 0x92601582488aa3 0x12a31cc02b1575 0xac4a3437b86f6) (w 0x192e01586728c8f 0x852282c02b0a09 0xac23142158056 0x13e4189446389f2))) (q (q (w 0x136e27c84da8627 0x12a27cc02b0a71 0x6240254147828e 0x6860d0804a8313) (w 0x12a0e2c02b0389 0xac1f144e789ce 0xa2e015828a87c7 0x3ba13dc02b04f5)) (q (w 0x4fc02540ef8056 0xae0158310827f 0x12a16cc2d90095 0x54402543118776) (w 0x74402a80848097 0x291202acbe10332 0xc44c4151908e 0x7460b183fa8333)))))) (q (q (q (q (q (w 0x440ef86c30f4e 0x1c7c10583d10332 0x66606487a7006a 0x221a1ddcb490705) (w 0x7ec405427984f2 0xc2e5b4830a83f7 0x55229cc3b50d29 0x32c2db4155813a)) (q (w 0x22c406b825d0192 0x18c448f818702aa 0xe4271872709ba 0xfdc20345b78126) (w 0x2dac17388b10a36 0x1c9c2db80cb019a 0x247c067863109c6 0xe426e8093030e))) (q (q (w 0xea449684428197 0x247422b860706b2 0x247c39382f50196 0x33c27184dd0c62) (w 0x35406980d7019a 0x672065c0930072 0x24c065809709c6 0x1882065c4e10072)) (q (w 0xfde1fb82470956 0x101e3d0834102c1 0x12ae22384550a99 0x15363f883c30ff9) (w 0x1d9c42b809d0ead 0x44021878c8b6f 0x1e5c25e87948087 0x19362498b328c43)))) (q (q (q (w 0xdc232ac35f1799 0x16443c443718172 0xc415d465d8f1e 0x190c479821c8cc3) (w 0xaec01886b68ce7 0x19e6271874a8577 0x22ba108c4010421 0x1adc018867b812a)) (q (w 0x23d435b46878162 0x1a3e04787728d1b 0x1dc34cc8e90849 0x1be4056877480ef) (w 0x108e3bc842311aa 0x1be41368b890e95 0x2dc056876b0d6e 0x91435b469f8172))) (q (q (w 0x1dd420f86f90152 0x108e36c84230d3e 0xa6414a8267154d 0x1d2a34fcb8d1342) (w 0x23f4447864311e6 0x1a7c35b80b10eea 0x1a343ba46a18846 0x1a363bc80b3015e)) (q (w 0x1a8634686a10ed5 0x85c10986730e95 0x2ec3b58a11124a 0x1be420f87750846) (w 0x1a8437c82bb0d42 0x1a3434f876a8847 0x1dd2330c6610df2 0x1de437c80ad11ea))))) (q (q (q (q (w 0x2a9a339c6610db2 0x9b4508829711b2 0x1a7e5d987748d1b 0x108c346876b0172) (w 0x198633986610db2 0x19ce36c88d71341 0x2dc346c44d0ee9 0x198435b84230ce6)) (q (w 0x2ec34f46739422 0x198435b86730ed6 0x190c34d874a8ce7 0x1b643b5888f11ae) (w 0x19cc37c80a9015e 0x108e21186610d6e 0x1adc4d089310531 0x1dd405686d90162))) (q (q (w 0x7060e086b68cc3 0x1e0448682110b41 0x23944758299052e 0x19ec3b984230f06) (w 0x1b6405886b70062 0x1982108c775015a 0x113437c821102d6 0x1adc058868c8423)) (q (w 0x10a2108c6f90422 0x84421187750d0e 0x11c49944298df2 0x268404445a191d6) (w 0x60a023c16b008e 0x15b41ed852900a2 0x8d448684a30ac6 0x1e040238299052e)))) (q (q (q (w 0xa1c34a862b0b42 0x1144159839b076a 0x1dcc12283e511ca 0x108c3c187790812) (w 0x1cc05f85b90ba2 0x273c13e843b0082 0x1df2020c4290422 0x1dbc3b9860d10e2)) (q (w 0xd4c1a8896b0732 0x1e0c3bc845106aa 0x10a410883e50846 0x1172023c297046a) (w 0xf6434a849910aa 0xb6453d83b51502 0x1c5c22883350ac6 0x1e0c47287790eda))) (q (q (w 0x10a410883e50846 0x1e0414b823503be 0x2714023821f01fe 0x24c401b82990082) (w 0x85c43e84508083 0x1144214404796a2 0xf5455c8b1a80a3 0x1445a880130846)) (q (w 0x10435b80a90db2 0x22637c82110852 0x1dcc4b580950455 0x4c043820d0112) (w 0x844028842916a2 0x1adc05486d90ef2 0x179a020c6f90082 0x702028cb87076a)))))))) (q (q (q (q (q (q (q (w 0x1be4020876b015e 0x22608986428083 0x22ba05fc2510e95 0x3fe020808b13d2) (w 0x18c45780390e95 0x23c2031c04101fe 0x108c3c184b91622 0x3fe34a86850cc6)) (q (w 0x86a089c1131375 0x136422884a5017e 0x104089864300c6 0x1df42c48118817f) (w 0x5643c188e5017e 0x2e7435b8423120e 0x274205fc7790082 0x1adc05a876b014a))) (q (q (w 0x1de405f8b9d089a 0x29603186d90082 0x5c53d83b501fd 0x8d414c856303be) (w 0x1adc05a876b052e 0x103c19a834f06aa 0x113422883e50a16 0x108c3c188e50ef2)) (q (w 0x1e0403186d90082 0x29dc4b440bf814a 0x1adc05a876b052e 0x1b640208779173a) (w 0x29605280bf00c6 0x2943ba80b70575 0x29602080630db2 0x2e43b58265052d)))) (q (q (q (w 0x29403186d90082 0x2d45ce86b6817f 0x1dd44e280ff8ed6 0x1b640208779017e) (w 0x1dd2089c0a500c6 0x2d405c86b7173a 0x18c36c80410ef2 0x225c53d83ac8233)) (q (w 0x1de422684510a16 0x18c211878311ca 0xa54107878103be 0x4643b5804104ca) (w 0x24c435b416b814a 0x5ac3ba8183816e 0x1b6408981190ed6 0x60c3b5411380c6))) (q (q (w 0x2fc03186d90172 0x44c2a940bf8eea 0x10449e81b9035a 0x1de407f874b014a) (w 0x2fc03186d90082 0x18e3bc8b9c8083 0x1132052c9fb0659 0xd0c2a240bf8482)) (q (w 0x2c9c47282870c1e 0x1dbc03186b70ee6 0x18ea031c08f0cf2 0x106c15940ff873a) (w 0x46609285808227 0x1e1437d80b30f1d 0xa2c0fd870e82d7 0x8ec2ed418382c2))))) (q (q (q (q (w 0x1c2c3d787970bc6 0x6e631b8784835b 0x1e520fdc9030c79 0x72a107c011073a) (w 0x19a2006c1cd001a 0x169437241cb8786 0x73611880c916b6 0xebc03b817f0f19)) (q (w 0x2e245b0878e8423 0x86e06480110b0e 0x1e3a120c1df1421 0x9041088721078a) (w 0x1b410d83df0bb2 0x324136839d0846 0x107c20a801b039a 0x1ec03b421187ca))) (q (q (w 0x4439081f900ef 0x220405c861483f3 0x7e42ec83de8437 0x4400d81bf045a) (w 0xf142d287f083f3 0x105400d81cd0022 0x86a116c41f07ca 0x734008822d0d32)) (q (w 0x8441f284150036 0x104c3d0421b883e 0x2322116c0b9051e 0xb0440285110116) (w 0x1e9c1e880370f9e 0x86c03c822d0fe2 0xa6c00881f90082 0xf9420a801b039a)))) (q (q (q (w 0xde046841f0422 0x1e60458031118d 0x108404583830765 0x62a01bc037082a) (w 0x2b8c3d3418b8172 0x1aea0c5c2310316 0x1b7408a80a9048a 0x45601b818b0dfa)) (q (w 0xd429b80ab0dad 0x45601b8115096e 0x3fe08a803501fd 0x1b4163807b0295) (w 0x1c0c05486e480f7 0x1ec35c414b8d82 0x324211801b073a 0x1b1c46a89ad0152))) (q (q (w 0x52c08a83e50152 0x49203dc037081a 0xeba0e6c07b135a 0x440bf806d00ee) (w 0x73400d839d0df6 0x454064842300f6 0xdc20680ff0296 0xc1c2d2801a80ef)) (q (w 0x3fc0a5807704de 0x324211803707ca 0x1c1203bc40d022a 0x2dd436186e70152) (w 0xde01b807701fe 0x15a4109820d0e65 0x2dc44a9853480ef 0xa5414c826b04ce)))))) (q (q (q (q (q (w 0x2eea03bc03700ee 0x18ea03dc9d70162 0x974133807b0d36 0x1dc01b829504d6) (w 0x123c31d40ff8862 0x85c106807b11e6 0x32403b80ff0426 0x248203bc0370862)) (q (w 0x6a07fc0c911e6 0x2a242d28303131a 0xf9431d869b17b6 0x1034064888f01fe) (w 0x3fc1b6803700ee 0x11420a5c0370ad2 0x105c06e81130456 0x275c0578bba839b))) (q (q (w 0x24c0e641f992f2 0x52c0fc8077006e 0x65c26e84a0839b 0x81c10c833d04e6) (w 0x44c0148087039a 0x105c01b81f901ba 0x20a014c14b00ee 0x38c089845105d6)) (q (w 0xdc03b8029082e 0xbac06f88748053 0xa4070811308a2 0xa603b8417006e) (w 0xde36780af0e1d 0x25c03bc3870a45 0x20c030874a8107 0xd741c8840a8107)))) (q (q (q (w 0xe40fb88c88227 0x1dbc2c887748297 0x8404041cd8082 0x206138880a8043) (w 0x7de3a980b910c9 0x10343ab82f50265 0x1d841ca84d707ca 0x7dc3ac847b09b2)) (q (w 0x1d9422d83cb056a 0x1d3c10480f50236 0x12843aa87530eba 0xe7442b80190dae) (w 0x2784049819a81eb 0xe74250875d01ea 0xe74250875d167e 0x18c417a872681eb))) (q (q (w 0x46e049891f114e 0x3d2099c1e90511 0x25c2db40f589c2 0x232a07ac0f509c2) (w 0x26bc3da419b812a 0x14e457541f7928a 0x4e009887483f3 0x38c13c81051511)) (q (w 0x4163bc80e101ba 0x3f2103c40d11cd 0x262c1de83c703c6 0x1efc39a84650a7a) (w 0x110c47f884d0926 0x26a40e7844712be 0x130425540fd884a 0xdc41e280a2839f))))) (q (q (q (q (w 0x2dec01d886b0dd2 0x156c1b1880309c2 0x7cc395846f08ea 0x38c07080110f26) (w 0x1e4c04b87f501ba 0x25c3c940a38022 0x8d403a42118022 0x49408a857b07ca)) (q (w 0x1fd404e882111ce 0x28c43586e90422 0x7cc5bd872b057a 0x299c3c9855b09c2) (w 0x11bc008803b0c0e 0x25e423984750556 0x1d607080e301ba 0x138c1f284f30fa5))) (q (q (w 0x27626e881511ce 0x1d2402484e30fa5 0x2dec22a8363013a 0x32c27088150e56) (w 0x38406e80e309ba 0x11bc23a855b0fea 0x2082024c07510ae 0x8d411e823b0232)) (q (w 0x27623984750556 0xac423a846f0a31 0x77c04580e48147 0x58c2d880510e0e) (w 0x1d442b80350d8e 0x38c06e8979013a 0x12408ac79301c2 0x46645c84468093)))) (q (q (q (w 0x38c0ef895b1761 0x164a092c0e101ba 0x23445041f3813a 0x38c2c586e9150e) (w 0x88c15880e101ba 0x239c1f285a48423 0x25e409282111042 0x2074212884d043a)) (q (w 0x28c03a804908e2 0x37407180e10e56 0x7cc3c942118fea 0x3744bc80a30422) (w 0x1243bc80e101c6 0x7ce03a883e8147 0xaac1db8015010d 0x2d40e8401581ba))) (q (q (w 0x7cc36380150dd2 0x3844bc812500ea 0x11c407180dd043a 0x205200ac0a30092) (w 0x12642b84dd03f2 0x1e4c0ba809d0ad9 0x11d4237855b0c4e 0x38c07080dd12f2)) (q (w 0x103c2868706810f 0x2054043850f07ca 0xac415784e309ba 0x1d422188ff12f2) (w 0x38406e82070e92 0x3f2043c01501c6 0x65204ec0750a3a 0x189c2f5837d012e))))))) (q (q (q (q (q (w 0x11c440e809d01c6 0x81c3a480870ef2 0x38c070872b002a 0x1384408408781ba) (w 0x272043c087013b 0x21344bc81251316 0x155c2ac8075084a 0x384071846f08ea)) (q (w 0x207406e8015040e 0x45200ac08708e2 0x215c04380150196 0x1d442b401580ea) (w 0x7a41e183d6810f 0x28e01a89d6813b 0x3744bc80bb8176 0x5440180e101c6))) (q (q (w 0x138c3e9833f02c2 0x1d447383e5010e 0xfe2043c0151006 0x119426083e31416) (w 0x200c03a87bf0e6a 0x3744bc815f002a 0x205207ec0e101c6 0x2b4442b80fd09ba)) (q (w 0x5440189790a0a 0x37404387490f26 0x2ec03a80e301c2 0x1e4c28f85e70cc6) (w 0x25e400a880316f6 0x215c07180e101ba 0x1d442b84e100ea 0x1d442b80cb010f)))) (q (q (q (w 0x1d241f58a5e8177 0x5440183e511ce 0x37407180e1010e 0x38c238818081fb) (w 0x2ec00a80e101ba 0x5440180750c32 0x23c38340bb81fa 0x3744bc80bb0166)) (q (w 0x5440180e101c6 0x1d2412780488177 0xabc383842711ce 0x38c06e89790562) (w 0x3f400a807501c2 0x56043808d0176 0x1260bf82350ad9 0x54064810510ad))) (q (q (w 0x21a2043c4e100eb 0xedc23f80870556 0x1d460a80a28177 0x384395808716f6) (w 0x22e43e980dd01c6 0x540648105088e 0x23d400ac47f0176 0x21e2bf826280eb)) (q (w 0x1e12051c8bd050d 0x2a9205dc1f7128a 0x232c22a842502fe 0xd3206ec6310bf2) (w 0x5422684510726 0x38e0bf897c81c3 0x2e7207ec383002d 0x541594105802a))))) (q (q (q (w 0x49600a88d0822b 0x1a0c0c01511a9 0x541b44007802a 0x42600a8108832b) (w 0x2c2a0e8c01506a5 0x544f841f3802a 0x81e00a8af483ef 0x142a108c01512d5)) (q (w 0x542844219802a 0x87600a88d28437 0x18b2002c0150009 0x5416f4223802a) (w 0x4fe00a813e8457 0x12a116c0150811 0x5416c404b802a 0x5600a80be8483))) (q (q (w 0x894464809516d1 0xa1c3078039006a 0x1f3c3c78011100e 0x258c271864a817f) (w 0xc2404680970fe2 0x2fa112c0c900fe 0x3ba01ec225007a 0xa6414a8159046a)) (w 0xe445ca40bf83be 0x17bc0fc86370aee 0x8961f2814681df 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(2,869296444452053127),(3,98967590600851),(4,80274013601808),(6,767611684168092490685460398120),(7,59485062437019639940397353020015870024),(8,516155),(9,1013424827204436121),(10,15101190301),(11,995415378846400626),(12,12416393279),(13,14362001441),(14,14362787926),(15,3122240455364105195389349438561857214248787978),(16,828755250437587079),(17,1761427),(18,9298276019114752237646),(19,102816619053134),(20,9335047882586253582369),(21,940931153109499728499986358304),(23,1139534413333717165),(25,284757342270103324890753482774),(27,9150287701274698194977),(29,639039),(30,1053965471060451424),(32,12214255649),(33,138553096355903),(34,1414199006430904349),(35,136904298733721),(36,103911566827575),(37,123709487718514),(38,940939013525403965817992208413),(40,292768064666533936),(42,626472922373686482334343438451),(46,869296994879168658),(48,1859759),(49,123707273224246),(53,117112015798416),(58,16980385937),(59,8338914727845095194738),(60,105563653546048),(61,54408008319310177917214753),(62,14429610098),(63,12550848575),(64,9298276029017134923869),(65,986406528108871734),(67,29319845736436971480891424),(68,6826115061372641706038),(72,37783396492987538130559026),(78,36573585103541738058211360),(79,15503646784),(81,391858252256100374),(82,55497297290311080367837318040611078150),(83,1013422628717961364),(93,1135012671697158205),(95,114861530536291477507375161),(98,20605488388509700368837798718706532384),(100,1581239),(101,14429937839),(102,12013682822),(103,15234908294),(104,14905419600110310195234),(105,11342594182),(106,11611029638),(107,12147900550),(109,9298280535915499159667),(110,4746653355892999819025467700658231),(112,15101223119),(113,111830250545370408382062647),(114,101167352111250),(118,1324087979945549830),(119,20771621605574420126955835801035096096),(120,1117019163707097185),(121,136901479964807),(122,1040449174217523315),(126,66801195282514881545879698),(127,16980123821),(129,1585320401054597152),(130,15100780689),(131,108203325485547936780312655),(132,76473708734155476956676211),(134,1892538),(136,15436898479),(137,4243192540849809039422),(138,14228750536),(140,2744382),(141,104580717400736256251289687),(142,136904767873081),(145,30225285546889652440727562),(146,16980385999),(147,7261716727097430492021553269260367),(148,139102986379445),(149,12987052816778924843040),(150,9335110971468977643692),(151,235851418918986),(153,96718529974004236354510880),(154,30225396254380090508771338),(155,4612122917624391122976),(159,1139547610426384498),(160,139104932528309),(161,74961665885259530552983584),(163,139104932823154),(164,1139547609687761010),(165,1008911881392504865),(166,14429904959),(167,2329664114094884505091516547099688827202001722914122252317),(168,911198830801367122339372212241),(169,247617327665806404465943920669),(170,563008783400951837),(171,1630361895557537869),(174,96718529974004235079254033),(176,436899746759032864),(180,1121502421832638609),(181,8265006138415385100321),(182,1504258906900848719),(183,8744625989032181301392),(184,7600923335263932358715),(185,12885770304),(192,139103322218696),(193,5030592244735427105547358508138528),(194,136901480063090),(195,12550455324),(196,14430150770),(197,1008911880117485601),(199,102816619585650),(200,1017931725567844466),(201,102816350888050),(202,9335174026261874442440),(203,1139544861848338604),(204,9187487455640946892896),(205,120409006587962),(206,69521278376644494291419251),(207,9150593984536695742522),(208,626472923849592648565219623026),(209,921139219441970303187357958226),(212,14362820694),(213,126034796609696959604080660),(214,4746559272450382979432707090997280),(216,36573253026124012515213345),(217,139102986346675),(218,8634112156672665083962),(219,9335169500119573962904),(220,58035301809553786477674528),(221,2329668621640077112015172918362076787495932921320432893986),(224,12214255632),(226,20771621605574722358410737808524582946),(227,1008911879848984609),(229,4464575989931483578424),(230,8265069186606581661750),(231,4612203991215320317994),(232,123709286916241),(233,101167352037427),(234,37782879903081534077534237),(236,103367400792108542938767439),(238,102816619577519),(247,11806208973589042167833),(249,1121502422503882887),(251,828762948294213779),(252,563008783467921468),(253,53174150423633513432617823005210820640),(254,136349979033720),(256,136901882740917),(257,111829881547431942942285874),(258,623986463087249792682428973088),(259,6899911046515666509959),(263,1139537162514776127),(264,123709890977992),(266,170161124050871441018041038352705722384418),(268,123709890822301),(269,8043744285425212391538),(270,123709823811729),(272,104580717454789901032243264),(273,76473745587108476802629746),(274,139104931954781),(275,15100256337),(276,74962034730071763123183671),(277,139103321694353),(278,15101288593),(279,101167352103058),(280,1008911879848075288),(281,4612231017211399487548),(287,120960977551443),(288,8302030246898474532978),(289,5608467797627088674833),(292,1657384041802375185),(294,123617277192009961460531234),(296,106114617548957),(297,1008923975953350745),(298,916177787583101432530488442964),(299,70730646814484068185931814),(300,1135026965348532287),(301,9335110950026084720754),(303,1139535512979595432),(304,8634112154473641828406),(315,3948040130970779910173),(316,12885418039),(317,3948013103325702045758),(319,1117015867252736089),(321,136904768422005),(322,623992510003987377582081540160),(323,3506238),(324,11806208975238779568160),(325,4464548962835691454496),(326,11806208975238511067168),(327,207),(328,57179973861424),(329,8486466157489234174016),(338,14794739153262386675778),(351,1504250109599760391),(352,34760417753075723381891134),(354,12027664488512367419398),(356,235850546364486),(357,1925182),(358,105563653455936),(359,14020088505352482938909),(360,1040456323190939762),(361,616556406365087977856096124961),(365,15435874367),(369,10201735192),(370,1121514518204801081),(371,134155586650226),(374,14020088512500852293692),(376,14698340486),(377,1892414),(382,950361788238839923),(383,1117021365884239977),(384,12953436223),(385,50583642456126),(386,37783396411922196894187582),(387,14429650968),(389,60152678555913023355153157013407359072),(390,1630361895557636173),(391,136901480013993),(392,1139539361538678898),(393,1666451723256750181),(394,297137347494716231541116469282),(395,1099002567986659442),(396,130306826453197),(397,109412398879115155631464527),(398,129208120270962),(399,8043428983966091452445),(400,1139547606802047090),(402,626472924144618949957228265586),(403,1504246261309063238),(404,183623811194954),(405,183623811194950),(406,183623744045126),(407,123709488251087),(408,1504261105521385542),(409,1035930730914758803),(411,12986944727088460570656),(412,15052993570294656000066),(413,544971292731113504),(418,8043645193034236928064),(427,102816350781554),(429,100953792421997818657062991),(431,15089887047994768236578),(432,1013428127685787792),(434,1585320401323098192),(437,1540279456911376406),(439,1139528917520367730),(440,1008889885924794401),(441,9298023790046486437952),(442,1612355193965133894),(443,100953940049995807582715983),(444,14698602643),(445,1017931725836279922),(447,8338910223695174844530),(448,8117553798412569755763),(450,1017933926738837618),(451,15167807602),(459,37782879826512643830841361),(462,16980123835),(464,463918595677077521),(467,846820506821127387566534443087),(468,190221619183690),(469,1020099165956225363057544921120),(471,279253966913945622),(472,96718677800160054565314592),(474,3383358),(476,139104933027954),(477,68010121084111809313636467),(479,9298212975317508284491),(484,7896134288640320413774),(489,2434136767347830231678982132613144),(493,190221686366290),(494,37783396497499936803790910),(495,3539006),(503,1508774601827303498),(507,940939013525403961419945697309),(509,292768064398032928),(510,122408351372412926619615298),(511,1693419988130136120),(513,123708884189328),(515,510089328204000892112729276433),(517,522480785270915134),(521,436899747296043070),(524,12282208401),(526,1693419987324829752),(530,3440702),(533,4612122911026113151005),(534,109412029908202684592807978),(535,12987070831177366765585),(536,1008911880117420065),(537,12987052816778052313120),(538,1693419988130267224),(539,1558304301117038671),(540,1504258906229702735),(542,837770147146031219),(545,3407934),(546,1693419988130267192),(547,3473470),(548,4612172457219889520669),(551,202317388120144),(553,12618117929805699014681),(555,124258908258418),(556,108211921663782136115421222),(558,1711436585126035516),(559,15705358563),(560,15436898419),(561,579425459663488706752232800306),(573,15101239470),(576,36573806468976971180458009),(579,436897547735777312),(580,9335174026259726737522),(581,202317388120112),(587,136901480038553),(590,1116991675178483832),(591,1711436585663037500),(593,1711436585662906428),(601,202317119488048),(602,15906685155),(603,702645114417717281),(604,114861530536291476567720016),(605,563008784273375294),(606,4243233078742872473638),(614,11806208974139200765984),(615,7600743172038122463310),(616,7505070978808051422927532427984912),(617,1139547610761887858),(618,102816619479154),(621,837770147750010995),(623,35738087563281),(627,8338910223695779127410),(631,436884901674221593),(632,1139539363686424690),(633,3948017612972844769342),(634,9335174024061777281193),(635,101167351881842),(636,7708107968795989384971852416778296),(637,136905573933257),(638,183631797157967),(639,139104932905173),(649,111229809129349007580717121),(650,111228776327895446086025270),(651,1135044009322422387),(655,3383355),(656,292766414593589277),(662,13724918087124272185396),(663,931043344219167655751412285492),(664,921139219441970303187357696050),(665,837770147146121331),(666,828759649557880980),(669,14832787571),(670,544999333499174974),(671,1139547610627449013),(672,1053947875585507377),(673,1139547610090455154),(674,100953939941889617062133814),(675,104581381609640746623664220),(678,9150593986729276547159),(680,36573289924111361313603601),(681,134152365400178),(682,14698602610),(687,123159127916625),(690,846779546565165170),(691,136905574105288),(694,4027015218),(695,1139547610761625714),(696,8338874179505261527154),(697,4746653365566915367323706623385658),(698,139103322202320),(699,292768064666468384),(702,4543769826040101425720461453910048),(705,62266321312731439733334087),(706,3579078221850168524829),(710,9298276030114298216562),(711,206716307021912),(712,436897547668668448),(713,63225945612343),(714,1035928528602734689),(715,74961887156130719258574904),(716,544992735422562360),(717,1017933924591100018),(718,871585958027008451779867836448),(719,14351864145614343323654),(721,14315123789751604543522),(722,517964540790104126),(723,61146921947822517541241761887934545954),(724,15089887040847405711394),(725,12952510521),(726,284755528844466903999616122909),(727,3547451),(729,14499591230488700059682),(730,3547417),(731,16913219758),(733,3318049),(734,14794739135668052885538),(735,14499591248083033849922),(736,4464548965584470523936),(737,623992510003987377580067520571),(738,1558308699163549783),(739,76473745587107379573063794),(741,1139547610090717298),(742,563008783870550058),(743,136904701386921),(745,3187015),(746,136902151151730),(747,3449143),(748,3547447),(750,3416379),(751,8634085111984552419361),(752,563008782662615088),(753,11806208973589243494429),(754,9798991939),(756,436897547735752736),(758,32342566113845914806902846),(759,563013732276879420),(760,3547457),(761,11806479192865622130720),(762,145657470238023674397888280710453490106374),(763,14942313105852063088706),(764,126453636186214),(765,190770569625670),(766,85771705958428),(767,15052993570294320398402),(768,136349240836216),(769,13355924648406880313355),(770,9298086821201158496334),(772,7505070978810781986962331767668786),(773,103367400792108542871592982),(775,3514703),(776,4612167954171158978619),(777,3187027),(779,9150449853955188408377),(780,436899747295903776),(782,3514711),(784,579425458482892557694504747046),(785,1630371791766306890),(786,7505070978810781986970028349177906),(789,3514715),(791,292768064666337297),(792,128652659441770),(794,13024270579493684084816),(795,292768064666533920),(796,1711436585663029340),(797,1523886),(798,6490925728341436618938218147414048),(799,8486511163792654278743),(800,11806479192865622130736),(801,819754099772031030),(803,6490985162157264901172992024117280),(805,70730425516595134570651710),(806,13208413755560050876454),(808,4243165518152600313926),(809,2535600812172505880590685340917794),(810,503638508511097500995821861312091128209442),(811,3416427),(812,3481963),(814,67707446794695515482570784),(815,106114684625049),(818,136902151102633),(819,562985691509030944),(820,544992185666748472),(821,9150404794861318774800),(822,36573806468986316895223830),(823,9298140877039728304144),(824,8634085150470546735193),(826,3449203),(833,1657393389329195085),(836,563013732277125182),(837,34760417753075723381891146),(839,100066094956598),(840,981897974974726225),(841,122408203798455938494070850),(843,1925306),(845,106114617516185),(846,16711688361),(850,500916249595990120877827675837286534676546),(851,222109000089699),(852,13356005718149586182223),(857,12322906983029065572431),(881,1585320401054588960),(890,8486340029207381065789),(908,1139547610627408053),(911,12349530287),(912,11437499272096421175318),(915,113259496652878),(916,13577348630435292782609),(919,119856566419546),(924,96718677800160054364004384),(932,1135006073687965820),(1053,1657393389329047629),(1054,1504255607157899334),(1055,1187902),(1056,196819561537571),(1059,1117019166458323040),(1060,109417084888092659004588074),(1063,1135035763991093344),(1065,1135026963334570077),(1066,309521584144417456451582492706),(1067,1425470),(1070,12886097984),(1071,4464548965584940433470),(1073,106114214731921),(1075,102816686727343),(1079,3481959),(1084,12281389107),(1087,284758551601751306392155185190),(1089,9150287688076867641403),(1090,34760417753075723381899343),(1091,12885426239),(1092,102266258858047),(1093,31435023081800216468652064),(1095,139101174407321),(1096,1657391190574424112),(1097,1135043461982617785),(1099,14430118089),(1103,1139516820946280621),(1107,1558308699096408138),(1108,117657543163990),(1111,100065357119542),(1112,138548264091772),(1115,3514721),(1116,3481935),(1117,14832812243),(1123,105562915258432),(1124,123155101302880),(1125,102264380375098),(1126,102265118572602),(1127,9298028310144627409052),(1131,139102986444973),(1135,35063091988392191936053318),(1138,12214329398),(1141,136902151110809),(1142,15101296721),(1143,108207347222540873015803968),(1145,139101174358189),(1147,127005875388591),(1148,26599578134329822517215302),(1149,9150593984536427307062),(1151,3416445),(1153,9150593972441799458873),(1157,4612122911575868964893),(1159,11806208975238779502624),(1160,14315123807345938333762),(1161,562985691508899857),(1162,9298140911124588765262),(1166,12282118278),(1167,12550455386),(1170,106115020071065),(1171,199027308986435),(1173,4612167956919132602416),(1174,3416411),(1181,8634112177563386011744),(1185,8486484121853924925523),(1188,8486340029205837258813),(1191,1612355193964904486),(1192,11678138502),(1194,8265006121920630620221),(1199,3481969),(1201,1135030266030686301),(1202,98967590600839),(1209,128657558478954),(1210,11806479223652350386217),(1211,927847082864812096),(1213,9150639008432972570679),(1214,13651153631026661179442),(1215,123160000249952),(1216,12349530259),(1222,1761363),(1223,20771215915288153484462613428554760226),(1226,1414193508939948087),(1235,1657393389530382384),(1236,3449191),(1240,120409409241152),(1241,8634112159971199967296),(1243,16710967353),(1249,12953551023),(1254,1761415),(1259,810742502202146832),(1261,136905573728361),(1266,14362493014),(1275,12322888965331752706122),(1276,111829918476942290041921591),(1277,2028466290842674116885172300431366),(1279,1843281),(1284,11437499272096421175334),(1286,1657384043480358991),(1288,139101174431901),(1295,1666466560019808338),(1298,13577366647034503503951),(1306,13651113095330943262770),(1308,12322906976431257542726),(1314,1657381842779119633),(1320,1761351),(1321,1139544861848600780),(1328,127005942538386),(1332,1135030815786868892),(1333,15705333935),(1337,9150287705671201398812),(1339,136902151110825),(1340,1666466566462398514),(1342,927841585306673206),(1344,15200986377992186560592),(1348,6863008549519725232191),(1349,7896044216647773003834),(1355,3039579),(1361,986390585190768703),(1366,950361788171845811),(1368,1053937976423866443),(1369,837768498281513018),(1370,9150566928848098377817),(1374,16711065657),(1376,15503908999),(1378,14429085767),(1381,1585320401323024416),(1387,103916198338713),(1390,16980386011),(1395,12282282131),(1400,995415378779332754),(1406,11745247248),(1410,1558298803491717149),(1411,123709488218256),(1415,14429921343),(1419,70729281741940957694337130),(1422,10268868671),(1429,101167351873670),(1440,9298194954321929101383),(1442,108203325458526339015991366),(1443,1135043460975263849),(1448,12953395353),(1449,9187577554575019221164),(1451,1121521114201645228),(1455,1053941280395296874),(1458,927840490828922958),(1460,8265123242997524987979),(1463,8265123215512351850589),(1465,5756041755716806778913),(1466,702645114417979425),(1469,1035926881885814886),(1472,16711950520),(1474,792357796103220073476047437872),(1477,15235121323),(1481,13208332681419566997542),(1484,15101190289),(1488,1053955570891857998),(1491,136902151151773),(1494,9150548933144977547322),(1495,10884029392041627942946),(1497,16980385949),(1498,172627352576050),(1504,111829881506892948957519927),(1508,9298212975316300472413),(1514,1139535513248047272),(1517,981883686357368922),(1518,9150512885652569923662),(1520,139104932520117),(1524,9298275991627162722397),(1525,9298086840441269624910),(1529,76170370100764090078830625),(1535,12349530258),(1546,1504258906229694481),(1552,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c0ff820703b5 0x91614787b6840f 0x1d42127c4e10ea1 0x1374493425d89c6) (w 0x196423e832709d2 0x109422389a91172 0x1d44151829f053a 0x4412e87b704c7)) (q (w 0x1d42132c7870f82 0x98c3e0426f89ba 0x1fa131c25d0f6e 0x98e1328263037e) (w 0xc9c3de83350ae9 0x99614f829d107a 0x98e3a884e104c5 0x1f2427182650f6d))) (q (q (w 0x192430786570c46 0xa7c14e83750c9e 0x12fc49342658546 0x188c3e4840d09a6) (w 0x9c63e182a3053e 0x1edc13882c90cb5 0x1f0c13287c709c6 0x93c3e0829f053a)) (q (w 0x1f1a132c75109ba 0xf141e186df092e 0xa7c14e833f11f2 0x1ee4131876d0542) (w 0x1db40c7802704e3 0x9ce13287bd04c6 0xa7c14e81191079 0x18ea13ec7870022)))) (q (q (q (w 0x9cc13e87b709c6 0x652132c2650f7a 0x155413241958822 0xa8414f808684cb) (w 0x1f241f78326810f 0xa742258147066a 0xc8c00b82a3053e 0x51c3e4427384ca)) (q (w 0xcfc1b8808707d6 0x125c00b82730f7a 0x63c3dd80c90f3e 0x1db43e180270646) (w 0x1d42043c26504c6 0x99404384e700c2 0x21e13782630eda 0x188c3e0831d0f85))) (q (q (w 0x18a4437865906ea 0xa7c14e858d0752 0x1db40c782a10546 0x1f2404387c704c6) (w 0x1352137c2650f76 0xdec2f24273891a 0x1db426a80fb04e6 0x23b43de427384c6)) (q (w 0x193c307883d064e 0x5c13987c106ea 0x994151829f053a 0x21e19180870f8e) (w 0x15943de802f1715 0x21c273825f04e2 0x75c087826f04ca 0x98c3b684d5031e))))) (q (q (q (q (w 0x9e131876d004e 0x9c3c380110231 0xa7c14e8245065a 0x10944d48374804f) (w 0x1792043c2a3053a 0x1e1c3a880930072 0x1f1c3e080870022 0x249a043c75109c2)) (q (w 0x22e432c832709d2 0xa7446f85010cee 0x9c15082a3053e 0x11f4164864e804f) (w 0x9c28d855d0922 0xa7412787c109ba 0x21c3a882a3053e 0x2592013c25d0f6e))) (q (q (w 0x2b14283408781e6 0x13d44b240f388fa 0x1a42087c4d90282 0x46630c848707da) (w 0x2a220a0c0cb0601 0xa64133816782ce 0x91644f80c9052a 0xc040a080c91545)) (q (w 0x2c3c12282588283 0x1fc0a080c90c76 0xe7434b41418192 0x18ec0b28166849f) (w 0x138410741658192 0x29dc4798a8882cf 0xe740b280c90c76 0x227c00c821e84bb)))) (q (q (q (w 0x59a06cc0c901b2 0x2eb40f6806d0cda 0x364544865f0db6 0x740b2825d0f36) (w 0x5041ce87690c76 0x43206cc0c90022 0x1b4336820f073a 0x1e6c3b486db03da)) (q (w 0xe740648bad003a 0x912086c0110282 0x4320a0c63b0032 0x93c06c81410a7e) (w 0x2a8c31d40d9873a 0x36606c80c904b2 0x362086c0390335 0x172a03fc0c900fe))) (q (q (w 0x14ca06cc1491176 0x115424180e715ce 0x13743cb845f01b2 0xaf423b88871112) (w 0x443b4814d0352 0x21bc01d807f04f2 0x6a415e836b0c36 0x9e40088769029a)) (q (w 0xca0a0c03b00fe 0x117c2e5878d05ea 0xf9445d840d0f2e 0x2a2c3c7844d09ba) (w 0x221c444803b0282 0x443b4814d0352 0x11dc00c807f04f2 0xe8c073887e8067)))))) (q (q (q (q (q (w 0x232c2b9878d15ce 0x117c01c80d90336 0x221c44484dd0f2e 0x5340d482bd08ee) (w 0x1fc13c80110ed2 0x2222019c0330076 0x36603f888709c2 0x3643ca80330e3d)) (q (w 0x1da444388891566 0xce03f82790022 0x37c0ff81f701c9 0x1da444388890066) (w 0xce03f82790022 0x221c44480110219 0x2c745d640d980fe 0xe44658053029a))) (q (q (w 0x221c44482790ed2 0x221206fc07f0022 0x39615e8651044e 0x37c0728061070d) (w 0x23dc3ca85950f1e 0xec01c88cb00ae 0x5340d488871112 0x1e3403f82790ed2)) (q (w 0x15e008879b01b2 0xc3c06c80430066 0x221c44482790ed2 0x4602b801100fe) (w 0x75c008818d14c1 0x44199822e8067 0xce00888670066 0x18c408d82f50bf5)))) (q (q (q (w 0x440498323123e 0x137401c803b057a 0x10c0c781dc8087 0xf2c24040438022) (w 0x117c12d8b570eca 0x221c26a84e701ce 0xec15e8477161e 0x16dc01980190dae)) (q (w 0x21a02bc01100fe 0xb540848087840e 0x1ad400f806913f6 0x11ec01785b5043a) (w 0xfc417b87590c3e 0x16b40ec83e507ea 0x77c00886510d16 0x1c4c3ad803b057a))) (q (q (w 0x6436b80ab0016 0x9c03f88870066 0xbc04387648017 0x2c3c00882530796) (w 0x7e01980190dae 0x7c345800b1561 0x16dc3ab86f700ae 0x25c01d804312a2)) (q (w 0x2e008808d0126 0x2ac01785ad0eb1 0x1d5c37b80f5003e 0x1d7c36b89510b6e) (w 0xcc00c8b0f110e 0x440468093012e 0xb6a00cc00b00fe 0x66005801909c2))))) (q (q (q (q (w 0x13540ee80fb0ebd 0x640c784e7019e 0x25c0198b0f0016 0x24c4f280110126) (w 0x2e0198b0f0022 0x2392008c4930839 0x2e005807f04f2 0x2c22388b90661)) (q (w 0x31c5c987368033 0x18fc3f3401f8182 0xce0058856805f 0xf7a01dc00b050d) (w 0xf1408140438016 0x1a6005848680af 0xbca03fc00b0595 0x2c1da40878016))) (q (q (w 0x366005890a8157 0xc0928075007d 0x396005883e81bf 0x169207ac00b0c31) (w 0x21e42b640fb8016 0x426005828c8207 0xa22086c00b121d 0x2c1d5411b8016)) (q (w 0x52600583ae8283 0x104a0a6c00b07b9 0x2c21241658016 0x636005844282cf) (w 0x13ca0c7c00b088d 0x9c34941d78016 0x77601386a483b3 0x17da0fbc0270549)))) (q (q (q (w 0x9c48841ff804e 0x83e01385fe840f 0x167a10ec0270b7d 0x9c000421f804e) (w 0x8be00582c08003 0x2152122c00b0761 0x2c25d424f804e 0x96600584bc84a7)) (q (w 0x58212dc00b0815 0x2c29e41618016 0x97e01383fc84bb 0x1782131c00b0b81) (w 0x2c2bb42658016 0x9c00580c484cf 0x9be0058668818b 0x1a220a7c027029d))) (q (q (w 0x2c2cc42718016 0x9e6005888a84e7 0x54a13ec00b0b21 0x2c1814153804e) (w 0xa26005885e850f 0x194a146c00b07f5 0x2c31e429b804e 0x576005815c853b)) (q (w 0x17ba14fc02707a5 0x9c19c42a18016 0xa9600585ec8547 0xe82102c00b0409) (w 0x2c0a142ab8016 0xabe005862e8287 0x1542158c00b0c6d 0x2c32342b38016))))))) (q (q (q (q (q (q (w 0xb06005864a8577 0x118a10ac0270429 0x2c18242c78016 0xb6600584f88597) (w 0x24aa16dc00b0855 0x2c14842df8016 0xbae013898e8523 0x9e013800b0375)) (q (w 0xa2a0ddc00b04f5 0x2c119427b8016 0x6c600581b08467 0x2720c1c00b0305) (w 0x2c099409d8016 0x72e00581ca8267 0x73a145c00b080d 0x2c06e41cf8016))) (q (q (w 0x28e00580a281bb 0x4da179c00b0cb9 0x2c0fc41378016 0xbde005862083f3) (w 0x32028c00b00a1 0x2c0dc400d8016 0x73600581cc8373 0x3ba089c00b0225)) (q (w 0x2c0fd40ef8016 0x2e005811883f7 0x2bc208cc0cb0065 0x32403c40fd81fa) (w 0x176064805c80f3 0x19aa0d0c0c90341 0x17c4133811b02c6 0xe5c35b411b8086)))) (q (q (q (w 0x1df43b587690f06 0xc0e0fc87828603 0x1ebc3cb87391059 0x253a182c82f0efa) (w 0x3dc019430994a2 0xc76535803281ef 0x63a191c0390065 0x1fbc1a084391172)) (q (w 0xcae1d2832a865b 0x198c08582370b4d 0x2ac148828d04ce 0x51434e87488217) (w 0x80410b8299052a 0xea100c217052a 0xbe430143318c3a 0x17c0bd81aa85f3))) (q (q (w 0x16cc11b81f10a56 0x3b42e48001043a 0x1b2405b86ea8003 0x3b6121800880bf) (w 0x5ee3ed81ed0dc1 0xb320d5c21f0b45 0xb2401d421d8072 0xb8418a421f857a)) (q (w 0x43408486e3034a 0x1cba086c5e70c66 0x19bc01888b107d6 0x154c01941a58116) (w 0x284409481b68487 0x164c2d581488593 0x2bf4019414982fe 0x3945ba808b059b))))) (q (q (q (q (w 0xd641434315816e 0xcce1718b74850f 0xb8c04589cd01d9 0xf2076c3150666) (w 0x3b6076803309ba 0x8620f6c1ed04dd 0x8662268451112e 0xcc2718b0701d9)) (q (w 0xcba076c033006a 0x1144226824101c2 0x5a60b4803281c3 0xca01ec03d0065) (w 0x844b2406180c2 0x97c0684021800a 0x1450880668483 0x14d2001c0030042))) (q (q (w 0x14c003865f0426 0x1e13689c2800b 0x2645b98add12fd 0x23cc01c8005000e) (w 0x3b444780330196 0x284042400781ca 0xa1c18b4021852a 0xfac01082171126)) (q (w 0x23241c28bdb00f6 0x33c45880cd01a6 0x3940708189000a 0x14e07680070646) (w 0xc8c029807d01a9 0x83456b829480a7 0x14e029806781da 0x514010811904e9)))) (q (q (q (w 0x262010c2950532 0x1134464407b8232 0x91c04883e50802 0x1ec04b819b02fe) (w 0x541dd407b8bfa 0x21604781050766 0x26341ed8a9712f9 0x5fc04288c907d6)) (q (w 0x23c046872f1196 0x85c30088b100f6 0x1c02980670042 0x3b401180c90082) (w 0x2a437e40078646 0x22010c4b70d76 0x26c42fe80af01ca 0x2541918007011e))) (q (q (w 0x19e05d859280a7 0x1ee00380e50861 0x22c042c14b0065 0xc1a03dc07b000e) (w 0x35c06980b50026 0xc8c00388c70012 0x262003c4510116 0x1ec02980070046)) (q (w 0x8a441a400781ca 0x14e16c84448027 0x1172003c119000d 0x122c06884410272) (w 0x1a0c12781ff089e 0x15ac227407b8a4e 0x10d403d83470512 0x198c34281eb03c6)))))) (q (q (q (q (q (w 0x634055827311fe 0x22c318407b8786 0x1c2c050c0310123 0x10ec3d785df0166) (w 0xd940478bc88153 0x284401d88b70696 0x32e05086cb0152 0x8d408b82830945)) (q (w 0x20b44758295162e 0x20bc06583c3087e 0x2dc376801b1422 0x1b2c003818d11fe) (w 0x902065c0a90142 0x5bc2c040d38a52 0xf94069882f11e6 0xd2c24c849b06ca))) (q (q (w 0x9cc09882690a36 0x20b45af83c307fe 0x77c10b8213041a 0x1bb445b86850196) (w 0x1b2c05b803b0156 0x6c409873b0142 0x1f5a050c0070152 0xfb40b280b7851e)) (q (w 0x2c436589730ff2 0x20b2065c0a10e16 0x1bb406583c302d2 0x1c2c05880ad0d96) (w 0x1c00d80a90142 0x1a41a080b68143 0x2a607286cb0142 0x158434e81bd16bd)))) (q (q (q (w 0x16431840ad852a 0xa540a280ac8163 0x2c2056c21711d6 0xf0c3f483b3139a) (w 0x2a605480ad105a 0xec30784fd076d 0x19c427187d7067e 0x9f2054c0a90876)) (q (w 0xa3c3eb80a90142 0x8e426640a98066 0x2c607c8032815b 0x201a05bc4150e09) (w 0x122414b40a98152 0xa044ca40cb84d6 0x35613e87d481a7 0x1f6c41682f513ed))) (q (q (w 0x1a206bc3c30a9a 0x183c0b640e1868e 0x34c2f940ed8076 0x177405585e70cce) (w 0x16ec05e40d3831a 0x3e647d81cc817b 0x31208bc19f05e5 0x8f407740c58786)) (q (w 0x200440688070263 0x124c03d41398e62 0x20b419f82a480f7 0x5163ed87fd104e) (w 0x1da437c81d50ef9 0x4c43be414b8ede 0x1dac3bb87170ed2 0x5a60e2821482cb))))) (q (q (q (q (w 0x5be565812b0fb5 0x206a006cbaf0019 0x1ce43ee41898b1e 0x1e843c487db0ede) (w 0x58c1a58140833f 0xcfc08684b28283 0x6f65628a38821b 0x32086c6630219)) (q (w 0x75611c823702be 0x2b62f380ad0219 0x436234846b1419 0x4a0eac1d50265) (w 0xb043f841e383d2 0xbf4073830883d7 0xf3c0ee420d8766 0x77210ac663079a))) (q (q (w 0x9f45658433079a 0x752086c10d067e 0x1dec0bf833b03d2 0x2ac2f3880f0e6e) (w 0x12ba0eac1670bae 0x12ba0eec11f098e 0x113a08fc11f0276 0x83a09dc1570986)) (q (w 0x39c0e9422985ae 0xad41ac894f12fa 0x7640d483b70766 0x7d426484cb01a2) (w 0x53412281df0c2e 0x1a144d48675088a 0x2ac0b384930bce 0x1e4438d879504ba)))) (q (q (q (w 0x74422841d38a3a 0x7d6147878883a3 0x14ba05bc40d016d 0x115a120c5a90d02) (w 0x76435340cd819a 0x11b4235849e83b3 0x9f410a8262848b 0xf1c0d842158156)) (q (w 0x14a0d8c0070036 0x1e72029c1f10a52 0x2d920f8c6b900ea 0x93e5af8bdb0376) (w 0x1e22084c15f0211 0x794084425d867e 0x17cc248811c8213 0x47611e82530542))) (q (q (w 0x796019830f0445 0x11f2088c1110b95 0x34c417425f936e 0x98e1ac8a1e81a7) (w 0x15e2134c3b30ace 0x146c1ac8a530632 0x1d1a135c5030a0e 0x30c063873b0b9a)) (q (w 0x1f5c1fb86fe84e7 0xa0626787da84eb 0x140c3ff851d0ff9 0x24b42ee82748507) (w 0x284403427591fe 0xa1e34d8b7a8143 0x2d9214cc92504a2 0xf3c07042c18d36)))))))) (q (q (q (q (q (q (q (w 0x1c03d801a81c3 0x5ec140801080f7 0x1e22008c7d50fb6 0x5ee3ca878d0c16) (w 0x7b43cd42818662 0x1f720f6c7950db6 0xa5213ac7cd04ea 0xa5650481df0092)) (q (w 0x150c2e5805b00b9 0x1ae4217879c85b3 0xd42af42e38f1a 0xf0c13e42fd82c2) (w 0x22c409b872e860f 0x214c0d2808b0682 0xc1c04041a5922a 0xa0a040c16f122a))) (q (q (w 0x372141c17f1782 0xcc01c80dd931a 0x8d44e1430980fe 0xc2408b84e50b26) (w 0xc26147807f012a 0xfa41f380e1001d 0x1f343ed84550926 0x59c4d487d50fa2)) (q (w 0xc3e011819c801f 0x35218ac0330072 0x5fc1e1862501da 0xc540d48117028a) (w 0xa3c0b386750612 0x181451a40ed80fe 0x141a08bc7d50fb6 0x5fc22a8309931a)))) (q (q (q (w 0x59c33a87890faa 0x124412981a2862b 0x15241d9855d06b2 0x96c0de8254862f) (w 0x184c33e83170a36 0x9a416a820703ee 0x974565838d061a 0x183c3c881b505e6)) (q (w 0x59c33a803b116e 0x6f61cf818d0cae 0x37601c809501b9 0x81e1db82b5049d) (w 0x3740d2853f11e6 0x22dc19f8acb0d3a 0xc5401980390076 0xa3c03f80a901da))) (q (q (w 0x23cc024819681bb 0x149409081aa8093 0x1243ee884903ba 0x140c283851b06ce) (w 0x115407480eb0066 0x1f44392817f052a 0x10c2ec87890faa 0x63432b81670cea)) (q (w 0x5b43ca40498352 0x522076c03b0c1e 0x183c13e833f0656 0x6a402480ed0076) (w 0x1fc14780a901ba 0x376043807f007a 0x48650882130591 0xa1a0a4c88f0581))))) (q (q (q (q (w 0xc8453b4197911e 0xb6425a856f17aa 0x2544e680ce8427 0xb4422f40cf80ee) (w 0x3143ed425580ee 0x9fa143c7d50fa2 0xc1c0a1849d16a2 0x235c1888569050e)) (q (w 0x22dc0d4816f07ca 0x32412a80870076 0x9fc065832484ff 0xc44147809500ba) (w 0x2f7213fc0dd00fe 0x1614005855f10c6 0x1f345b281210dfe 0x81a005c8d70f12))) (q (q (w 0x9dc53942078d36 0xfa0dbc1b7156a 0x6dc001820701ca 0x9f403e805d06de) (w 0x5c46b800b067e 0x60a001c3110152 0x2c10d8121067e 0x6a40b783e511ae)) (q (w 0xc4401d88b70006 0x12140658b528017 0xfe16c83b90426 0xfc147827f0015) (w 0x1fc01e80dd00fe 0x2fac16786fe8017 0x1f745d0808f0fba 0x32e147805d8f12)))) (q (q (q (w 0xcfc13d808f17d1 0x32c06781a902de 0xec05588b70d2a 0x1fc005828f0192) (w 0x1a5402e40cb81ba 0x32412a405d8156 0x85c2ea88ce819f 0x48419f82048243)) (q (w 0x32c067805d011e 0x1fc00580dd051e 0x32e072855e80bb 0x33e3ee87cd026e) (w 0x22dc56589cd0349 0x6a406ec0cf0076 0x48601d88b70102 0xec45b88531595))) (q (q (w 0x56416f820082df 0xcfc2ce41a591d6 0x33c06e81a9034a 0x484054803b116e) (w 0x2c03f828f00ba 0x1e22005c07f007a 0x8940b0405d84ea 0x1e040f9810e819f)) (q (w 0x11844578215025a 0x1ddc26c80950ef6 0x235c2b480c9094e 0x29f43b7816107ca) (w 0x324005828f0eea 0x4a4044829681bb 0x161437c8a1104da 0x3741f2877311ae)))))) (q (q (q (q (q (w 0x1dd453e876902c2 0x226064800b051e 0x1dd416d808f0df1 0x1dca06ec0c90ede) (w 0x3763c180dd026e 0x3243ba8a7d0112 0x1e02044c28f0016 0x15a43bb80cf042a)) (q (w 0x374064877b0eea 0x1dd453e808909b2 0x324005828f0ede 0x47c0684089894e) (w 0xa440ff817d0202 0x124c070864d01e6 0x1c5c3bb878101f2 0xe340b386751352))) (q (q (w 0x63432b830d039a 0x3763ba8a7d02c2 0x37429f869d0c85 0x235c054877b04c2) (w 0x1dd453e816107ca 0x2b0445740dd8192 0x190a070c0c901f2 0x374070853f0b9e)) (q (w 0x5841f2809511ae 0x376064877514fa 0x183c06e85450ee5 0x1dd453e87690076) (w 0xa3c00580890192 0x29f409b868e81bb 0x1dd40a580c90eea 0x3743c1828f0112)))) (q (q (q (w 0xa06ec0c90016 0x1e0413d81a90106 0x3243ba8a7d007e 0xfac31a8aca8007) (w 0x1e0c0a5808f0ee6 0x1dbc3ba8a7d0006 0x22406e80a90192 0xb3a001c00b051e)) (q (w 0x172a005c4c10802 0x1b02041c543155a 0x22636886af07ee 0x65a002c0050131) (w 0x38601980dd91e6 0x26400288f301bd 0x1656e8bb3111e 0x37e22888970301))) (q (q (w 0x1132079c4371045 0xf9407d40df81be 0x6a40088127089a 0x1a1456e800501be) (w 0xa3c0b389a90156 0x37e00b844c800b 0x43e147800515ba 0x2f6c08fc3430549)) (q (w 0x3740a48b5f13ae 0x37601988f30d36 0x2eb40f6412180ea 0x20b422986ec8253) (w 0x52e35986e4825b 0x52c22986b30ff9 0x1fda096c2bd025a 0x11341f2812d01e6))))) (q (q (q (q (w 0x6a4079c1210022 0x141888add021e 0x18743158685051e 0x1fc01d80ab0c1e) (w 0x1d41b0410f8006 0x5fc135412188a2 0x1b6c036817a825b 0x113427d818080db)) (q (w 0x1b40bf82c70a36 0x2b7430e80470352 0x11440928121007e 0x43c01fc07f0076) (w 0x14744fc40478006 0x250c071882880db 0x94a071c795104e 0x1804249810f8686))) (q (q (w 0x2445887270c62 0x52e04a80330072 0x94c01c854b0b2d 0x127c1a18033017e) (w 0x20a437a86c90982 0x52c41387d51046 0x198c04a822d011e 0xe614780ab0d2a)) (q (w 0x1134025853b0765 0x1b43fc404b960e 0x1b63cb882d105e 0x115408382830f35) (w 0x1b60d4806d0092 0xaf454081d906e9 0x1b2c3eb883b0686 0x204c416882f05fe)))) (q (q (q (w 0x43c35c40bf8cc6 0x6ea087c79d0f12 0x1f745a087ff0686 0x27fc129414b8da2) (w 0x1b3a0bdc4930296 0x5ec3ed87fd023e 0x26a40558035017e 0xcc02581a902ce)) (q (w 0x59c33a89a900da 0x12e147804b0072 0xfdc38482990065 0x1e543fb88231052) (w 0x16bc01d862b0096 0xe405586950086 0x8645348402817f 0x1b40714035806a))) (q (q (w 0x26a401980350352 0xe414781670cea 0xe414780de806b 0xadc2fa4035806a) (w 0xe9c1f984b1057e 0x184417a84c108a6 0x208c41486eb1842 0x12c40788270fee)) (q (w 0x6a40948011003e 0xa3c01c80bf006a 0x1a1401d861d0c1e 0x195c0b389a90156) (w 0x4603f80c9031a 0x1f5a01ac0470006 0x145c22840398092 0x1132024c44d0422))))))) (q (q (q (q (q (q (w 0x1dc04a85711176 0x1fc024845f0192 0x11e41a183268093 0x43c35c82f50d52) (w 0x1e743c687890f2e 0x94419a824e8097 0x1b63328ba708a2 0x11641780450e15)) (q (w 0x1c0c2608495029d 0x80c0a581dd08fa 0xaf4036804508aa 0xe401980c101d2) (w 0x5fc14a81a90626 0x10c2d785d9160e 0x19d44d480ab0d2a 0xa3c072804b02ce))) (q (q (w 0x183c0c686570092 0x1b2022c07f0076 0x2e9c33282510b06 0x2fe15586ca80db) (w 0x17405f8c150111 0x37c0d4803300da 0x183c072804b008a 0x10c2d7803b0c56)) (q (w 0x63432b80ab0d2a 0x116147804900fe 0x2e9c128866516f5 0x20a41fb87090066) (w 0x1143ca87f71046 0x16bc01d862b0092 0x1fc05586950086 0xc0238035008b)))) (q (q (q (w 0x11e0cc8032806b 0xca024c21d0065 0xbf4019404b8292 0x1b6088803280bb) (w 0x6a019c4db0065 0x38402f401b800e 0x25401885f880bf 0x2d9402582d28113)) (q (w 0xc8c5b9404b8d3a 0x39404a808f01bf 0x38603f8003007a 0x59c4d481070071) (w 0x3741648b748073 0xf9402f80390622 0x514072855f0512 0xf4054801b000e))) (q (q (w 0x1fc00180e1051e 0x12c19f83768073 0xf400380ff0072 0xa3c070803b0c1e) (w 0x1fda01cc07f0006 0x157c165872d00f6 0xf0c0c480e50296 0x1a1401e80a9028a)) (q (w 0x6c14780e10156 0x12e001807f0072 0x17e4758159134d 0x157c02f8bf30971) (w 0x2a402580e50296 0x2ac34a8663007a 0x6c03f828f01c2 0xe604380390006))))) (q (q (q (q (w 0x32401c80410005 0xc4456e80f28007 0x2ac342828f000a 0xec315861d0c1e) (w 0xd400d800300fe 0x140088002800b 0x21c01f4005810e 0x112008c003000a)) (q (w 0x140018011010e 0x741528772800b 0x1dbc0908add066a 0x1dec001812508a2) (w 0x14064807f0efa 0x11341f281f88023 0x18c37c8769048e 0x1fc3be80110f06))) (q (q (w 0x21c00180c9000a 0x1e3c0e587948007 0x4607286b8800b 0x2ac00d80358282) (w 0x1e143cd878f000a 0x1600181bf0c2e 0x57c0ad82370481 0x2ac19d82b10d0a)) (q (w 0x8d4133403983d2 0x1160458430807f 0x124c0b1834304f1 0x12e3ca87890d72) (w 0x17e2b08a790765 0x1ee0a38555002d 0x2a623684670a05 0xc0b583231199)))) (q (q (q (w 0x113428b80da81bb 0x4dc3d240db88a2 0x1ae2070c7b512ee 0x38e37d80af1732) (w 0x3941b9828b0d75 0x22c2fc40e9811e 0x12437e40f38646 0x25dc3d2858501ff)) (q (w 0xc1c3d0410f8f4e 0x32088c7b30f4e 0x8e411b81010182 0x1764158828d1412) (w 0x59c33a80a90086 0x22c458400d82fe 0x2bc36841018646 0xc7c381411f8e22))) (q (q (w 0x38607087a68243 0xc3c2801501c5 0x4a6154819481c7 0x1e2407681bd0039) (w 0x1e3c03f8797037e 0x9aa002c005051e 0x25dc4d9816107ca 0x3b60b386750f4e)) (q (w 0x20b43eb810d1045 0x2ac3318633100e 0x59c33a812c821b 0x4de0ea8826825b) (w 0xf9420a805d03f5 0x43409b8455025a 0x15a405585e7037e 0x140bf828f01da)))))) (q (q (q (q (q (w 0x1c2a0a4c00300fe 0x17c0ef85e3011e 0x1f5c411816d003a 0x183c05585e7100e) (w 0x52e0b386750076 0x14c41d181a70e41 0x7fc1d9867f003a 0x58407a815705ba)) (q (w 0x4b41ac838b07ca 0x17640df85070a06 0x2a40c686570086 0x15a40b3867502fe) (w 0x22436441578a92 0x11543ea80ad02c6 0x15240558157018e 0x14840f086548113))) (q (q (w 0x4b420a80b7053a 0x52c04487311276 0xc07681490a92 0x2a405585e7037e) (w 0x1fc0b3867502fe 0x226002828f0ad2 0x13c0ad82370355 0xa3415880c101d6)) (q (w 0x10c2ec8a090e42 0x59c33a817f0152 0x13e05585e70212 0x1ff414f82b90375) (w 0xbe4027854f03ce 0x18cc00786e3067e 0x141c1c580a90156 0x5fc0b386750a06)))) (q (q (q (w 0x11540c68657061a 0x512007c1bf026e 0x3e02e800f013a 0x1f3c05bc2f9009d) (w 0x1154283800f1206 0x19d40df810d026e 0x5fc0c6865702ce 0x1c2c1918090801f)) (q (w 0x201c39d87f902a6 0x59c33a817f0152 0x19d41d986248123 0x7fc33f40c182ce) (w 0x78400e85310782 0xbe4186804f0766 0xe2c06086e31596 0x1154283850306b2))) (q (q (w 0x195c0558633037e 0x19d40bf80a9031a 0x8a2060c54902ce 0xd7c19b81bb07ce) (w 0x1fdc0f0833f1596 0x3406a87d5015a 0x2ac31980c10e6e 0x59c33a817f0152)) (q (w 0x72056c0910a92 0x24ec1018507131a 0x24405688050fe2 0xa3c044810f001e) (w 0x19d40df80030ad2 0x140bf807f02ce 0xc0478066801f 0x226007800500cf))))) (q (q (q (q (w 0x1f74048c10102dd 0x2b411e8592815b 0xc044828f01c2 0x34c1858005001e) (w 0x3c044828f01c2 0x63432b8003000a 0x254042400580fe 0x3942af8376801f)) (q (w 0x19d401d860f0c4a 0x3c0bf800702ce 0xc00280dd051e 0x3e56e800580fe) (w 0x48a044c24b0269 0x6e413381e102b6 0x73c311802d0112 0x1e14084800f0f3a))) (q (q (w 0x1e443ca81b50f2e 0x195c05585e70006 0x1b22016c07f031a 0x2da044c8291226) (w 0x63432b811703c6 0x59c33a84550a0e 0x19a056c17f00fe 0x1602007c02d001e)) (q (w 0xca41f284ed007e 0x183c281851b086e 0x59c33a803b0c56 0x195c17a84ad097e) (w 0xe24151402d831a 0x16a421b83a90652 0x12b4262802d02f2 0x183c147878905ea)))) (q (q (q (w 0x63432b803b0c56 0x1e5c0da87910e36 0x179c084800f0f1a 0xc3c2807f0156) (w 0x1e7418d81f4805b 0x1e543cb878d005a 0x3c03f818d0cae 0x26cc1848608805b)) (q (w 0xfe0b3867502fe 0xaec0d6822b0a81 0x179c0df800312f6 0x6b205bc07f0156) (w 0xc02f8bb303be 0xb540c040c180fe 0x1c41c780a5089a 0x182c4fc822f00de))) (q (q (w 0x2dc060801d057a 0x1cec3eb88230ff2 0xec30e860f037e 0x59c33a817f0152) (w 0xbe416240b780fe 0x9bc02780eb05ae 0x14c40f4864d06ea 0x168c2de85d30cfa)) (q (w 0x2a40c686571352 0x141c05585e70212 0x5fc0b3867508aa 0x1c92054c239046e) (w 0x306061872d085a 0xe7c10181270c49 0x4dc06085930152 0x59c33a89a9037e))))))))) (q (q (q (q (q (q (q (q (w 0x5fc03f818d0cae 0x11f40ef89da8153 0x189417c82bd009e 0xd6428d83b3003a) (w 0x6fc22a85070a06 0x195c0b386751352 0x75a027c17f031a 0x74226894307ca)) (q (w 0x1f543fb81df00be 0x2dc054804f001a 0x5fc0b38675037e 0xb4147803f0ad2) (w 0xc03f8005001e 0x1e9418d87ae801b 0xfe3d687b50f42 0x36c0df80ad026d))) (q (q (w 0xa3c01f80d3000a 0xc0c68657001e 0x36016807f001a 0xaf410181c905ed) (w 0x1e5c3c682810f12 0x1342007c07f0f2a 0x3941bb835b0686 0x3c0bf802d8c4a)) (q (w 0xec3078add051e 0x1403f81670cea 0xfe006801b000e 0x1e24124822d0d71) (w 0x1e7426080e3001e 0x198c00187970f0a 0x1fc0b386750156 0xfc006801b000a)))) (q (q (q (w 0x3e01f8067000b 0xfe3eb80bf1045 0x5fc147800f0059 0x34003801b000a) (w 0x59c33a803b0c1e 0x394361400580fe 0x3940228084801b 0x160438004801f)) (q (w 0xc3c280350f35 0x1c62016c0ab0f1e 0x6fc2a18083035e 0x18401ac00500fe) (w 0xd2027c02d008b 0x1d435c405f863a 0x1e143cd833b02c6 0x4fc22f40678006))) (q (q (w 0x1fc0028067006a 0xe3c296404f809e 0x94a033c27101ea 0xbac1a3806905c2) (w 0x92c126868100ce 0x1e3c016854901de 0xc3c287910e36 0x2ec08286b8805b)) (q (w 0x1e6c19d813302c6 0x2ac2f38109005a 0x1e5c3ce80030f0a 0x92435c406780fe) (w 0x2ec00a8789020a 0xb4033854901de 0x2ac2f386630212 0x1e143c8871b000a))))) (q (q (q (q (w 0x13c3ce84c10006 0x7c200ac07f0f2e 0x198c3cd8493148a 0x1e543c480ab006a) (w 0x15a4043828f08be 0x374001878500fe 0x9240084015802a 0xc3c2828f0f12)) (q (w 0x198c3cb879d0982 0x4603f80150156 0x1bf200ac4930071 0x1e941ac8049160a) (w 0x31400e80770766 0x1ea43d687a70f66 0x20b2016c5690006 0x204c39d82ff0072))) (q (q (w 0x1b143588014806b 0x5619d81630d92 0x58c277404f81ca 0x39415c86cf053e) (w 0xcfc19b83e70376 0x50c3fe87db00ba 0x13c40d88271016 0x18cc00e8077051e)) (q (w 0x18ac01680350156 0x15a40df845f0076 0xd603f80050022 0x1cc440088470071) (w 0x8fc051404f813a 0x27dc1f2832b05de 0x35c02e833f057a 0x209c40581430fb6)))) (q (q (q (w 0xb401a828f009e 0x142b48011037e 0xec315860f08be 0xc007402d80fe) (w 0x114043802d006b 0x207c5a38038805b 0x140f180130be6 0x1fc05585e704e6)) (q (w 0x28940cf40398022 0x1e9c3d9828f0926 0xc1401c87ad0f6a 0x6fc05585e70cc6) (w 0x21c001807f005a 0x2c07f404f806a 0x1ebc00880ab0d2a 0x1e9c01687b500fe))) (q (q (w 0x1dc048400b8006 0x1fc22f8005037e 0x176016828f0fba 0xc41ac80950199) (w 0xcac36880a3077e 0x741968b4113ee 0x1f7413e833f00ba 0x140df8829051e)) (q (w 0xb401d860f08be 0x70c22c405d80fe 0x2ed427586451046 0x9cc0e2835f0262) (w 0x59c4d480430b5e 0x1a5411e82450cce 0x2ac2f385f303c2 0xb4008800500ba)))))) (q (q (q (q (q (w 0x2c027854900fe 0x440028139010e 0x13c2a4807f005a 0x404388405d8016) (w 0x7140bb856c80cf 0x13040fc844104ca 0x1a5411e824504e6 0x28405980670156)) (q (w 0x19040b1800c80cf 0x213c406816903c2 0x179c03387311002 0x2c02e80a10156) (w 0x1fc016804f0a92 0x262005c011000a 0xc9a016c55500fa 0xb414988ef0952))) (q (q (w 0x1e8435d8343089e 0x124c09280750092 0xc3d980870f5a 0x2c00287af009f) (w 0xec30780ab0cc6 0xc03f81671352 0x19e03f805f00bb 0xc8c14789b10b85)) (q (w 0x4403f80030092 0x137c2fe406780ce 0x23c03a80950012 0x540fe40778646) (w 0xc8c043856900ea 0x440058067000a 0x54441811a810b 0x15a40428075037e)))) (q (q (q (w 0x2c0088067010e 0x5603f805f000a 0x5403380870071 0xac40ef8b808073) (w 0xf9401581010176 0x1a542f38003089a 0x19c00580110156 0x1c2a00ac039002a)) (q (w 0x1af201cc6cb015e 0x1c2202fc6c9054a 0x17c05786ff054a 0xe44ff805f8036) (w 0x21c03b8bb30242 0x174278801103a2 0x14005828f008a 0x1502002c01500fe))) (q (q (w 0x2ac2f38b8501ca 0x58c05e80d0808b 0x19044ba805302b6 0x26c080823d048a) (w 0x1cc34a86850bce 0x6c4202802680bb 0xe440b186bd0d5e 0xa840298051048a)) (q (w 0x17405d811f03f2 0x10ec02280e5051e 0x9cc00181e30016 0x179c03380130022) (w 0x2ac34a86850cc6 0x9e03f8005002a 0x11636880b50de5 0x113416a83e50535))))) (q (q (q (q (w 0x11411e82450806 0x2c01380e5051e 0x19c009801104e6 0x1400a80ab0d2a) (w 0x15045c2401380fe 0x116080811e804f 0x7e42518abd004d 0x11341f28045047a)) (q (w 0xc07286950bce 0x19c009800b0022 0x1fc00280150156 0x2e0d98082800b) (w 0x229a008c05f0241 0x199a009c03b0c56 0x4a200ac82f0a82 0xd2c1804027855a))) (q (q (w 0x14600280030d6e 0x2e02029caf1028d 0x26c4110405d8416 0xa3c01983b306b2) (w 0x143b5803b0c56 0x5b40d4405f8006 0xec307807f00be 0x1e843b5809f0f5a)) (q (w 0x17e14780050006 0x1e0405581410381 0x3c2033c05f000a 0x19e03380870066) (w 0xd7c0d182e50519 0x83c0fb81ef0cfa 0xc3413482d5053e 0x1ddc38b854904c2)))) (q (q (q (w 0x179c1c6839f0efa 0x59c33a87690a3e 0x21c002818d0cae 0x147c0b085e7023a) (w 0x1df43b48067039a 0x17c1478a7d00fe 0x3940284073800a 0x1de177838080a3)) (q (w 0x13fc15289f70ee6 0x4743c180870ef6 0x5842f3860f07ca 0x1cc0d480ab0076) (w 0x1dbc53e807f0efa 0x17c14780050ed2 0x23c5f5405f80ce 0x3943684073922a))) (q (q (w 0x1c22041c829065a 0x20c06c816d01e6 0xec307816100e6 0x21614780ca8107) (w 0xecc17880590339 0x21c02f8033051e 0x125c02a81da80b3 0xf2403980558416)) (q (w 0x214147806902c2 0x1a6033805900be 0xa944fb80770dc9 0x13fc02a8671005e) (w 0x6a401d860f010e 0x15c1f28083067e 0x1a419f827d1596 0x6a404380ab0c66))))))) (q (q (q (q (q (q (w 0x19c147807f00b2 0xbc40ce402f80be 0xa3c01985330162 0x1dd4106880480ab) (w 0x59c4d48087000a 0x1dd402a80471016 0x5440064057800a 0xc3d38087001b)) (q (w 0xa3c05586630f9e 0x39c2994059805e 0x1f3c40282bd04b2 0x201c0028775051e) (w 0x164023807f010e 0xbc3ba80570352 0x1f442e402f800a 0x382023c02f0006))) (q (q (w 0xf0c3d980cf01d2 0x25dc02381a90bd2 0xbc14780030f0a 0x73415981c0808f) (w 0x1e04002828f14fa 0x1ea02bc005008e 0x15c03f8051051e 0xc8c0784051805e)) (q (w 0xb8a02cc08700af 0x155406789630832 0xbc3c4825d1596 0x17e14780ab0c66) (w 0x792033c02f0aa9 0x1a603f8be108be 0x58c03f8667077d 0x106415a866f107a)))) (q (q (q (w 0x58448a8963076e 0x19c00b8069010a 0x11c01d860f00be 0xbc028828f00b2) (w 0x33c3c14051810e 0x1e043bb87170262 0x29f403f877d04f6 0xbc14780050ed2)) (q (w 0x11e02881a9008e 0x88a02bc08700ae 0xee42b0820907c2 0x117c173805b00a6) (w 0x1fc1dc8be100da 0x6a4042808280b3 0x11c02b8059051e 0x11e043802f00a2))) (q (q (w 0x1e9c0c7895f0019 0x3614787cf0006 0x2034098807f100d 0x1cc4400878f00b2) (w 0x342a480030f4e 0x11c0028775005e 0x1c1420c857c80a3 0x201c4278b690892)) (q (w 0x1fc4034880d00fe 0x340288555002e 0xa3c00187a70f1e 0xbc00280470eea) (w 0x1d43c1400d810e 0xf9411d851505da 0x1be424986630d2a 0x1dec3c0851f089a))))) (q (q (q (q (w 0x143b5876900c6 0x5e001828f001a 0x5ca017c37900a9 0x1ecc0c7886f020e) (w 0xa3c00187a10f5a 0x2b743ce40478352 0x34001879b03a6 0x1c3c0b1852080a3)) (q (w 0x2e840a640578d9e 0x124c08380250fba 0x20d2012c18f10de 0x5401286cf1226) (w 0x14403f8add0112 0xa3c0068003008e 0x39400b802f0352 0x5c019830e804b))) (q (q (w 0x1ae200bc28f004a 0x1e6c3c487950e52 0xb0c0004051851e 0x4ec09e834905f6) (w 0x99c259801306ea 0x57422a864d1122 0x1af43eb87cd02c6 0x257c0c6828f000a)) (q (w 0x210402185f10cb2 0x60c7886f0926 0x1fc00081070a25 0x63c437895f0926) (w 0x1f6c15586ce8003 0x6072828f0002 0x58c13380f31291 0x39402880010d92)))) (q (q (q (w 0xc4c023818f12be 0x59c33a80170352 0x98c5294001804a 0xa9c22585170766) (w 0x4e0b3867504d2 0xf94206802b0f05 0x147c00985e70d2a 0x1fc3b5876904c2)) (q (w 0x40028003005e 0x10f40cd4013801a 0xaf403f82f701ce 0xa3c00287690f12) (w 0x178c130825e802f 0x1dbc37c82bd00fe 0x14001876b00c6 0x17c40c7886f051e))) (q (q (w 0x10f44d840258086 0xc149825701ce 0x2b743ee402b851e 0xa3c35e81630cce) (w 0xe04177821e805f 0x6a403f840d004e 0x1254275814e804f 0x11f436286af0da2)) (q (w 0x11540af815b02c6 0x9c05d801504ce 0xbc00f82bd011e 0x9403f802b01ca) (w 0x6a40068003002e 0x1a540c7865910de 0x4e00080130156 0x560b1894904cd)))))) (q (q (q (q (q (w 0x1eb407286c9011e 0x1ada009c0030026 0x99c3c1816300ea 0x1dcc37c823b009a) (w 0xc3b5876900c6 0x16bc0558695000a 0x5e01d862b0086 0xa3200fc02300a9)) (q (w 0x1ae40b18a45136e 0xa3c00187850f12 0x5ca011c0ab0cc6 0x1e9435d8343054a) (w 0x9614780030f42 0x22c39382ab0011 0x1af40b882ae8013 0x178a013c28f0006))) (q (q (w 0xae357823b0206 0x9c05585e70556 0x9401980090046 0x5c072801f0352) (w 0x4c0068001051e 0x39400a802a8013 0x143bd80550116 0x17c43ca80030f5a)) (q (w 0xadc0dd40178086 0xd0c03f810b1046 0x6a407286c902c6 0xc3d68549002e) (w 0xa3c3ea87370f2a 0x400980090fee 0x2620681a08003 0xc0a009c4f10b8d)))) (q (q (q (w 0x1df411d83e5081a 0x18c03f86f9089a 0x14001876b0ed2 0x2d141934017801a) (w 0x257c45c886f089e 0xd0c03f87af031e 0xa4c24980e50d76 0xc3d087ad0f66)) (q (w 0x2ffa00fc555051e 0x1e6c025802383be 0x166c072801f051e 0x400b807f08be) (w 0x124c52282cc804b 0x63c013895f00ae 0x39400f8025004f 0x1fc22f859b011e))) (q (q (w 0x1b2200bc001002e 0x3940478017002a 0x2a00ac001003e 0x5943c18543081a) (w 0x342a480050006 0x39460a86ba8017 0x15540d487a10f5a 0xac200bc003051e)) (q (w 0x2405d80170046 0x1842cd8003011e 0x184005818f1172 0x4006801500fe) (w 0xbd41f2812e8013 0x1dcc3be844d0076 0x34002876f00fe 0xa12005c009051e))))) (q (q (q (q (w 0xc3d78049009e 0x63c43788b912be 0xc8c48e4015851e 0x14200fc08b002f) (w 0x4016402381ca 0x5d44a4856c804b 0x117c012837f004e 0x63c4af80150046)) (q (w 0x34004800100fe 0x7c22f80e5070e 0x56005800100fe 0x146c31886391161) (w 0xba41f2855d0646 0x29c08a844d1766 0x82c1588065046a 0x11445ff806b03be))) (q (q (w 0xc04581050092 0x1a54006807f051e 0x64407e40238156 0x1b427881a10026) (w 0x2ffa009c07f08be 0x2ec15881df09ee 0xc0118013050a 0x4006807f030a)) (q (w 0x54147800b0012 0x2601a8001810e 0xe4008802911d9 0xda005cadd1766) (w 0x6c01f823303fa 0x1440058045047a 0xa3c023818f12be 0x1e0008323000e)))) (q (q (q (w 0x117c00383871239 0x14020832300fe 0x21c07280090002 0x82c4c08b2a800f) (w 0x1e405c88c88013 0x24118818b0116 0x82c5ff40098062 0x2421881c70116)) (q (w 0x2600280410006 0x4002801f0081 0x12dc01086dc8017 0x24072805d0016) (w 0x40208003000e 0x16544644001800a 0x1602985ca8007 0x2003c3570001))) (q (q (w 0x2340004009812e 0x3604980008017 0x2008c1930001 0x13540004013923e) (w 0x6e0c38000802b 0x200fc4e70001 0xe7400040218232 0x240c15887a68003)) (q (w 0xc3004023807a 0x961f680fa8007 0x51407c809d0221 0x8403f801d0002) (w 0x2ac319801d0102 0xa601080f8804f 0x18cc095809d0689 0xfb421b402b8156)))))))) (q (q (q (q (w 0x20b43ed870f005b 0xa4005802b0ffa 0x8400e803b0c56 0x403f828f0012) (w 0x1f3c15e80188053 0xa440287f1100e 0xa3c0048021003a 0x24013401980fe)) (q (w 0x2552013c021051e 0xf4011880d0016 0x6603f8019004e 0x1c9a000c001001d) (w 0x3400d801302aa 0xec31585470646 0x1fc050800b12c6 0x640008009051e))) (q (q (w 0x1f2c01687008033 0x1bfa00dc7e90fbe 0x60c19f87cd004a 0x1fc01d862b0036) (w 0x3400180f7002a 0xe14780210016 0x8bc23e854b04b5 0x7c22a886f06c6)) (q (w 0x1fc422f8807031e 0x1fc3f08805057a 0xa3c001880b0f9e 0x3c00c80210012) (w 0x1712001c0190192 0x34005801316de 0xec3158323001f 0x56010801d0012)))) (q (q (q (w 0x1c0b080310abd 0x54002837f12c6 0x84001807f08be 0xa3c006800b0012) (w 0x1fc22f8004800f 0xb7408980a4800b 0x75c307807100de 0xec49d80a30376)) (q (w 0x1fc1b1822f100e 0x1fc439888010eea 0x5640287cf057a 0xee400280110485) (w 0x24003828f002a 0xe0018021003a 0x2c4b1807f03d5 0x24003828f0006))) (q (q (w 0xc07280de8007 0x282002c00d0016 0x20343e7807f02aa 0x2c00287050fe2) (w 0xc0008009051e 0xc8c00788a88003 0x34010803b0c56 0xc030801e8007)) (q (w 0x600080090042 0x17e421b82270549 0xc8c00986310e4e 0x34010801d0002) (w 0xa3c03f803b0c56 0x400680168003 0x10e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h56 h59 h61 h75 h79 h80 h95 h97 h108 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4133,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1425,Z2345,Z3642⟩,⟨(R (R Z612 u75 75) u80 80),Z1617,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u18 Z971 18),Z1886,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨Z1256,(R Z2114 u97 97),(R Z3229 u128 128),Z4048⟩⟩,⟨⟨⟨Z175,Z4152,Z175,Z175⟩,Z1446,Z2374,Z3726⟩,⟨(R u77 Z703 77),(R u34 (R u1 Z1668 1) 34),Z2682,Z3881⟩,⟨Z1043,(R u98 Z1948 98),Z2969,Z3988⟩,⟨(R u18 Z1296 18),Z2172,Z3318,Z4067⟩⟩,⟨⟨Z353,Z1507,Z2450,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R u56 Z2755 56),Z3908⟩,⟨(R u82 Z1107 82),Z2020,Z3013,Z4012⟩,⟨Z1342,Z2228,Z3493,Z4091⟩⟩,⟨⟨Z472,Z1535,(R Z2538 u97 97),Z3823⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R u127 (R u119 Z2850 119) 127),Z3928⟩,⟨(R u56 Z1201 56),Z2074,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4029 u23 23)⟩,⟨Z1395,(R u77 Z2309 77),Z3596,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4138,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1429,Z2356,Z3682⟩,⟨(R (R Z617 u80 80) u108 108),Z1629,(R u119 Z2626 119),Z3860⟩,⟨(R u18 Z983 18),Z1905,Z2946,Z3955⟩,⟨Z1265,(R u34 Z2122 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4053⟩⟩,⟨⟨⟨Z187,Z4157,Z187,Z187⟩,(R Z1469 u61 61),Z2378,Z3738⟩,⟨Z788,(R u98 Z1736 98),Z2706,Z3885⟩,⟨Z1058,(R (R Z1982 u7 7) u55 55),Z2978,Z3995⟩,⟨(R u18 Z1306 18),(R Z2193 u59 59),Z3328,Z4071⟩⟩,⟨⟨Z406,Z1512,Z2460,Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R u56 Z2767 56),Z3912⟩,⟨(R u82 Z1120 82),(R u56 Z2030 56),Z3071,Z4016⟩,⟨Z1355,Z2232,Z3500,Z4101⟩⟩,⟨⟨Z516,Z1540,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z926,(R u98 Z1837 98),(R u56 Z2871 56),Z3933⟩,⟨Z1216,Z2083,Z3177,Z4034⟩,⟨Z1401,Z2331,Z3615,Z4119⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),Z4142,(R Z113 u7 7),(R Z113 u7 7)⟩,Z1436,Z2361,Z3688⟩,⟨(R u77 Z650 77),Z1643,Z2647,Z3866⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z1277,(R u34 Z2134 34),(R u63 Z3268 63),Z4057⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),Z4165,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,(R u77 Z1481 77),(R u63 Z2388 63),Z3756⟩,⟨Z792,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3898⟩,⟨Z1076,(R u119 (R u71 Z1994 71) 119),Z2991,Z3999⟩,⟨(R u82 Z1322 82),(R (R (R Z2218 u75 75) u108 108) u111 111),Z3341,Z4076⟩⟩,⟨⟨(R u1 Z426 1),Z1519,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,Z2788,Z3917⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2046,Z3091,(R Z4020 u23 23)⟩,⟨Z1369,Z2242,Z3553,Z4106⟩⟩,⟨⟨Z532,Z1546,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨Z948,Z1854,(R u56 (R Z2880 u55 55) 56),Z3938⟩,⟨(R Z1232 u120 120),Z2091,(R Z3200 u61 61),Z4039⟩,⟨Z1407,Z2336,Z3619,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1440,Z2368,Z3719⟩,⟨(R u77 (R Z669 u69 69) 77),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u56 Z2664 56),Z3875⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3984⟩,⟨Z1286,(R u98 Z2160 98),(R u63 (R u56 Z3272 56) 63),Z4062⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1502,(R u63 Z2399 63),Z3761⟩,⟨Z796,Z1752,(R u119 Z2738 119),Z3902⟩,⟨(R u18 Z1087 18),(R u56 Z2014 56),Z2997,Z4006⟩,⟨(R u82 Z1329 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3469,Z4081⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1528,Z2512,Z3806⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3923⟩,⟨Z1182,Z2064,(R Z3096 u59 59),(R Z4025 u23 23)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z2297 u61 61),Z3579,Z4111⟩⟩,⟨⟨Z572,(R u63 Z1560 63),Z2597,Z3840⟩,⟨Z961,Z1868,Z2912,Z3944⟩,⟨Z1239,Z2103,(R (R Z3224 u125 125) u128 128),Z4043⟩,⟨Z1414,Z2341,Z3635,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1426,Z2348,Z3644⟩,⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z1620,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u18 Z972 18),Z1892,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨Z1259,(R Z2115 u97 97),(R u63 Z3235 63),Z4049⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,Z1447,Z2375,Z3733⟩,⟨(R u77 Z704 77),(R u34 (R u1 Z1669 1) 34),Z2693,Z3882⟩,⟨(R Z1044 u23 23),Z1958,Z2971,Z3991⟩,⟨(R u18 Z1297 18),Z2174,Z3319,Z4068⟩⟩,⟨⟨(R u71 Z385 71),Z1508,Z2456,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R u56 Z2756 56),Z3909⟩,⟨(R u82 Z1109 82),(R u56 Z2021 56),Z3015,Z4013⟩,⟨Z1343,Z2229,Z3495,Z4093⟩⟩,⟨⟨Z486,Z1536,(R Z2539 u97 97),Z3826⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R u127 (R u119 Z2852 119) 127),Z3929⟩,⟨(R u56 Z1202 56),Z2076,(R (R Z3121 u108 108) u123 123),(R Z4031 u23 23)⟩,⟨Z1398,(R (R Z2323 u111 111) u125 125),Z3601,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1430,Z2357,Z3683⟩,⟨(R u79 (R u77 Z645 77) 79),Z1630,(R u119 Z2632 119),Z3861⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2947,Z3956⟩,⟨Z1268,(R u34 Z2125 34),(R u63 Z3265 63),Z4054⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4159,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1470 u13 13) u61 61),Z2379,Z3739⟩,⟨Z789,(R u98 Z1737 98),Z2710,Z3886⟩,⟨Z1064,(R (R Z1983 u7 7) u55 55),Z2981,Z3996⟩,⟨Z1311,(R Z2195 u59 59),Z3333,Z4072⟩⟩,⟨⟨(R u1 Z414 1),Z1513,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,(R u56 Z2768 56),Z3913⟩,⟨Z1126,(R u56 Z2031 56),Z3085,(R Z4017 u23 23)⟩,⟨(R Z1363 u59 59),Z2233,Z3505,Z4103⟩⟩,⟨⟨Z521,Z1541,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z937,(R u98 Z1838 98),(R u56 Z2872 56),Z3934⟩,⟨Z1222,Z2086,Z3194,Z4035⟩,⟨Z1403,Z2332,Z3616,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1437,Z2363,Z3697⟩,⟨(R u79 (R u77 Z656 77) 79),(R (R Z1654 u95 95) u128 128),(R u56 Z2652 56),Z3868⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨Z1280,(R u98 Z2148 98),(R u63 (R u56 Z3269 56) 63),Z4058⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4166,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3758⟩,⟨Z793,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3899⟩,⟨(R u18 Z1077 18),(R u119 Z1996 119),Z2992,Z4000⟩,⟨(R u82 Z1323 82),(R (R (R (R Z2219 u75 75) u108 108) u111 111) u123 123),Z3349,Z4077⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1520,Z2488,Z3800⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2789,Z3918⟩,⟨(R u119 Z1168 119),Z2052,(R Z3092 u59 59),(R Z4022 u23 23)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2247,Z3564,Z4107⟩⟩,⟨⟨Z565,Z1547,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z951,Z1855,(R u56 (R Z2881 u55 55) 56),Z3939⟩,⟨(R Z1233 u120 120),Z2093,(R Z3201 u61 61),Z4040⟩,⟨Z1410,Z2337,Z3620,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1441,Z2369,Z3721⟩,⟨Z671,(R (R Z1658 u80 80) u128 128),(R u56 Z2665 56),Z3876⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z2965,Z3985⟩,⟨Z1288,(R u98 Z2161 98),(R u63 (R u56 Z3273 56) 63),Z4063⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1503,Z2435,Z3762⟩,⟨Z797,Z1754,(R u119 Z2739 119),Z3903⟩,⟨(R u18 Z1089 18),Z2016,Z2998,Z4007⟩,⟨(R u82 Z1331 82),Z2224,Z3473,Z4083⟩⟩,⟨⟨(R u65 Z452 65),Z1529,Z2513,Z3808⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),(R u127 (R u119 Z2846 119) 127),Z3924⟩,⟨(R u56 Z1197 56),Z2065,Z3112,(R Z4026 u23 23)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2299 u13 13) u61 61),Z3589,Z4112⟩⟩,⟨⟨Z584,(R u63 Z1566 63),Z2598,Z3841⟩,⟨Z963,Z1872,Z2920,Z3945⟩,⟨Z1241,Z2106,(R (R Z3225 u125 125) u128 128),Z4044⟩,⟨Z1421,Z2342,Z3637,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1427,Z2349,Z3661⟩,⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z1623,(R u119 Z2621 119),Z3858⟩,⟨(R u18 Z974 18),(R (R Z1900 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨Z1262,Z2117,(R u63 Z3236 63),Z4050⟩⟩,⟨⟨⟨Z184,Z4155,Z184,Z184⟩,Z1449,Z2376,Z3735⟩,⟨(R u77 Z707 77),(R u34 (R Z1729 u2 2) 34),(R Z2696 u120 120),Z3883⟩,⟨(R Z1046 u23 23),Z1959,Z2972,Z3993⟩,⟨(R u18 Z1299 18),Z2179,Z3325,Z4069⟩⟩,⟨⟨(R u71 Z386 71),Z1509,Z2458,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R u56 Z2757 56),Z3910⟩,⟨(R u82 Z1113 82),(R u56 Z2025 56),Z3016,Z4014⟩,⟨Z1344,Z2230,Z3496,Z4097⟩⟩,⟨⟨(R Z509 u66 66),Z1538,Z2541,Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R u119 Z2855 119) u120 120),Z3930⟩,⟨Z1210,Z2077,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4032 u23 23)⟩,⟨Z1399,Z2329,Z3613,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1432,Z2358,Z3684⟩,⟨(R u79 (R u77 Z647 77) 79),Z1631,(R u119 Z2633 119),Z3862⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2948,Z3958⟩,⟨Z1273,(R u34 Z2128 34),(R u63 (R u56 Z3266 56) 63),Z4055⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1471 u13 13) u61 61),Z2380,Z3741⟩,⟨Z790,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R Z1070 u69 69),(R (R Z1984 u7 7) u55 55),Z2989,Z3997⟩,⟨(R u82 Z1316 82),(R Z2196 u59 59),Z3335,Z4073⟩⟩,⟨⟨(R u1 Z420 1),Z1515,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,Z2778,Z3915⟩,⟨Z1156,Z2039,Z3086,(R Z4018 u23 23)⟩,⟨(R Z1364 u59 59),Z2235,Z3517,Z4104⟩⟩,⟨⟨Z522,Z1542,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨(R Z938 u23 23),(R Z1850 u108 108),(R u56 Z2875 56),Z3935⟩,⟨Z1225,Z2088,(R Z3198 u61 61),Z4036⟩,⟨Z1404,Z2333,Z3617,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1438,Z2365,Z3716⟩,⟨(R u79 (R u77 Z657 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u56 Z2653 56),Z3873⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R Z2962 u123 123),(R Z3982 u23 23)⟩,⟨Z1282,(R u98 Z2151 98),(R u63 Z3270 63),Z4059⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),Z4167,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,Z1500,(R u63 Z2394 63),Z3759⟩,⟨Z794,Z1746,(R u119 Z2727 119),(R Z3900 u23 23)⟩,⟨(R u18 Z1081 18),Z2011,Z2994,Z4002⟩,⟨(R u82 Z1325 82),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3439,Z4078⟩⟩,⟨⟨(R u65 Z440 65),Z1521,Z2499,Z3801⟩,⟨(R u82 Z902 82),Z1799,Z2799,Z3921⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2055,(R Z3093 u59 59),(R Z4023 u23 23)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2276,Z3574,Z4108⟩⟩,⟨⟨Z569,Z1551,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z952,Z1866,(R u56 (R Z2883 u55 55) 56),Z3942⟩,⟨Z1235,Z2096,Z3220,Z4041⟩,⟨Z1412,Z2338,Z3632,Z4126⟩⟩⟩,⟨⟨⟨⟨Z146,Z4150,Z146,Z146⟩,Z1442,Z2370,Z3722⟩,⟨(R Z694 u13 13),(R u34 (R u1 Z1663 1) 34),Z2671,Z3877⟩,⟨Z1023,(R u98 Z1943 98),Z2966,Z3986⟩,⟨(R u18 Z1290 18),(R u98 Z2163 98),(R u63 Z3274 63),Z4064⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1504,Z2446,Z3763⟩,⟨(R Z799 u15 15),Z1763,(R Z2751 u125 125),Z3906⟩,⟨(R u18 Z1094 18),(R u56 Z2017 56),Z3003,Z4008⟩,⟨(R u82 Z1332 82),Z2226,Z3488,Z4085⟩⟩,⟨⟨Z460,Z1530,Z2525,Z3810⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u127 (R u119 Z2847 119) 127),Z3925⟩,⟨Z1199,Z2067,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4027 u23 23)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2300 u13 13) u61 61),Z3591,Z4113⟩⟩,⟨⟨Z588,Z1606,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z966,Z1874,Z2921,Z3946⟩,⟨Z1242,Z2109,(R (R Z3226 u125 125) u128 128),Z4045⟩,⟨Z1423,Z2343,Z3639,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1428,Z2354,Z3680⟩,⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z1628,Z2623,Z3859⟩,⟨(R u18 Z981 18),(R (R Z1901 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨Z1264,(R u34 Z2119 34),(R u63 Z3246 63),Z4051⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z1452,Z2377,Z3737⟩,⟨(R Z723 u80 80),(R u98 Z1735 98),Z2700,Z3884⟩,⟨Z1051,(R Z1979 u55 55),Z2977,Z3994⟩,⟨(R u18 Z1303 18),(R Z2191 u59 59),Z3327,Z4070⟩⟩,⟨⟨Z398,Z1510,Z2459,Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z2762,Z3911⟩,⟨(R u82 Z1115 82),(R u56 Z2028 56),Z3017,Z4015⟩,⟨Z1353,Z2231,Z3498,Z4099⟩⟩,⟨⟨(R Z510 u66 66),Z1539,(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z917,(R u98 Z1829 98),(R u56 Z2870 56),Z3931⟩,⟨Z1213,Z2080,(R (R Z3123 u108 108) u128 128),(R Z4033 u23 23)⟩,⟨Z1400,Z2330,Z3614,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1433,Z2359,Z3686⟩,⟨(R u79 (R u77 Z648 77) 79),Z1632,(R Z2644 u123 123),Z3863⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z1274,(R u34 Z2131 34),(R u63 Z3267 63),Z4056⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4161,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u77 Z1479 77),(R u63 Z2385 63),Z3745⟩,⟨Z791,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R Z1072 u69 69),(R u119 Z1990 119),Z2990,Z3998⟩,⟨(R u82 Z1319 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3339,Z4074⟩⟩,⟨⟨(R u1 Z421 1),Z1516,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,Z2787,Z3916⟩,⟨(R u119 Z1162 119),Z2042,Z3087,(R Z4019 u23 23)⟩,⟨(R Z1366 u59 59),Z2240,Z3521,Z4105⟩⟩,⟨⟨Z528,Z1545,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R Z940 u23 23),Z1852,(R u56 Z2878 56),Z3937⟩,⟨(R Z1231 u120 120),Z2089,(R Z3199 u61 61),Z4038⟩,⟨Z1406,Z2335,Z3618,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1439,Z2367,Z3718⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u56 Z2654 56),Z3874⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z2963 u125 125),Z3983⟩,⟨Z1285,(R u98 Z2152 98),(R u63 Z3271 63),Z4060⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1501,(R u63 Z2396 63),Z3760⟩,⟨Z795,Z1751,(R u119 Z2729 119),Z3901⟩,⟨(R u18 Z1082 18),Z2013,Z2995,Z4005⟩,⟨(R u82 Z1328 82),(R (R (R (R Z2221 u75 75) u108 108) u111 111) u123 123),Z3458,Z4079⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1527,Z2511,Z3803⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R Z2802 u120 120),(R Z3922 u23 23)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z2060 u120 120),(R Z3094 u59 59),(R Z4024 u23 23)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2281,Z3575,Z4109⟩⟩,⟨⟨Z571,(R u63 Z1557 63),Z2594,Z3839⟩,⟨Z960,Z1867,(R u56 (R Z2884 u55 55) 56),(R Z3943 u23 23)⟩,⟨Z1236,Z2102,Z3222,Z4042⟩,⟨Z1413,Z2339,Z3633,Z4127⟩⟩⟩,⟨⟨⟨⟨Z159,Z4151,Z159,Z159⟩,Z1444,Z2371,Z3724⟩,⟨(R Z695 u13 13),(R u34 (R u1 Z1666 1) 34),Z2681,Z3880⟩,⟨Z1032,(R u98 Z1944 98),Z2968,Z3987⟩,⟨(R u18 Z1293 18),Z2170,Z3317,Z4065⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z1506,Z2448,Z3764⟩,⟨(R Z802 u15 15),Z1764,Z2753,Z3907⟩,⟨(R u82 Z1103 82),(R u56 Z2019 56),Z3004,Z4011⟩,⟨Z1341,Z2227,Z3489,Z4088⟩⟩,⟨⟨Z469,Z1533,(R Z2537 u97 97),Z3813⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R u127 (R u119 Z2849 119) 127),Z3926⟩,⟨(R u56 Z1200 56),Z2070,(R (R Z3119 u123 123) u128 128),(R Z4028 u23 23)⟩,⟨Z1394,(R (R Z2302 u13 13) u61 61),Z3593,Z4114⟩⟩,⟨⟨Z590,Z1611,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z970,Z1880,Z2922,Z3949⟩,⟨Z1248,(R Z2112 u97 97),(R (R Z3227 u125 125) u128 128),Z4047⟩,⟨Z1424,Z2344,Z3641,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
