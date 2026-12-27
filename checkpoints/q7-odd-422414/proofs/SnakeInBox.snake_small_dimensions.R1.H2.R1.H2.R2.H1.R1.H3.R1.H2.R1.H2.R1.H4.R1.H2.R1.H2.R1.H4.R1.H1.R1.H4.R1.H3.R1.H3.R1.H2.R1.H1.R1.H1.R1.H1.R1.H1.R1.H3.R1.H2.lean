import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (lf 56628540137479) (lf 15638012041) (lf 68726792233005)) (node (node (lf 87420906365067) (lf 136349911810076) (lf 87420906365067) (lf 87420906365067)) (lf 35737416572945) (lf 6510223377) (lf 13872528070710125199448)) (node (node (lf 819742003801809042) (lf 136351656640566) (lf 819742003801809042) (lf 819742003801809042)) (lf 66524279136281) (lf 66526426865689) (lf 3178789)) (node (lf 10551960966121102983182) (lf 9298023808194401697948) (lf 106994141370980030466244642) (lf 3244369))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 120410282221707) (lf 1657395038596497456)) (node (node (lf 114908697043081) (lf 136350046027806) (lf 114908697043081) (lf 114908697043081)) (lf 32439284424723) (lf 7718264915) (lf 14020102025498287898684)) (node (node (lf 828750302635262088) (lf 12885729344) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288604825) (lf 14698496154) (lf 3244337)) (node (lf 53328528793617) (lf 35738221944865) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 136349106503696) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 7315496973) (lf 134156727894194)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 6241853525) (lf 1056865)) (node (node (lf 85232590957988797898440714) (lf 133054732320846) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12685107355) (lf 105180088500219139439820828) (lf 3440955)) (node (lf 123708011454623) (lf 11953940565911115726914) (lf 8121032777) (lf 3342691))) (node (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 114912858300615) (lf 136905641320661)) (node (node (lf 1237015) (lf 1425509) (lf 1237015) (lf 1237015)) (lf 31339772796951) (lf 5570617367) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 15435874405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 53332555735073) (lf 3227973)) (node (lf 417827) (lf 113812943986823) (lf 130307900137643) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 58829174317131) (lf 130307900154029)) (node (node (lf 113809185431687) (lf 11678236702) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783085) (lf 123709085573321) (lf 136905641238713)) (node (node (lf 31338296188951) (lf 119859250413626) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023593) (lf 103972048137830297449857048) (lf 3309861)) (node (lf 10805829775) (lf 1581231) (lf 133056612294818) (lf 3359063))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 12416524455) (lf 129207314768011) (lf 64329148555315)) (node (node (lf 7674638247921714299016) (lf 12214255651) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031301390908245950482) (lf 102158438020455122562727954) (lf 16980476092)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 7084382990303170461848) (lf 53332555817037) (lf 3309875)) (node (lf 53328528777241) (lf 11806492703664571285536) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 1138699) (lf 10200834072) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 15906513101) (lf 68727597867123)) (node (node (lf 12013723795) (lf 16241680498) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 16443416787) (lf 3187075)) (node (node (lf 120407060603027) (lf 14630559834) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 794719) (lf 3277117)) (node (lf 106113677893777) (lf 14228750536) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 13624500363) (lf 11678220316) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 114363102445710) (lf 134706483601589)) (node (node (lf 2080579607) (lf 16644423800) (lf 2080579607) (lf 2080579607)) (lf 1396146674501730326) (lf 1540282755513368598) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 16912449637) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 95507501207548606221221916) (lf 106390194929471084095471648) (lf 3162439)) (node (lf 1466531) (lf 126457260597382) (lf 129758144315562) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 58829174300683) (lf 138554371571884)) (node (node (lf 113811198697611) (lf 10603749406) (lf 113811198697611) (lf 113811198697611)) (lf 106114751766673) (lf 123709085524113) (lf 136905574121656)) (node (node (lf 101715631349911) (lf 128655343566906) (lf 101715631349911) (lf 101715631349911)) (lf 94300641436780481642561560) (lf 12765570287955625001034) (lf 3227943)) (node (lf 18144022470681) (lf 1532063) (lf 958565) (lf 3490135))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 1679437) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 133605361344659) (lf 25636634718)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487963) (lf 68725718605901) (lf 3408183)) (node (lf 53330676293657) (lf 106115557171361) (lf 127558852591782) (lf 3473761))) (node (node (node (lf 5033287691) (lf 105563317338136) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 44535523139655) (lf 68727329415221)) (node (node (lf 14161436819) (lf 16912769148) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 6376071251) (lf 3285391)) (node (node (lf 120407194820747) (lf 136354072559706) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026805) (lf 6376087631) (lf 3408193)) (node (lf 123705863905425) (lf 6912811079) (lf 1925227) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 10469531676) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702699) (lf 5436465229) (lf 1117027414004367540)) (node (node (lf 3691175955) (lf 12214362166) (lf 3691175955) (lf 3691175955)) (lf 828762948696850582) (lf 5973385241) (lf 3375389)) (node (node (lf 846763051944411276) (lf 138553901154406) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100906021021) (lf 1843360) (lf 3244363)) (node (lf 1417379) (lf 7047028807) (lf 8389501035) (lf 3506547)))) (node (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 99740291233316286277107722) (lf 7047094321)) (node (node (lf 113811198828687) (lf 10604027934) (lf 113811198828687) (lf 113811198828687)) (lf 32439284441139) (lf 1728595) (lf 68727329235005)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614297241) (lf 120410684874907) (lf 3244331)) (node (lf 18144022437905) (lf 864793395251757214) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 6241787981) (lf 134706483716275)) (node (node (lf 3422740499) (lf 14631067738) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 1744981) (lf 8658067521)) (node (node (lf 50031738740763) (lf 123159127523406) (lf 50031738740763) (lf 50031738740763)) (lf 1414163272303001626) (lf 68725987057741) (lf 3211577)) (node (lf 123705863954589) (lf 680003) (lf 7047274569) (lf 3162467))) (node (node (node (lf 10403029131) (lf 10201374744) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 12322848423588720623686) (lf 112434528969722038816768052)) (node (node (lf 86321931657363) (lf 1425475) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 6376071191) (lf 3416479)) (node (node (lf 6862900449933387776138) (lf 128657893703776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860085) (lf 6375989279) (lf 3522881)) (node (lf 8265006124671624773776) (lf 56630151012359) (lf 1630362445917470762) (lf 3342701))) (node (node (node (lf 43432789811215) (lf 10469810204) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 6510223439) (lf 66528306077785)) (node (node (lf 3691175943) (lf 12214640694) (lf 3691175943) (lf 3691175943)) (lf 35737953558569) (lf 8120901705) (lf 3440927)) (node (node (lf 18144022454287) (lf 138554706460786) (lf 18144022454287) (lf 18144022454287)) (lf 139101174472861) (lf 1859683) (lf 3440975)) (node (lf 1482925) (lf 14027399367) (lf 68726792478765) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (lf 10846928731713944436742) (lf 1044949476249747592) (lf 110016824868412175078228012)) (node (node (lf 113809185431691) (lf 138548935098396) (lf 113809185431691) (lf 113809185431691)) (lf 4362477609) (lf 101553310987325458780586000) (lf 13872528070710125199416)) (node (node (lf 819742003801809030) (lf 138550679928886) (lf 819742003801809030) (lf 819742003801809030)) (lf 35737953542169) (lf 66526963769417) (lf 3195173)) (node (lf 10551960966121102950414) (lf 9298023808194401632412) (lf 133606435250403) (lf 3162451))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 3288670217) (lf 129207314800843) (lf 13577380158383141290032)) (node (node (lf 114910844690577) (lf 138549069316126) (lf 114910844690577) (lf 114910844690577)) (lf 63225878470707) (lf 6107586579) (lf 16980541676)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 120410617757850) (lf 3326257)) (node (lf 53330676293663) (lf 35737953509409) (lf 128108608643271) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 138548129792016) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 14027432139) (lf 134156727763122)) (node (node (lf 12013707411) (lf 15704342563) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 7852466261) (lf 1056833)) (node (node (lf 87421711769747) (lf 136353267253326) (lf 87421711769747) (lf 87421711769747)) (lf 103916399648939) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 88521223381137) (lf 1679561) (lf 8121032745) (lf 3359079))) (node (node (node (lf 13624270987) (lf 138548666662936) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 17044108140563) (lf 15436464230) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 1540282755513466950) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 15704342629) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 53332287299617) (lf 3260741)) (node (lf 811043) (lf 127007083520135) (lf 129758144512202) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 58829979623499) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 100066161770526) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 114912858284177) (lf 16712106216)) (node (node (lf 48932092846103) (lf 123157785346106) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 1794139) (lf 3326245)) (node (lf 10671579279) (lf 1581215) (lf 827491) (lf 3408215))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 981897982156300426) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 12215148598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031319405306755432466) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 9150449853405433594024) (lf 68725987057755) (lf 3326259)) (node (lf 35736342732817) (lf 11806492703664302850080) (lf 127558852821190) (lf 3375457))) (node (node (node (lf 1006739467) (lf 11678187544) (lf 1006739467) (lf 1006739467)) (lf 6862972516324592599178) (lf 15906480269) (lf 66528306159701)) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 14295916693) (lf 3195139)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 12550758555) (lf 6510338127) (lf 3326269)) (node (lf 123705863938193) (lf 1630279) (lf 136904835670185) (lf 3506535))) (node (node (node (lf 86321394720907) (lf 100066027552796) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 113813011087502) (lf 139104933028053)) (node (node (lf 3691192343) (lf 16912859260) (lf 3691192343) (lf 3691192343)) (lf 1396146124410372118) (lf 1540282755110715414) (lf 3522841)) (node (node (lf 720662262378037388) (lf 128658296356966) (lf 720662262378037388) (lf 720662262378037388)) (lf 95509714816837451367415836) (lf 106390194929471083827036192) (lf 3211591)) (node (lf 1859747) (lf 1646665) (lf 1062978719843958954) (lf 3359091)))) (node (node (node (node (lf 89070240874630) (lf 3416479) (lf 89070240874630) (lf 89070240874630)) (lf 127005875298439) (lf 58829979607051) (lf 7315726417)) (node (node (lf 96217938911367) (lf 113260301500446) (lf 96217938911367) (lf 96217938911367)) (lf 106114751733905) (lf 1008921229322191048) (lf 16712007864)) (node (node (lf 101715631349909) (lf 133053390143546) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3309863)) (node (lf 18144022470673) (lf 1499311) (lf 1892455) (lf 3539287))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 5436448843) (lf 1666395641519685682)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 133603213631667) (lf 119860996235410) (lf 8658067577)) (node (node (lf 50029859659795) (lf 16643981379) (lf 50029859659795) (lf 50029859659795)) (lf 32439015923739) (lf 68725718605853) (lf 3424567)) (node (lf 53330676293649) (lf 869298094524989600) (lf 127008761233574) (lf 3490145))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 44535523139599) (lf 68727597867093)) (node (node (lf 15944596496403) (lf 12215238710) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 5973368903) (lf 3293443)) (node (node (lf 120409073901723) (lf 138553095848026) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026797) (lf 6376087583) (lf 3440961)) (node (lf 123708011454617) (lf 56629748359175) (lf 59930565173323) (lf 3457387))) (node (node (node (lf 1171471) (lf 113260167282716) (lf 1171471) (lf 1171471)) (lf 11745452199) (lf 53331750412361) (lf 1135041812513849524)) (node (node (lf 30238650327047) (lf 113261912113206) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 6510288969) (lf 3490077)) (node (node (lf 846764701413179532) (lf 136355146301546) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115557138589) (lf 15101198496) (lf 3342667)) (node (lf 1482915) (lf 5973352521) (lf 7315742797) (lf 3539315)))) (node (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 120410416455883) (lf 1657395038865129552)) (node (node (lf 1187857) (lf 126454441230366) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 6107603027) (lf 14020102025498824900700)) (node (node (lf 828750302635278484) (lf 113262583201856) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288703129) (lf 14698561738) (lf 3309867)) (node (lf 35736342749209) (lf 1581121) (lf 1612345848116297798) (lf 3391835))) (node (node (node (lf 40133852274697) (lf 126453501706256) (lf 40133852274697) (lf 40133852274697)) (lf 10994520700901422022666) (lf 7315529805) (lf 134706483585203)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 5973385299) (lf 1056889)) (node (node (lf 50031738707987) (lf 13825253454) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272302936090) (lf 53332555702301) (lf 3277113)) (node (lf 123705863954585) (lf 811075) (lf 7047274537) (lf 3228003))) (node (node (node (lf 11476770955) (lf 126454038577176) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 12322848423588720623630) (lf 112434676543674628493180980)) (node (node (lf 117108525670547) (lf 13825851470) (lf 117108525670547) (lf 117108525670547)) (lf 16443154581) (lf 5973270551) (lf 3449251)) (node (node (lf 1286173) (lf 133055940280416) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 1843297) (lf 3547567)) (node (lf 1335331) (lf 6912794631) (lf 1630362445917274154) (lf 3285391))) (node (node (node (lf 43432789794827) (lf 126454307012636) (lf 43432789794827) (lf 43432789794827)) (lf 35737416605713) (lf 5436465169) (lf 66528306077753)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558553) (lf 5973286937) (lf 3473695)) (node (node (lf 18144022421519) (lf 138555109113976) (lf 18144022421519) (lf 18144022421519)) (lf 139100905971869) (lf 63229100089443) (lf 3457359)) (node (lf 98967590600866) (lf 15638012103) (lf 8389501005) (lf 3309941))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3449251) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10847144904496058220550) (lf 1663051) (lf 139104127639757)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 4362477585) (lf 123709085573325) (lf 13872528070710125068344)) (node (node (lf 819742003734659206) (lf 105565599039546) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524816023605) (lf 66526963769369) (lf 3227941)) (node (lf 10551960965571011592206) (lf 1581243) (lf 128658297348258) (lf 3277139))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 7046832169) (lf 120410416439435) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 1425443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610002451) (lf 7718199315) (lf 139104597409980)) (node (node (lf 17044376608787) (lf 128655746220096) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184537) (lf 120410617757850) (lf 3162419)) (node (lf 18143888220177) (lf 11806492703664571351088) (lf 128108608643239) (lf 3277149))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 15906480331) (lf 133605831098546)) (node (node (lf 14161191059) (lf 15704809578) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 7852499029) (lf 8657838145)) (node (node (lf 87421711769739) (lf 138552290541646) (lf 87421711769739) (lf 87421711769739)) (lf 103916399648923) (lf 105181121531399715324264476) (lf 3522875)) (node (lf 106113677893785) (lf 1745097) (lf 108807751456828358694338600) (lf 3408231))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 936862535504150670) (lf 139104664576213)) (node (node (lf 1677910035) (lf 15704899690) (lf 1677910035) (lf 1677910035)) (lf 1396146674501828646) (lf 12617996333166321254422) (lf 3244303)) (node (node (lf 103914654638235) (lf 16241279077) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 106390194929471084095537232) (lf 3293509)) (node (lf 1368227) (lf 127007486173319) (lf 129758144512170) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 58829979639883) (lf 138554371817676)) (node (node (lf 113811198713999) (lf 102265185058846) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 123709085573265) (lf 136905574121656)) (node (node (lf 84628054252200188107210772) (lf 12483076154) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 51133398278219) (lf 3162407)) (node (lf 720663361889681550) (lf 1532087) (lf 860261) (lf 3424599))) (node (node (node (lf 11208351879) (lf 11678122000) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 1053955576194228362) (lf 63228563054643)) (node (node (lf 7674638256168252850312) (lf 12482723875) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133602945179827) (lf 120410819158163) (lf 139104597409980)) (node (node (lf 50029725442067) (lf 15033172035) (lf 50029725442067) (lf 50029725442067)) (lf 1531963) (lf 53332555816989) (lf 3391797)) (node (lf 53330676293661) (lf 12953559201) (lf 127558852821158) (lf 3408225))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 8633913991695816810658) (lf 1062963875027697804) (lf 66528306159669)) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 16443416725) (lf 3227907)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 6510338079) (lf 3350935)) (node (lf 123708011454621) (lf 5302198343) (lf 128108541313192) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 102265050841116) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 1712209) (lf 139104933028021)) (node (node (lf 30238650327059) (lf 102266795671606) (lf 30238650327059) (lf 30238650327059)) (lf 12416639155) (lf 6510288981) (lf 3244315)) (node (node (lf 846764701413228692) (lf 133056342933606) (lf 846764701413228692) (lf 846764701413228692)) (lf 139101174472891) (lf 1843408) (lf 3342663)) (node (lf 368681) (lf 5436416071) (lf 129207784521898) (lf 3391859)))) (node (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 7315726385)) (node (node (lf 113810124955783) (lf 119857371365406) (lf 113810124955783) (lf 113810124955783)) (lf 864788446778294416) (lf 941365585509941392) (lf 2072701)) (node (node (lf 101715094446217) (lf 136351925076026) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184567) (lf 12765570287955624935450) (lf 3326247)) (node (lf 35736342749213) (lf 1499295) (lf 57731273482311) (lf 3211609))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 6241755211) (lf 1666395090623021106)) (node (node (lf 1812111379) (lf 13825064995) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 133055135768722) (lf 1056893)) (node (node (lf 32437673615371) (lf 16912449603) (lf 32437673615371) (lf 32437673615371)) (lf 11584825526706189451290) (lf 68725987057749) (lf 3506487)) (node (lf 88521357631641) (lf 581699) (lf 1908841) (lf 3514795))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 44535523106831) (lf 68727597867061)) (node (node (lf 46732801122323) (lf 12483674170) (lf 46732801122323) (lf 46732801122323)) (lf 12685090997) (lf 5973368855) (lf 3326211)) (node (node (lf 120409073868947) (lf 15033213024) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 778319) (lf 3473729)) (node (lf 123708011454609) (lf 6912860231) (lf 59930565173291) (lf 3539307))) (node (node (node (lf 17043571204107) (lf 119857237147676) (lf 17043571204107) (lf 17043571204107)) (lf 11745419407) (lf 5436465225) (lf 1135043461982617780)) (node (node (lf 2080563207) (lf 119858981978166) (lf 2080563207) (lf 2080563207)) (lf 35737953558581) (lf 8120967257) (lf 3359007)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 15101198496) (lf 3359055)) (node (lf 1417385) (lf 7047094345) (lf 7315742765) (lf 3178869)))) (node (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 129206509478091) (lf 1657395038865129520)) (node (node (lf 79724190736521) (lf 128653464518686) (lf 79724190736521) (lf 79724190736521)) (lf 32439150206995) (lf 7718215763) (lf 14020102025498824900668)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184565) (lf 120410617757850) (lf 3326251)) (node (lf 53328528793625) (lf 35738222010417) (lf 1612345848116297766) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 128652524994576) (lf 84122371432583) (lf 84122371432583)) (lf 10994736873683535806474) (lf 5436448781) (lf 133605898215603)) (node (node (lf 3422773267) (lf 15033720928) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 6241820755) (lf 8658034785)) (node (node (lf 50031738707979) (lf 126457662455886) (lf 50031738707979) (lf 50031738707979)) (lf 1414162721943142426) (lf 68725987057693) (lf 3359035)) (node (lf 106113677910161) (lf 630857) (lf 66527500755017) (lf 3260771))) (node (node (node (lf 13624254603) (lf 128653061865496) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 12322848423588720590862) (lf 112434676557187076642734132)) (node (node (lf 99516339658901) (lf 14631157850) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 6376022087) (lf 3482023)) (node (node (lf 33537319477275) (lf 136354475212896) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860061) (lf 53332555800657) (lf 3178821)) (node (lf 319523) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 3375473))) (node (node (node (lf 43432789794823) (lf 128653330300956) (lf 43432789794823) (lf 43432789794823)) (lf 4362477613) (lf 6510223437) (lf 66528305946681)) (node (node (lf 87421443301511) (lf 128655075131446) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023607) (lf 8120901657) (lf 3490079)) (node (lf 17044242358287) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 1368103) (lf 13490512009) (lf 8389500973) (lf 3342709))))) (node (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 50033081294923) (lf 139104127639725)) (node (node (lf 96216999387271) (lf 10940039198) (lf 96216999387271) (lf 96216999387271)) (lf 11215908654132547092496) (lf 114912858316945) (lf 13872528070709319761976)) (node (node (lf 1253401) (lf 113262180548666) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 66526426767385) (lf 3260709)) (node (lf 10805829787) (lf 1581239) (lf 133056343859362) (lf 3342675))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 7046897705) (lf 129206509461643) (lf 64329148555347)) (node (node (lf 7674566190327676371080) (lf 1425571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878437907) (lf 63228026183699) (lf 16980541628)) (node (node (lf 17044376608779) (lf 133053792796736) (lf 17044376608779) (lf 17044376608779)) (lf 136901614182553) (lf 53332555817045) (lf 3277107)) (node (lf 35736342732825) (lf 11806492703664571351072) (lf 128108608413863) (lf 3342685))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 13758980237) (lf 2007157)) (node (node (lf 10403111059) (lf 16241279011) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 7852433429) (lf 3162371)) (node (node (lf 120407194837147) (lf 123159932829786) (lf 120407194837147) (lf 120407194837147)) (lf 12550824107) (lf 6510338139) (lf 3244349)) (node (lf 123705863938201) (lf 1745101) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 13624369291) (lf 10469269532) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 114363102478478) (lf 139104664576181)) (node (node (lf 30238650343447) (lf 16241770610) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828630) (lf 1540282755513466902) (lf 3375385)) (node (node (lf 103914386137229) (lf 16643981413) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311901) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 1400995) (lf 113263121064070) (lf 1062978719843958954) (lf 3506545)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (lf 127005875364007) (lf 50033081278475) (lf 130307833036972)) (node (node (lf 113810124955787) (lf 105563719991326) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783057) (lf 123709085556881) (lf 16712106168)) (node (node (lf 84628054252200188107210760) (lf 126456320278586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94298575369917379513745432) (lf 51133398212635) (lf 3211559)) (node (lf 1318945) (lf 1532079) (lf 893029) (lf 3473751))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 1053962173263995018) (lf 1666395641519816786)) (node (node (lf 7674638256168252833928) (lf 12483584058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213615283) (lf 133604958691475) (lf 1056863)) (node (node (lf 50031738724379) (lf 15704342595) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 68725718605909) (lf 3359031)) (node (lf 35736342700049) (lf 12953526433) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 1695823) (lf 68727329415253)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 134154714497172) (lf 3260675)) (node (node (lf 120407194820755) (lf 133055537627226) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 778331) (lf 3375425)) (node (lf 106113677861009) (lf 56630151028807) (lf 136355079848104) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 53331750412365) (lf 136905641074869)) (node (node (lf 2080563219) (lf 105565330604086) (lf 2080563219) (lf 2080563219)) (lf 12416639143) (lf 8120901717) (lf 3277083)) (node (node (lf 846764701413228684) (lf 136354877866086) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100906021037) (lf 15101198496) (lf 3162443)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 1941613) (lf 3424627)))) (node (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 7315529777)) (node (node (lf 113811198697607) (lf 123155906297886) (lf 113811198697607) (lf 113811198697607)) (lf 1466419) (lf 1008921229187940496) (lf 68727329366109)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 12765570287405265141786) (lf 3162411)) (node (lf 53328528793629) (lf 1433759) (lf 57731273482279) (lf 3342681))) (node (node (node (lf 7305658333200028598407) (lf 119856431841296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 7315497035) (lf 134706483716307)) (node (node (lf 1812127763) (lf 14630469667) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 133055538421906) (lf 8658067553)) (node (node (lf 50029859659787) (lf 119860592590926) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272303001642) (lf 53332555767837) (lf 3522871)) (node (lf 88521357631633) (lf 614467) (lf 8121032807) (lf 3539297))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 43435743043599) (lf 66528305913909)) (node (node (lf 46731190542357) (lf 12886327360) (lf 46731190542357) (lf 46731190542357)) (lf 16443187381) (lf 6376071239) (lf 3350935)) (node (node (lf 120409073868939) (lf 126458870415456) (lf 120409073868939) (lf 120409073868939)) (lf 68723839311931) (lf 778271) (lf 3506497)) (node (lf 7084274890716363292816) (lf 5302181895) (lf 1630362445917470794) (lf 3244397))) (node (node (node (lf 17043571204103) (lf 123155772080156) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 44535523123217) (lf 2039929)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (lf 66524279136309) (lf 6510288921) (lf 3408159)) (node (node (lf 18144022454295) (lf 136355683172466) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472877) (lf 15101198496) (lf 3408207)) (node (lf 1482921) (lf 7047159881) (lf 68726792478797) (lf 3228021)))) (node (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 129207314784459) (lf 1657395038864932912)) (node (node (lf 114908697059469) (lf 133051511095326) (lf 114908697059469) (lf 114908697059469)) (lf 63225878454323) (lf 63228026200147) (lf 14020102025498824769596)) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280857) (lf 14698561690) (lf 3211569)) (node (lf 35736342749201) (lf 35738222010401) (lf 1612345848116068390) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 133050571571216) (lf 110511187370119) (lf 110511187370119)) (lf 129204361732267) (lf 7315628109) (lf 134156727894226)) (node (node (lf 5570256915) (lf 15435874339) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 7852433491) (lf 8658034753)) (node (node (lf 85232590831888008332066826) (lf 128656685744206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12685107379) (lf 68725718556701) (lf 3391803)) (node (lf 123705863954577) (lf 696393) (lf 66527500754985) (lf 3309923))) (node (node (node (lf 10403045515) (lf 133051108442136) (lf 10403045515) (lf 10403045515)) (lf 7315234829) (lf 12322848423038629232654) (lf 139104933028083)) (node (node (lf 117108525703317) (lf 15033811040) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796967) (lf 6376022039) (lf 3514795)) (node (node (lf 51131384569883) (lf 138553498501216) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 53332555800609) (lf 3195205)) (node (lf 352291) (lf 127007486189767) (lf 130307900334283) (lf 3408241))) (node (node (node (lf 9961593089371192508422) (lf 133051376877596) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3288702993) (lf 6510223433) (lf 66527500640313)) (node (node (lf 100615582834823) (lf 133053121708086) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136297) (lf 66526963769429) (lf 3522847)) (node (lf 10551960966121102983190) (lf 7084401006900703232156) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 56628540153895) (lf 15638077641) (lf 7315497005) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a4bec58f0c05 0x2606416897f850a 0x260e23c854b08b1 0x26160ee81e30b39) (w 0x261e23583f908cd 0x1f0a4c4c9810c41 0x206c37a498b9036 0x25724c6c74f0deb)) (q (w 0x1d3a4c7c9570b6e 0x4e40bf49919036 0x24542a381a31327 0x119a4cac9511142) (w 0x26660468997890e 0x1d5a3acc6e10eb1 0x266e37e83ab0dbe 0x1d4c4cec8051005))) (q (q (w 0x200c40287e0933f 0x268e14283aa9343 0x16aa4d2c1391215 0x20143d749a78b06) (w 0x15342b549a99006 0x16dc34049ab8346 0x252c09c890e935b 0x26c637a87aa935f)) (q (w 0x26ce37188190d61 0x20624dac81b1001 0x1ac43d589b79036 0x20024ddc56b1373) (w 0x26b42cd898b9316 0x206c39e49bd8b6e 0x2706240882a937f 0x16844e1c6dd0f91)))) (q (q (q (w 0x26de4db8800938b 0x26d439749c78d62 0x2726211851a936b 0x1f724e5c22b0b9d) (w 0x188440c89cd9036 0x121c24583c8939f 0x274e37086fe93a3 0x1c143ebc7ff0fad)) (q (w 0x1f5c3b049d58c06 0x1ac2301c3c10c06 0x1b8441247d79046 0x11aa37fc6ff0d62) (w 0xf2c23449d78796 0xe9c1aa887493b3 0x2224122888c93b7 0x27762458468848b))) (q (q (w 0x26224efc1390301 0x67c41c49898b6e 0x13d44dd49e18346 0x18824f1c90b122a) (w 0xeac2b589e58cfe 0x279e3a787ab0fba 0x27a60f482b70025 0x1c924f5c48d08d1)) (q (w 0xaa438087259016 0xbf417249ed83de 0x27c61ab83a493df 0x1a724f9c2d70ce9) (w 0x27d6359865506b2 0x273630d89cd0f85 0x27de0ce80e70305 0x1a924fcc2cd0571))))) (q (q (q (q (w 0x1d3a4fdc26304ce 0x71c48f49fd937e 0x1ffc3b049ff838a 0x15041e087a31403) (w 0x204440987ac9407 0xe2c1c48888940b 0x28260e38896940f 0x1eca505c2f30241)) (q (w 0x1d5e3ab8a0d8f6a 0x2084507c7e50ef5 0x1df63da877c9423 0x15a236dc6db0e65) (w 0x204c3a847339362 0x284e1d487519022 0x1e6250ac54f1129 0xde40b94a179036))) (q (q (w 0x286e36f87429433 0x1bdc39fc8130e7d 0x286e50d879e943b 0x203a45cc8b90025) (w 0x23440094a1f942e 0x22ce459801291a3 0x4a45ec8bd0025 0x1b5c3b348af915e)) (q (w 0x1ac2510c70b0782 0x106c2904a23903e 0x289e24283c8944b 0x155c4514a299236) (w 0x28b62ab88929457 0x28b2517c557111d 0x206c3974a2d8aaa 0x28c64cf86848e5f)))) (q (q (q (w 0xba4519c72f0e9d 0x1e54406875e946b 0xa5c19c47958782 0xba436f8734946f) (w 0x20143c64a398dfa 0x13a451ec6f91477 0x290640d8788947f 0x1b6c37c4a439002)) (q (w 0x22ae4558012948b 0x2402523ca3b0ef1 0x1eaa524c8f709ea 0x204c4084a4b9482) (w 0x1b7e36f86fc949b 0x257237ec9910f11 0x293e47b891f05fa 0x7bc39c880d0e05))) (q (q (w 0xaac368872694a3 0x1d741e046d18e0e 0x7bc36b870a8e4f 0x1c2e32f868e8daf) (w 0x294e2ab8549112d 0x4a52ac5491215 0x27540f74a57819a 0xce439f873093ab)) (q (w 0x197c3204a5985d6 0x29762c185e494b7 0x1dd252fc5490ad1 0x204c3cd47759036) (w 0x1a2a3c5c78b14c3 0x1b0c4944a638cbe 0x283c37d4a658d76 0x2572534c45d14cf)))))) (q (q (q (q (q (w 0x1a3a535c6bb0d82 0x29a40c14a6d85e6 0x2222537c88911b6 0x15644444a718aae) (w 0x155c50a4a7391b6 0x29d6212851a942b 0x29de1ab83551105 0x1ac41d489911031)) (q (w 0x21ea53cc3671323 0x244a53dc90f06aa 0x23aa53ec87f06aa 0x167a53fc86906ce) (w 0x155c4504a818b6e 0x266e4cd81829507 0x2272542c8a70025 0x2a2644f8a878af6))) (q (q (w 0x179a545c57b12b1 0x2a3620e823f0c12 0x243c44d812910f5 0x208e3da8822951f) (w 0x1f8a548c6ff0305 0x273c3584a938dba 0x2a5627a88e8939f 0x2a5e131826b0bd1)) (q (w 0x125a54cc4490c21 0x11a254dc3c5078e 0x20143f74a9d87ca 0x1faa54fc7410fdf) (w 0x7e41954aa19036 0x1d441d3432b83ea 0x1fb440987308ea3 0x2a9623684689547)))) (q (q (q (w 0x1c04553c80b0d8d 0x2282554c1ef000a 0x204c3f64aab8c92 0x1a1426c82e6955b) (w 0x1b8c36c88010e62 0x136635787eb0fda 0x134417389b50d09 0x1abc26c863309be)) (q (w 0x1fb440987c489b3 0x1b6655588a289bf 0x1b1e36486c70009 0x1f7a364c3f907d1) (w 0xcc23447c5949a 0x1fae32486328fbf 0x1b2623586c908cd 0x1fb617d82fd10c1))) (q (q (w 0x26d646982fd11ad 0x161a370c6e10e89 0x19c2f6458783d6 0x108c2354aab80ca) (w 0x18403185ec955f 0x2ace32484d89563 0x1a8a36ec6dd0ea9 0x1b743f14ab58c8e)) (q (w 0x2ade1a786a68dbb 0xbf44474ab98c8e 0x2af651982e69577 0x2ad631785ef1569) (w 0x1f4a55fc6470d4d 0xb6435147d38fca 0xa8c19c4ac18d52 0x2b162f786a29587))))) (q (q (q (q (w 0x12d23e8c8130fa1 0x15ec2ee4ac78992 0x2b2e2f786a89593 0x1b8419b4acd869e) (w 0x2b462f785d6959f 0x1dba3c1c80b0f05 0x10543ae876f9016 0x2645424ad38782)) (q (w 0x108c2924095812a 0x268e35789a28133 0x1a8256ac66b0d4d 0x29043ee4ad78be2) (w 0x2b6e180892895b3 0x187a56ec39711ad 0x20143e34adf8be2 0x246c2448a2895c3))) (q (q (w 0x2b8e02f84669453 0x223a572c35d10dd 0xffc2b64ae795ba 0xa560fc829495d3) (w 0x1a2c34982d70ce5 0x28be56e8a2e8ce7 0x2bae491857b1249 0x1a2a55acab50bad)) (q (w 0x16d43494aed8c8e 0x1732578c2f315df 0x2bce345868f0462 0x289a57ac2150b59) (w 0x203c3504a278912 0x1f7430f4af78dc6 0x2a9c3ae46e38dc6 0xe4553c3c1000a)))) (q (q (q (w 0x43c06b80d30076 0x2aa201cc1a5021a 0x7ba01dc2990542 0xd3c35440d39442) (w 0x6962aa88da81af 0x2372510c6e10671 0xbec4254af98a9e 0x12042b54afb91a6)) (q (w 0x634033846a95fb 0x1ed43f34aff811e 0x2c0e20f85209603 0x118a582c4ab0a3d) (w 0x236c5138b078846 0xf2c2c188e307aa 0x1a2c118868e9613 0xb9c51983aa9617))) (q (q (w 0x1b4636881ee961b 0x131c220825f01a5 0x1a7c35083050612 0x203c1d3816102c6) (w 0x183a12fc74f0de2 0x18fc222826b0bbe 0x159a220c6a70d46 0x5fa378c17f1362)) (q (w 0x161a587c55701d2 0x204c37b45a98b52 0x75424785729623 0x1ac44db86849627) (w 0x159a58ac649136f 0x298440e4b179372 0x2c6e35885111633 0x2c762a386b70a56))))))) (q (q (q (q (q (q (w 0x2c7e203840f154d 0x6541b3812b04bd 0xfe42d8425f8d7e 0x160c31f4b2187fe) (w 0x2c9650e833a9647 0x10b2593c26b0d45 0x2ca628f851b00ce 0x1a8c16a826b03f5)) (q (w 0xe9a595c68f1616 0xe9a596c6b906ce 0x1252518c6bf1462 0xf142b685710396) (w 0xccc31a4b2f878e 0x2bdc3cc4b318bba 0x1a0259ac5111667 0x16ac31f85b50c8e))) (q (q (w 0x2ce62f885d6966f 0x2cee01483fd008d 0x2cf62748a4b0ad5 0x264c588cb110f35) (w 0x1e0259fc1390a2a 0x120e24183c11402 0x1e06251849b154d 0x16842cd85bb0405)) (q (w 0x2d0641086b09403 0x1f263e48b438fca 0x1b4c3d487131402 0xf542ac80f5000a) (w 0x1e0427580ef081e 0x166c22e801b0b72 0x1e343e3877b0b42 0x207c41088050fca)))) (q (q (q (w 0x101c20783d50ab2 0x10340958514968b 0x2d264d8856a968f 0x14525a5c12902fd) (w 0x19c5714b4d8a56 0x2d3e4c083aa95c7 0x105c36a874d0ee5 0x18142f14b51800a)) (q (w 0x1eca5aac41d16a7 0x2bf44c48b019602 0x235c41684810366 0x16e423f861a96af) (w 0x2d6e33085ce96b3 0xb9a5aec0df10d1 0x28f40c14a45948a 0x2d240bf4b5f89ce))) (q (q (w 0x2d8623c861a9693 0x5fa5b1c52d162d 0x2d9607b8a3f947e 0x21a25b3c4730ad5) (w 0x5c44344b69832e 0x1a6c34e8533069e 0x1ac4411879096d7 0x264a5b6c4e91047)) (q (w 0x20743584b6f8dfe 0x2dce1b8886896e3 0x2dd6295852d11d6 0x20725bbc52b162d) (w 0x1ac45bcc8111026 0x14ac5bec69b16f7 0x2dfe323866511d6 0x212a3b3c7670781))))) (q (q (q (q (w 0x2e06084818f0236 0x48c0a68b6902fd 0x2e0e407869c96d3 0xd42d64b859036) (w 0x7d45ad85ab170f 0x160c31f86650c22 0x1bfc0bf4b89878e 0x1f263e4859a9717)) (q (w 0x19845794b8d8b6e 0x2e46236856c971f 0x16dc2cd898b0d0d 0x281c46b498b91c6) (w 0x2e560e985709727 0x166a5c6cb8d11c5 0xd5c46a49cd939a 0x2224503839111ae))) (q (q (w 0x2e661c288d4972f 0x186c5a1cb430fc5 0x2e3c47485b71737 0x2be41f4846308da) (w 0x27325cec8e30bde 0x1e424e6c5b708f2 0x3dc5b647918f6a 0x20641ab8af6973f)) (q (w 0xe4435888d711aa 0x2e7c57bc889140e 0x17bc1ea89cc9743 0x1ac45bc86a09747) (w 0x18fc2bc8ba296f3 0x2dfe2f7855116fe 0x23a2124c24913d1 0x14cc4344b7f96fe)))) (q (q (q (w 0x15c457b81b91747 0x19944758b9f1112 0x236c1ea85510bde 0x281c4da898a974b) (w 0x2e9431f8579173e 0x236c1ea855111a6 0xd5c5c24ba791c6 0x2e1635888d71032)) (q (w 0x23ac1c6838711aa 0x15442f786470cca 0x28825d4c8dd11b6 0x235c412813906ae) (w 0xe541c386b11112 0x18fc2bc8b8c9757 0xf542a88ba71752 0x2e3c5bf88df11d2))) (q (q (w 0x238c46e8b9d11b6 0x17b42bc87c89753 0xf1c30885b704ce 0x206c12f4bad8cca) (w 0x235c43488190a66 0x74c0e386b11112 0x199447585710376 0x154447088a511b2)) (q (w 0x7442ba425f91b6 0x11b423d882d175f 0x1f0c40d87dd0c36 0x133a3e1c5b70b36) (w 0x2ec62998b5d96ba 0x97c31f85790f85 0x2ea427c84fd1096 0x237c47483d50bde)))))) (q (q (q (q (q (w 0x2e7446d8b8f16fe 0x92a3e1c8e311ba 0x29ba5bfc2b9001a 0x20b4444807901ee) (w 0x63c0e881bb08da 0x29be46d85710ada 0xcf45cec6e11049 0x146c3e14ba98d62)) (q (w 0x2ece4e389ac8f87 0xe444444bb591c6 0x206c407869a976f 0x1ac443488190a66) (w 0x334135826d02e2 0x229c21380130c22 0x2daa5dcc8eb0bde 0x10ac02e806716f6))) (q (q (w 0x17bc46e8af91772 0x13343238645078e 0x177c31f866511d6 0x10a452b851e96d7) (w 0x177c453864516d6 0x268430d47c38f86 0x268647185b7135a 0x209439bc75b0e6d)) (q (w 0xc0452bc6b105ce 0x11b42314b6b81d6 0x2eb44d08bb98796 0x23a432388e30bde) (w 0xf545d649a18cc2 0x198447489a111b6 0x2eac46a4bbb91c6 0xa5c5dfc2b3177b)))) (q (q (q (w 0x2be45dd8bc18c86 0xbc2314bbb91ba 0x26e42b24bc388ce 0x2f0c5e3c46d178b) (w 0x236c1ea8ba09793 0x234c2f7852b1792 0x238c4d08ba49743 0x260437188189343)) (q (w 0x7e415c83850d62 0x2f0c236848d0c22 0x1b8e00485ef114e 0x2e9c5d2caf311d1) (w 0x237c4d086430dc6 0xf1c5dd88d31742 0x1f0c46e8af90d2a 0x2e3c54a49a191c6))) (q (q (w 0x74c4c089ce9743 0x11b424685b70ae2 0x23a427e884b1786 0x13e4425825f0cc2) (w 0x273e33088e909fa 0x23a427e8a6f1095 0x1b8c46d83d515e6 0xf1c46989cf0c86)) (q (w 0x237c47187c30d2a 0xbcc34146e39742 0x943f2811d100e 0xf2c30d846b0fc6) (w 0x2f0c2368bad0b6e 0x23a426686470bde 0x212c07f825f0cc2 0x198447484fd09f2))))) (q (q (q (q (w 0x2e8446f86e31782 0x1f0c4718af91342 0x4e4510402591ba 0xe543588889104a) (w 0xcfc16788d50572 0xa5c45386a7069e 0x1994321800901ff 0x944758af90f86)) (q (w 0x3dc52b402591ba 0xe441c28889136a 0xa5c45382b911a6 0x23a44758af9177e) (w 0x19a43308665052e 0x942ef863f0c8a 0x963e1800911ba 0x9212fc35d0671))) (q (q (w 0xe1c5c246e38a36 0x229c1a488d50572 0x19a433288eb034a 0x18fc3228b050c8e) (w 0x9437185df0846 0x963e180090bde 0x1b8e30d8b010ac9 0x18423e1c34d0495)) (q (w 0xad400949a184ce 0x16b41f38215084e 0x99c5ad85ed0b56 0xf1c308858303ea) (w 0x199432288a71712 0x9601285830c7e 0x198431f858315e5 0x9601286bb11d2)))) (q (q (q (w 0x18fc4e7c64716f9 0x2222510c8eb0d6a 0x2d6e4168a6f8116 0x2e162318bc307d1) (w 0x236c1ea89cd1749 0x273647186b5170a 0x6842b489b10301 0x222441681390902)) (q (w 0x1cc009808f0106 0x151c45384671786 0x18e44e649b191aa 0xe1c46b46398af2) (w 0x18e44e78642939b 0x112422285ef1442 0x23ac29585470d6a 0x18e601283c90c0a))) (q (q (w 0x288603082490495 0x2e2643481b91111 0x112431c856d11bd 0x15b231cc0250792) (w 0x2e9e1e48ba18892 0x23723e1c0650f85 0x111431c8bad8a36 0x2dfa31cc0250792)) (q (w 0x16b401a820b0492 0x7ec33a85c90b56 0x18fc32285ed05a6 0x181430486390b06) (w 0x229c01283c9088a 0x2bcc36089ce804b 0x68c44446398bde 0x2dfe18c884a939f)))))))) (q (q (q (q (q (q (q (w 0x1814475852b0c71 0x13245794bbb8a8e 0x2eec5e0c3c9177f 0x11245c24bbb804a) (w 0x236c23c8b9a9793 0x1b042a385ef1792 0x2eec47188e90b6e 0x2b642714bc991be)) (q (w 0x1b0423c83d50c36 0xbcc0708b8095b3 0x1ec434384e70ad6 0x1f8c3f288070f1e) (w 0x2e1423688078c36 0x132c54a8ad911b6 0x23a42db8bc90792 0x12642f786c11776))) (q (q (w 0x237c2a388e3004a 0x2eee5df80249703 0x26f44c582c50cb5 0x1efc3fd83cb0b02) (w 0x1d9404487a908d2 0x120423e83c1105a 0x229446c846d08fe 0x201c36088e311c2)) (q (w 0x236c2138013163a 0x23a454a85b715b2 0x189445386c11776 0x151c24c85ef0ba2) (w 0x132c25784b9080a 0x238c01284450792 0x20b40d08888900f 0x237c4038b809317)))) (q (q (q (w 0x21a429e8638900f 0x17b4032824b029a 0x14842a488a70c6e 0x181447584450c12) (w 0x201c46e84ab0792 0x5fa31cc8df004a 0x18e45794b8181ee 0x2b645c288da8c73)) (q (w 0x18e44748a950b6e 0xf242a484450892 0x237c40388dd0956 0x238c01284990bde) (w 0x201e41184e28c73 0x9431c8ba11781 0x2eee0e8884a95b3 0xf043dc880b0eb9))) (q (q (w 0x2efe5d086388ebb 0x17b429984051669 0x18e25e4c86914fe 0x11b45cd46398ada) (w 0x2be431c85ef0b6e 0x945df83c90956 0x238c56c88e90d76 0x65c0b588688c73)) (q (w 0x1ea43fd4ad9831e 0x2efe1e0865b0eca 0x145a5e5c5b70b35 0x3bc58f845f02fa) (w 0x1e343bd84eb01ea 0x204c40287e50f36 0x2f3640e881f1042 0x1a4a5e7c2ed0d1d))))) (q (q (q (q (w 0x2f462e485ad0452 0x198c1e4860903f5 0x2f443478bd38992 0xbb43204bd58b06) (w 0x172410585ac97af 0x197c59586a697b3 0x2dfe5bf88d29657 0x19045edc0d10965)) (q (w 0x17b43e1852097bb 0x12ac1e484450c12 0x1d841e047c38b06 0x235c0b88bc88ec3) (w 0xd241a3833f04da 0xae40fd84cb070a 0x34417682cd0966 0x2f5457c8bd30c82))) (q (q (w 0x12642f7850b17a2 0x2cac47586390b06 0x4a176c8a7004a 0x172403285ad041a) (w 0x11145e985ed0a42 0x12c43e183c90c82 0x229c17688dd0956 0xbb631c8583004a)) (q (w 0x20b456c8a6f08cd 0x11e4240812311b6 0x1e642b285670a26 0x203c409881b0f5a) (w 0x19d416d869b1022 0x23ac29585470c8e 0x204623c8bc48f33 0x142c24c879917b9)))) (q (q (q (w 0x1f1434d47998b06 0x92415c47c58c36 0x2a543cc4ad98416 0x111430284490896) (w 0x18e401285ef0792 0x109c1f3479985da 0x16ac2d680350026 0x7d413385cf0bda)) (q (w 0xab41f282149793 0x173c0fd85ab0b5a 0x16b41f28ad897a7 0x2b660fb85830b56) (w 0x206c23687ab0ac9 0x138c12487891362 0x8ac2d983cb07ca 0x151c4538bd315b2))) (q (q (w 0xf9a4d8c5830bda 0x16ac5eac5ad006a 0x1b8c5f0c5b517bf 0x16ca5f1c8db08f2) (w 0x4c1068be587ca 0x2f4c4d8820d884e 0x151c24c85ef17c6 0x2f242648641152a)) (q (w 0xbb40128799095e 0x26c645386390b06 0x5ac3d5818f0ad5 0x19402d881b08da) (w 0x2884009878908ce 0x16cc1e583e509c6 0x160c2f68ad90456 0x16e2c18bd3041a)))))) (q (q (q (q (q (w 0xf2c3f2878f09c5 0x8ac30d85b30fc6 0x11e45ef85b50b9e 0x14b4434805b11b6) (w 0x2a543208bc91362 0x1e6425784cb0992 0x9424c85ef114e 0x151c17686390b06)) (q (w 0x16ac4e585b280b7 0x1e662da861a841b 0x4c3408bc317c1 0x148432080650c8e) (w 0x17b422484b10f86 0x160c25583c9088a 0x138c3c4881b1002 0x16c46e8a950a92))) (q (q (w 0x23a40128499114e 0x160c176820d0796 0x2e9c46f405b8c72 0x3fc308405b80b6) (w 0x12bc2648bc90c82 0x94453805b078e 0x18e42c1850b15f2 0x173c5c3405b85da)) (q (w 0x19d403281f70026 0x181432085ed0a42 0x12c41e487c3088a 0x83402d88dd0956) (w 0x160c01288a705da 0x1ad447540258c72 0x1aec4748b2b00b7 0x212a012c8a7004a)))) (q (q (q (w 0x26d418082ed83a6 0x29fc1d3463991a6 0x1f0e09c8b968f13 0x1a8a3f1c337067a) (w 0x6cc5c949b18cbe 0x288641689cb8342 0x2b66475865f15e5 0x2374595c41f0a35)) (q (w 0x2f26513856c970f 0x1ad45e9c9b111d5 0x2c7c07884ea97c7 0x16042d082010f02) (w 0xf043b287a90f7e 0x260c27984ed081e 0x1e343e3877b0aca 0x206c40287e50f56))) (q (q (w 0x152440c881f1042 0x297a5f3c47907aa 0x2e1423684871442 0x206c46d87ab083a) (w 0x14ac358881917ce 0x174447088a511b2 0x234c47183c90862 0x2f9e1e48b870a92)) (q (w 0x289c5f4c41d1709 0x29fc46b4beb8792 0x2fb62b881b90382 0x22243f1839111a9) (w 0x1e0427580f705c6 0x166c2d085b90402 0x178c2f48579046a 0x2e4422c8405081e))))) (q (q (q (q (w 0x1d143c687c70ef6 0x20843ad88050fca 0x23643588825103e 0xf2421888e1114a) (w 0x236c1ea81a511a6 0x18945f388df17d6 0x2e1c471802517c6 0x2f4e0128bd30792)) (q (w 0x28045f3c01b0b41 0x1ea43df87130b02 0x13cc27683c10eca 0x1f1c3bd856508ba) (w 0x206c40287e50f56 0x236440c881f1042 0xf542a488e1114a 0x11b452f4a0188f2))) (q (q (w 0x236c3d5841d170a 0x206450081a31036 0xe1c358888911ae 0x1744312852b072a) (w 0x238c0128be30862 0xf245c3854905ba 0x72c4164a0197a6 0x11642bc8b4497df)) (q (w 0x1f9414b877b0c8a 0x222446a88211756 0xe541c68b910d62 0xb7447088a511b2) (w 0x236c1ea81a517a6 0x2f8c50088df17d6 0xf245c388e3004a 0x4e428a477b95b2)))) (q (q (q (w 0x11ec5f785768fcb 0x1d941e0482188da 0x166c3d483cf0ecb 0x18fc0f785790e12) (w 0x191c32986550442 0x1f9c4d686870c42 0x1ecc3da88090f96 0x1aec37185650bfa)) (q (w 0x18fa3d9c4790b6e 0x280632387cb8af2 0x20043e389ad0b36 0x206440f881b100a) (w 0x19d256cc5b70d76 0x2d1631f864505a6 0x2b6635d8ad90d61 0x2e124e3c9c70d0d))) (q (q (w 0x1ecc46d841d178e 0x229446c8a950a56 0x23a435d843111c2 0x15c23d9c54f11c6) (w 0xf543e44bab8382 0x1ecc46f8beb11b6 0x16dc35d83c90a9e 0x2d142bc88e311d2)) (q (w 0xf245c3877b0d2a 0x151c56c88e28f67 0xc2c0d383a68f93 0x6845b18868970f) (w 0x2d5c3548a0706f2 0x10745c28487105a 0x1f225abc8e30d76 0x2a545ab88db07aa))))))) (q (q (q (q (q (q (w 0x237447488e3004a 0x1f264758b2b15f2 0x262256ccad911d1 0x11b424781d31686) (w 0x13f42b685711096 0xf5447486bb15b2 0x1f2446f8beb11b6 0x238c3d98b2b15f2)) (q (w 0x180a3bdc77b0792 0x26a4340460384b6 0x1f264da83a68f67 0x2e4a4d4c1970acd) (w 0x2d6a56cc19d0362 0x23525abc1a30366 0x2d6e09c812b16e6 0x2d8e46a838d11a5))) (q (q (w 0x23525b9c3a911ad 0xa5c11a83470fc6 0x2f4e53683a68fc7 0x1dea5f7c7b50f3d) (w 0x2edc46a4bf1971e 0x2e765ce86b097e7 0x23a25fac0f705cd 0x2a545fbc8e31766)) (q (w 0x26225fcc64717e2 0x212c40d81d30fba 0x2ed435884fd1032 0x2ff62468bfb91c6) (w 0x29fc5184bff88da 0x212c46b84fd0616 0x2cbc24a81d103aa 0x15c40c7856d078e)))) (q (q (q (w 0x15b42b88bff1803 0x2fc44748bf911be 0x2fe63bd86650c8e 0x2ffe57c89c90349) (w 0xe345de4bf997f2 0x2fca5b5cb6b11a6 0x133a5dec12b025e 0x2ef45ae4c0381be)) (q (w 0x17a42028bb10a2a 0x204c3a2879b0fc6 0x212c412881d0eb6 0x190c14b8b6b0d62) (w 0x2fc45fc88e90ef6 0x2e7419c4b5d804a 0x2e7635188ea96d7 0x2d765fc802516ba))) (q (q (w 0x238c47483d51719 0x2d7446e89c911b6 0x2fe431f857917e2 0x1a42154b5d97fe) (w 0x238a5d8c5e50bc6 0x19943514bf99796 0x301635988eb17ff 0x234a603c52b1739)) (q (w 0x30145ae4c0981ee 0x943bd8bf111d2 0x1ac458c85128ef7 0x2d761ea84589633) (w 0x2f7a5f8c3d51305 0x92c602c1f50b9e 0x1a4215851f069a 0x7d42e78af49817))))) (q (q (q (q (w 0x27a4009824b056a 0x19841068c0b07ca 0x1a4322863f078e 0xd0c131824a95eb) (w 0x2bd64538af48687 0xf24605c4430ad9 0x29742c185e315ea 0x235257ac0250ef6)) (q (w 0x2c14091834d067a 0x1a021a6c297046a 0x23a45ef8a950b6a 0x20143a0834c981b) (w 0x19143238c0d1006 0x1a4215863f0cc2 0x2d321a6c8df078e 0x203c3cf869f0f86))) (q (q (w 0x1cf43a1881b0f6a 0x151c1a387e311aa 0x108c46e873d8a56 0x297433288eb069a) (w 0x101431f86450c8e 0x1dec01285830bc6 0x23aa1a6caf511be 0x107c46e86a90e7a)) (q (w 0x2bd446f834d0792 0xd0c202863f0c8e 0x160c32285e300d2 0x229c012877b14ba) (w 0xd0c354805a869b 0xd34453864500d2 0x1dec2c18a5d0bc6 0x2844358434d804a)))) (q (q (q (w 0x1d0603c81808e7b 0x1dee03c8a690301 0x2f8c3cfc6bb11d1 0x1d6c3a287e28f87) (w 0x1aac47586b1104a 0x17942f180690686 0x237401288a70c7a 0xd0e1a683c90992)) (q (w 0xe540c787c911d1 0x22242b8868b172e 0x2f343a2ca0711ae 0x138c2cd85b507ee) (w 0x20143a7878d0f8e 0x1ac440c881f1036 0x238445288d907aa 0x2ef4434478d91c6))) (q (q (w 0x262434b81cd0a26 0x11b4246861b17f6 0x1f742db856d0ae2 0x204c3cd88191036) (w 0x23a447186b1103a 0x12643c688db1782 0xf2426484b915f2 0x1a8c47588dd0af2)) (q (w 0xf2426483430c82 0xd0e57c834d004a 0x8522c2c1eb0b09 0x7ac2c4421583ca) (w 0x92e0f3824a8b13 0x93a126c1e70499 0x79410b424f83ce 0xae60f482b8842f)))))) (q (q (q (q (q (w 0x26023c6c1e913f1 0x23c04a479b8736 0x2560ef823c811f 0x196a11ec6bb1359) (w 0x1b144d5465b8b22 0x10661db84188f8f 0x105220bc3b7082d 0x16342e24415876e)) (q (w 0x19762c8865c8b8b 0xaaa32cc5910cb1 0x78415442ab83c2 0x80e0ee82028553) (w 0x8ea254c3b90951 0x774102423b83be 0xf761da83dc840b 0x15f22bfc1e30afd))) (q (q (w 0x78c2c0457d83c6 0x1f262a689f68b03 0x2d323f1c5531325 0x1aec4de48038a8e) (w 0x20663608afc900b 0x2d4240dc1e113d9 0x152459e481d876e 0x229e1db8b1e903f)) (q (w 0x1e024c9c54716ed 0x15345a447818772 0x1b8e36086e29357 0x29e23bdc5590ef5) (w 0x15345b449ad8d72 0x279e35f89e6937b 0x12369c6d30009 0x1b2c00246d58daa)))) (q (q (q (w 0x1b3636680048d97 0x7ba002c6cf0009 0x1c0c0f746cf8e02 0x1c0e38281ee8e03) (w 0x7ba382c70703dd 0x1cb416541ef8e12 0x1c1e3af83c08597 0x1ac21e0c7630781)) (q (w 0x204c16546b1904a 0x1ba63da86e88597 0x1baa379c7b50de5 0x202c3dc46eb8eb6) (w 0x1cb640587688e13 0x1c5a386c80b0e19 0x203436547179016 0x1c0640687008d97))) (q (q (w 0x1eea383c80d0e0d 0x1ffc388475b8ffe 0x1d7e3ff87f68e23 0x1c0a366c7ff0d99) (w 0x1ffc3b047038ffe 0x1d8e3ed87bc8ec3 0x1c12002c7db0009 0x1f6c1e047058fb6)) (q (w 0x1b4e3d486d28783 0x1c523b2c7a90ec9 0x1d3438e47158e9a 0x1c8e3a687228e3b) (w 0x1d2a395c74d0e55 0x1d3436a474b8e9a 0x7960f280128dab 0x4a0f9c1f30025))))) (q (q (q (q (w 0x76c00941eb83d6 0x79e0f3801283b7 0x4a0f4c1e90025 0x221c00941f183e2) (w 0x1da646080128e9b 0x4a3d4c8c90025 0x231400947b5919a 0x2e00581fa8027)) (q (w 0x7ea007c00f03f5 0xeec2bf40118022 0x15f61dd857c83f7 0x7ea2bfc3bb0b01) (w 0x162c2be41fb8b16 0x15fe2c5857e8afb 0x2e022c0c6b913e1 0x154c59f47b98aae))) (q (q (w 0x1ef635d89888f77 0x2e7a3edc6b71325 0x29544f147f78aae 0x12ac35a83428fff) (w 0xf2426486a311d6 0x23a21a1c025069a 0x166c2da868b17f2 0x19042bc8a2315c2)) (q (w 0x302c2f1480b91c6 0xd0c012880b0c6e 0x13bc3b2480b869a 0x1f0c405480d89f2) (w 0x2fac06888db07aa 0xd340128af90966 0x202e1a183c711c6 0x236a178c2f111a5)))) (q (q (q (w 0x118a409c56d090a 0x1e45cb48258796 0x123c19d845d105a 0x113439f8a0f08da) (w 0x92c1328b711682 0x194091834b11aa 0x107c2f48521046a 0x18dc35188eb0f86)) (q (w 0x178c58481a511b6 0x94405841f17d6 0x9961a183c7069a 0x1a3c10983470f19) (w 0x19041f2820d0b66 0x12bc264842b03ce 0x302c03483c90956 0x160c2f1834d14ba))) (q (q (w 0x2d72132c265004a 0x17c45ce4343881a 0x23942db861b0bde 0x2f04474844d84ca) (w 0x97e097825e8c6f 0x202e13285850c7d 0x15c457c8bfd1801 0x15b423688eb0d66)) (q (w 0x191c332866111d2 0x1a0a405c3c91016 0x187434e8887873a 0x26cc5498a4d1002) (w 0x18da460cb4116e2 0xf242648b411526 0x1a9a31bc46d11c6 0x1afc47588d7075a))))))))) (q (q (q (q (q (q (q (q (w 0x73443448c58d66 0x2f0447448c98a66 0x15b42b88637118a 0xf244058af90992) (w 0x2fec0c38a708c6f 0x15b42b8846d091a 0x198447588e90d66 0x18fc59486470cca)) (q (w 0xf2431b84ab160a 0x7a231bc2650b0a 0x1132405c00f0016 0x2d04549856d08da) (w 0x11342a88812889b 0x23161aa83a6889b 0x238c46e844d0c6d 0x23361858b2c889b))) (q (q (w 0x1136579844d11d1 0x113622686bb1749 0xeaa4c4c3f301a5 0x16fc06949938616) (w 0x1cf41a149e38b7a 0x11b424288db0aa2 0x239446e88e30ada 0x1d3a39ec2650c6e)) (q (w 0x2d0c30f49ed9366 0x27de1ca88d293e3 0x27e63cf865f00b5 0x1cf2394c6d30e51) (w 0xce2226c44d13f2 0x290c273473d86ae 0x4a419c49f98d0a 0x222252ac3551423)))) (q (q (q (w 0x48c1ea81870ef6 0x1214416852111b6 0x63c236848f0886 0x113447185710ada) (w 0x11243e1444d8c6e 0x132432246378ada 0x1acc4744a698c82 0x29e6332866111d6)) (q (w 0x222257aca670301 0x4ec11d4afd8302 0x1c6c36385170277 0x13c3b287270f02) (w 0xf5c1e685f90bee 0x116422d85d70bba 0x1f5c50787d317de 0x229446c88e11682))) (q (q (w 0x1a8a2fbc40d0af2 0x2d0447587d315a2 0x12e42b6846d0bee 0x30022fbc40d0af2) (w 0x199433088e9089e 0x2ca446e85f70c8e 0x9941e488e5089e 0xe1c1c282b88bef)) (q (w 0x23ac2f8861f12fe 0x20b44d980ff0fba 0x11b424682d10186 0x2394321856d099e) (w 0x17dc46d83c904ca 0x2ce43e98b4081ff 0x110447542d191ca 0x237428d840505a2))))) (q (q (q (q (w 0x3fe2bc826501fe 0x187c34d88c912fd 0x2eb4464c7dd101e 0xb444d9840515a3) (w 0x11b4246882d0be2 0x19942b6857111d6 0x17dc46d80ff0c8e 0x9941e488e50af2)) (q (w 0x23a43238c0081ff 0x3fc31f86650cc2 0x26cc56845f78792 0x83441685f108c2) (w 0x23ac23685f7091a 0x1994330856d0ae2 0x239407f863f0c8e 0x3fe132844d0792))) (q (q (w 0x1c9c38d813b0d8d 0xf3412b843f0eca 0x144428b804f07ae 0x116c22c85d70bba) (w 0x1f5c50787d317de 0x229446c88e11682 0x3dc01c413b881a 0x18e4425886909fa)) (q (w 0x74c0e688e911a6 0x25fc3458745070e 0x104c30d861f0b6a 0x238416885f10816) (w 0x11b42b888a511b2 0x1f74373874f0ada 0x183a01cc8e51366 0x18e635385f784d6)))) (q (q (q (w 0x4cc5c446e78d46 0xf5c02686d3025a 0x116c22c85170f7e 0x4ec5078bef03f6) (w 0x229446c8b410fae 0x239431288db081a 0x15b423684b90b26 0x1954474412d8ae2)) (q (w 0x89413f868b0dae 0x186c30f87c10b6a 0xe43ee88c903f6 0x15c445288e11366) (w 0x23942f8856d08da 0x1234373882d11d6 0x132446e856d025a 0x189407f84990956))) (q (q (w 0x99422683c90b26 0x29c40c3851e8073 0x12ac57c40ff95f2 0x3fe07f8570825b) (w 0xe61e48039025a 0x11b424689810c3d 0x3d407786d4825b 0x1b5a226c18304ff)) (q (w 0x29fc1d4474586ca 0x1452568c9811193 0x14cc09786a1143e 0xf2c1064b0986ba) (w 0xf5c1e68aa6963f 0x2cfe1f28a84967b 0x1f2a5a1c533168d 0x2a4c30f47cb8932)))))) (q (q (q (q (q (w 0x20b44c0881508f6 0x2eac5f681bf0d42 0x6e45d185710d2a 0x7344bf48158ae2) (w 0x1f745a1861f10d2 0x116c3bb877514c2 0x17c440a888900f2 0x15b4236848f105a)) (q (w 0x2d1a3bbc40d0ae2 0x21a453f85331666 0x1ddc01c48158d2a 0xeaa3bbc26511ca) (w 0x1ddc409497f93da 0x15e45f047778072 0x2cce36a87c09027 0x235a5a1c1cb0ae5))) (q (q (w 0x1e1a40ac889102a 0x2c5424b498daa 0x190a5a6c00f0022 0x3840c64b518932) (w 0xd8c1848aa896bb 0x6403a80ef06be 0x6040bf83a90756 0x1f5c4d986df0e9e)) (q (w 0x2e844d843638f36 0x2bd657a845a96d3 0x26425bbcb5b00f2 0x22245d588d71302) (w 0x20b42b8818f16ee 0x1aa446d840d069e 0x11b42478449090a 0x1ddc475826511ca)))) (q (q (q (w 0x11ec57a47778072 0xeb43544af580f2 0x1dde3bb856c96ef 0x2c3a5c0c23701a5) (w 0x212c4348b898256 0x2e7e0c781d3039a 0x2de647285f116f1 0x2e415e85c31035)) (q (w 0x139c4db868105c2 0x1f5c3c889b31002 0x13f417685709747 0x281c1c38c0885db) (w 0x1e4417684e7174b 0x3dc4cd42ed8fae 0x234c4da819500f2 0x5341c6888910d2))) (q (q (w 0x2e8a5d5c8d702a6 0xd3c19c83a50cfe 0x23ac35186a90c8e 0x187c31085f10bea) (w 0x26cc39f874f0fba 0x26045d588d516e2 0x189447082ed11ae 0x1ddc46e826511ca)) (q (w 0x27c2176c123105a 0x126417649f18be2 0x121428d852111b6 0x11b424784430892) (w 0x23a401c877711ba 0x2e8e3cd899085db 0x1052176c2ed0ad9 0x23525d5c5d900ae))))) (q (q (q (q (w 0xe9c4348357029a 0x51c4444b2d965a 0x2224587884a975b 0x15c40c781c103a6) (w 0x148409186b113a6 0x106c2334bbd8886 0x2a44039807911b6 0x74c444884b01d2)) (q (w 0x2ef42b9818f0382 0x29fa589cb13105a 0x6bc1d48b0f175a 0x71c4644bad8246) (w 0x2eb44258571031e 0x187c3f4875913a6 0x20b4290879b0be2 0x2394236848f0886))) (q (q (w 0x29fc5d148c991d6 0x2eb60c781bf0372 0x48c5dec4990a3d 0x3a458784e71783) (w 0x1b7c3c88bad1112 0x23525d6c18f0fae 0x23242b64bcd871a 0x2c3a464cb1311ae)) (q (w 0x2da44644b138dfe 0x9943bb88dd05da 0x12140d242ed8072 0x146c258808e8eef) (w 0x29c40d2841b08ce 0xe41768af90eee 0x1b9c30687c28073 0xe41e48a7904ca)))) (q (q (q (w 0x1dea01cc0390c6e 0x2dec34f42658326 0x18de3ac878885db 0x2d323bbc0eb13f1) (w 0xe9a18ec31d0646 0x18ac289432393da 0x29843c4c69f04be 0x26cc5b8880f0e7e)) (q (w 0x20523e1c12f06ba 0xeaa40ac1bf03aa 0xc2c07484e70dfa 0x235c425888909fa) (w 0x7340e381b91302 0x2c4a37ec18f0396 0x744444884b0256 0x23260c78495037e))) (q (q (w 0x1a9a4f6c5ef0bc5 0x284c34f49f98992 0x284e324853306ce 0x178c4d0c9a10bd9) (w 0x1d64466884a94f3 0x1a7c4c0881703a2 0x235c29983671426 0x238a40bc18f0c92)) (q (w 0x2e7c44448cd841a 0x35c4754a138382 0x4b440b8ba30bde 0x23242468a1311ae) (w 0x63c25086fd10d2 0x1f5c36f89b30fba 0x15c42b6803911ce 0x2b34096481791d2))))))) (q (q (q (q (q (q (w 0x26cc3a787dd0752 0x139a464c48d1302 0x9640694acd81d6 0x1a744fa85c10b86) (w 0x1f74407861b0c3e 0x116c026851695f3 0x1dde180877696d3 0x2e7e1eb83cd114d)) (q (w 0x15e45f0c6470c5d 0x2fae3b287cc97c7 0x13f4074819916bd 0x18bc409868097db) (w 0xe9c55c86849027 0x1e4c52087591002 0x2ff603c818297f3 0x234a599cb330af9))) (q (q (w 0x2762600c38d01ce 0xd8a4ecc4e900e6 0x2364470851f0246 0x2e8a604c82d114a) (w 0x2cca605c18f06ce 0x18bc07a80ef00ea 0x48c33c817f0302 0x2a4c29087bd0c46)) (q (w 0x174421186f51542 0xea4307874f0eaa 0x1a8c1a7826b0bde 0x132460588eb0d4e) (w 0x22244348c090932 0x235c4c0882d092a 0x74c0e881bb038e 0x229446c84fd1096)))) (q (q (q (w 0x63c01c88e70792 0x2fe431b462388da 0x147c24c84e70f26 0x3a41858b130246) (w 0x74444488d71096 0x125459781bf03aa 0x15b4311818f0792 0xd8c43446378ae2)) (q (w 0x6ec0e388d71112 0x229446c88e103a6 0x2eb21b1c82d031e 0x22240e088d71192) (w 0x274c1b1884b161e 0x63c28f81230d62 0x1cc2354363891a 0x138c09183cb0302))) (q (q (w 0x108c37a8a410a42 0x9ac1d4860f0e9e 0x23ac35386a3069e 0x235c4c088891816) (w 0x12340c781d30376 0xd8c24c86fd10d2 0x3a441184e68cf3 0x183c1e58aae9193)) (q (w 0x1a8c5fc826b09c6 0xc2c60588eb0d4e 0x22240e0808f11ae 0x21a433c884b1192) (w 0x126426484ad0dfa 0x188c31b848d06c6 0xf242b8856d031e 0xf2c1ea88cc86c7))))) (q (q (q (q (w 0x2b8c5e18a848c47 0xd8c47446378a32 0x2fb21b1c81711ba 0x704425888900f2) (w 0x1bfc3a0467983a6 0x205e07b8b628dfb 0x232607481911715 0x2c3a466c46d0ae5)) (q (w 0x17bc5ce4b138332 0x2a4c342812d0c92 0x268c3a98755133a 0x235c416830b09fa) (w 0x6ec0e081bf1096 0x3fc2648a71034a 0x239c2b8856d031e 0x23a41e4803906c6))) (q (q (w 0xd8e1bc816c81ff 0x17ec069475390d2 0x53c54247558bfa 0x17c430d4b3382a2) (w 0x2e2c60088d4975b 0x1f0e09585330f86 0x212a5f6c6e104bd 0x74443488890f86)) (q (w 0x63c24a8b2f037e 0x15b401c88e70ae2 0x97a5fcc8dd0792 0xe9c151874f137e) (w 0x235c46a88d315f6 0xe441ca8b9710d2 0x5d40dc81bb0382 0xb545a64c01831e)))) (q (q (q (w 0x1a8c35386071813 0x302e3358b0b0d1e 0x3fc6058bf911d5 0x17c440a4bf98792) (w 0x15b446d8495165e 0x1b9a40ac5710792 0x30464758c0f8cd6 0x23941e480ff102a)) (q (w 0x21a240ac8dd17f2 0x74c0e6884b0f86 0x1f0e6008889031e 0x26041d58af10c41) (w 0x1d3c3ee87c311ae 0xf723e1c18f1366 0x1f0a578c6d50eda 0x239c24688eb08da))) (q (q (w 0x239a5fcc56d1816 0x15b4246846d0f86 0x205401c857111ba 0xe45fc8c1101fe) (w 0x3fc40a88dd0ae2 0x48c28f47c38792 0x4a45e68afa902b 0xd9c464874f074e)) (q (w 0x26cc44488d71096 0x6fc0ea81d110d2 0x15c40c78495165e 0x1482464c3c90ada) (w 0x30062028bf98246 0x302c464c8c911d5 0x2322608c3c901fe 0x235c1d3834f0d4e)))))) (q (q (q (q (q (w 0x1a3c3a782f3075e 0x304459484c91366 0x1f0c07f8571031e 0x1ee45bf48c98792) (w 0x1d3c37a8b1316ff 0xebc44488d7165a 0x1a3c091818705e6 0x302c264852111d6)) (q (w 0x20b40c789c90846 0x2bba0c3c56d091a 0x11b4096861b075e 0x2c4e33586a2825b) (w 0x4b42f785f111d6 0x61c47289b30fba 0x1f0c2b685711192 0x146a07fc0ff0792))) (q (q (w 0x13ac22c8499080a 0x288c3eb8a3b0efa 0x61e2118a78825b 0xbcc3e1c6470d1d) (w 0x14cc09787889193 0xeac36e86208f13 0xa8c55e89a294f3 0x23544698afb01d6)) (q (w 0xe441ca884b11ae 0x239c53881bb0382 0x20b42b8818f0072 0x3fc2b681a5091a) (w 0x4ac299851281ff 0x191c3248b9c957b 0x26044c9884a95f7 0x63c0e681c711ae)))) (q (q (q (w 0x19c616c86709327 0x204a4c9c1cb1325 0x2ed451187ef133a 0x1a8c33886a89027) (w 0x1a9c01285f68ce3 0x2f141e48665180e 0x1e022fbc47911ce 0x260c22d83d7009e)) (q (w 0x2384206813b0bba 0x2dc43e88479114a 0x303209dc7d70efa 0x7ec09d88e50b06) (w 0x170429387650f7e 0x267450686810aca 0x23644708a230fae 0x236c23c88e711d2))) (q (q (w 0x10c44748bb50b26 0x2cb646d88dd0bee 0x1034055807308b5 0x239446b82790f36) (w 0x181422483790c3e 0x1a9c43485ef0896 0x1f742b2852d180e 0x1f5c4d9877d141a)) (q (w 0x17dc596864708f2 0x17de47588dd11b6 0x188a3cdcb750d51 0x138c1ea88e30b06) (w 0x204a311c34d0932 0x2dc36a481395f6 0x176c28b8053165b 0x2da436a4b75881a))))) (q (q (q (q (w 0x15f431a80b9114e 0x1efc40985ef16ea 0x14a429387650ece 0x15941ea83cd07ae) (w 0x1df450684e309ce 0x28ec3f78a610fa2 0x11e45118b710fae 0x236c45288d911c2)) (q (w 0x103458d48138942 0x144422885649637 0x28ec5308a0d09c6 0x2da65118b710fae) (w 0x204e474881311bd 0x234a5bac07d154d 0x2e761ca88d50546 0x17da5b4c4a116d1))) (q (q (w 0x17de46e88df1026 0x21a446b83790d51 0x1442409c1970346 0x160c24c85e3080a) (w 0x2a542fb4bc5869a 0x2b642b345f791be 0x30360d8884a980f 0x1a0a608c1b1074d)) (q (w 0x304e2e186210442 0x18c434185b70af9 0x304c0f782bf0586 0x17f42fd87650f7e) (w 0x140c27f869b0d3e 0x1fbc4ce8a4d1526 0x288c5b88b411022 0x1a6a60ac4790c92)))) (q (q (q (w 0x192460a8c178be2 0x30565b88a4d0a56 0x193460cc4a10c5d 0x1d943df81ef0afa) (w 0x16dc2e185c104fa 0x1fbc23c861b0c3e 0x14a45a08a931446 0x113c2fb4c1b8a4e)) (q (w 0x23a460a850b0ab6 0x17de47088d9114a 0x70c46b898113cd 0x1414434884b038a) (w 0x63c2b4856b0a5a 0x307654a8810838b 0x12842738ba511ad 0x189433885ef1836))) (q (q (w 0x7142fb83c50f22 0x11e44d987d7141a 0x30544758a95183a 0x238446c88a511d2) (w 0x145c0268b2c982b 0x116c00e84a109ce 0x2a5460a840d1306 0x307429485270ece)) (q (w 0x28340e285f707d6 0x26cc3be879117de 0x236447084790fae 0x2e620e2c8e9114a) (w 0xf0c5d845f78546 0x2e661d588d6965b 0x142c2c18b2d1789 0x30562c18b44965b)))))))) (q (q (q (q (q (q (q (w 0xf5c274801908bd 0x307e4d388e49837 0x196a610c5830bc5 0x308e3408687058a) (w 0x260a612c3790765 0x307a613c4e30a1a 0x239c47181fb0276 0x236447087650f7e)) (q (w 0x1fe461185b507aa 0x309c1e583cd0782 0x1f5c51d899d0efa 0x14a446c88e11446) (w 0x307447485270a56 0x190209dca95038a 0x10d422c41c58cce 0x6436a4c1d8872))) (q (q (w 0x307e22e845900a2 0x138c27480bb0951 0x65c0d68b929853 0x13a42528c1e9857) (w 0x1e9c3b083cd09c6 0x308a616c5430f46 0x1c242d587f50b6a 0x30be2bc88e303f6)) (q (w 0x5ec44481470319 0x12a460f87869863 0x30ce27184e90176 0x30c261ac473079a) (w 0x30c6070818f00e6 0x52c61bc4290a41 0xd341f583c09873 0x138c61484990f0a)))) (q (q (q (w 0x30ee47388d911c2 0x30f61e484ab0699 0x1a7261fc0cb1509 0x7bc2fe861f04b2) (w 0x1efc2be8631057a 0x304c34085c10eca 0x26743f78649162a 0x2a4c5b88a4d1446)) (q (w 0x1a5c3404c419682 0xf2c4d34c438c36 0x174462088e71876 0x28ec45288d911c2) (w 0xda2620c8e31446 0x2be41d182c304b2 0x2be63248b150d3a 0x94c0f789f50475))) (q (q (w 0x7ec16885d90822 0x23942f8861f15f2 0x229446c88e11882 0x2dc452687d11366) (w 0x16dc3df8b411526 0x1d843b287190e8e 0x310c2da85c30b82 0x238429e85390a6a)) (q (w 0x2a4c511899d11b2 0x1f5c506856b1682 0x309446b474788f2 0x10fc30f82790746) (w 0xbcc6158869185a 0x11e445288d911c2 0x30b257cc8eb031e 0x229446c88e11856))))) (q (q (q (q (w 0x30b61bd8b4c984b 0x191c57d86a70c0e 0xb9c46985b10416 0xf2c61884e70c56) (w 0x10d460e886908b6 0x1a1c2da8c250a76 0x1cdc46e8af9136e 0x288c4ce8a3b0d62)) (q (w 0x15ac5a08a930efa 0x23ac23c87d7141a 0xbcc08f884a95f7 0x139c34380e10212) (w 0x16ac24c85b50802 0x160c1e58623166e 0x236457d88e71866 0x288c4ce8a3b114a))) (q (q (w 0x28342b5818f0efa 0x2a543a384790fae 0x139a084c13b11d2 0x116c2eb8c310c4e) (w 0x14ec21f843510d2 0x237457c89b7184a 0x2dc43e88a231476 0x15ac5a08a930efa)) (q (w 0x188e23c87d7141a 0x2be63b087a30a85 0x10fc21a8c2f0bad 0x23644708c2b15f2) (w 0x188c61a8c330796 0x2364471810911ca 0x288c4ce8a3b114a 0x15ac3be8b710fa2)))) (q (q (q (w 0x1d1c23c87d7141a 0x42609d88e9152a 0x2e3427186271865 0x4242c983d5047a) (w 0x4ec47488a511b2 0x267451d8479152a 0x4263eb877d1446 0x84c4448b330a41)) (q (w 0x16c446b89b50f8e 0x16d422d8405174a 0x26dc34083cb1862 0x21a427184e7176a) (w 0x42429b84bd098a 0x26743be8a0d0ad6 0x11e451187d71476 0x4ec46e88e9152a))) (q (q (w 0x116402884188213 0x111c053413b88ba 0x188421f86028c47 0x1d1e2db86038c36) (w 0x26d621f84350bad 0x1f3a084c1091021 0x107c61e4afb8dae 0x30541e2834c966f)) (q (w 0x42654a8108984b 0x30da617c1ad10d1 0xf0c3084c3182ae 0x30842f6802504ce) (w 0x2140c64c378b06 0x21a441680fd028e 0x2b640d681b31096 0x281c46b8889031e)))))) (q (q (q (q (q (w 0x148403285ec810b 0x65c3a988d69883 0x1d4e2b587c7031e 0x310e2d983fb0b59) (w 0x21a4444853d1351 0x2a9a0a9c14d02a6 0x1ccc0bf49a980f6 0x31161c288d68e67)) (q (w 0x12d2623c74f0755 0x2cac624c521019e 0x15b2625c3c7083e 0x7342b84c4d87f2) (w 0x190c0918a36989f 0xc242c04a378a3e 0x175419b4c518506 0x314e1ab89908bab))) (q (q (w 0x3156215800d0965 0x229a5fec0e917f9 0xf542714c5781ea 0x316e24c84e298b3) (w 0x315a62ec67d0d3d 0x144c27585110266 0x2b4656888d698bf 0x2e1e4348a7f170d)) (q (w 0x21a446b81ab15a1 0x2e1c5dd4ad1905a 0x238a568c8d715a2 0xa0c1d24b87934e) (w 0x195432987550612 0x2b425ddc6a10d3e 0x2e1c47249939326 0x116c22e840d07aa)))) (q (q (q (w 0xffc1fc882d00f2 0x186a568c46d0922 0x318e2388c618bf6 0x1ac43ac89930ae1) (w 0x264e474810911be 0x116a632c4050a41 0x222403c87411802 0x237c2b8818f0382)) (q (w 0x1df436f89930212 0x2372600c47b0fae 0x20b43a08c010256 0x7040ea88691112) (w 0x264c2b8818f039a 0x1f5c36f810911be 0x4242b888de9327 0x264c5d086709803))) (q (q (w 0x3fc1e3810911be 0x212a633c10911be 0x7040e9888917fa 0x2a4c36f861f1302) (w 0x20b40c78b410fae 0x15b423684910383 0x264c33885ef1802 0x319c1e2810911be)) (q (w 0x33c216852097fb 0x10b659484b5001a 0x2d32568cad10071 0x2ae41d34c6786de) (w 0x19e446b4ab9936e 0x269c5948ba30932 0x1aa4323834f17f6 0x70441685ef0d46))))) (q (q (q (q (w 0x11b41ff849107f2 0x264c474844f0ada 0x63c5fe80390786 0x19e608488df1802) (w 0x26042f780d70751 0xe423684910382 0x1d640c7899317fa 0x1b7c50988d70d62)) (q (w 0x300433c88dd0fae 0x237c2b6810911be 0x1b5c3fe41098212 0x6340a388688cf3) (w 0x11742b480730a7a 0x4b45078a0d01c2 0x264e1ea8b410fae 0x186c30f82250b89))) (q (q (w 0x15f424c862f0d2e 0x1c243e689930a3e 0x1c9c3b281b5028e 0x14f429c884b10d2) (w 0x15a427b84ed09e6 0x1fbc5498a0d0ad6 0x11e45118b410fae 0x42433b88d911c2)) (q (w 0x23ac2e8888911be 0x3f461f41b591ce 0x10a422d8073031a 0x51c28f8521080a) (w 0x6b40d888691096 0x2d045078b93031e 0x237c0da80fd88f2 0x8d419b41b59112)))) (q (q (q (w 0x234c2f782a30bca 0xe441ca8af711aa 0x2dc439f8889172e 0x171c33949938b0e) (w 0xbcc323868c9747 0x1c0c38c80948d1b 0x2ff64dc856897f7 0xf2431985c715d9)) (q (w 0x2bb628f8b030932 0x51c19c835510d1 0x1cfc6058aed0246 0xa8c5118b710fde) (w 0xe441ca88d511a6 0x4244448a0711ae 0x4ec3b7872695db 0x13cc1ea84351607))) (q (q (w 0x3006260847917e2 0x234c15183550671 0xe441ca88d711aa 0x30042b54c3f8716) (w 0x283423c8c698ad2 0x238c5a087d7141e 0x239c46c88e115da 0x222407e85d111ba)) (q (w 0x237446f81b511ba 0x6d65f585c481fb 0x8941fb85350a72 0x186c30f85690ad6) (w 0x2d043eb8a93141a 0x11e45f5c5f115db 0x19dc46c88e10b26 0x31ae47588e50212))))))) (q (q (q (q (w 0xa8c19c8bc10c69 0xe441ca88d511a6 0x175a636c889172e 0x1264202862f0d2e) (w 0x21a40a3851f0a42 0x1cfc6364c6f8a7a 0x15ec5118b710fde 0x23746358c7191c6)) (q (w 0x1a82635c8eb11ca 0x14f41ae8569140a 0x237c63588e6940b 0xe8c1724c6b81fa) (w 0x235c469862903fa 0xe5463685ad0d3a 0x31b64448b970716 0x2a4c30d861f0b6a))) (q (q (w 0x1b6c3f7873f149a 0x17c45118b711682 0x31c423c88eb11ca 0x239c63588eb11ca) (w 0x3f42c488df11ba 0x31c601a821498d7 0x2ad25cec3911739 0x147c2908499080a)) (q (w 0x16b463885aa956b 0xd3c2ea863098e3 0x17bc35186a90c8e 0x235463885b50c36) (w 0xe441ca8b9d17a2 0x2d043f7873f1526 0x4244738a2316e2 0x51c61f88688bab)))) (q (q (w 0x1cfc3e88ab50246 0x15ec5118b710fde 0x239c23c85d511c6 0x31ac46e88e50b12) (w 0x3f607e888911be 0x212a2eacbd118e1 0x31ce46b8c6b864a 0x31c25e9c64717a5)) (w 0x16b45e8869305de 0x5df 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(18,1094505017351143598),(28,133605763907758),(29,16616688732438838669006218255830958086),(45,16912859265),(66,8080457604843490779166),(71,113810124980367),(74,1342130966025822218),(76,1058466323049865370),(105,2028448957264014187371642338213922),(107,16980475965),(126,599230685280065922371274006558),(127,1013422079767593088),(132,1116988373690204239),(150,66193411413766167700488214),(157,6775141880085588885621298107613254),(169,58490474125281666808543006609990467672),(195,9298217483321558556876),(210,13825851487),(218,2434149150677748508063339809095720),(224,4563973012619874636025981307584591),(226,1139544311555596466),(237,80273610948643),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(247,14905419600110310195234),(248,95117554827398),(249,99515601338502),(253,194621209362531),(257,1324087979945549830),(258,1324114368224616454),(262,1117019716349132998),(266,819750800968704134),(267,1035927981128999046),(285,1342104577746755594),(286,1693419988130259032),(290,1058439931279917086),(292,8966176068551625236614),(293,837765199746654346),(294,1053944579064430763),(295,1053944578930204810),(303,11585118278274758623261),(306,24181431293125247895814161),(319,15089733908563597910026),(330,864790646137094288),(340,11289920813158069854226),(341,11289920815357093109778),(348,837769598330101906),(357,126034796609696959604080660),(360,70728580490922936001871946),(374,4722929496601049923644),(375,1121523866068074670),(376,6789203555527439859766),(398,1121502422503899308),(401,4722789856972772933664),(405,1116998273120780461),(417,100949254004975754705240143),(422,1094503916161794222),(433,9334921783996583198868),(480,14794739153262386675778),(494,12027736546106405347334),(522,12175256455500821782538),(523,12175328513094859710474),(524,12175328519691929477130),(534,8929278094398979686604),(544,1139544862452498635),(550,8296213658008196325213164938575882),(577,2028478670243140771177216585777168),(596,12470512453668838203410),(620,36574286205933820859310130),(623,3039591),(702,194620672491619),(703,194621209395299),(704,11806479192865622130736),(706,15705358563),(707,16242229475),(708,16242262243),(724,133056142303399),(738,13282196222757367775272),(746,9187523510829667762350),(763,869290393312092211),(769,500916914270835242448950593916315722383426),(785,62871706699349633019265160),(795,66196474086762586370695314),(796,1139544862050042060),(812,13724918087124272185396),(813,13724936101522781667380),(814,13724936103172250435636),(824,1139547061408858324),(825,1135044011537268948),(828,13761721467540317995042),(838,136904767873081),(856,28992077918),(867,14351864145614343323654),(868,1035941727305842822),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,2312442300355490579888528234397714),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,9298275992726473170974),(877,3449143),(878,3023169),(879,3514655),(880,3547451),(881,32644834489263166379982928),(883,139104597393612),(884,3514649),(885,3547417),(888,2596388618048186536226288233037846),(889,3514653),(890,3383583),(894,38689094571355955815202833),(895,19261292638),(896,14499591230488700059682),(897,14647165183078376472610),(898,14794739135668052885538),(899,14499591248083033849922),(900,3187043),(901,139104933011640),(902,3186983),(904,3252519),(906,3350823),(907,3186987),(910,3350827),(913,3350833),(914,3186995),(915,14315123807345938333762),(916,11326598117525976858630),(917,3350835),(918,3187015),(919,3383607),(921,2596388618048186500197491214073878),(923,3547447),(926,11585118263981107462170),(927,3416379),(928,86441664446133808216096785),(930,1012672734756945604285477224482),(931,4103511361706986547238525150220001306152075330),(933,3350845),(934,711649014735487006),(936,14056995480657136648224),(937,479159612989568655823380710178697578676255),(938,2535571101611267883558907536539682),(939,2892097),(940,3547457),(941,3252579),(942,13097638698481107927106),(943,3252597),(944,14647165200672710262850),(945,3285347),(946,14942313105852063088706),(947,15052993570294320398402),(948,1035908187906162790),(951,3187019),(954,3383631),(955,316949224343168704756314464281),(957,24181431293125797785845777),(958,3514703),(960,247615513981974117185715519494),(961,3187027),(964,517286693199637728055689100903967571271709),(965,2842967),(966,837771247731761298),(968,3514711),(970,12728703817006916894786),(972,1657452764567797840),(973,76473265796096880548749403),(975,16644423809),(980,1089951383434608754),(985,13023977843319485825112),(986,1116972981198831736),(988,1288059732145463322),(989,27808651491856696322809878),(990,111228259737975696661471312),(993,16711614581),(994,38690238436163498361454672),(995,12986944725439260139551),(996,10551974489564368805902),(997,134156726853715),(1000,3416427),(1001,3481963),(1003,28723642462),(1005,563003285842886688),(1007,936862532081139847),(1009,10551947470165694996502),(1010,104575551798932479471476767),(1013,13651153631026661179442),(1014,1116976274834137143),(1015,3449203),(1019,576509135513116703),(1023,74961665795191935515181088),(1025,12765709902292852490266),(1026,4464634540025912688710),(1027,576512435256180806),(1029,810746350761476242),(1030,14942407690241203339330),(1032,4722803383716721393743),(1033,9335115446473114001439),(1034,14698561563),(1035,95661404184599),(1036,12986944728738331623441),(1037,282280554095039643588122443794),(1038,262466865186225991416331452422),(1039,38689205292379185615208470),(1040,1013405584206733391),(1041,23019389022),(1042,114363102478407),(1091,930969599633468175431185702961),(1107,2028466290842674116885172300431366),(1109,819735405792378934),(1111,837749804301860922),(1113,864771402066083904),(1116,981864992377716826),(1118,1008886590141939808),(1120,316950433453554850310979829825),(1122,96718788228419618752167965),(1124,16711065657),(1126,15100805201),(1128,1134987379708313724),(1214,13429788191944845393964),(1215,4722789856972504432672),(1216,105564794388529),(1217,1504255607157899334),(1218,196819561537571),(1219,113813011112078),(1220,16617155289764583561958767352223170594),(1221,783713206245531681),(1222,2629919),(1223,1117019166458323040),(1224,4722789856972772868128),(1225,40213913808255574365247450051523608606),(1226,5801383230797183359292692140400662),(1227,932357836364718222),(1228,932357836364963985),(1229,2596381181641910286021285139103758),(1230,3449209),(1231,3088705),(1232,9298226495469085360330),(1233,11806344084876599492625),(1234,8264979067335235330075),(1235,1094503917638443206),(1236,136126905264829674339568550660943521112070),(1237,316941969755170267668999782422),(1238,4612109392529710120989),(1239,8486484160886587252763),(1240,139104933011692),(1241,27717009502),(1242,1630361895557636173),(1243,4722911482202540408888),(1244,23690477662),(1245,4722803383716452892704),(1246,708167898059727413310809956374),(1247,3383611),(1248,711647912471961630),(1249,3481959),(1250,1914086473058533414),(1251,4722911475605470642232),(1252,129207314825423),(1253,95664021446673),(1254,12282347584),(1255,783713203091152929),(1256,116562259992721),(1257,3547423),(1258,2515288693821595256373964144181282),(1259,113813010628679),(1260,103370832354882263428808719),(1261,6490910862178492698276088439570464),(1262,932355637073027214),(1263,86441664500191847218667534),(1264,1008885485730537503),(1265,20106703344301110340738612848971055138),(1266,111225898316013242266624048),(1267,1020099165956288421698866642976),(1268,1094477525801844870),(1269,1013423728900579470),(1270,129207784521837),(1271,11437526296992653131814),(1272,4722929491653247500336),(1273,1135043461982617785),(1274,14020088512500382261301),(1275,11678244918),(1276,139102516830396),(1277,139104596893867),(1278,2629947),(1279,725165861937872960),(1280,133604756594787),(1281,2028478672963555933725056765018140),(1282,2596457946921811380661609713369117),(1283,1581086),(1284,5940563246797531381790),(1285,720660062952030265),(1286,3514721),(1287,3481935),(1288,11584825526706189361181),(1289,10552551026192572227675),(1290,14631026783),(1291,3383643),(1292,9334921783996583149708),(1293,2842939),(1294,2580767),(1295,3121499),(1296,95667176087585),(1297,28186771550),(1298,120410416455834),(1299,123709286916303),(1300,8301989711202151415872),(1301,138549069316191),(1302,13825720415),(1303,12885680192),(1304,36574286084320138514333728),(1305,2629943),(1306,1445686270402805782),(1307,94909679945351480543248443),(1308,1292563883072208918),(1309,3449175),(1310,2810143),(1311,28413003703170326669246486),(1312,3383639),(1313,3088727),(1314,1292563883072307222),(1315,2810191),(1316,1117015865104736310),(1317,2892119),(1318,3416445),(1319,9150593972441799458873),(1320,11548112178695171801122),(1321,15033679967),(1322,11584848044704326213661),(1323,4722789852024635015190),(1324,18136064257745605194104854),(1325,1139547611231699122),(1326,1094504467595583658),(1327,12987084341976316379168),(1328,3416411),(1329,139104933011688),(1330,16644571265),(1331,2744607),(1332,133605831123122),(1333,16644833409),(1334,16712106041),(1335,932340790109265950),(1336,11678236767),(1337,113261375897695),(1338,120410617798795),(1339,1134992872366907451),(1340,38689463510759173253365792),(1341,8486340029205837258813),(1342,8929061886975671803965),(1343,1135002774078496829),(1344,1612355193964904486),(1345,136350046027871),(1346,95667310641286),(1347,8633787858466026315806),(1348,8929278060856559296542),(1349,8634085096041432768608),(1350,8670987641972487217325),(1351,8486340030308973068315),(1352,4722789838828884639758),(1353,3481969),(1354,136351119581273),(1355,129206173802669),(1356,138554371612844),(1357,123159598211216),(1358,1040445877024571527),(1359,3039547),(1360,3383667),(1361,3039543),(1362,113812742193233),(1363,2028448957264014187361744988487686),(1364,2028404384168011861222355525255174),(1365,129207784136843),(1366,3416435),(1367,1058466322848465038),(1368,129207784038539),(1369,37783396492989187129532466),(1370,916185046192895401651203825762),(1371,16980541501),(1372,6490997509518503701202938517454880),(1373,7084261359569871495198),(1374,104576695506072249255059485),(1375,16980082805),(1376,16980476085),(1377,11585073225236054728730),(1378,16980541549),(1379,134706416476306),(1380,13355960682153647882282),(1381,16980082797),(1382,12617996333166321131545),(1383,1950091627960090666),(1384,6774926514488539492435702890225695),(1385,2028463814962558657141726528421898),(1386,139104932765884),(1387,14020102025498220789820),(1388,95664021446681),(1389,9150449786876590481433),(1390,12886204480),(1391,13577380167729191452720),(1392,3449191),(1393,114363102093451),(1394,7084252354570109820987),(1395,12885426206),(1396,15638208713),(1397,8634112159971199967296),(1398,174245343485111210921746199892062705827872),(1399,16711614569),(1400,2068998919981883390543564107759622),(1401,136905574105288),(1402,28412671679791398406799377),(1403,52592996082728572103131166),(1404,2515266406971510306941989988876316),(1405,13318999609771288756258),(1406,86444616281004057234194446),(1407,7637843847213575487627),(1408,3023201),(1409,3724368744495445259213762556098501381221564482),(1410,133605361361050),(1411,1058466322915647686),(1412,316950432973840415854866948125),(1413,16712106153),(1414,316932297167909149824252117014),(1415,1288047087694594073),(1416,2842911),(1417,139104932954325),(1418,38690238458685344117882936),(1419,4722803383716721393696),(1420,4722789871818260496410),(1421,38689574254288856049926223),(1422,563003285842837578),(1423,1117019716349132871),(1424,127007620407462),(1425,1099011915513651410),(1426,1292566082363932698),(1427,139104597024941),(1428,1053962723422486732),(1429,129207314825421),(1430,57494040027610030316928122996459798619),(1431,123709354000541),(1432,7505387856700126030729720984199195),(1433,986383986577334406),(1434,2596457946921700691196017059119164),(1435,8966176086145422131374),(1436,1630371791766306890),(1437,109412682498185),(1438,2028448958170856148560897942634506),(1439,8523328116589763641482),(1440,28455207006),(1441,123709018054801),(1442,9298276039463033012434),(1443,856686849419560108616812060701),(1444,12507189738243388162054),(1445,86441664356061815668711446),(1446,98967724851368),(1447,792339660002100404506197426208),(1448,134156727500883),(1449,1139539913509281994),(1450,1139539913509298381),(1451,7637735751472508313633),(1452,13577380158383074320457),(1453,9334903777290224918555),(1454,720663361889615895),(1455,28413003757213522197659662),(1456,13577380158383141429327),(1457,11677417526),(1458,28413003703182971120115738),(1459,871548476862227118711013711904),(1460,316947410253463010211216949327),(1461,4722789854223926706202),(1462,576512435256082454),(1463,38689094625413994817773590),(1464,27918336094),(1465,96721149902591346377883680),(1466,136126905264829674339568550660943521112074),(1467,139104060186785),(1468,70728580490922935733420092),(1469,25569525854),(1470,4722929496601989464156),(1471,708176964929587479110387712024),(1472,145657470096019569166547312004427082432546),(1473,15200693646216236204092),(1474,1035942277397692616),(1475,8966176093291911954534),(1476,10551947455322220896281),(1477,4722789838828884672534),(1478,69519654671306107803910214),(1479,1121529913314812104),(1480,1843281),(1481,11677466654),(1482,15101075609),(1483,95665900724254),(1484,96721149902591346109448224),(1485,576520132911415376),(1486,95668182868019),(1487,247615514018881117783767400466),(1488,15906644173),(1489,9298280542513240113353),(1490,12953436183),(1491,130307229122760),(1492,4722789853673566847002),(1493,7343049349592778218679346689310795),(1494,13577380167729191649360),(1495,123709018022033),(1496,8707921672962785788108),(1497,4722911482203144437848),(1498,69519654671306109011869784),(1499,12550783006),(1500,113813010128967),(1501,4237577170420660731495846063642204999273381922),(1502,14698102867),(1503,2515308503280075497729613917339700),(1504,14697521179),(1505,114363102478471),(1506,57494040027610030316901101398695575643),(1507,7711315536895518933080),(1508,15101231311),(1509,1612355193965133894),(1510,12282347578),(1511,136905573720243),(1512,136904701657257),(1513,96723252624244119429414944),(1514,8560329705973794537671),(1515,1099011914909294775),(1516,1121523315976364201),(1517,119860996235443),(1518,9003105606939157627091),(1519,1044962122311254216),(1520,1666466560019808338),(1521,1666466567536140370),(1522,1040455772629418119),(1523,13208332681418425622535),(1524,8671005656920886976712),(1525,174245343485108735041667629131512907579424),(1526,15975443367817631907869),(1527,3514715),(1528,1504258906900783178),(1529,11677417502),(1530,1396146674501828639),(1531,74961887102077626917568600),(1532,14698496027),(1533,262473513392650549699564290058),(1534,4722803383716721328160),(1535,139104530301141),(1536,454634856566653743826283113118801976746050),(1537,1098995421160906905),(1538,9150625516332500189357),(1539,871562380652864333614804566041),(1540,851282046076944552),(1541,1139547610694721710),(1542,783709904556269601),(1543,1139547610627612876),(1544,96718788372538105631539225),(1545,113652604423940673194557481),(1546,76171477315286115515269330),(1547,14020102025498824892508),(1548,1666395641519816795),(1549,103375480425478781204512775),(1550,12322848430735546228806),(1551,67963555842068352477073370509482319890),(1552,1094504467595583690),(1553,7627107077052457967525339046019156),(1554,76171477315286115515252910),(1555,6937411057715033451439006467874886),(1556,846853145309238580850943754310),(1557,95664021446685),(1558,9334903777295661858973),(1559,783712103579525153),(1560,129207314636939),(1561,3813882065134348640283395877810807422956617762),(1562,3813882065134409497416331757606895766878044194),(1563,9298253517067185111214),(1564,129207314391179),(1565,56829263616899603234751990235419738182),(1566,8966176086145489240238),(1567,11585338992043653046298),(1568,1058470171944501387),(1569,127008761258150),(1570,12550783040),(1571,15200693613226860347424),(1572,1089991520575709386),(1573,133056679338189),(1574,15101141191),(1575,15101075613),(1576,11806479223652350386217),(1577,38690238337060664039047200),(1578,8043735295270669877451),(1579,16617195854583186365523331486006304786),(1580,12618036868861905223759),(1581,1540347077346394182),(1582,940873120095347681622732800057),(1583,31608786470838291406244759275742157847980115509279),(1584,13577380167728990126157),(1585,13577380167728990117965),(1586,14698102859),(1587,9334903784443024359592),(1588,32156760419970205038346152717172181787529873735712),(1589,1121502422503899160),(1590,19084657603967005449409958289682078969588695636488642822938654),(1591,503678055052076747761843985121332245045341),(1592,8560329705972183711912),(1593,1121498023718289432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d410982a511a5 0x15f405884a5150a 0xf3439387090d8e 0x7403d84b90b66) (w 0x260c22d83c90796 0x178c202841f0852 0x171c30d8c630bde 0x236447082ef0b6a)) (q (w 0x11e42c985d1114a 0x26f415388d498eb 0x1b1c25280ef0c6a 0x7403d84b90e4e) (w 0x260c22d83c9079a 0x146c28f8405083e 0x11e445288d911c2 0x31de19288d6937b))) (q (q (w 0x15a40ce81a318e5 0x18bc32386970d1e 0x186c63189bd0932 0x1fbc08485b50b8e) (w 0x2d045498a0f1446 0x11e43eb8a0d0dbe 0x14e44084c738af2 0x10144c184d3137a)) (q (w 0x191c264862f0a36 0x31cc339868b078a 0x239c0848c750af2 0x283c51187ef11d6) (w 0x1f5c36f8b411526 0x31ce24c851a937b 0x13aa4dec9bd11bd 0x26a263ac4a501de)))) (q (q (q (w 0x117c24e847308de 0x306c63a84e308b2 0x5ec63449a987aa 0x17441ea812d08ba) (w 0x1f5c5068b41141e 0x26f4471812d88f2 0x3f446f88d911c2 0x19412549bd91ba)) (q (w 0x31a62e385aa9837 0x31e629a84ed0ac9 0x17de18a85f711a5 0x117c276807b16e9) (w 0x11cc1ea8c751352 0xd2c60d49a988de 0xd5c5e9869e8697 0x2f4e5f1868a96eb))) (q (q (w 0xf2426985c705de 0x2f8e202841f08b2 0x1a4a60dcc490a35 0x171c46b819d18d6) (w 0x2f8c1e487c70ad6 0x302c4738c1b083e 0x2a5c3544be388f2 0xc9c5a64a978c0e)) (q (w 0x16d434586930cda 0x13dc279884b0c06 0x23842b4856b0982 0x2f8a624c69511b2) (w 0x1f5c3f78a0f141a 0x2f8e0848a231682 0x148454b834b0bd9 0x2364470812c8697))))) (q (q (q (q (w 0xc94349412d91ba 0x2f8c09688e298d7 0x26f446e80fd11be 0x235c2da8c6a825b) (w 0x6740d1861b1096 0x23844d98aed0fba 0x26f62c9867711b2 0x6d25f1c357074d)) (q (w 0x187c1fb8c7b844a 0x11e44de4c7d8c36 0x147a63fc10911d6 0x17c463f4c818292) (w 0xd5c1d44c7f91d6 0x31fe63f88e49907 0x8ec328829f0c61 0x2294470871d0dae))) (q (q (w 0x14d4327869a990b 0x94c2dd8c850ece 0x2d642ec861b0c3e 0x11e42f884110812) (w 0x15ec46c88e105a2 0x1fbc4d9880f0fba 0x23945b887d11446 0x239c4758c7f11c6)) (q (w 0x102609680fd11be 0x1e443be89a908b1 0x2c3c5bf49a987aa 0x26a420285230246) (w 0x1a2c323862f0932 0xf542cd85b50d26 0x1b7c45288d911c2 0x1fbc57087d70212)))) (q (q (q (w 0x2d2a4d4c57b1446 0xdbc4c188d509b6 0x19b460d8b4d080a 0x1a8c3548af90cd6) (w 0x172430d85ef0be6 0x1a5446c88e10b6a 0x13cc260847911ba 0x182c06b83a696ff)) (q (w 0x19ac5a688d7085a 0xbcc16b8325064e 0x113c5bf86930d16 0x42446e88e501fa) (w 0x1d3c46f84f71096 0x1f5c3be86df0fba 0x102423c856b0ad2 0x237c09689b30f56))) (q (q (w 0x1a4c2f7879881af 0x235c1bc83250d52 0x6740d188691096 0x42406b860b832e) (w 0x102423c89b30fba 0x26a206bc8df01fa 0x11e406b88e30c16 0x237c47389b30fba)) (q (w 0x42409688e501fa 0x1c4a06bc8dd0812 0x2d4a07ec2030da6 0xdbc354412d883e) (w 0x1c3c10244098c0e 0x26a62028c1a8c17 0x2d4e1e283ff0ce5 0x15b45a98c4b01fd)))))) (q (q (q (q (q (w 0x2dfe08480d711ba 0x3fc22c83c51351 0x2e6a4d4cc4b07aa 0x3fc1e386730b6a) (w 0x4242b6846d16a6 0x23ac5bf88e50be2 0x185c3504b7f81ae 0x75446b8367135a)) (q (w 0x26cc407847b105a 0x1b543b949ad831e 0x117409d807b00fa 0x8ea63fc3d518ea) (w 0x2372642c6cf0e2e 0x8a41944c879896 0x222434983950376 0x1e43368b21140e))) (q (q (w 0x26a422d86a311c6 0x1f5c0e0877d0bde 0x11b42b88c1b080a 0x124441683ff078a) (w 0x2dfc2b68c8701fe 0x26a606b88dd0212 0x15b41e384431835 0x18ba5bfc0d711ba)) (q (w 0x10b2643ca230fde 0x26a45bf80ff078a 0x35e46e80d7089e 0x16aa216c0791335) (w 0x2dfe30d89a98b6a 0x164c2be8b9d0c69 0x1efc4c98c898ba2 0x2c743f784070eca)))) (q (q (q (w 0x128446c88e11446 0x14ac5b484ed09e6 0x264e44488e701ae 0x144c1eb8133114d) (w 0x264c3c88bef18be 0x229447087d7163a 0x2da427684f30942 0x239c06b88eb0a56)) (q (w 0x307c275499391be 0x2f445383d708f2 0x22942c9857d0c6a 0x1d943df87670942) (w 0x322e46c88e1080e 0x3236303837d0d51 0x1efc345857d17c1 0xf3430187650b6a))) (q (q (w 0x3234624855f184e 0x14a4293852d10d2 0x1a542e888d911c2 0x180e23c84a10b26) (w 0x144427984ed1915 0x1fbc3018b690a26 0x1f743be879117de 0x26cc3eb8a230f56)) (q (w 0x239c06b81090942 0x180e4c988df0ba2 0x18bc5a6857917a1 0x30b25f0c6470cda) (w 0x18cc32386a71616 0x13cc3b38c1f0172 0xf5427184eb0aba 0x229446c88e10942))))) (q (q (q (q (w 0x14b443485270a52 0xc9c020811e984f 0x21a46468c26985b 0x264c08488df0a5a) (w 0x1fbc3eb87910efa 0x238c47380d71446 0x11e460f49938c06 0x13b405b84070ece)) (q (w 0x144c28884eb09e6 0x238425083d516d2 0x1e443be88a511b2 0x239c06b87d717de) (w 0x309e3368b4c96d3 0x2d3446b83271819 0x1a2c349866d063a 0x17bc303861b0b6a))) (q (q (w 0x303660688d69917 0x2da2647cc8d10d1 0x237c30188e31326 0xf141e380fe8c07) (w 0x13ac05c8c1e9327 0x1efc3e08765079a 0xb8c20780fc96d3 0x116405c821b003e)) (q (w 0x15f41ea84eb0b3e 0x1a5c317863316d2 0x21a441086210c36 0x2364470852f0a66) (w 0x3f663184a1114a 0x15dc41089ad10d1 0x1f742f784490c36 0x1efc64445779366)))) (q (q (q (w 0x114462f87651112 0x229446c88e108ea 0x1172228c4a10a22 0x1b1c1e684eb0032) (w 0xa0c13e86cf0eaa 0x235c22886210c36 0x194405e868f0bee 0x18bc31a86470c9e)) (q (w 0x236447085e30af2 0x144c02a8c63114a 0x15dc2508511080a 0x3f45f78ba301fe) (w 0x1e445118ae10fde 0x26cc3ee87d70efa 0x23ac4c986730b6a 0x35c2e886030212))) (q (q (w 0x11d4453445191ce 0x27b434d861b0c9e 0x13ac2cf80b7003e 0x1144471858707aa) (w 0x3f42898511080a 0x1e445f78ae10fde 0x288c3ee880f0efa 0x19cc2da89b30fae)) (q (w 0x4242e888a511c2 0x128447586031326 0x179207ec0d711ce 0x2f8431782630af2) (w 0x181435486a30c8e 0x15e45d8445181fe 0x191c5f0862f0c0e 0x11441e185c70d16))))))) (q (q (q (q (q (q (w 0x142c2278a230fde 0x128407e81090c06 0x234a228c0d711ce 0xc4c2bbc84b01d6) (w 0xc4e336868f063e 0x181c07f85cb1699 0xb8c17845f78c0a 0x191c3448633052e)) (q (w 0x17dc35181fd01c2 0x16d42cf84a10626 0xc5c193857685c7 0x4bc202851685e3) (w 0x98c43488d50bd6 0x181c3548c8d0812 0xc4c34982f1169a 0x1fbc27582e30942))) (q (q (w 0x288c3c88bef15c2 0x238c2c383d50fae 0x239c06b84a108a2 0x3f607e81090c06) (w 0x1f12171cb4f11ad 0xb4423c85f10c4e 0x35c2958b1b081a 0xbc62da88e511ce)) (q (w 0xc4e3458647182d 0x239408489b3101e 0x23ac17880d70a56 0x2d32178c0fd11be) (w 0x1aa418bc37b06fa 0x2c6a204c52d10d2 0x17bc20484518942 0x4242e484790c36)))) (q (q (q (w 0x1f742da82f111be 0x35c07e88e51366 0xf542cd457791ce 0x2b842bb88e30af6) (w 0x3f447288e71446 0xfc463d45778b6a 0x11e44c1861f0c36 0x19dc46c88e10bde)) (q (w 0x8a42d745eb8b26 0x17ac4c183cb0812 0x102629385290d26 0xc544258c1111ad) (w 0xcbc15188d30632 0x1a4c32382f30c62 0x17bc3cd88d50d16 0x238c2bd85d70bba))) (q (q (w 0x1df43f787d10812 0x288c5b8874f0fba 0x162447389b30fae 0x35c07e88e5081a) (w 0x15dc08482f111be 0x239422888e685e3 0xbc617880d701fa 0x15b4509848f1301)) (q (w 0x35c5c886210ae2 0x1f7436f82f101fe 0x16d42e389b30fae 0x3f42c482ef0212) (w 0x184c2eb42f18212 0x2b843e884590b36 0x1f5c5118b710efa 0xbc4471857b07aa))))) (q (q (q (q (w 0x35c07e88e5081a 0xc5c35340d791ce 0x323a07ec52d10d2 0x128462c42f18a5a) (w 0x1a7a228c8230813 0x2cdc61b45778ea2 0x12c432245af8b8e 0x17de2f786a48bd7)) (q (w 0x21a41bb81ad11ad 0x180e16a8317169a 0xefe32c83bf0b89 0x146a3a8c0e702fd) (w 0x6c42b5479b888a 0xc5442588d709ee 0x11e45d643158632 0x1e4429a8c328f8b))) (q (q (w 0xf543eb88110efa 0x30d463d482188f2 0x204463c861f0a72 0x11e42f887c51042) (w 0x1df44d987dd0f56 0x2cb2411c7d70f22 0x1f1430d88e50bde 0x1f5c3ee8bef08f2)) (q (w 0x35c22785b51366 0x30324d6c8df0a56 0xc765a6831d063e 0xe840c783b311ad) (w 0x11e4310856904f2 0x191c344869f069e 0x13b420387648d13 0x1264271851109e6)))) (q (q (q (w 0x17442bf863f0f7e 0x2a9a4f6c5790c4a 0x11cc237804d0036 0x200c22f849b0946) (w 0x14ac2068b1b0686 0xf543eb8bef0efa 0x239434489ec8687 0xf542cd859f0686)) (q (w 0x203c3c88bef15c2 0x288c47187ab0fba 0x16d44d689b30fae 0x35c45288d911c2) (w 0xd0e46f852b0212 0x1d52344c68b0211 0x235c2cd83610b76 0x212c3df83250afe))) (q (q (w 0x31e427984f70eca 0x1a4c23c88110bf6 0x189445288d911c2 0x288c57087ab0212) (w 0x238c1ea85d10d3e 0x1a6c2f780d7165a 0x203c1a186890c8e 0x2fbc46f852b1366)) (q (w 0x23924d6c44f0fae 0x191c34d89ad0be2 0x14ac4d9880f0d12 0xd0e475834311be) (w 0x4ec1ea85af11c5 0x31e427987610ee2 0x174423c881118c6 0x237c08488d911c2)))))) (q (q (q (q (q (w 0x35c1a188dd11d6 0x1df44d987dd0f56 0x2392344c5b50fae 0x237c2da86890f8a) (w 0x1a264d987dd11d6 0x26b61e583d5170d 0x191c34d85fb1605 0x204463c84f30d16)) (q (w 0x42446c88e108f2 0x1eac1a188eb11be 0x1f5c3be89b3101e 0x35c34489ad0ba2) (w 0x23ac189810893db 0x239434489b3101e 0x3004410468993da 0x1f1447285af11c6))) (q (q (w 0x189445288d911c2 0x26cc3ee88eb11be 0x42434487d70efa 0x16d406b834311ba) (w 0x1dc427987608b5f 0x17444d6813b1876 0x208631288d911c2 0x235c12c83610dad)) (q (w 0x1a4c32383250d3a 0x1d9c112884b0d16 0x208c1fb861f09ee 0x208447287c50be2) (w 0x229446c88e108f2 0x203c3ee86250cee 0x1f5c3c8877d1366 0x237c47585390a6a)))) (q (q (q (w 0x35c1a181090d12 0x1b405243438b5e 0x29fc02181c30b5f 0xc9c46b8981169a) (w 0x2eda344c279064a 0xbcc34948218346 0x186c30185f69047 0x17de3d587dd0ad2)) (q (w 0x30224f6c2d518cd 0x1a3c4d886a704d6 0x35c1a1865f1616 0x2f7431f43438212) (w 0xd0c5748038966f 0x3943694b4f81ae 0x212c3c087bf09d6 0x166c344801b0afe))) (q (q (w 0x236447086210b3e 0x39603983eb114a 0x1a260c78a131731 0x1a242ba8ad1172d) (w 0x117420780e50c2a 0x2cb447189ad08b2 0x17bc2fd85f111ca 0x2fbc570869b0d3e)) (q (w 0x203c36f877d0f22 0x1f5c511874f0fba 0x189422788dd1366 0x1a2c331864711d6) (w 0xe45a7869305e6 0x39608480d70686 0x15de46b8a7f0aed 0x1b5415f80f114ad))))) (q (q (q (q (w 0x16ec00d87030406 0x238c2bf859b0b42 0x1dcc61b875b0e22 0x4ec20280510ee2) (w 0x23944d6845908ba 0x1a7c2fd85fd0be2 0x203c3be8ae10d36 0x142c4d987d71446)) (q (w 0x229446c88e101ca 0x1a2c32388eb0c4a 0x35c5a7869305e6 0x7542bb40e58212) (w 0x20b42ba818f0396 0x23ac072846d08f6 0x1a4c179868b0c8e 0x3960848343169e))) (q (q (w 0x12440c781cd05c5 0x1d3c171c56d0ae2 0x2d3c34982f31366 0x23ac46e853310d2) (w 0x35c1a1803901ca 0x14fc43445778212 0x1df421f82e31606 0x26cc3eb81c10e9e)) (q (w 0x23ac1f588d911c2 0x124423685710a16 0x26b42e8869305e6 0x3942bb856d07fe) (w 0x4241a180d70072 0x23942f881c081cb 0x15c4236849101ca 0x35c01c88eb0ada)))) (q (q (q (w 0x2ba434540e58686 0xd0c01c80e50cbe 0x209201cc10901ae 0xd743c440d7880a) (w 0x281c4ef88d481cb 0xf1c60d4109870a 0x118c2d181c1830e 0x2bf2171c423170a)) (q (w 0x126429281230316 0x1eac4e98a4109c6 0xd0e03985670f6e 0x35a29fc05715a5) (w 0x1594271851108da 0x1f5c3d5879117de 0x35e01c88db1366 0x15de039808f15f9))) (q (q (w 0x35a344c41b1835 0x2ccc57e47038942 0x138c24c85250246 0x119c5e183cb00e6) (w 0x99c125471188c6 0x19be337868e8eb7 0x2bca38fc7010e3d 0x2a123c4c3c50cd6)) (q (w 0x105a412c0890106 0x2e4a4d6c7270ede 0xf2c275817716ae 0x20b2509c46308ce) (w 0x235c0b481b300da 0x21a4192831d01be 0xd3c0ae868f1616 0x1a6c35083c90c8e)))))))) (q (q (q (q (q (q (q (w 0x63c09188eb16a6 0x178c2da8bd282bb 0x284c0ae8c8b0c36 0x10c421b84330ad2) (w 0x236447085d1135a 0x101447384a111b6 0x3e44fb415d80aa 0x113405b88890d8e)) (q (w 0x284c1e5807309d6 0x229446c846308ce 0x2eb205bc03911b6 0xc542ea44378b6a) (w 0x166a21bc4370d26 0x1a2c36385b507b6 0x18bc31a8647017a 0xb0432e49f78af6))) (q (q (w 0xf22509c62f0c6a 0x174c63e4a7f8cd6 0x27dc47184371426 0xf043fc80b708da) (w 0x162420587270ece 0x2364470815d11ca 0x13cc33b8039114a 0x203c3ee87ab09da)) (q (w 0x2b843c886df1366 0x13dc4258a230fde 0x144c02a84050e06 0x12843eb8bef0a22) (w 0x68c5f940b791ce 0x234c46b815d8546 0x191c3478315064a 0x1a3a4fbc62f0c6a)))) (q (q (q (w 0x13dc6034ad198ee 0x2bf630386a495a7 0x237a18ec31d0c06 0x302c60d40b7816e) (w 0x2d3e26489c8965b 0x2cb4171868b0ce6 0xb8e211846307be 0x11aa339c4f71599)) (q (w 0x61c34588250b46 0xf1c26484ad1536 0xb8c59689c91836 0x237401c88db0846) (w 0xc642ea42e3816e 0xa0c63b4acd8d26 0x191c32886d70d1e 0x187434d876704b2))) (q (q (w 0x16d45bc85f108fa 0x13b427b884b159a 0x229446c88e109e6 0x1eac3ee8437101e) (w 0x2b4221bc8e51366 0x187434d83a10c8e 0x2b342da8b790be2 0x10dc58b8ad91096)) (q (w 0x23944d9880f0fba 0x146c2568824886f 0xf22568c4671836 0xf1c3444b2d981e) (w 0xbbc2e38b2d0d13 0x10dc47542ef8b12 0x236c171858905de 0x237447388df0072))))) (q (q (q (q (w 0xc4c47242e3816e 0xf1460d431391d6 0x2a6221bc423170a 0x17b413384370696) (w 0x10de2c384230bc6 0x118c54cc40505a1 0xc4c2da859b0796 0x15ec01c88db11d6)) (q (w 0x288c57089b3101e 0xf22189c8e711ca 0x180c5b94b139626 0x1a941928617069e) (w 0x17bc3a7868f0bee 0x2224029818496d3 0x13845ce87670daa 0x18bc318849d094a))) (q (q (w 0x172c2f98b690c8e 0x175c2ee85ef1626 0x11a4202841b00e6 0xf2c1ed83d108c6) (w 0x236447085b50b36 0x15ec01c88db114a 0x1fbc57087d70dbe 0x212c5b887d11446)) (q (w 0xf6e4d987ab15a6 0x8040ff804d1551 0x68c5c582e91522 0x94414d888901ee) (w 0x2d3446984a5173a 0xc9c46b862f0c62 0x191c33682f30632 0xf6c345869318d6)))) (q (q (q (w 0x23841898ad31096 0x1eac2bd88a511b2 0x288c3f786db1366 0x2c5a189c8e711ca) (w 0x1a94425860309ee 0x17bc4d9868f16d2 0x238c21b831287b7 0xc4e01c88db11ba)) (q (w 0x235c318815d11a5 0x1a4c6358647062a 0x134c2cd85b50d16 0x159456c884b13ee) (w 0x1fbc189846d0ad2 0x26cc51187ab15c2 0x238c21b88e50af6 0x236c05b88dd05c6))) (q (q (w 0x2de47388df0072 0x7020aec0551359 0x841ee41c18846 0x1c0a010c4e709c6) (w 0x239c05b88df152a 0x18423342e391ba 0x20b2030c4270bda 0xf2c1a189cb15a2)) (q (w 0xe446d846308ce 0x108c54a8bc70627 0x237c05b803911b6 0x33c31b42e385c6) (w 0x108c4e48521062b 0x138c2bb89d68687 0x148424c8123019e 0x237221bc4231392)))))) (q (q (q (q (q (w 0x239c18986038e06 0x2d5c4e682148627 0x16ac234822b005a 0x52461746378b66) (w 0x12645d2851f11ae 0xf9427184e9150a 0x1f5c3c886370796 0x180c01c88db162e)) (q (w 0xe446d8313084a 0xc4e47385890c06 0xc4a301c6490d3d 0x2dc46f8a95178e) (w 0x94c2ec431385c6 0x8740f785f50c3a 0x1934343859d0eca 0x16dc23f847d0c96))) (q (q (w 0x229446c88e1176a 0x26cc40087dd0af6 0x2dc43e88a2315c2 0x1eac54a856511c6) (w 0x239c47288e91366 0x2dc46f82e30626 0x9f414186d6816f 0x16fc0ff859c85c7)) (q (w 0x222409181808627 0x1c0e07b81828b7f 0x273643483790d4d 0x31124ebc0251789) (w 0x101423348219042 0x2b461ef834c93ef 0xd345b4c4af0791 0xf941ef8a85170f)))) (q (q (q (w 0x171c5c388249727 0x10745c989a708d2 0x2e1e2c18c3700c2 0xe1c1ca89cf11ad) (w 0x3644128468939f 0x65c09083fb10d2 0x63c503832518d6 0xf2c2cd4b978086)) (q (w 0x2bdc5ccc4690c26 0x2e5c46b81a316ae 0x20b42368ad31096 0xf845424ad38902) (w 0x1efc2bf8ad295ef 0x126424d834d0eca 0x189446c88e101ae 0x159c01c88db0ba2))) (q (q (w 0x2b842b2847f08fa 0x2e5c46b4ad39446 0x119c5c2884b16ae 0x2b4c46e842315b2) (w 0x2e1c471856711d6 0x15942368481105a 0x236c05b88df1372 0x1f2c2884ad38072)) (q (w 0x1ff41df47cb9672 0x89412c86d70f9e 0xefe164861b0c3e 0x1f3e3b287fb0cb1) (w 0xf2c07b8a6f08d1 0x1f3c25f84e309ce 0x203c3c8869b0592 0x234c5bc89b30fae))))) (q (q (q (q (w 0x236c46c88e1139e 0x20b447285f10072 0x11b4240847d08fe 0x2b4c4dc85670aca) (w 0x2dc31288df11d6 0x2c2c18e4a6f91d2 0x26e42b3831d8d1e 0x112418a4ad38cbe)) (q (w 0x2e7600e83dc970f 0x3dc3fb8139030a 0x1a2a5d1c7d70dbe 0x222404584690b46) (w 0x18fc383876b1746 0x238406b84990936 0x11f4236865f11b2 0x273c469859308fe))) (q (q (w 0x23542b28481105a 0x159c01c88db1042 0x27341cc4ba39372 0x2cb24e6c175032e) (w 0x2ccc2348a2507be 0x273444480850116 0x273c4108ba311ba 0x2b4c32f803911b6)) (q (w 0x1204416846d0ace 0x201a599c9b90aca 0x236c23488078796 0x18e44d84ba38072) (w 0x2e8a31cc65f0836 0x190424c80d1104a 0x20b459985850c7e 0x26e42b2846d0902)))) (q (q (q (w 0x23a4537865f15a6 0x2dc46f803911b6 0x309424c80d694df 0x13a407a888895a7) (w 0x1b54599c3cb0116 0x1014209846308ce 0x191c41687670f96 0x11b4240847d08fe)) (q (w 0x2fbc3e885650d36 0x128c3d5880f0f22 0x26cc3eb8b710936 0x2b4c47285f101ae) (w 0x23ac45288d911c2 0x30da3e5c03911b6 0x2eac1684ad38846 0x1c9c384876f03f6))) (q (q (w 0x1a6c23e847f0ca6 0x1eac40787d10aca 0x23942f889b316e2 0x164c3e588dd15a6) (w 0xe446d88d911c2 0x29bc47586770c4a 0x18723b7c8df016e 0x1d540f786a104b2)) (q (w 0x11fc2ce8765043a 0x1594343857908fa 0x20044078ae10c7e 0x191c32a87ab0fba) (w 0x26cc51184990936 0x236447080d7176a 0x1f2e47185b7114a 0x11f423183cb1875))))))) (q (q (q (q (q (q (w 0x1eac3c8856508da 0x2ed44d987d70ca6 0xe446d88dd0846 0x88436b4ba38c4a) (w 0x1d9c30e868704b2 0x1f74400847d08fe 0x2de437186550ca6 0x23942f88bb51366)) (q (w 0x238c2db87cb1746 0x236447088eb0ede 0x29bc05b88df114a 0xf1458f84e28dc7) (w 0x1dbe31f8b370932 0x16d44d383df13ad 0x26743b786470d02 0x1eac3d78a41142e))) (q (q (w 0x142c33b803911b6 0x10742f1476f8b06 0x18dc1ef8b93004a 0x159c2b2846d00c2) (w 0xe446d85830ede 0x119c59987808c6f 0x175c202841308c6 0x1fe40fd8c230c26)) (q (w 0x20b439383c10e12 0x11b4240847d08fe 0x20043c887d10aca 0x1f5c5b8849b0f56) (w 0x18dc47280d71366 0x189445288d911c2 0xe446d85930d2a 0x269c1ff84628c6f)))) (q (q (q (w 0x108c0968c3d07be 0x3204434476f8b06 0x22c2588889032e 0x33428f47af904a) (w 0x2a1433284ab0c86 0xf7c212841b0792 0x1ebc234846707ca 0x15942368481105a)) (q (w 0x18dc46e89b90ace 0x29bc46f803911b6 0x145231bc0b70dc6 0x235409c87d717de) (w 0x22c46b8889070a 0x118c234840516ae 0x2e32371c03911b6 0x12643e5cbb51402))) (q (q (w 0x20b437183cb01ae 0x159c2b2846d0902 0x1e4462d40d79372 0x11a41e587d70f96) (w 0x11b4240882d0f5e 0x236c4dc85670aca 0x18dc06b88dd0072 0x35e05b88df14de)) (q (w 0xefc164847d0f9d 0x126458e43bf8d36 0x2e4c4d385c7069a 0x101420e842711ba) (w 0x18de4758c3715a6 0x26cc3ee880f077d 0x18dc47285f116f2 0x189445288d911c2))))) (q (q (q (q (w 0x23ac27684f30b26 0xefe01c88db11d2 0x1f3a31bc2f305c9 0x119a371c2c90986) (w 0x275e4128a85084e 0x1a6a500c6610c7d 0x2372371c6a10dc6 0x118c2028423163a)) (q (w 0x15fc2cd83cb09a6 0x1b8c3b286130f7e 0x2364470846d08fa 0x29be27684f30ba2) (w 0x122c23483e113ad 0x2e3c25949d7904a 0xe446d89d7069a 0x3ec08c4b1f8a16))) (q (q (w 0x68c434888901b2 0x122c5cb88d7035a 0x272c416818f0086 0x10142438b849667) (w 0x12642578b1d0792 0x20b458f8b33069a 0x2c7e01c88db1396 0x275c23384871879)) (q (w 0xd324ebc423104a 0x23744eb84b11666 0x15a44e5882d163e 0x288c4078ae114de) (w 0x238c47486251366 0x13dc425803911b6 0x35c47583bf1372 0x1c12537c8df016e)))) (q (q (q (w 0x187c3fc85bb04b2 0xb2423e86590c36 0x2d6434d86e30986 0x26cc5bc87dd101e) (w 0x238c53788e50be2 0x236447088eb077e 0x2dc31288df114a 0x944d843bf81ae)) (q (w 0xad41cc4a6f8b8e 0x224045864313d2 0x14444168499104a 0x1b7c5f784810212) (w 0x236c4d987d70bee 0x109c46e80730072 0x118c23484050846 0x29bc57983fb07fe))) (q (q (w 0x237c01c88db063a 0x1a2c2da8b0b0d1e 0x23a405b83bf0cbe 0xb9407c82048213) (w 0x1c4c15f831d85ce 0xe9c3b287670dae 0x18742b1847d0506 0x1d3c3ee85f70db6)) (q (w 0x23844d98a2307b6 0x16d417988a511b2 0x235c27684f30d16 0x94418c88d3064a) (w 0x13dc425831f169a 0x237c2c98b0b0d1e 0x2dc1df865f01ae 0x144446e43db91d2)))))) (q (q (q (q (q (w 0x209423284050c72 0x17dc5f78481105a 0xe446d89b30fae 0x190406884990cbe) (w 0x16141fd83ff0c7e 0x16d408483db15e6 0x197c347868b1616 0x2dc46f88e9077e)) (q (w 0x42620e8996816f 0x35c05b86771529 0xf0c5f440b791be 0xefe07b87e281af) (w 0xae21edc21b0c15 0x27640c145f7859e 0x205a305ca07174a 0x6040c188dd0272))) (q (q (w 0x11a423180730846 0x205e3b287fa8c73 0x265e30d8b010ad5 0x2a4c2ec8b590a7d) (w 0x2dc45a082d10fa2 0xe446c88e10af6 0x2a4229fc8e50be2 0x288c51d84e9173a)) (q (w 0x176c028818093b3 0x2762537c239026a 0x1d9c393872d04fe 0x14e429a855d08fe) (w 0x27661fa859a84ff 0x2094580c3e508d5 0x33c0a58a9b150a 0x7042908c1b0b0e)))) (q (q (q (w 0x2c7e1a189c90846 0x235427181531779 0x4537872d07ba 0x15ac23f827f0e4e) (w 0x14d445288d911c2 0x2dc29588dd0a72 0x1eac2f8803911be 0x1f5c3c886df1366)) (q (w 0x2a52000cb710fa2 0x238c000855d137a 0x2c7c472853f0be2 0x14e429a803911b6) (w 0x14f4434852b11ba 0x23ac47388df016e 0x274c52084368003 0x237c2b587b70f56))) (q (q (w 0xe446d834308da 0x206427a8aec82a7 0x17c44d987ab0902 0x239446c88e10a7e) (w 0x10de11c85dc84ff 0x22c0db8b5d09cd 0x9fc3eb882d0f22 0x23740a3803911b6)) (q (w 0x1484211851f0932 0xe446d88dd028e 0x21a447380011112 0x14ac29a85390a7a) (w 0x6de46f88eb016e 0x2dc43e88aad18dd 0x148421188e50af6 0x237429e8869028e))))) (q (q (q (q (w 0x236c46f80b70a56 0x13d45f5427f8072 0x239413f81b70aba 0x22240a385210846) (w 0x236447088e70002 0x14ac46e853d10d2 0x236c46f80b711d6 0x2a6438840018072)) (q (w 0xe446d859303f6 0x6de3eb87910dbe 0x6da13fc4b11901 0x15ac236847f0eba) (w 0x236447089b30f56 0x189429c853502a6 0x23ac29588dd0002 0x2f320dbc0b711be))) (q (q (w 0x3dc22688d3026a 0x1cc04785771112 0xf2c1e884690ece 0x236447084e709c6) (w 0x13c5d4475d914a 0x1e145348005052e 0xf8405d8c290792 0x11a40bf81810796)) (q (w 0x51c2bb88d51112 0x126428f8123029a 0x106c54280150eba 0x15ac2368711084a) (w 0x1f5c3d586df0f22 0x238c0a985851366 0x14d445288d9036e 0x413f86250a72)))) (q (q (q (w 0x14f4434803911b6 0x237c475852b11ba 0x122c4c041b7816e 0x1e6430f8c6b0806) (w 0xfc4d985f10fba 0x239454283c907c2 0x108c212841b0956 0x236c47585210a3e)) (q (w 0xd6415447118072 0x1b54027833d0676 0x1cfc07b80ef0302 0x1f5c5b88b8b0dbe) (w 0x2a1444480150e56 0x5340a5814711aa 0x1d9c42587110246 0x157454a84f309ee))) (q (q (w 0x4312827f036e 0x14d429c88dd10d2 0x2384475852b0a7a 0x2dc46f88a511b2) (w 0x277c3e48b628003 0x3640e1816c836f 0x6dc0c0884b16b6 0x6de039808b1112)) (q (w 0x15aa154c8010d01 0x16fc0db47118f66 0x6de03988250116 0x16fe393872d0041) (w 0x1cae1a7837916e5 0x11a23aec7910fe1 0x11b441683cb036e 0x1e442b5881909c6))))))))) (q (q (q (q (q (q (q (q (w 0x26cc3eb87ab0dbe 0x21a4000803911b6 0x128446f80b70a5a 0x1a4a3c2c8dd11ce) (w 0x3f23ccc5c9064e 0x186a3d9c2f1184e 0x16d44d987dd1596 0xc5c3d98589159a)) (q (w 0x2dc29688690f32 0x1f7462447b391be 0x174417889b30f56 0x1f2605b88df0002) (w 0x15ec5b88aad1425 0x1ecc47187c911ca 0x13dc3b2884b0ff6 0x157427a8a9509e6))) (q (q (w 0x14a429384a10f0a 0x237c46c88e111ba 0x239c0008695016e 0x306c6058a948f0b) (w 0x236c46f842302a6 0x1ece00087850072 0x2cb43e4c3df18d1 0x8e41aa833a9303)) (q (w 0x3d41c686d511aa 0x22243dc817f11a6 0x1d9c57c88d7187e 0x11b421c847f0c16) (w 0x1b7c3c8873f0ad6 0x26cc3eb8b710f56 0x237c45288d911c2 0x1ecc472850b0d2a)))) (q (q (q (w 0x48c47384a5093a 0x236c05b84990a3e 0x182e00087850072 0x15dc0c0814f1111) (w 0x2afa0a7c0730246 0x19c4340860f04d6 0x8344d983c51002 0x260447485ab0b6a)) (q (w 0x106c3d985890002 0x1e1401c88db08c6 0x26ea2bbc60b100e 0x237c2bb860b88da) (w 0x15dc1778a948aef 0x1e1400088df0f66 0x2e62177c03911b6 0x15ac0a785d708da))) (q (q (w 0x1eac36f87d115c2 0x26cc3eb8b711446 0x272420288e50af6 0x236c46f851b0a3e) (w 0xbbc47187850072 0x108c1a5457791ce 0x2ad423683148697 0x1eac3e88aad0ad6)) (q (w 0x23942bd89b316e2 0x1e1400088df0696 0x238c2c3803911b6 0xd2e2bb88e705de) (w 0x2e2a2bbc4490791 0x30fc509888909aa 0x13cc3b28af90ff6 0x237c46c88e109ea))))) (q (q (q (q (w 0xd2c260850b0d2a 0x2ad409189b50e7e 0x2ab4000857b0fa2 0x1ecc47280b716e2) (w 0x1e1447382ef11c6 0x1264568846885df 0x11fc41685bf036e 0x1e442b5881908da)) (q (w 0x26cc3eb87ab0dbe 0x149c29488d911c2 0xbbc2c9852d10d2 0x236c46f80b70002) (w 0x8ac5a6434b8072 0xf7c62182d30b56 0x160c1a686450c7e 0xd2e1a588dc869b))) (q (q (w 0xf2c32f87cb11d1 0x6dc23384690882 0xe446d8819105a 0x14b4434800105de) (w 0x237c2b5846d016e 0x23c062816a8883 0x2224038818b0312 0x118c31c81b7084e)) (q (w 0x126427183cb08d2 0x15ac23680d70882 0x1f5c3d586df0f22 0x21a401c88db1366) (w 0x237c05b82f10a5a 0x1c646e834b0002 0x17bc30b872b0d51 0x119c0fd84050bae)))) (q (q (q (w 0x20b439381b70e12 0x15ac40c846d08fe 0x1b7c506874f0fa2 0x23843eb89b316e2) (w 0x189401c88db11b2 0x149c294800105de 0x237c05b852d10d2 0x1c446e859311ca)) (q (w 0x11a41e584e280e3 0x206424c882d036e 0x429688690882 0x11b401c88db016e) (w 0x1e4450688df0ad6 0x237403887d70dbe 0x191c32f8bf680e3 0x197c58580fc81af))) (q (q (w 0x417788dd152a 0x1c646f8071016e 0x15ac34386190755 0x26cc506899d0e9e) (w 0x1e6a0c4c7d71446 0x62e3078a25170e 0x26c40dbc6a704d6 0x1a8a178c76f0cbe)) (q (w 0x146a0dbc76f036e 0xc5620d8a25062a 0x12c428f86ff029d 0x26e440c882d104a) (w 0xc541e483df08d2 0x236c03882ef11be 0x6dc332860b0072 0x1c4177800111be)))))) (q (q (q (q (q (w 0x2a520a7c03911b6 0xe446d814f05e2 0x1c4177800111be 0xe40c588da829f) (w 0x54c35186a704d6 0x35a038c0710002 0x41778071029e 0x53e1f0846880e3)) (q (w 0xc944f6826b06fd 0x212c3538317063e 0x197c4d88b0b0d1e 0x23520a9ca9509ee) (w 0x2894091834516d6 0xd3c13582970c1e 0x236c35186a70c82 0x54c038418b8072))) (q (q (w 0x646f800105de 0x1c61e484ad1901 0x16ac63683cb0fed 0x1cfc30d861f0b6a) (w 0x1b6c3f787dd101e 0x17c451189b316e2 0x234c58f88e50b12 0x42b0855f139e)) (q (w 0x14ac46e853d10d2 0xe446d88df016e 0x14fa0a9c8eb11ce 0x236c0a988e3163e) (w 0x237429c85350072 0x23ac29e88690a56 0x54e47388df016e 0x119c2348425167d)))) (q (q (q (w 0x1f742bc8b7e836f 0x101423089b305a2 0x122c1e484ab0a36 0x20b441281b7090e) (w 0x9fc00085611396 0x23942f8853d10d2 0x2dc29588dd15a6 0xe446d815311be)) (q (w 0x23c4c542d191d6 0x37c08c408f904a 0xf8401480330792 0x11a4212841b150a) (w 0x2b64425818f08ce 0x21a40a9827f011e 0x23ac29588dd0a7a 0x236c46f8001016e))) (q (q (w 0x1c8c143408f8072 0x176c2dd876704a6 0x1f4430d861f16b2 0x68c4d98b710fba) (w 0x147c20281471112 0xf242f884ab0a36 0x275c243848b11ca 0x158446c88e1105a)) (q (w 0x9fc00085390a6a 0x236c29e886902a6 0x23ac29588dd0072 0x272c04780b711be) (w 0xb4447188df0002 0x54e25084e6811f 0x5cc063809d0231 0x7f439b8636813b))))) (q (q (q (q (w 0xf401b87a1022e 0x10140918a850a2e 0x384235818d15fe 0xde27184e70796) (w 0x2e941cc81430319 0x8b418b40c781c2 0x1ac0b780ab014e 0x1284271414395c6)) (q (w 0xbbe23483cb05a3 0x22241bc809d0ea5 0x209404588d701b2 0x2b6442582ef16ae) (w 0x21a42b0855f031e 0x404780b70a5a 0x1e4401c88db11be 0xe6204ec7d7141a))) (q (q (w 0x139c5d280c7006e 0x235415180df0942 0x2b6441088d31096 0x42af818f139e) (w 0x122c1e487d70f22 0x14b4434809d090e 0x237447380b711be 0x286201bc03911b6)) (q (w 0x209404f88d701b6 0x122c1e4803716ae 0x40c7809d090e 0x2374296886911ce) (w 0x236c05b808f11be 0x16dc31040378072 0x401b8a20813b 0x31c5b6403791be)))) (q (q (q (w 0x50c1e583e5150a 0x20842af818f08d2 0x23c46f8001139e 0x27e01c88db016e) (w 0x1a9c012837d0c1d 0x122c1e486650d46 0xd3430740c7890e 0x5cc067844b04da)) (q (w 0x3641bc86a902da 0x27c5ab882511ae 0x40c78ad91096 0x237c2968869018e) (w 0xe446d80b7011e 0x9e45ab80ac813f 0xde4020861f11ae 0x1a9c07e87dd0bde))) (q (q (w 0x212c06b89b30d46 0x63c063809f15b2 0x14b443485610abe 0x236c46f8001016e) (w 0xdc510808f0072 0xde46f88dd0002 0x11a41ef8071036d 0x2cb40a48af680e3)) (q (w 0x1fbc3e888e9156a 0x15ec5118b71171a 0x23941e5807111c6 0xd0c18a84690286) (w 0xe446d8001031e 0x183a038c08f006e 0x27340b98b4f04da 0x63c50383791026))))))) (q (q (q (q (q (q (w 0x212c1e480df139e 0x1094542409f95b2 0x634042852101f6 0x235c1cc81a3028e) (w 0x1c4243848b013e 0x212c41089cf031e 0xdc01c88db15b2 0x1c646f8001011e)) (q (w 0x235c0a480d906c5 0x63c0388b57104a 0x456c884b011e 0xe446d88df006e) (w 0x161406b818a80e3 0x1ebc06381b713ae 0x157c03888e704fe 0x30ac434803911b6))) (q (q (w 0x2dc000808f006e 0x446f8a2111be 0x3a42508b5e8003 0x236c4c98bc8806f) (w 0x1a3a000c0010072 0x1b0446f40398cda 0x4042c56d00e3 0x16e02d8000811f)) (q (w 0x2dda04fc3af0d25 0x15c40ea84951742 0x2de00086c311ae 0x2dc1ff809f0ae1) (w 0x1b0c47488d7011e 0x16c00080710d76 0x1c6370833a80b7 0x1ad44758c0b1659)))) (q (q (q (w 0x2142428a270912 0x16c3cf86c111be 0x194c3aa40018002 0x4bc289405b8caa) (w 0x23e2c1820c810b 0x79204fca4f0d05 0x240205bc0310196 0x160c2f640c78616)) (q (w 0x36e1ae86a081af 0x3ee2e085c30ea9 0x1b5207ec6dd15bd 0xe9a0a1c131026a) (w 0x1a7a0c5c30506c2 0x6361b083a7058a 0x6de09981370da5 0x22aa177c41d1331))) (q (q (w 0xbc60058011001e 0x11aa18ac39711a5 0x292c3e343178122 0xd16028881c8687) (w 0x16a21a5c3151115 0x33c28d434d8c4a 0xdec35343638a42 0x23bc1c5888a86f3)) (q (w 0x14fe221842e8883 0x16a628b878b09c5 0x15ca2dfc8171845 0x1b143eb4573891a) (w 0x2ac1168b3a8c17 0x3040b9460f814e 0x8ac10b463782de 0x30842c189a0842f))))) (q (q (q (q (w 0xabc33186408c73 0x1b761ef83c88cab 0x16ca37fc35d10c9 0x137c317472383fa) (w 0x1cae224806089bf 0x2c323a9cb3912bd 0x28d41d5476f85f6 0x32606481e88f0b)) (q (w 0x191431f82d30571 0x14fe29f846883d3 0x1dba3c5c5f90d39 0x3f4641476f8d5e) (w 0xbec3c240fd850a 0x1e7e1cb8a528f0b 0x16ac2d9822b0429 0x1e7e3cf88de842b))) (q (q (w 0x1d6e2f6875b0bc5 0x1e7a3d7c3cb0b41 0x126431a479f8a92 0x1f2e2bd862e8f67) (w 0x17a2403c2a30c65 0x18ca409c4050bde 0xa8c1724817955a 0xeec2c58aa8903b)) (q (w 0xb541d883288777 0x28ba1d8c68f1616 0xbc2d94821874e 0x11b44fb4825805a) (w 0x21a61518ab2905b 0xcda452c9f90a3d 0x1e7a46ac29906b2 0xfec1f448db8ae2)))) (q (q (q (w 0x181c1b786a487d3 0x2c2c3c682cd1016 0x190431f80d10d1e 0x11142f6436f8cbe) (w 0x11ec3bd44458bca 0x237653980008ef7 0x265a46fc47b0c41 0x139a470c6c108f2)) (q (w 0x68441948e381ee 0x21ca472c91f111e 0x23a648388930252 0x9042f2838f0049) (w 0x1a3c166880b0f1a 0x190431f80d11616 0xe441c788dc804b 0x3443c68b37030e))) (q (q (w 0x941e286410c7e 0x1e34120836f088a 0x2c2c34782cd1016 0x96320863f01a2) (w 0x116a1c8c6b50c35 0x1b045b0478d88f2 0xd5c56786b091bb 0x2606369871a91d7)) (q (w 0x2c3d4498b8476 0x2c45747a9801e 0x1d324cbc011001e 0x2666008800b001e) (w 0x2c00780111165 0x26e662183e69343 0x248a4dec5830b65 0x160c2d649cb87aa)))))) (q (q (q (q (q (w 0x273e1e585b2939b 0x275e11f86070bc9 0x1a924f6c40d08b1 0x15ec47d46a58cbe) (w 0x103c203878093ef 0x28663238b5093f3 0xf22510c5f11139 0x266251ac48f0922)) (q (w 0x10e44c44a5384ce 0x186c12c82210586 0x1ad430e869d0d36 0x20c044874c9313) (w 0x29ce23c856894df 0x1a9a542c5b70c39 0x19b4347866d05aa 0x145254cc999152b))) (q (q (w 0x53428f4ab3881a 0x137e26f859a829b 0x2ad635a85f11735 0x177c0128bcf0c81) (w 0x160c5eb80248bbf 0x2b361c988889597 0x159c567c52b1129 0x22344328a0d029a)) (q (w 0x1a141ab83671012 0x6c418586b31462 0xae4006875a829b 0x9244cc820b0412) (w 0x160c31f86450cc6 0x266410488889013 0x2b465e889989463 0x1caa569c5830cc6)))) (q (q (q (w 0x1cae2138c210b06 0xdbc1568bd91331 0x1d34213872b0c72 0x160c569864101a2) (w 0x10745b4472b87ca 0x99c1218c210e9a 0x1cae1ef83e50e56 0x109c1e484af0e99)) (q (w 0x160c39585ed088a 0x16b2395c3df07ca 0x20244cc8ad38b92 0x111420e8c210c12) (w 0x18fc33086630792 0xf7c1f285830e56 0x13bc27c815c8c13 0x285c27185110a26))) (q (q (w 0x14cc34d880f1482 0x225450a817110ca 0x226444884b1019e 0x1843a6415d8932) (w 0x19d416c815c80c3 0x12c40628b370c8e 0x18144518b4500c2 0x1aec2f7844b0892)) (q (w 0xf1c218841d1842 0x228422785830ba2 0x576123888880c3 0x1d34213841d8bda) (w 0x2192395c583095e 0x2c24136826b02e2 0x285e45185ef0c22 0x7d411f85cf18e1))))) (q (q (q (q (w 0x223c282814c95b3 0x15b41c48847112e 0x16b41188233023a 0x2b644cc824b0412) (w 0x3344468a1714ba 0x1d344f480c9056a 0x18e42028461084e 0x225450a88a30d66)) (q (w 0x191c33484cd0cca 0x29a4395863f1392 0x182445080610792 0xf2c2c183e507be) (w 0x92c10489b880c3 0x1a403085831332 0x31c41fd83e6829b 0xad40a681f5047e))) (q (q (w 0x1842c180090562 0x7d41c9824a829b 0x199c15c85cf07f7 0xf1c5ed8b45166e) (w 0x1d341f18bdf0856 0x160c0308069029a 0x14160b886fe899b 0x18264cc823f1111)) (q (w 0x18fc33482b907f6 0x133420f83c90956 0x160c0a6874d07c6 0x12ca0a6c34700d2) (w 0x107c1fdc3e70012 0x12c43a644cd8792 0x13341e183e31762 0x1a40a6864514d2)))) (q (q (q (w 0x53603085830bc2 0x1bfe25884290e99 0x181c518472b98aa 0x18fc3228b4505a6) (w 0xf141f18c430e56 0x53422285e500c2 0x30143084a178b06 0x184255863f0cca)) (q (w 0x111450b83c90bca 0xf9a518c583029a 0x285c518842b000e 0x1842c1814d088a) (w 0x10762c1841d029b 0xf241fd86051689 0xf1c31c43fb8b06 0x11d423885be942f))) (q (q (w 0x290454988010c36 0x211c27e84e30f1e 0x8c424c84cb023a 0x19942e7863f0d76) (w 0xfec25c8a170d2a 0xf9c2da80290066 0x224444a855117be 0xf2c2c186251132)) (q (w 0x17bc45080611126 0x18421fdc14d1842 0xf1c255863f0cca 0x13bc27c87608f1f) (w 0x290409d84e30ee2 0x11ec30d87dd0eea 0x8bc24c80a91056 0x18142e78b450d76)))))))) (q (q (q (q (w 0xf24218844b0892 0x16d441280290f1e 0x22445168bdf07ce 0x224c1e585d11132) (w 0x99c2f788a100c2 0x160c0a685ed1842 0x148a014c3fb0a16 0x8be2588645019a)) (q (w 0x211c1f3c4fd0eed 0x126405b80c5023a 0x222c3ad82b70c8a 0x1aec114820b0412) (w 0x308413386671332 0x82e32385830bda 0x222c107838d0eb5 0x47442384fd0eee))) (q (q (w 0x1acc24c80b7018a 0x82c4518b4513e6 0x1d341178b370c8e 0xff46218a2d083a) (w 0x53401483c507c6 0xa603085831142 0x30842f6826715a1 0x160c1e183e30e56)) (q (w 0xa4331866100c2 0x30842e48a52818b 0xf242668bdf088a 0x19840308583018a) (w 0x2022062c0290cc6 0x26642e485ad006a 0xa42c18c2104ce 0x824124824a829b)))) (w 0x26642e485ad006a 0x105c0290b06 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(16,846849518089057878094476066888),(18,9187577560622870315190),(20,74962366992199751054901278),(27,284754622150102162789017788430),(28,139104932528309),(29,16616688732438838669006218255830958086),(45,2535600817311067929355453626384418),(48,73450914551748692584677406),(56,1950091627960025114),(66,104575551798932480008347677),(71,9150679564477508681926),(74,1342130966025822218),(76,1058466323049865370),(78,13577380165529899761712),(79,62478746394127924395127306217507848288),(91,116009685147786),(98,606664070164388085592178802718),(99,9150404751430072582169),(100,98416425255046),(105,2028448957264014187371642338213922),(107,1094503917571096746),(109,114852675792881974466011165),(114,63145348290971402350547985950191345693),(125,2535600814893068716180202670424098),(126,316950432936883863018006642705),(127,1013422079767593088),(132,1058459725644046478),(150,1139539913509396685),(157,6775141880085588885621298107613254),(161,123615100291544634567647238),(166,40380067310215451990759143167164137502),(167,936862535436583047),(169,12618090912057635045398),(174,1058439931280580638),(195,9298217483321558556876),(196,316949223642192429954210660384),(197,96718788498669681859010592),(198,940931148645387662662274818080),(210,13825851487),(218,2434149150677748508063339809095720),(219,122407096840658888262115334),(224,9298249013467222335695),(226,1139544311555596466),(237,80273610948643),(242,91819019944070),(243,94018043199622),(244,8966135548799832473746),(245,124804368777350),(247,14905419600110310195234),(248,95117554827398),(249,99515601338502),(253,194621209362531),(257,1324087979945549830),(258,1324114368224616454),(261,330793511405257741377604708787154972655646),(262,1117019716349132998),(266,8523413684433464967302),(267,1049465169229701254),(285,1342104577746755594),(286,1693419988130259032),(290,1058439931279917086),(292,8966176068551625236614),(293,837765199746654346),(294,1053944579064430763),(295,1053944578930204810),(303,11585118278274758623261),(306,24181431293125247895814161),(319,133605360902291),(330,864790646137094288),(340,15200693644017212915800),(341,11289920815357093109778),(348,837769598330101906),(357,126034796609696959604080660),(360,12618090912057635045446),(369,15089887047994768236578),(374,4722929496601049923644),(375,1058459725644292241),(376,819754099772031030),(393,13208413748962376736809),(394,12215115830),(395,932356186829086859),(398,93702598165047054264844328),(401,4722789856972772933664),(405,1116998273120780461),(417,12654903332112488210463),(418,262466865186225991416331493382),(421,12214255646),(422,124807925784691),(433,14698496147),(439,9335174031210683580598),(444,139104596959389),(456,1657393389597687888),(472,9187577530932499062936),(477,245127845437653925773738852358),(479,10551947470167238508575),(480,14794739153262386675778),(493,1765467132310904838),(494,12027736546106405347334),(499,38690090862203210626949145),(500,128108541304966),(516,103367400792110192407543887),(522,12175256455500821782538),(523,12175328513094859710474),(524,12175328519691929477130),(534,21269554674675570541391111796107165713),(539,13355924648406880313355),(544,100059853537310),(546,129207784546474),(550,8296213658008196325213164938575882),(552,38689869442727531560763471),(577,2028478670243140771177216585777168),(596,12470512453668838203410),(620,36574286205933820859310130),(623,35063091988392191936053318),(642,3813484241088033141850664021221406),(671,70730204160228680669446282),(697,123708950970513),(699,130306356682952),(702,194620672491619),(703,194621209395299),(704,11806479192865622130736),(706,15705358563),(707,16242229475),(708,16242262243),(724,28413114464727052895961114),(727,53199119357155448965939336),(735,4192714342501109059612010883309064809450373186),(738,13282196222757367775272),(746,9187523510829667762350),(751,9187577560623004606667),(757,1094498968963268755),(763,851282596369686674),(769,114852675792889122835365948),(772,8670780456595935707166),(773,235301998673985),(775,62871485144761566481203340),(785,62871706699349633019265160),(795,846764701413171340),(796,9298253517067185127626),(810,1121529913046163637),(812,13724918087124272185396),(813,13724936101522781667380),(814,13724936103172250435636),(823,136903493353653),(824,1139547061408858324),(825,12618009847263738126361),(828,13761721467540317995042),(836,133055605498061),(838,136904767873081),(850,1139547611231781052),(856,28992077918),(867,14351864145614343323654),(868,1035941727305842822),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,2312442300355490579888528234397714),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,9298275992726473170974),(877,3449143),(878,1040448076048335047),(879,3514655),(880,3547451),(881,4237315833064303522959802078134545244209348674),(883,139104597393612),(884,3514649),(885,3547417),(888,2596388618048186536226288233037846),(889,3514653),(890,3383583),(894,38689094571355955815202833),(895,601709891565221448482181660702),(896,14499591230488700059682),(897,10551960978765553852430),(898,14794739135668052885538),(899,14499591248083033849922),(900,3187043),(901,139104933011640),(902,3186983),(904,2596448045819607004784198213566496),(906,3350823),(907,3186987),(910,3350827),(911,11252964273515818975266),(913,127008761233447),(914,3186995),(915,14315123807345938333762),(916,11326598117525976858630),(917,40380067263174032876966079609615466526),(918,3187015),(919,3383607),(921,2596388618048186500197491214073878),(923,3547447),(926,11585118263981107462170),(927,3416379),(928,86441664446133808216096785),(930,1012672734756945604285477224482),(931,4103511361706986547238525150220001306152075330),(933,3350845),(934,711649014735487006),(936,86441664338047417159204889),(937,109417084843002236905455690),(938,2535571101611267883558907536539682),(939,2892097),(940,3547457),(941,8670987639222433071242),(942,3039575),(943,3252597),(944,14647165200672710262850),(945,3285347),(946,14942313105852063088706),(947,15052993570294320398402),(948,1035908187906162790),(951,235228254538158044434768535574),(957,2914900833214291722257),(958,3514703),(960,247615513981974117185715519494),(961,3187027),(962,316932297130984129881297854486),(964,139104932905173),(965,114852675792886373519163437),(966,12322861942084184129550),(968,3514711),(970,12728703817006916894786),(972,136904701190297),(973,130306826453197),(975,1835103),(980,8929034874177625145458),(983,1612398074918617126),(985,1666447868322136114),(986,1116972981198831736),(988,1288059732145463322),(989,27808651491856696322809878),(990,111228259737975696661471312),(993,16711614581),(994,111225898334037537991696463),(995,12986944725439260139551),(996,1121523315976560841),(997,13651113095330943262802),(999,2434178864865468816033824912195636),(1000,3416427),(1001,3481963),(1003,28723642462),(1005,563003285842886688),(1007,936862532081139847),(1009,10551947470165694996502),(1010,104575551798932479471476767),(1013,13651153631026661179442),(1014,1116976274834137143),(1015,3449203),(1019,576509135513116703),(1023,74961665795191935515181088),(1025,12765709902292852490266),(1026,4464634540025912688710),(1027,13651113095329265180727),(1029,810746350761476242),(1030,14942407690241203339330),(1032,4722803383716721393743),(1033,129204025663563),(1034,14698561563),(1035,1878064824006098994),(1036,12986944728738331623441),(1037,282280554095039643588122443794),(1038,11437499272096421175334),(1039,38689205292379185615208470),(1040,96721149695407621577048096),(1041,16712007737),(1046,113808983597131),(1076,37783396492989187330867255),(1091,930969599633468175431185702961),(1106,1139531116543705242),(1107,2028466290842674116885172300431366),(1109,819735405792378934),(1111,837749804301860922),(1113,864771402066083904),(1116,981864992377716826),(1118,1008886590141939808),(1120,316950433453554850310979829825),(1122,96718788228419618752167965),(1124,16711065657),(1126,15100805201),(1128,1134987379708313724),(1130,11585118260682304167978),(1133,1310815),(1134,1657384043480358991),(1135,13577380156182440050705),(1136,32644834489263166111473696),(1137,12617996333166321131551),(1138,8265006123021417054241),(1140,7600896314770914394139),(1141,38690238337060664039063594),(1214,13429788191944845393964),(1215,4722789856972504432672),(1216,11031450212346624032774),(1217,1504255607157899334),(1218,196819561537571),(1219,113813011112078),(1220,4237642504136466479389822913818292476390613026),(1221,163425616233561760373040824326),(1222,2629919),(1223,1117019166458323040),(1224,4722789856972772868128),(1225,123709353738368),(1226,5801383230797183359292692140400662),(1227,837768498281513018),(1228,810742502202261534),(1229,2596381181641910286021285139103758),(1230,3449209),(1231,3088705),(1232,864790096045736000),(1233,11806344084876599492625),(1234,8264979067335235330075),(1235,1094503917638443206),(1236,127008761233513),(1237,316941969755170267668999782422),(1238,2150183031385254387290908018622474),(1239,8486484160886587252763),(1240,139104933011692),(1241,27717009502),(1242,1630361895557636173),(1243,4722911482202540408888),(1244,8523413688832652263558),(1245,4722803383716452892704),(1246,1094503917571063974),(1247,3383611),(1248,711647912471961630),(1249,3481959),(1250,1914086473058533414),(1251,4722911475605470642232),(1252,129207314825423),(1253,1035933472713662528),(1254,1094503917638443174),(1255,127008760971335),(1256,116562259992721),(1257,3547423),(1258,2515288693821595256373964144181282),(1259,1139539913509036205),(1260,13208332681419164295238),(1261,6490910862178492698276088439570464),(1262,932355637073027214),(1263,86441664500191847218667534),(1264,1008885485730537503),(1265,20106703344301110340738612848971055138),(1266,111225898316013242266624048),(1267,1020099165956288421698866642976),(1268,1094477525801844870),(1269,1013423728900579470),(1270,100949253964441708053258310),(1271,11437526296992653131814),(1272,4722929491653247500336),(1274,14020088512500382261301),(1275,8486321992267675230262),(1276,247615513981987629636415406086),(1277,139104596893867),(1278,2629947),(1279,725165861937872960),(1280,1121529913046376658),(1281,2028478672963555933725056765018140),(1282,2596457946921811380661609713369117),(1283,1581086),(1284,5940563246797531381790),(1285,720660062952030265),(1286,3514721),(1287,3481935),(1288,11584825526706189361181),(1289,921139219441970303187357958226),(1290,14631026783),(1292,133602609111123),(1293,2842939),(1294,2580767),(1295,3121499),(1296,1053929182612791326),(1297,28186771550),(1298,120410416455834),(1299,123709286916303),(1300,8301989711202151415872),(1301,138549069316191),(1302,13825720415),(1303,12885680192),(1305,2629943),(1306,123709286916241),(1307,94909679945351480543248443),(1308,1292563883072208918),(1309,3449175),(1310,2810143),(1311,28413003703170326669246486),(1312,3383639),(1313,3088727),(1314,1292563883072307222),(1315,2810191),(1316,1117015865104736310),(1317,2892119),(1318,3416445),(1319,9150593972441799458873),(1320,11548112178695171801122),(1322,11584848044704326213661),(1323,4722789852024635015190),(1324,18136064257745605194104854),(1325,1139547611231699122),(1326,1094504467595583658),(1327,12987084341976316379168),(1328,3416411),(1329,139104933011688),(1330,16644571265),(1331,2744607),(1332,133605831123122),(1333,16644833409),(1334,16712106041),(1335,7637663695530959691806),(1336,11678236767),(1337,106390194929471084095463456),(1338,120410617798795),(1339,1134992872366907451),(1340,38689463510759173253365792),(1341,8486340029205837258813),(1342,8929061886975671803965),(1343,1139547611365736648),(1344,1612355193964904486),(1345,136350046027871),(1346,13577380165530235494448),(1347,8633787858466026315806),(1348,8929278060856559296542),(1349,8634085096041432768608),(1350,8670987641972487217325),(1351,8486340030308973068315),(1352,4722789838828884639758),(1353,3481969),(1354,16980582581),(1355,139103993151661),(1356,9335173992173523943454),(1357,123159598211216),(1358,1040445877024571527),(1359,3039547),(1360,3383667),(1361,3039543),(1362,113812742193233),(1363,2028448957264014187361744988487686),(1364,2028404384168011861222355525255174),(1365,129207784136843),(1366,3416435),(1367,1058466322848465038),(1368,129207784038539),(1369,104576031423286146071388186),(1370,563008784273490000),(1371,16980541501),(1372,6490997509518503701202938517454880),(1373,7084261359569871495198),(1374,104576695506072249255059485),(1375,16980082805),(1376,16980476085),(1377,11585073225236054728730),(1378,16980541549),(1379,134706416476306),(1380,13355960682153647882282),(1381,9187577560622870356153),(1382,12282216478),(1383,8043492053604476100638),(1384,75264155684685203314556958),(1385,1121523315976249510),(1386,139104932765884),(1387,14020102025498220789820),(1389,9150449786876590481433),(1390,12886204480),(1391,13577380167729191452720),(1392,3449191),(1393,114363102093451),(1394,7084252354570109820987),(1395,12885426206),(1396,15638208713),(1397,8634112159971199967296),(1399,16711614569),(1400,2068998919981883390543564107759622),(1401,136905574105288),(1402,28412671679791398406799377),(1404,2515266406971510306941989988876316),(1405,13318999609771288756258),(1406,1139544861915447469),(1408,1040445326933213319),(1409,3724368744495445259213762556098501381221564482),(1410,133605361361050),(1411,1058466322915647686),(1413,16712106153),(1415,1288047087694594073),(1416,2842911),(1417,1139547610761756872),(1418,38690238458685344117882936),(1419,4722803383716721393696),(1420,4722789871818260496410),(1421,38689574254288856049926223),(1422,563003285842837578),(1424,127007620407462),(1425,1099011915513651410),(1426,1292566082363932698),(1427,139104597024941),(1428,1053962723422486732),(1429,129207314825421),(1430,1139547610627539144),(1431,123709354000541),(1432,7505387856700126030729720984199195),(1434,2596457946921700691196017059119164),(1435,1099011914909565140),(1436,1630371791766306890),(1438,2028448958170856148560897942634506),(1440,28455207006),(1441,123709018054801),(1442,9298276039463033012434),(1443,856686849419560108616812060701),(1444,12507189738243388162054),(1445,86441664356061815668711446),(1447,1103511116020621519),(1449,1135044011537080521),(1450,1139539913509298381),(1452,13577380158383074320457),(1458,28413003703182971120115738),(1459,871548476862227118711013711904),(1461,4722789854223926706202),(1463,38689094625413994817773590),(1464,27918336094),(1466,7708108006273132604969962017611808),(1469,25569525854),(1470,4722929496601989464156),(1472,145657470096019569166547312004427082432546),(1473,15200693646216236204092),(1476,10551947455322220896281),(1477,4722789838828884672534),(1480,1843281),(1482,15101075609),(1487,247615514018881117783767400466),(1488,15906644173),(1491,130307229122760),(1492,4722789853673566847002),(1495,123709018022033),(1496,8707921672962785788108),(1497,4722911482203144437848),(1500,113813010128967),(1501,4237577170420660731495846063642204999273381922),(1502,14698102867),(1503,2515308503280075497729613917339700),(1504,14697521179),(1505,114363102478471),(1508,15101231311),(1509,1612355193965133894),(1511,136905573720243),(1512,136904701657257),(1514,8560329705973794537671),(1516,1121523315976364201),(1519,1044962122311254216),(1521,96718788498638895130804256),(1522,1040455772629418119),(1523,13208332681418425622535),(1526,15975443367817631907869),(1527,3514715),(1528,1504258906900783178),(1530,1396146674501828639),(1532,14698496027),(1533,262473513392650549699564290058),(1534,4722803383716721328160),(1535,139104530301141),(1537,1098995421160906905),(1543,1139547610627612876),(1545,113652604423940673194557481),(1546,76171477315286115515269330),(1548,1666395641519816795),(1549,133055605539018),(1550,12322848430735546228806),(1551,67963555842068352477073370509482319890),(1552,1094504467595583690),(1553,7627107077052457967525339046019156),(1556,846853145309238580850943754310),(1558,9187239745015581425809),(1560,129207314636939),(1561,3813882065134348640283395877810807422956617762),(1564,129207314391179),(1568,1058470171944501387),(1569,127008761258150),(1571,15200693613226860347424),(1573,133056679338189),(1574,15101141191),(1575,15101075613),(1576,11806479223652350386217),(1577,38690238337060664039047200),(1579,16617195854583186365523331486006304786),(1582,940873120095347681622732800057),(1584,13577380167728990126157),(1585,13577380167728990117965),(1586,14698102859),(1589,136904768495769),(1592,8560329705972183711912),(1593,14698496083),(1594,12618090912056225292307),(1596,106390195055573523063545936),(1599,31243321878943707634565192200020858049033459220511),(1601,96718788498638895130738720),(1602,247605539200120032794440384522),(1603,4722888963654916227154),(1606,139103992914077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x31c401a82b50e99 0x2fb43bf422f8b5a 0x225c0b8898310ca 0x1d342b680cd0186) (w 0x5c614b88930796 0x5c40048acd0571 0x82c1318241111a 0x107c2218447112a)) (q (w 0xf24222814d080a 0xa4331866100c2 0x1a720a6c5830c8a 0x9b4135880f0a0a) (w 0x179435a89b30bde 0x160c0fa822f047e 0x334061888d15a2 0xf8c516874d13d2))) (q (q (w 0x314322814d0b8e 0x1842c186470cc6 0x92061c8a30052 0x160c062c641055a) (w 0x3445e782b8829b 0x5c62c1863f0c82 0x5340b882b30049 0xa42c180c30c82)) (q (w 0x181c4fd8a5c8187 0x19041568bd91332 0x5362c1865f06de 0x90c2f285df0bd9) (w 0x160c014814d0186 0x310c107888882e3 0x11140b886610792 0xab45ec89990486)))) (q (q (q (w 0x160c014814d0186 0x171c1c785d482e3 0xae412484450792 0x1c2c186610cc6) (w 0xa40a680c3001a 0x160c0b8802502e2 0x111439541718052 0x30c00380610bda)) (q (w 0x29a43228029029a 0x30c0ae858302e2 0x18e2014c029029a 0x18633385cf0786) (w 0x266415686410cc6 0x1a41238243042a 0x160c2d9822b000e 0x1d32061c029134e))) (q (q (w 0x190412580d10422 0x57633186550c7e 0xabc3a682110495 0x5c631f864101a2) (w 0x17844cc815d00c2 0x160c2d9822b04ce 0x1860618029134e 0x82e107838d0495)) (q (w 0x14ac4328a0902d9 0x8be28b8511025e 0x46c44b81d3111d 0x1a0434184f505fa) (w 0x211c117879d133a 0x33c44a8a1507ce 0x844122874d0dfe 0x1acc105888b1112))))) (q (q (q (q (w 0x2d144518499016e 0xb6416b82db0cce 0x5c445086470cd2 0x160c2d981f902ba) (w 0x30c01489a70b6a 0x18240308c21080a 0x269c2c185b30456 0x2a441540618052)) (q (w 0x187430d827908f6 0x224c2a889b30fba 0x2ac4213805d112a 0x2224108874d0dfe) (w 0xffc20086670c7e 0x22842e789990d76 0x8ac2da814d0c0e 0x17b401489a70b66))) (q (q (w 0x160c03085e50bde 0x83c1c782b88153 0x1904061c88903f2 0x8ac2e783c50cea) (w 0x7e401489a70b66 0x179405484450c22 0x29a20a6c58300c2 0x5342e383c90186)) (q (w 0xa42d989a70c22 0x160c03084450bca 0x198404740a98152 0x171c1e440c3878a) (w 0x266430380c3168a 0x8ac06882b10c7e 0x179401489a70b66 0x2a42c18061088a)))) (q (q (q (w 0x266430386748153 0x7e433386108187 0x29a41e485c70186 0x179422280a90c82) (w 0x269c2d9822b00c2 0x119a014c5830052 0x23423340618846 0xe0a061c48d0153)) (q (w 0x2d02068c38103f2 0x213a0a6c57b138a 0x21320aec91509fa 0x173a0b8c90109fa) (w 0x13f442b41f987fe 0x13dc4ae420b89ea 0x1252105c20b10c2 0x256a107c3c5078e))) (q (q (w 0x227a117c85f09ee 0x6443a842418052 0x91638e87728487 0x16341da83cd0369) (w 0x20ac0d98896836b 0x11e4479424993c2 0xab606e812084c7 0xab2157c38911a5)) (q (w 0xe1c15742ad863e 0xade12488e48567 0x320a045c08b14dd 0x154c3f242d98d72) (w 0xe0635a8ade85b7 0x180a1c1c0111015 0x1ad456b43e38d66 0xfee2ab88e287cf)))))) (q (q (q (q (q (w 0x2d1a0a9c54f02a5 0x154c55e43fd8aa2 0x111e2ac8740883b 0x277a266c54918f1) (w 0x154420445058aa6 0x17562ab8c748813 0x62a2efc1911711 0x155c381418b8d66)) (q (w 0x18262a6860a8c07 0xeea305c54b11c1 0x1b0453943bb83c6 0x19a62c887ce8cab) (w 0x26b233ac6c10f89 0x154422846ff876e 0x3f636180fc88a3 0x6d2381c1df1315))) (q (q (w 0x1aec5d941b587aa 0x1cae3598b148e3b 0x2bd23a0c6c11021 0x1aec60947518ab2) (w 0x1d562c787548eeb 0x3ea2d4c54f0b51 0x1ae40c640fb8b1a 0x16e2c7805a831b)) (q (w 0x278a01bc553006d 0x1af438847778b1a 0x11362ab844c8e23 0x23023c7ca6b0ffd) (w 0x156463f479d8d66 0x40400481028f8b 0x40e3608b588203 0x318a266c6b70999)))) (q (q (q (w 0x152433947cf8d6a 0xb462a782d08ce7 0x19522a7c54b0f19 0x152c3a046558a96) (w 0x1e362a88b1a8e83 0x314a3f2c6b71409 0x1ae447547ff8d72 0x1d1e35d87469013)) (q (w 0x402405c3551321 0x1fa0dec1bd039e 0x15ba408c6cd0dca 0x108c0614825946a) (w 0x269c2c18bd49113 0x234e2bd859c9183 0x85a470c4230a41 0x15fa10bc0350b4e))) (q (q (w 0x1a436445a78f82 0xf2c20285a891c7 0x6a443745a988ce 0x16b462185ce8353) (w 0x1c0439c830e91cb 0x25c42db897a861f 0x178c034824a8e73 0x1c3c10140698bca)) (q (w 0x23ae57d85c48497 0x262e2f284450c21 0x25b64b685b712ed 0x1b224d6c9b90b65) (w 0x251a4dcc007084e 0x145a4e2c95b02a6 0x10342ee49df881a 0x107450f869e93c3))))) (q (q (q (q (w 0x34e18680d2883b 0x2c007801103d5 0x278e00881e4861b 0x27a641f847b1281) (w 0x1d224f9c2551909 0x16dc34147498e0a 0x281604b8b0093f7 0x1b5238fc71f050d)) (q (w 0x1d9a092c127024a 0x19ac347412785c6 0x285e1ff86929413 0x18c2319c75d0c65) (w 0x1c041254a1f955a 0x1acc5bd83e29463 0x144c50c869e87c7 0x1f5c4d98bef101e))) (q (q (w 0x294e1ea88929433 0x2272537c3d51865 0xb9a014c89f0052 0x1df422f4a738546) (w 0x2c9c3534abd8fae 0x3c0058012959b 0x2c0f34ad18022 0x4a443a4ad78022)) (q (w 0x24e4206894695b3 0x2b6609c8ad895bf 0x22f2576c6bd17f9 0x2bd600780110016) (w 0x219257bc6bd1375 0x21b257dc12f0272 0x3a44264aff8256 0x443d44b0181ee)))) (q (q (q (w 0x2c2635a8b408f53 0x90a586c0f705d1 0x66c1d342438252 0x112c3084b1585f6) (w 0x87416281ee8897 0x1e444e24b1b8b22 0x201e2508806938b 0x10724bfc2fd12fd)) (q (w 0x10761b385330d72 0x1d9258fc3d508b9 0xd843a24b278a6a 0x2cce23e8c608e8b) (w 0x1d9a59dc2e30ff9 0x196259fc5390a6a 0x17b259dc2c51676 0x140c5b34b458852))) (q (q (w 0x2c9e29c8b26968f 0x1b5a5a6c21117c9 0x23525a8c2ff05ee 0x2340304b57846a) (w 0x2a760448a9c96b3 0x2d6e367870d0409 0x15a25aec7d30bb1 0x108c1b14b5f8a56)) (q (w 0x13fc281875496c3 0x2d9e2118bc296c7 0x2b4a5b4c1350d8d 0x2db62c18ad38412) (w 0x2c225b9c31f0d1d 0x1ac25bbc5f116ba 0x68c191407180e2 0x63c2b84b798a9a))))))) (q (q (q (q (q (q (w 0x28b42118a1496f7 0x237e14288de96ff 0x2e163228a690965 0x2d7e35a848116bd) (w 0x9da5c3c0f30d8d 0xfcc5534b89846a 0x12c26380b30032 0x159c2b4869f087a)) (q (w 0x58c0b0818102fe 0x1bcc36f8a0d101e 0x14f419c8743137e 0x1adc2a6835d0252) (w 0x4e429587328097 0x49a059c6b70a9a 0x1cc5c4416188fa 0x10f60e3857082c7))) (q (q (w 0x212263c65f1615 0x1b0c58a46f38a5a 0x2c5625f865c8e87 0x1a9a5c6c70d0d9d) (w 0x1a9a167c2cf05a6 0x26fc56142d38cbe 0x1aec4fd49bf8e9e 0x2e4e2968bfc971f)) (q (w 0x2da25cbc5c70d25 0x2e663678b698262 0x16725c3c0ed170d 0x2c5431a4b9b8afe) (w 0x1ff42be8b158c62 0x1c2636786d70e12 0x18c21b7c58306dd 0x1efc0f7857d0c9a)))) (q (q (q (w 0x18741fa85c4973b 0x171612c825d0c3e 0x17a25d1c5831359 0x1162130c26104d2) (w 0x1d9c20c83cf08e6 0x15ec31a42698ee6 0x476021811c974b 0x1a0c34384c30cb5)) (q (w 0x119620284648cb7 0x17aa5cbc319172d 0x221c54242b5856a 0x15c22f5c6bf0b6e) (w 0x6e42b8488783a2 0x2eb617e886a9757 0x502394c7290555 0x13aa0a0c6cd0dda))) (q (q (w 0x1ca2376c3b50772 0xeaa394c1e1017a 0x2ed617c8bb38502 0x3dc522ca450f71) (w 0xdae3a4836a976f 0xbd43674749857e 0x1ec03e8140978b 0x18ec31e80248283)) (q (w 0xf242e58692804b 0x13cc239881e8b97 0x4ac378463b879a 0x15a624085688c7b) (w 0x16c2378c7950a11 0x1e454847958b92 0xbb629582ec978f 0x31e3f680c71099))))) (q (q (q (q (w 0x1fb63f68adb10a1 0x2b6e58080eb108d 0x2dca56bc00f15ad 0x13542894b738cda) (w 0x1dac1ee4bcd97de 0x1f5c5e68b8a8ed7 0x14b431e4bcd962e 0x210417e882e8c7b)) (q (w 0x2b3e56788a2979f 0x14de29d85370ecd 0x2daa29dc1391799 0x16343404bcd852e) (w 0xbf41914bd38b22 0x23d2191c8a11116 0x4cc5534bd581ee 0x2f6618f830c97af))) (q (q (w 0x2ff453084330a29 0x5ba5edc52916e2 0x1d1459f4bdd80da 0x2f9609c88ec97c3) (w 0x5aa5eec37d17b9 0xdec0b64be981be 0xdf43524beb81ba 0x37408d46a58c0e)) (q (w 0x2fce1fa866897db 0x1a3a5fbc2a316d5 0x1682600c31f0cc6 0x17c449f4c0587aa) (w 0x2eb65d68880980f 0x302647982fd1285 0x302e15184a10c69 0x303636281ad1015)))) (q (q (q (w 0x4a608c06d04dd 0x14ac4a64145828a 0x26a446e4c1392ea 0xc9c18649a98796) (w 0x30963c485ca982f 0x148a528ca510621 0x12745534c278932 0x30be0cb886e9857)) (q (w 0x145a1fec52d07f9 0x21b2619c1370826 0x1d421fec91107fa 0x2e1261ac40d0256) (w 0x245261bc3830022 0x2e1261dc90f13f6 0x14144514c3d8706 0x4a44144c3f922e))) (q (q (w 0x6744284c459062 0x6c44234c498346 0xc3461e4c538346 0x2c45c4c3d8022) (w 0x308245cc011001e 0xeca62ac0d704ce 0x1d6a0e4c1c90522 0xe0c52d4c598846)) (q (w 0x316e26285be8707 0x317e0a98a3d0fc5 0x254a630c4791375 0xdd40e44c3f987e) (w 0x245c09c89528393 0x3c00589e298c7 0xdde1bb8afc93c7 0x316a57ec5b7138d)))))) (q (q (q (q (q (w 0x1c74400847d08fe 0x16dc4d98af7162e 0x319e095890898b7 0x21d21c0c4810701) (w 0x2df2634cb4b0fc6 0x79c2f64c6d8be2 0x31c627b884e98df 0x2c6a136c26d0895)) (q (w 0xb7456d444b83ba 0x2c6e2aa8b1e95b7 0x237a4f6c55113d9 0x151c37948df8d86) (w 0x154e2a98c328de7 0x2d1a58fc6b51665 0x1aec5424b338a96 0x2d1e2a38b5e950b))) (q (q (w 0x3212475c58d11d5 0x77c4f94b5f83be 0x30ce0e1857093e7 0x30d25b2c55716c9) (w 0x15343994c358326 0x1cce3628b788a9b 0x1712025c1970095 0x78401d41ed83da)) (q (w 0xbb635b82ec8077 0x15a22e2c5470c79 0x154455e45498a92 0x15662ac86fc8ad3) (w 0x2eea2dfcbd30b7d 0x1af4599463d8d86 0x15462a88ab28dfb 0x25fa559c6650dcd)))) (q (q (q (w 0x1ad44f8497f8d7e 0xbb62a382ec93e3 0x9a22a3c1970b89 0x155453742698a96) (w 0x99e1338ad68a97 0x226a2aac5f112b1 0x1cac39c45c594a6 0x11ec58d4a53938e)) (q (w 0x2af6135898a94df 0x25b2599c4f51215 0x257a4b6c9c714a6 0x1d544c44a5389ea) (w 0x28461ae8a109313 0x24523bdc1290ef5 0x2b6444a4b339666 0x79c4c54b7995f6))) (q (q (w 0x31d623c8b1a9777 0x31de6248c53111d 0x31e648281b1109d 0x1d5263dc3930001) (w 0x26e2497c8c3125e 0x70c08b40838106 0xdec008411781b2 0x3640208bdd02da)) (q (w 0x26e6617888e86f7 0x2d12617c1c317b9 0x70c0b44b45848e 0x6b40d1886482d3) (w 0x68c44949b99372 0x68c44d4c7d9236 0x277c48d4c7f9246 0x1d324efc925123a))))) (q (q (q (q (w 0x29a640c8b30346 0xaf40934c838086 0x2f6c5b5847f0976 0x2e4c37983a7162e) (w 0xd542968c0d025e 0x1f5c5f789b30e9e 0x1bce1a986d6824f 0x18d25c9c07d114d)) (q (w 0x2e92642c1e103c6 0xc245d94ba58942 0x26cc3a78ab89767 0x32264e5891a9573) (w 0x240dc2531035 0x33c3224c8b872e 0x68c4d040cd819a 0x30ae2528c2a991f))) (q (q (w 0x1a9a648c4ab144d 0x2272649cacd06fe 0xe4c5384c958aae 0x32660b286a6992f) (w 0x134626884d709bd 0x1d3226bc56d0f3d 0x155c44d44df8aae 0x137455087ca8e9b)) (q (w 0x134411e88051002 0x16dc44f8a890db2 0x1b9a268ca830aae 0x28b43448a75158e) (w 0x148226ec00d142a 0x134464a47cb82ae 0x20163c48bc889a3 0x462210c4210a35)))) (q (q (q (w 0x2d4c24a4aa18996 0xe561ca8c9696a7 0x2b8e2128ae30a41 0x2232210c4211651) (w 0x74c5174c978aae 0x1dbe142876e9937 0x1a9c1a7836d1041 0x1d644ce86830c8e)) (q (w 0xdb635787e90fc2 0xc0417e8c9b108d 0x155c445879f10d2 0x155c44547e1872a) (w 0x1f8444f47e9872a 0x8323f0cc970aae 0x1624244851b08c2 0x2086516879f09ae))) (q (q (w 0xf9423087cb09bd 0x2084256820d0f97 0x135c2c48a270912 0x15c2256ca2d0f3e) (w 0x13443a684ad0fc2 0x12b65418a2b0f3e 0x7ac557809714e1 0x15c43f08c310f96)) (q (w 0x2dfc1b1879f09ae 0x12b40e08587145a 0x12b65158a2d1506 0x20ac50380fd145d) (w 0x29c2268cc970aae 0x123423684d1071e 0x1f2e3cf88db031e 0x29e23f0c5571055)))))))) (q (q (q (q (q (q (q (w 0xebc2da8a2f050a 0x21a6347868b05e6 0x135c64a87cb1455 0x2d3c43447cb945a) (w 0x12b446d818f0f96 0x1f84513846d0d5e 0x28b43cf84d7091a 0x2b6c3b78846895b)) (q (w 0x1e7c0e681c7145e 0x28ba3b7c557031e 0xc0417e8847172a 0x304267864709b2) (w 0x227c151876f02b2 0x289c3f48c970aae 0x15c4541848d0fc2 0x147c516879f09ae))) (q (q (w 0x1ef417e836c8183 0xe142db838f145e 0x132406088210e9a 0x123423684dd0dce) (w 0x2a0c51387e9090a 0x12b426b8571031e 0x18d2060ca2d0f3e 0x15e41518ac3153e)) (q (w 0x5642ab8aab113e 0xd0409187e9192e 0x1264353834f02ca 0x2d3c0b2c3630a42) (w 0x15c40608b7f1392 0x12b451684d7144e 0x5944e440c18f3e 0x236c596866b16fe)))) (q (q (q (w 0x121451384ad0182 0x1e7c51684d70912 0x155c42340c1942a 0xc0417e8a2f03a6) (w 0x137a0b2c7e90f3e 0x28b457183631786 0x28bc1c48a708683 0x1f843ea87591346)) (q (w 0x13441a48a6886db 0x10141b68b390af2 0x594255851f0a36 0x11b42468a27031e) (w 0x2a0c060856d0ae2 0x3254515879f145a 0x12145598a2682cb 0x59451684d70693))) (q (q (w 0xca20b2c0c10f3e 0x190c1d782cd0226 0x19843478b0b099e 0x236c26b8a270956) (w 0xe543cf8165145a 0x32441a041138182 0x44c5168b7f1392 0x30650a80c10f3e)) (q (w 0x16c2089c5f1125d 0x7c45dd4165805a 0x6ec2b841f183d6 0x3fe1cb80fe859b) (w 0x27221a0cbbd0fd5 0x11242f1436d8956 0x3041cb81a4872b 0x30435780fe834b))))) (q (q (q (q (w 0x1e7c0d28489090a 0x1fb447740c189ae 0x696060832281ff 0xc8e0cf81951051) (w 0xebe06081390a25 0xa1407382fb0859 0x72c482884f1062 0x3040c781cd038e)) (q (w 0x1f8c58883ae839b 0x12b663e8938885b 0x133e4ac81a31249 0x134644a81a31239) (w 0x21d2267c4cf1139 0x223a26bc895032a 0x136643788510322 0x2c5a26ec19b1089))) (q (q (w 0x2f3450c44df8182 0x30464545578182 0x1abe06087fe8b63 0x31723a6c0c118f5) (w 0x2dc458b8733149a 0x13444a3476f8182 0x3041c480008f3f 0xd7409785568f7b)) (q (w 0xbfc0ff82e8825f 0x20604080128aaf 0x1f2e34585a30c7d 0x2ba26ec19509b9) (w 0x11e449b47d58082 0x1fa62068b388fc3 0x2eba000c0c10001 0x295c47747ed8922)))) (q (q (q (w 0x225a3ffc0c101fe 0x26e448f8877032a 0x30451c817e9043 0x236e23c889290d3) (w 0x2b2a497c3050d9d 0x2bec19c49a38cbe 0x211c0d388649373 0x226cc4d909ba)) (q (w 0x8243ca44dd871e 0x15562aa895e8f2b 0x281e35a86c31255 0x266a50ac5790eb5) (w 0x28660608079050a 0x6ae43281ab1055 0x28ae4ae81a31141 0x28b647b81a31115))) (q (q (w 0xe0a517c0c11631 0xc8c0d54383861a 0x1cc0fe82768357 0xeac0c182e904f2) (w 0x3043ac89d30e6e 0x5fe060817e8647 0x138a0c1c0c10305 0x3042b544e38182)) (q (w 0x159e06085668ad7 0x6120c0c0c10301 0x30428a41858182 0x144e06085128a2b) (w 0x1592288c0c10a21 0x30427445658182 0x13ae06084ea89d3 0x145a273c0c109cd)))))) (q (q (q (q (q (w 0x30427245178182 0x279e06089e689cb 0x117222dc0c108b5 0x30422c445d8182) (w 0x117e060845e88b3 0x266a51cc0c11521 0x30459a499b8182 0x2066060881894e3)) (q (w 0x2d2a395c0c10e55 0x30452b4a798182 0x26ce06089b294af 0x1e724dbc0c1136d) (w 0x304358479d8182 0x288e0608a228d63 0x1f5a541c0c116e1 0x3045a047d78182))) (q (q (w 0x4ee060813a9523 0x2ea254fc0c1183d 0x3046144aab8182 0x2c5e0608b8a95c7) (w 0x3072072c0c101c9 0x3043f24b198182 0x2c0e0608b028fcb 0x26ea010c0c10041)) (q (w 0x30440449bb8182 0x21606080849013 0x53255ac0c11569 0x304643414d8182) (w 0x1c460608710966b 0x2ff2405c0c11015 0x30438e4b418182 0x2d2e0608b7c8e3b)))) (q (q (q (w 0x2daa1f1c0c107c5 0x3041214b6b8182 0x25fe060897e8487 0x2bb257bc0c115ed) (w 0x3045844aed8182 0x2dc60608b769613 0x26424f8c0c113e1 0x30429d49918182)) (q (w 0x2dde0608bda8a77 0x2f1a038c0c100e1 0x3046064b7d8182 0x2e2e0608bf696ff) (w 0x25b25d4c0c118b5 0x30457e496d8182 0x2ebe0608c6c95fb 0x271a5ddc0c118d1))) (q (q (w 0x30437649c78182 0x277e06089de8ddb 0x6225e1c0c118c1 0x30451f41898182) (w 0x2dbe0608b6e947f 0x2ae2093c0c1024d 0x2fbc3eb40c18182 0x2f1e0748a3e9573)) (q (w 0x249c5e6c38911cd 0x2fde3c884e897b7 0x2ff65808adb1115 0x2cde59b8663186d) (w 0x13aa138c2710001 0x286c0424a3d947a 0x1bdc53085129437 0x5fc3f18afe981b))))) (q (q (q (q (w 0x307603c818295ff 0x188430f825d11d5 0x30a613b8000983f 0x5aa618c397113d) (w 0xe5c4734c3780d6 0xb5c1944c5b913e 0xca63a688fe85af 0x1f7452f843f0c3d)) (q (w 0x297a62ec47d0f56 0x124a630c46f0a52 0x299c22e44938886 0x31a6094818094cf) (w 0x31b625e80bf154d 0x5fa63dc22711d5 0x2d6071810d016a 0x1592071c1a318b5))) (q (q (w 0x1af427a87d7141a 0x38e0718bda98fb 0x614643c9d30d61 0x1d64407863c9917) (w 0x1ae41ab86b11366 0x21fc0ca8c5a9923 0x249c071895b1866 0x293454140e3979a)) (q (w 0x20fc0cf8c5a992b 0x38e5e6892701c6 0x38c42f819b1861 0x38e4738bcd124e) (w 0x24725e6c2590dad 0x6644284c3182a6 0x325e23d883298b7 0x102229fc53f08d5)))) (q (q (q (w 0x28ba204cb1b148e 0x4a45db4a478942 0x11b422c4c9b8546 0x327e2508516993b) (w 0x23ba132c47b04c9 0x13aa650c8510632 0x2c4428b475d8eba 0x1e45338c1c9623)) (q (w 0x1b04361891e94cf 0x238a652cbc91947 0x93412780070122 0x93e3618926849b) (w 0xc9e193831f15ad 0x2eda471c6c31341 0x2aca653c2a30272 0x1264250824f1646))) (q (q (w 0xb544714ca9940e 0x281c54b86a71957 0x1a3c5668caa995b 0x19ac3538cab9616) (w 0x32965328ca5140e 0x2472657c6c310dd 0x1b0c4474cb18d86 0x32d636188509967)) (q (w 0x95e12e82570675 0x32ca07fc0c701fd 0x1b0c4914cb3872e 0x3294361891a996f) (w 0x32ee0e585709973 0x274c2ef888710a1 0x2f1a65ec1530f26 0x171c65a84d91912))))))) (q (q (q (q (q (q (w 0x5d45328ca50fda 0x1b9a26ccca31976 0x1a8c5798ba11346 0x1c2c531865f09b2) (w 0x32bc0958cbd049e 0x328c5328a071976 0x139c4fc845a89b3 0xf5c1e68a3b141e)) (q (w 0x60c53386f90df6 0x20cc23d8b7b00f2 0x22c44908ca309b2 0x30d454b892489b3) (w 0x15c422181c7195e 0x1e641e489a10ada 0x1e42048cb7172e 0x93c5b98ca308f6))) (q (q (w 0xc64347866b0e16 0x3dc47780e910a2 0x93e5328a0709b2 0x93c204c8871065) (w 0x328c26c80e910a2 0x1a3c5858cac849f 0x145c2028cac89b3 0x32a43478b0b13be)) (q (w 0x281c335850b194a 0x1bdc530878914ca 0x123c51a8cb50bbe 0x32bc095856d110e) (w 0x328c5328a071976 0x2a5c5b988e28bbf 0x249464484050f32 0x30d413281d70ea2)))) (q (q (q (w 0x3294503815b0256 0x177c419817514ca 0x9966518571031e 0x4cc3d185450a25) (w 0x116c20388a70ec2 0x134c1eb8a61141e 0x60c53386f70df6 0x32d407484fb09e2)) (q (w 0x63c1328caf038e 0x1b0450386950ae2 0x246445889211946 0x20cc03c847b049e) (w 0x1d34477424f8bbe 0x11ee26c8a6484cb 0x268451a879903ad 0x2a5c23d866d0cd6))) (q (q (w 0x15c42b68a65140e 0x3a4650447b9946 0x1dfc4e98c1d0c06 0x20cc50b807908b6) (w 0x11b45328a350792 0x110c2028571031e 0x229226ccca30ada 0x299426c866b1956)) (q (w 0x281c1278cb10a42 0x123c23d8b2c89e3 0x29945038cbb0922 0x2cb223dcca30ada) (w 0x26c41b783ff1742 0x11ec10784b514c6 0x146406784eb1912 0x281c5328ca50932))))) (q (q (q (q (w 0xec2067cca30ada 0x19ac10786a703a2 0x3294067851b09b2 0x15b4658817514ca) (w 0x63c0bf86f91476 0x328c503824f0ae2 0x33e3a684f10246 0x83c38584d91835)) (q (w 0x214447788870632 0x329406780e901ee 0x93c2b68cb114ca 0x46598ca3140e) (w 0x3421540cf8d86 0x33e0678cb8841f 0x13aa127c9b3188d 0x26cc3a743198942))) (q (q (w 0x231443b43b1874e 0x11ee067891f1216 0x123e5dd8aff1211 0x12462f184431761) (w 0x136631887ef1445 0x13c6073819b0f09 0x16ae5ef83f90b55 0x166a2efca931521)) (q (w 0x302448d46fb87a2 0x13f407484e68ea3 0x93c54989e48eff 0x14cc09747859522) (w 0x105c1228094825f 0x145c12a8057086a 0x2fbc19e8339075e 0x18d43f987f10dc2)))) (q (q (q (w 0x1e4427542458272 0x614270845e882f 0x205c54147ed8efa 0x77c0f185dc8fe3) (w 0x61422b84ea902f 0x64c2ac44578a2e 0x21c01e80ac8ab3 0x22962958566815b)) (q (w 0xb5e34582d70d25 0x2e0a471c7d31521 0x24662f886b51366 0x119c234841b0db9) (w 0x2e436846dd93a2 0xe9c17282e9057e 0xa0c13e87590e6e 0x1b424d1c24f0d62))) (q (q (w 0x11e42b546d1857e 0x237e2da88de93cb 0x15b4353866b144d 0x298e3168516940f) (w 0x17aa1c0c2850701 0x1f5a2f5c6470bde 0x103428b4a658efa 0x23cc47e84a114cf)) (q (w 0x32543504b8391ea 0x33c4ed891c972f 0x12ec0288aa693b7 0x2ddc04282db0176) (w 0x1b7c0c0801917de 0xfcc0948b170fae 0x248a042cb4109be 0x8dc5544ba19796)))))) (q (q (q (q (q (w 0x60419d804f0032 0x1cfc3eb86df162e 0x743694bbb9506 0x2f1e4c1854f009a) (w 0x2f7e27684f30ecd 0x302623a84710ecd 0x30d635b853d1681 0xf545fbcbf70fad)) (q (w 0x9641638aa8988f 0x2d40868223002e 0x5e0c1810f0756 0x2d2a05ac357172d) (w 0xa04497410d8c92 0x43e1d483a704f6 0xe9a111c1951189 0x33c5414017802e))) (q (q (w 0xa0626b891c84f7 0x2252163c8e30bb9 0x135e16884e917aa 0x177648a82fd1209) (w 0x238e067824f111d 0xa06484828113b5 0x18c2497cc49123d 0xa8c55549db8c92)) (q (w 0x2d2e50e8a109553 0x2f8a5cbc6b50fad 0x13aa64aca731466 0x3dc091894f177a) (w 0x23fc44f87b9077e 0xf2c0718393072e 0x12ec2544ca188d2 0x1962651c4e909d6)))) (q (q (q (w 0xd5c05a869d098a 0x5fa652c9b3101e 0x48c24c83cb147a 0x32a6290851b08d6) (w 0x25dc5968a171941 0x25e44e9879105e6 0x1ac43eb824f12fe 0x3dc65484230d5e)) (q (w 0x227c071839311fe 0x1a241cd80cf0b62 0x28e2654c9130002 0x239c1c988ff01ee) (w 0x227c0718ca900e6 0x32a61cd80cf0b62 0x11e44f48b4312b5 0x1aa42f7861f08da))) (q (q (w 0x25e43ee834f14fa 0x250435789b31322 0xe6c067891301c6 0x1ee419449e99952) (w 0x253c09c86b113a6 0x16c444f80e313d2 0xca61cd80cf1226 0x1b458582ad0f51)) (q (w 0x2fa44bb84c90142 0x8bc27a851f0386 0x48c4ad887f0f8e 0x2744246894f14f2) (w 0xefc07b87b908da 0x227c071808d1942 0x2861c988ff0b62 0x7bc6198bc712b5))))) (q (q (q (q (w 0x24c417d82f510be 0x295a117c8c712ca 0xd4419886cf170e 0x21fc202822f074e) (w 0x4a409a81310a42 0x231c4b289310246 0x1d3c2d8889f01c6 0x33c3eb877d1366)) (q (w 0xd440f7422f8736 0xec3698339055b 0x60407680f300f6 0x1ac437089d3162e) (w 0x253a3d4c39b019e 0x25043d48139045e 0x1eac4e987910142 0x24c44d986b10fae))) (q (q (w 0x227c07188c712ca 0x23fc1cd80cf0b62 0x9f4473883f0726 0x244c1948283050a) (w 0xd4c5cc81808143 0x274c07982f505f2 0x1ac451c824f1322 0x1b3a071c39b019e)) (q (w 0x5f45c3833906a2 0x295c5b48bc4845f 0x1b8401d822f162e 0x8be1cd80cf0d62) (w 0xca621382470bd9 0xbe403d807d045d 0xea41d580e306a6 0xe6c06789b30e9e)))) (q (q (q (w 0xb9419783a681c7 0xe6c067821b0442 0x2860508bda85cb 0x2523d4c4231881) (w 0x110c311471b8e36 0x20fe0738b6e8c47 0x81e043820704ed 0x266a42fc423130d)) (q (w 0x251a43fc2fb01ce 0x13460c784d10ae2 0x27c226cc57b09b1 0x18cc27348c788f2) (w 0x24fc5d2893c8c67 0x24ba47fc9371282 0x215c44b89138336 0x2a2c4ab493198ee))) (q (q (w 0x28ec5de84e69283 0x1b545ef494f9446 0xc661ea831892b7 0x124a4bbcacf112d) (w 0x287c13d449387fe 0x227e44f889b1512 0x24024cdcc870a09 0x8fc00049e98e9a)) (q (w 0x287e295853a847f 0x15ca53ec4051671 0xfc430d4a898396 0x110c2344a8b87da) (w 0x28ec511444388d6 0x2d2e5a58a789733 0x24725dec08d08d1 0x24944918927174a))))))))) (q (q (q (q (q (q (q (q (w 0x248c26c8926978f 0x310a26cc0cf124a 0x13d42b349278422 0x2fa627a856a97b7) (w 0x2620c0870001 0x12ac3214c77812e 0xc841d94ca18cca 0x64c4194ca98526)) (q (w 0x64e0d5886f111e 0x33a0d5c65f0c7d 0x41c4894cab8f7a 0x73e0e78ca89227) (w 0x2f8a559c3c71565 0xa341034be38d72 0x32a63608548840f 0x279235bc6b71149))) (q (q (w 0x29d421048a58d82 0x27963608c5c8843 0x21fa53ac1d10ae5 0x1afc5d9487f8336) (w 0x1b0e3618a189767 0x325250cc1df17f5 0x1ad45d74bfb8d72 0x31761dc8c6c975f)) (q (w 0x622615c3b91855 0x33c3ff41898d8a 0x1dbe362876e8fff 0x49a4b6c6bb12d9) (w 0x1afc0604127835a 0xe6c06783a88183 0x2bf635d8afc8d7f 0x432361c19f0d85)))) (q (q (q (w 0x1ae405a410d8d66 0x1ace3608bc2816b 0x49a35cc67712d9 0xc6c00541278d8a) (w 0x2aec44546c18642 0xd261a4856c8d8b 0x15de4c3857708cd 0x32723c5c35b0f15)) (q (w 0x1284216496d880a 0x2f0e56c8c669577 0x242a3f2c5f10fc9 0x19843e54c6798f2) (w 0x31b61c789108f97 0x31e642a80e711e9 0x3256427830b1229 0x224c49b8139120d))) (q (q (w 0x299e09c8a66993b 0x32b60c7816f1041 0x27a657c2850f09 0x27e535895d131e) (w 0x2282515ca2b1251 0x17744764cb18d8a 0x21629680848bbb 0x9ae169826b1361)) (q (w 0x2f8a659c2f505c5 0x20fc4294cb585fa 0x224c49b88f3120e 0x32de142882a90a7) (w 0xa144c84cb9911e 0x7660ec811e997b 0x245a65fc52b1289 0xd9e53b886d06ce))))) (q (q (q (q (w 0x24da333c66706f1 0xf542714a77997e 0x178c13385ec997f 0x141c18380d284cf) (w 0xa8c4bc40d38a02 0xc1e19d833d06ae 0x246a19ec9d70001 0x198c062450188f2)) (q (w 0x10d41db8b02818b 0x31413343b788b2 0x15ac2398b3e818b 0x96c36745078ace) (w 0xe9c11086a1031a 0x94c50c43a98752 0x198e19c833700a6 0x25e643283551371))) (q (q (w 0x26e6145828d1331 0x3306043803d0b5d 0x24a2661ccb71321 0x2760678923013a) (w 0x117a55ccab90aa1 0xe42662ca91141e 0x2bec43643918be2 0x4ae56c89090256)) (q (w 0x246a57dcc0d02fd 0x1fb2439c87306aa 0x67c41747ed8dbe 0x67c41b4c0d91de) (w 0x2f9447a4cc7923a 0x3326263838297cb 0x330e0678cc3111d 0x332e1e5808f1911)))) (q (q (q (w 0x21ba666c3d71945 0xc04185886b070e 0x250c359895c8603 0x1f1c2798536999f) (w 0xc044224cd194be 0x10cc21d85d68603 0x89c10e859c99a7 0x131c16a838299ab)) (q (w 0x3321c1c2d30e16 0x69c43b40cd8b06 0x24442bd890e898f 0x27de4fb88fc99af) (w 0x117a66cc4f51375 0x272c6624cdb8efa 0x24c00049cb819e 0x27e45cc84ea8127))) (q (q (w 0x299458d845f08ee 0x32241c988ef01ee 0x21c04b88331236 0x248406780730002) (w 0x26f449180151162 0x24c447802d005e 0x10144e54087923a 0x33c6438180812f)) (q (w 0x25c2904477911e 0x31a223bc4770246 0x246a5ccc6b113a6 0x24c0398c7708ee) (w 0xb401789bd010e 0x2dec62082b6805b 0x22ca016c093005a 0x272a017c05f0292)))))) (q (q (q (q (q (w 0x101404c891b00e6 0xbe016802f0a4a 0xbc2588c391165 0x1482017c593005a) (w 0x25c48d406380c6 0x22cc25880990a4a 0x164c016807300c6 0x24140678b9880c7)) (q (w 0x63c2b88820810f 0x223c03980870127 0x17c459815510de 0x2b74016802f00c6) (w 0xbac39b86b0805f 0x26b414b80f703fa 0xad404c864511de 0x2ac445984b1019a))) (q (q (w 0x33c01789230b06 0xb656e888f005a 0x20cc017c08d0001 0x21e135838280c7) (w 0x316a04bcc0d1115 0x209a04cc833087a 0x2640cd819f087a 0x556244856e8133)) (q (w 0x145a135c52b18f9 0x1d4a1c1c4a10272 0x259223bc9591282 0x16442c589491832) (w 0x149666388948913 0x226c44a8ba51139 0x1f5c4dd89c48ea7 0x25bc5f4895692cb)))) (q (q (q (w 0x2f8c4c687e2938b 0x1f7e01587de9397 0xfe1f0803f0805 0x2d21f0c3290001) (w 0x100e3578b410c2e 0x173a0fbc1f70529 0xec2119c4010466 0x19fc4c4429586ce)) (q (w 0x432200c3050612 0x26cc3d585650c26 0xe141ad886c8cff 0x1d14161886f0dae) (w 0x219c43c86130d3a 0xb0c5e64613844e 0x2e724c4c69d0c3e 0x17c42fe80fb057a))) (q (q (w 0x2cfc59386131312 0x1c7434082270b82 0x1924438886710f2 0x203c40087dd0a6a) (w 0x1aec51187ef1366 0xe1c5a8886a844f 0x262443785fd0c27 0x157459f84010eea)) (q (w 0x200440782270a06 0x219c43c89b30fba 0x14d432486bb10e2 0xd6c309886e844f) (w 0x219c43c886d06ce 0x1cac44046138d2a 0x21dc440822709ea 0x3ec15f8b9c844f))))) (q (q (q (q (w 0x1aec34189fb0b86 0xda207dc5fd0c92 0x10041618613065a 0x1d9c3b2874b01f6) (w 0x203c3f785fd0bf6 0x288c1f1810d0fba 0x21c443388791366 0x20043248baf0d76)) (q (w 0x1aec27f85031366 0x3ee11388771102 0x3ec4d9867f0551 0x192435d8877044e) (w 0xe3443540fb9102 0xa14357897f10da 0x7440e9882910de 0x220407d8571031e))) (q (q (w 0x1cac27e884481f7 0x3ee44080fb0602 0x20820e9cabd0bc9 0x89e0c781930ae6) (w 0xa564378bad052a 0x2492154c5b11141 0x230a196c83d050a 0xda60ef81e313c2)) (q (w 0xe364ac8ab91271 0x18a427ec7fd1949 0x23542ec880905c6 0x1b8458487d30be2) (w 0x184e1ab89190d62 0xb9a27ec2e309f9 0xa645f18b6b02ee 0x1ac439b875905ea)))) (q (q (q (w 0x4e42a0467f86ae 0xa8c561847f1422 0xb8c27e87a70ece 0x10e41ab86b10dc2) (w 0x18722a0c67f016a 0x2024309862917e6 0x1f4c54988d50bb2 0x131435886e11612)) (q (w 0x2d421c83571232 0xfd45c046298be2 0x187417c84390c52 0x2c24549858113e2) (w 0x246426286b10eb2 0x18a62f880b506ae 0x1aee3c8862709c5 0x1b4c22e801909d1))) (q (q (w 0x2ce428680bf082a 0xfc41fb86bb0c6a 0x259c49988cb0ece 0x1f4c3eb87910efa) (w 0x1ad45418aad1612 0x2d41ab8919098a 0x1dcc48a82390be2 0x26d42bd88ea87e3)) (q (w 0x1f4c30c83f1077a 0x13f417180b51612 0x7bc48a86b50be2 0x259c14188cb04fa) (w 0x15041cb88a087e3 0xa8c56183f1156a 0x18a430984fd0002 0x1b844b389331196))))))) (q (q (q (q (q (q (w 0x246426286b50d62 0x25cc2f880b506ae 0x19fc15443f1922a 0xaa648a86b507e2) (w 0x185430b8b630e21 0x10563ee874687e3 0x3162050c38f0141 0x2ec28b45418f52)) (q (w 0x1f5c5f78133162e 0x1ae035842e8177 0xb9a21dc43b13a9 0x1cdc0738b170662) (w 0x28447346138d62 0x186623c8c348143 0x95c04a80b91301 0x115a12bc33b0672))) (q (q (w 0x117222bc4a301de 0x19fe359847909b6 0x1d1448c82c50761 0xcc452b46b585c6) (w 0xe6c0678b170762 0xe1c1c988d6819f 0x1aee2028b308737 0x1d2e28f84990a42)) (q (w 0x1c72422c6491231 0x29944f648718c8e 0xa140cf86ae90ef 0x1a0c1d1862091ab) (w 0x239e2bd87e891af 0x282499c4c90dcd 0x26261e58981937a 0x13cc2b189f908b1)))) (q (q (q (w 0x1df41ea8c4709d6 0x144a4dec7d70f22 0x1c9a289c55f09aa 0x314a4eac5270a52) (w 0x212e4258857072e 0x27b6294846f0ac9 0x121c221806f0c1d 0x20bc03c88f2890f)) (q (w 0x21042a4895c8c1f 0x1af42b5454994d6 0x191632280a08d7b 0x19124fdc03b066d) (w 0x18b624c85790c5a 0x21da532c07914dd 0x1c641ec876113b2 0x1034163823b0e06))) (q (q (w 0x8ee6558a2315c2 0x1c0e49588451249 0x1c664478cb711c5 0x11b43ba48779962) (w 0x8c409047758ade 0x271a119c2330b9e 0x170423a86210746 0x11d665589b30fba)) (q (w 0x5f4092863b0a6d 0x3332092ccab00fa 0x212c428463b8006 0xa3464789b89097) (w 0xc7c337428d8516 0x32ac2ef86208cdf 0x20ac0cd88268bbf 0x6bc0cf884691c7))))) (q (q (q (q (w 0x4e439e41af91c6 0x115e09984568e7b 0x116a471cbcb121d 0xbd433149d9973e) (w 0x1f92535c2210546 0x297405047e5832e 0xac615880a094bb 0x282320c6410141)) (q (w 0x190c050463f8c7e 0x160e2c180a08c87 0xeaa2c4c6250b11 0x32ac1d243ab9956) (w 0x15ae655856a874b 0x2822b3ccab0acd 0x1994050465f8cbe 0x1a1665586848ccb))) (q (q (w 0x1a02343ccab0d0d 0x32ac34146819956 0x12ae25580a08d07 0x12d2257c4af0141) (w 0x189425b44b58c4a 0x12c625880a0896f 0x186a30fccab0c3d 0x32ac34d461b9956)) (q (w 0x1a8665586a08d37 0x1a7230eccab0c39 0x32ac52f469d9956 0x1596655856494bf) (w 0x28234fccab0d3d 0x32ac1d346618cc2 0x18866558620874f 0x2b1a51cccab1471)))) (q (q (q (w 0x18942c34a6f8c4a 0x207e655881e8b0f 0x137a538ccab14e1 0x2c1405044df9956) (w 0x295e6558a569563 0x26aa4d8c9b10141 0x2ffc05049ab9956 0x1fde65587f69573)) (q (w 0x282559cab30141 0x18943384abd982a 0x269e4d380a08ce3 0x26da4d9ccab1365) (w 0x32ac35849b79956 0x288e6558a228d63 0x1f5a541ccab1505 0x32ac54847d79956))) (q (q (w 0x1e36655878c9523 0x2aaa563ccab1845 0x29a40504aab9956 0x2c166558b1694d3) (w 0x264a072ccab01c9 0x308405049939956 0x1b8e65586e2962f 0x306a51bca370141)) (q (w 0x18946254b638c4a 0x114665584509703 0x702047c08f0141 0x9fc05041c18c4a) (w 0x26ee65589ba84ff 0x16fa31cc6390141 0x32ac0a645bf9956 0x2b2e56580a0829b)))))) (q (q (q (q (q (w 0x28259accab1669 0x32ac4054a5b94b6 0x230646080a09017 0x15325a0ccab1681) (w 0x714050454d9956 0x7a60f480a0838b 0x15a25b5ccab16d5 0x32ac4c845699956)) (q (w 0xb4e16980a09323 0x282385c70b0141 0xdbc0504b85970a 0x196e655865a86df) (w 0x2820f6ccab03d9 0x2db405040d781ae 0x69665581a496db 0x2f4a29dccab0a75))) (q (q (w 0x32ac2a34b999956 0x2dde6558b768a8f 0x2ed2038ccab00e1 0x32ac5be4b9d9956) (w 0x2e7e6558c3a96fb 0x2e2a5dacc550141 0x32ac5d44b8b9956 0x1ae631286b89753)) (q (w 0x271a591cb230141 0x32ac06d49c79956 0xad615a80a081b7 0x2dba5a9c62516a5) (w 0x32ac1914b6f9956 0x1a9635280a08647 0x4ba517ccab145d 0x282097c0a11956)))) (q (q (q (w 0x32ac0e64025804a 0x2f366558c60839b 0x307a523ccab148d 0x30f40504bd39956) (w 0x93e655824e97d3 0x282278ccab09e1 0x6ac0504b37966e 0x88e65582228357)) (q (w 0x2eea554ccab1551 0x32ac2ac4bbb9956 0x268e65589a28ab3 0x21fa41fccab107d) (w 0x32ac462487f9956 0x5e6558016918b 0x1e124e6c9cd0141 0x32ac08747859956))) (q (q (w 0x2fce6558c46821f 0x212163ccab058d 0x32ac5ed40859956 0x253e655894e97b7) (w 0x2fda5ffccab1915 0x32ac50f4bf79956 0x2f1e3128bc6943f 0x23fa1a4c3490141)) (q (w 0x189426c48ff8c4a 0x2a2e6558a8a89b3 0x227a344c6250d11 0x32ac3f8489f8c4a) (w 0x303665080a08fe3 0x2823c5ccab0f15 0x280405047cb8f96 0x305666480a09403))))) (q (q (q (q (w 0x32f2333c6670141 0x32ac1d84c199956 0x306e6558cae8763 0x266a183c625060d) (w 0x32ac283499b9956 0x214e65588528a0f 0x28260fccab19a1 0x32ac1d44c219996)) (q (w 0x31606280a08753 0x282066c0cd0141 0x32ac1c6402d805a 0x271665589c4871b) (w 0x18a2201ccab0805 0x189424446299956 0xa5665582948913 0x13f2043c0870141))) (q (q (w 0xdb405044fd9956 0x32ac312896486db 0x184e65586128c4b 0x1ad205dccab0175) (w 0x32ac66c46b59956 0x2e8e5d180a092cb 0x2dd246bccab11ad 0x32ac4de4b759956)) (q (w 0x27b665589ec937b 0x20ca050cc010141 0x94c35f4c01979e 0xb843678353066a) (w 0x1b843ac82f905ea 0x27862bd89e0866b 0xec2611cb4112bd 0x286c12f4c3585f6)))) (q (q (q (w 0x286e063824e84bf 0x2d76548857b16b9 0x270644b89c10c3d 0x2a92469c5b711a5) (w 0x11fc0b04aa580e6 0x23bc15184d882c3 0x242c359890689b3 0x30f61518a569877)) (q (w 0x310643e81971139 0x23ba623c07d0309 0xd3c4c842af855e 0x314e51d8a229897) (w 0x14464f4c5582a6 0xabe51682ae98b3 0x21ac0d381910881 0xc5444382ae8323))) (q (q (w 0xabc0c8884c855f 0x6c465d88f68323 0xabc426838b11de 0x15c447b41918322) (w 0x21340c8888b033a 0x25a0c8c18f055e 0x25e18a81910566 0x18fa0c8c2970c85)) (q (w 0x48c58242af8932 0xc561ab83b08567 0x110647680971206 0x1882516c285049d) (w 0x93c3ee82f315de 0x11b414289b31436 0x15b441788ef038e 0x25c65d8c4f0ae2)))))))) (q (q (q (q (q (q (q (w 0x313e179824e95df 0x309a62dc52b1681 0x191c3414c618246 0x322e2d882b6990f) (w 0x323e586881d1119 0x2412650c3550761 0x293c23d4ca58762 0x1a0c4cf83a688f7)) (q (w 0xbcc385499f85fa 0x180630086a09957 0x222a657c47d0ac9 0x32de47688f51336) (w 0x1b06360803d0241 0x131a65ec4f515f9 0x6a448f41b18362 0x6420d4c84b0362))) (q (q (w 0x1dec41741918c8e 0x25c577888710d6 0x1df458c8b028363 0x13b427987d71682) (w 0x25c47888f91376 0x131e2e884790a16 0x23b426381b111ed 0x186a0d8c17517fa)) (q (w 0x31a403d845504ae 0x2bbc435812906ba 0x2a4c39f88f713a6 0x2c2454186b30d62) (w 0x25c47888a91206 0x17dc356425791da 0x2c8c32084b1098f 0x182c38885ef0c8e)))) (q (q (q (w 0x23c57488f708f2 0x25c12b836f1202 0x160c26d80f50ba2 0xf5447d89a70b6a) (w 0x2cd20d8c1b10796 0x1bea12bc49d098a 0x128401045f787ea 0x23cc35988f68043)) (q (w 0x2a8c605460b812e 0x13cc45346fb903a 0x1dee3f78a228e23 0x30ea35eca4b0d79) (w 0x212e633890b18e2 0x23dc42684f70c15 0x213617e83a689ef 0xe9635887590749))) (q (q (w 0x24aa381c7031251 0x1fc2551c36715ca 0x12845c58a470d32 0x293454146998546) (w 0x17c45ae4ae587ce 0x319e236861a95d3 0x6223abc7570755 0x2d02662c2fd09ea)) (q (w 0xa1430f4cc782c2 0x320445e4cc98902 0x13d462984e69997 0x290c3434ccd9142) (w 0x4e45884a4389ce 0x12ac1e44b118fc6 0x1f7c22185891642 0x334601585b3155e))))) (q (q (q (q (w 0x17602e806702d5 0x30da0b5c4170fad 0x101458844178386 0x2742ee824e986f) (w 0x9dc14a827914f2 0x1f743eb86df071e 0x2ba4488409d9366 0x2a3c53c8235122e)) (q (w 0x41c78295013a 0x63c0e3817f0dce 0x15c43eb86df08da 0x289c5ca84c90956) (w 0x40407087df0886 0xac0198aaf0062 0x2763a680cb020a 0x26cc2db87dd0c41))) (q (q (w 0x11b42468b951972 0x274450889b0fbe 0x1d3406581050202 0x414019803119a2) (w 0x1a3a04ec74d0196 0x289c2b884c90222 0x1d34080809d0ada 0x12d41e28496813b)) (q (w 0xac221809d0fbe 0x1d3406581050066 0x81c1c7824c8223 0x434585cd03ea) (w 0x12d453783c50222 0x414019802b155e 0x31b2088c74d0196 0x24944ba832d0d5e)))) (q (q (q (w 0x8d42f885da840f 0x1f444f8827904ee 0x11b401580311506 0x57e0af8af8849b) (w 0x26444a789e50982 0x142c4d98c23160a 0xa144af8969126a 0x934451892b1086)) (q (w 0x31ac15b8001040e 0xf244e883eb07fe 0x38408884ab010e 0x110c04e8aaf0202) (w 0x146420287df08da 0x414015803308d6 0x25ea088c74d0196 0x16dc494420794a6))) (q (q (w 0x204410380fd0722 0x271440b804d0262 0x2c1451c84e70dda 0x1e4450687dd0fa2) (w 0x26cc541878f10ee 0x41c782b70fae 0x41400a849901c2 0x2594494424d8196)) (q (w 0x306c41c4295923e 0x57c4c8432d89ea 0x152414284ed13ca 0xcb4420896712ba) (w 0x2c1427386ed052a 0x26cc43b8791141a 0x93434a82b70fae 0x113c25583c907d6)))))) (q (q (q (q (q (w 0x110c285849901c2 0x11ac20287df08da 0x32c082802b0066 0x57e04e81110e9a) (w 0x93655183671209 0x1f7c0af8a9b0969 0x2743a680cb020a 0x13d435e84e682bf)) (q (w 0x57c196c97312b2 0x2abc24c80e1056e 0x11b404e802b0066 0x1d3406581050fbe) (w 0x11da0afc7bd0222 0x28ac0b6837109ea 0x29cc59983851042 0x29240c7812105e6))) (q (q (w 0x2ce4373820682db 0x5b419689c50af6 0x1e4439b87d109ce 0x1f5c3588a830f56) (w 0x132c26484ab1366 0x384088815f13a2 0x2abc01381010932 0x1f7c2368443013a)) (q (w 0xcc2358519080a 0x1d3406581050056 0x414019803119a2 0x1bc204ec74d0196) (w 0x144421f85b70b72 0x2fbc30f862109ce 0x26cc3eb87dd0f22 0x224444d88951972)))) (q (q (q (w 0x4462ad84991132 0x63c0e384dd15fd 0x57e4e980e10ae2 0x63c48e8c1b106d) (w 0x2bcc2b8815f12a2 0x1ac401980311302 0x12643eb879109ce 0x2e543ef846d0222)) (q (w 0xf1c21780311302 0xac003846b080a 0x12e426481050066 0x32c25b84b3078a) (w 0x1d340808107013a 0x125c3ef411181c2 0xf143a681050222 0x32c04e84b3078e))) (q (q (w 0x228c0438ccc8223 0x38444b8895163a 0x13d41a184e682bf 0x232c4b3895a82db) (w 0x13d429481370266 0x139c37685110a2e 0x3843eb879117de 0x11ac202815f002a)) (q (w 0x44453a802b0066 0x12643a681050202 0x32c04e84b7010e 0x6f41bb86c0865b) (w 0x251c0b6891c8687 0x2b1430d416d92a2 0x105428843678fce 0x13e41b38bef1366))))) (q (q (q (q (w 0x24b44aa898f1486 0xcb4527895d12ae 0x1a54043834302da 0x132426584b901c2) (w 0xc44c0815f0ba2 0x1c25983c7085e 0xac019846b080a 0x44453a87df08da)) (q (w 0x41404e84b70202 0xcb624c874d0196 0x13e4298813717ad 0x2fbc27385110a2e) (w 0x25544af8b970f22 0x251c4ae88bb125a 0x220c0e181208687 0x81c521854705e6))) (q (q (w 0xd9e58e873912f6 0x16dc0de8a0b1485 0x252c4a8816d09ea 0x3841a180e106ce) (w 0x26040af832d15e6 0x11ac2368405085e 0x5400384990fbe 0xac01380330062)) (q (w 0x12e41e383c5096e 0x29d425984c90996 0x414080809d0222 0x245a013c74d0196) (w 0x33a018c9531622 0x292c272403385fa 0x16c4013409d8ad6 0x40616782b8804f)))) (q (q (q (w 0x1a0c3438649040d 0x57e2aa85d68223 0x12ec05f8b490951 0x1f41ea8bf302d6) (w 0x2fe51c8b05009a 0xec44c884c51675 0x29e20b6c91915ca 0x65407b8223131a)) (q (w 0x81e2d88896837b 0x1afa15cc9d908b9 0xb62196c88f1972 0xd0e1ab8be314d6) (w 0x321a1b3c39711b1 0x3dc0b543718b6a 0xed41b3889106ef 0xe4c47843678772))) (q (q (w 0x23a1b3c8d906ce 0x160c1e28a69004a 0x23e1088000804b 0x12bc50042119302) (w 0x11a451381f9070b 0x8ae11581e50856 0x340f480250965 0x9d406b84450456)) (q (w 0x269c4c0838f04e6 0x1d341088583042a 0x84662683c8804b 0x8560128583088a) (w 0x8543308acb0d1d 0x79421388c08457 0x7d447285cf006a 0x297401ac5830c22))))))) (q (q (q (q (q (q (w 0xf14012844501ae 0x7961158583042a 0x10ac115c4610ad9 0x35c0f2800d04eb) (w 0x7962c18025088a 0xcfc2308b2f06fd 0xb3c2b68571075a 0x79430386650d4e)) (q (w 0x297406b821514d2 0x324a0f2c0250b06 0xf2465d81d50cca 0x15c416783f9092a) (w 0x91c4c941d58ada 0x199459184af03ce 0x7541f283df0792 0x9430281e5068e))) (q (q (w 0x754534821083ab 0x75601285830c0a 0x79e2b68a270921 0x7562c181d51572) (w 0x2ec20f3c58303cd 0x2c5c0f383c70456 0x18e2012c0250b06 0x942f081d5078e)) (q (w 0x2e9c01241e783ca 0xf0c31c41e783ce 0x79401285e103aa 0x4dc0c0402583ce) (w 0x232452b41d580f6 0x26341d341e58fe2 0x67c12741e782fe 0xe545b34211850a)))) (q (q (q (w 0x297a10ac1870846 0xd8c0ac422b88de 0x28d42b641598a42 0xb3e592817e848f) (w 0x223a19fcc5d09cd 0x6bc42888330332 0x6cc3ab8ca8835f 0xd9c1d08cc68367)) (q (w 0xa0c1b5852d068f 0x149c5df436b84fa 0x1fda1c7c3670a52 0x32ec42143918796) (w 0x69e0d388c4872b 0x11921b8c3710c81 0x2bc21cbc51508da 0x13cc0268133003a))) (q (q (w 0x315451c8b0502d6 0x1a021d6c3670942 0xed62de859b07de 0x145c0268b19154d) (w 0x13bc45385690a22 0xee61b384a109f2 0x22fa1e1c37d1821 0xfe60ee81e3180a)) (q (w 0x11cc0ea8b8713a9 0x1f5c4dd84df0dbe 0xd9c59e441586ce 0x10ae25d8510884f) (w 0xa3e1d9828f0001 0xece5fb84551375 0xbac22582010da5 0x112e1b380f717ea))))) (q (q (q (q (w 0x11bc1ea8b191681 0x1b543898bdf040a 0x4d403e83b30da6 0x1f5c3be8b051472) (w 0x143465f445586ce 0x1f5c3be82b888c3 0x69e17d81a68573 0x5a232caad100d)) (q (w 0x1d43ac89d30dd6 0xd9c0a980370f26 0x1b44e88c82806f 0xe3a23bc08d0386) (w 0x159c35b82c107ea 0x26743d586850d0e 0x26ac52286f90dea 0xd9c40642c182fe))) (q (q (w 0xfd61b386cc871f 0x1b4a002c3670009 0xd9c36a449186ce 0x11361b3844c892b) (w 0x2be2254c3670e8d 0xd9c3b044af86ce 0xf061b383c08967 0x1c9a25ac3670ec9)) (q (w 0xd9c3b344b786ce 0x14661b3870689cb 0x1b2a2b3c3670d8d 0xd9c54f456986ce) (w 0x17361b386e28b7b 0x18f22e7c3670cd1 0xd9c3e245e186ce 0x18f61b38b028c73)))) (q (q (q (w 0x1d52320c3671405 0xd9c0db466986ce 0x16e1b3805a836f 0x16fa0a1c3670285) (w 0xd9c3bb45bf86ce 0x1ade1b38b268d0f 0x2cfa2a5c3670a95 0xd9c02546bd86ce)) (q (w 0x9a61b382688097 0xea363c367170d 0xd9c5b4403b86ce 0x14de1b385368d97) (w 0x502366c3670e51 0xd9c5d4414186ce 0x49e1b381268da7 0x2eea36ac3671921))) (q (q (w 0xd9c11746e386ce 0x5e1b38016845f 0x120a071c36701c5 0xd9c5ef448386ce) (w 0x1bc61b38c088ddb 0x2042042c3670109 0xd9c069470786ce 0x5861b3816081a7)) (q (w 0x307a283c3670a0d 0xd9c314472786ce 0x10061b384008c53 0x8ea1f8c36707e1) (w 0xd9c5f0423b86ce 0x1d1e1b389fa8e53 0x4923aac36713a9 0xd9c05f412586ce)))))) (q (q (q (q (q (w 0x26dc0c88a56817f 0xd9e0ad8bc28323 0x212095c1750255 0x66401b4085832e) (w 0x6660948070806f 0x1d5e4828b8b11dd 0x1d9613c87619322 0xa145e7476784ee)) (q (w 0x1ac43ac8991074e 0x2c041058a3e8eef 0x1ddc38141d983b2 0x3c3b2826e8e07) (w 0x75c3818ad30cde 0x15c412680d10c1a 0x12ac53785890dce 0x30c51384850a36))) (q (q (w 0x1b243a68467001a 0x48c21280070122 0x89c02c815700ca 0x1660a581510712) (w 0x29bc34582170ecd 0x194091800d0842 0x3460ab814b049a 0x34606884ab0f95)) (q (w 0x23b448180fd105d 0x1ee207ec8fd11de 0x3f40ebc0f7147a 0x274428d84991986) (w 0x11b418b83cb01a2 0x244364874d08ce 0x89c0918425000e 0x55c0a5824d02a2)))) (q (q (q (w 0x1a244d840d18712 0x261c0688b2d0892 0x346212809108ce 0x7d4195804503b1) (w 0x2b04354887706fe 0x119c4c3857713a2 0xf1c4994045820a 0x28fc44b4045808a)) (q (w 0xf2c022851a81fb 0x48c2128091062e 0x89c003800d02ae 0x1640a581510712) (w 0x3f2022c74d01a2 0x1f9447b40fd903e 0x23f4476886b1206 0xec444741d986ee))) (q (q (w 0x146c24c81d91962 0x1640688045049a 0x119c23683170796 0x55c3a684250122) (w 0x52c0a88389044e 0x2ff410580fc808b 0x7dc06180a30236 0x1a9c64984cb05aa)) (q (w 0x98434586110a36 0x11242bb8277169e 0x17a406b85a3069a 0xe2411380450f52) (w 0x119c23683170796 0x48c21280910d92 0x4140ab814b00ca 0x1d34003800d02a2))))) (q (q (q (q (w 0x20ba003c4250a42 0x25ca006c8f71952 0x23f44928911196a 0x1c000404592ea) (w 0x1c5b08c6e800f 0x1661b1800703d6 0x2c6427984ed095d 0x2a445078b410f8e)) (q (w 0x1bb2032c9b30f56 0x136c2de80919632 0x10e462e40a381e2 0x18ac17340d187da) (w 0x28e207ec2fd0d0a 0x1d3448141518766 0x766108883082af 0x248c4478a651065))) (q (q (w 0xf542ea814083d7 0x191c15741f78632 0x10da105c23d197e 0xa7416542178822) (w 0xd44182865701aa 0x1c3c2b485190e02 0x14c19c40d58406 0xb845824203866e)) (q (w 0x26fc35f422796d6 0x9be0278a1884c3 0x1b3a14ec0750d8d 0x108c02c42af8ace) (w 0x12843ae42cb96ce 0xb562bc85831816 0x223218bc58303d1 0x24aa195c9050346)))) (q (q (q (w 0x5ca1a6c8a30346 0x25a1bbc06d06fa 0x524291437d8e9a 0xe26186826686ff) (w 0xece1ea8cdb0fad 0x229416183f718f5 0x1d3c3d586bf0756 0x10860738a44878f)) (q (w 0x2132212c04f0e0d 0x2d0221bcac313fa 0x1df4237845b086a 0x9741e344cb8fae) (w 0xe9a28cc6210c3e 0xc0e32e83030592 0x148e48e81391209 0x741f785670ea9))) (q (q (w 0x4cc287845908b6 0x13fc25b450f83aa 0x1b7c0ea86c7082a 0xa2415b45778fae) (w 0x37c1e442898516 0x1836323869c8517 0x4207dc0fb1105 0x2008c0d906ee)) (q (w 0x1adc0f742898512 0x195e63f895686ef 0x257a195c32b1215 0x2744233466f869a) (w 0x2ac11680468d17 0x2de45c54047814e 0x2ae154897a814f 0x8b65c5839f1879)))))))))) (q (q (q (q (q (w 0x1b3a154c0df082d 0xe6c3ab439f8506 0x6bc21e8192882f 0x1c0e36b84e48327) (w 0x1a82146c28d0001 0x18740f7856104b2 0x2c7c02d84b50c36 0x1a5c30d405b8ca6)) (q (w 0x1a0402d847f18fa 0x1f7440082ff05ee 0x2a0c4d989c7149a 0x16c4267405b89ea) (w 0x36409046538ab6 0xac04081048ebb 0xe1c052875d023e 0x2b4419082930082))) (q (q (w 0x63c329837506e6 0xac0b381208057 0xdd456883210082 0xae329818f06e6) (w 0x1b4568831b051d 0x194c01581cf031e 0x46c0a2810480db 0x5a40e483870d82)) (q (w 0x63c0e48ad101ba 0x1b4329802b039e 0x1b40c781728103 0x59400940a58056) (w 0x5bc22e805f0796 0x32f43eb896b0efa 0x11b44e8893f03f2 0x4542d780af00e6)))) (q (q (q (w 0x2b4414880a501be 0xbcc192831b12e6 0xac0e7818f0102 0x1b431b806d0ca6) (w 0x2272015c18f0056 0x21740ce805f8716 0x17a015c6530056 0x194c015883d0342)) (q (w 0xac1c58c408057 0x124438d402b8ca6 0xfd43b8841880bf 0x2dbc5e6857680db) (w 0xf02040c9b30f56 0x294439d835b0c02 0xb1434f40a58622 0x18ca052c0a50586))) (q (q (w 0x2be24e864f09da 0x1bb427483ed0ad5 0xbaa06ec5390d7a 0x1f40a141158036) (w 0x5960998b04828b 0x53600d801d0299 0x59e0298055058d 0x16f20b4c2a305d5)) (q (w 0x20b7c0ef09b6 0x291c48e41738f2a 0x12d43df419d8a46 0x73e1ab8c348393) (w 0x5ac0fcc2970c59 0xa460a98950851f 0x2622149c3530d7d 0x169c2fb431183fa))))) (q (q (q (w 0x139a18dc9f9092a 0x267436d8a3b01fa 0x13421c833e81fb 0x137c3c883ed003a) (w 0x1f5c5fb8b051472 0x22dc4a48625128e 0x22d4068432198aa 0x54426f89bb1276)) (q (w 0x2c1451c804d003a 0x3463eb879109ce 0x344274432597ee 0x1f5c5f987911272) (w 0x24f40a8895681a3 0x14ac21640d181a2 0x4dc00b433f8942 0x274c37582fb161e))) (w 0x2414456890d0eb2 0x54c62f879311da 0x15381d2 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(2,1805962143481282566),(3,14698537099),(5,98967590600839),(6,106393737087166692446355488),(7,98967590600843),(8,626452067739111748440538898577),(9,1053922586415644778),(11,29233222134314316329594321042099601097795785900042),(16,846849518568709254457613467720),(18,1058472921126355058),(19,14161666199),(20,1040418382992457758),(21,128649974784033),(22,8670956108524597166144),(23,13892722831),(24,5111707018196975146580953457221654),(25,36572404385814731508932630),(26,343045836731688281270044910182389402189938),(27,156546505979496175667890609727859991953425),(28,139104932528309),(29,247605841542286926641138581510),(31,8560226112736668622983),(34,6490995069910369124448569723273248),(35,515043508537341656271311437958),(37,309515236545769524621889232925),(44,1058466322848497798),(45,309521583664761591881644916769),(46,914318695823736971),(47,32038157726939636452900870),(48,1058466322915647630),(49,932350685579051024),(50,168796671310349374268959795590715549147164),(52,8707921672960638042284),(53,70730204146717879035895949),(54,262470491963684835303855570950),(56,32989308600346),(64,164713282907300588284988112196301576470559),(65,1058472370161983627),(66,30226724568576032986357789),(67,16980582514),(69,932325396946477086),(71,15503515783),(72,1010260021052593840892802621510),(73,105563720744993),(74,1342130966025822218),(75,12214255649),(76,8301899610619080089631),(78,29319698121950884975083542),(79,931005871429933259521228963936),(80,136901345615986),(81,55497297305169081291326929475465396247),(82,34712057846536005809471313895814696332731686862872),(83,65892287042749350055206967),(84,936862535503962257),(85,76171477274726773383766071),(86,62870636662092568835793031),(87,4612203985716554121238),(89,309514329630138465305336471574),(90,563009333223759931),(91,116009685147786),(93,409868250168680467),(95,282281462117691515710375976982),(96,9334597485234819104800),(97,1013423729169260689),(98,9187537018878160076914),(99,1116992773347090489),(100,98416425255046),(102,1058472916428152946),(103,19647221536770239666315286),(104,69521499696976103322411030),(105,299611715936415142285970522137),(106,312047499297970129331924029042210458677167662586478598),(107,1058472919582457970),(109,14020088505352482938909),(110,8276094731445308154166524625813526),(113,2028436574538595664740951072702495),(114,940939013525403965817992208413),(125,1135043456009134108),(126,127243907144467898371072022),(127,1116998272919207993),(128,1139512972521398418),(129,1657384043413250121),(132,1058459725644046478),(134,563016481593196636),(135,7870367244415686452791706793541649),(136,931007081019835621766788350008),(137,70726772624412777812230184),(138,11437229051168694591495),(139,55616380669045303061651592),(142,7416419864085382987921),(146,16617317571323727469869560439018577935),(147,30226724568579333198987293),(149,981886983817388059),(150,1139539913509396685),(151,563012631691485213),(157,827043686533867342118183862342),(160,1825612476385536330874805383479311),(161,15089702383366206349318),(162,123615579906890551015989263),(166,517972787932028935),(167,936862535436583047),(168,3579064710499718651926),(169,3894683212606102836338662117203993),(170,123708951306400),(171,16912449590),(172,8080583733674698309770),(174,1116994972370542650),(175,896344759403336132308023115850),(176,247617327407619541427951116322),(177,792729752825061391),(178,409845160357314579),(179,58830448975883),(180,11437499272096353927190),(181,5503500310),(182,2535598340524221206903788415500320),(183,1012735900725259662927052660759),(184,1116992773347287094),(185,136904701427881),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(194,1288046537603203086),(195,9298217483321558556876),(196,4464548963384440586272),(197,11806479223652350337056),(198,114859759342597481028821024),(200,63473070155292609173970966),(201,1013415479879008289),(204,270248416054075421),(206,65893541556454353273356319),(210,74960116142554318387806238),(211,11806208973589176360985),(212,1008911880117485601),(213,1139547610090717298),(215,864778000075456545),(216,4766908530817115286564888622915607),(217,3579082717203257491473),(218,36271648783040158756298792),(219,14942272545964605792262),(222,2398342472750273388573),(224,9298217483321558556787),(226,1139534962686836850),(228,1598832848935682120),(230,557129238669591904271804588063),(231,4611978784842451255321),(233,1135036313881780394),(234,10551947481160811274251),(235,3025581310300999901210),(236,6862837349504315228191),(237,80273610948643),(242,9186996507748172447766),(243,19647258430245742634549270),(244,8338874179505261527154),(245,100953792304873442019762240),(246,13578425000093626638381),(247,14905419600110310195234),(248,1135036308512653446),(249,99515601338502),(251,465525387689567027416577501579270093455375),(252,6644457523),(253,194621209362531),(257,1414163272303001611),(258,1324114368224616454),(259,15033171998),(261,931034281038656337069283672143),(262,1117019716349132998),(263,981897982156300435),(264,35737886253073),(266,9298217483321558556807),(267,13355924648407215857675),(273,11806208973589243486237),(275,18136064266755552825303066),(277,12986944727638216384544),(278,34759015656392787813941270),(279,1115125743146102711470055765401584230054576134),(281,9150634509235016376468),(285,1193230081073897613502191620003070664092303370),(286,1693419988130259032),(287,15772000427),(288,1058472916629209118),(289,10551803352778528759833),(290,2332739577330310856690096788619295),(291,15101231249),(292,1008893187613794337),(293,1765440743427858438),(294,1135012671697158205),(295,35737886392352),(299,63228496027733),(303,37782326473739374294351901),(304,284745856294081232413839851546),(305,927841585306673206),(306,12885426230),(307,1058470170803470504),(308,555396320233986056471815510634630555992074),(309,563016480385097808),(310,16913375373),(311,32040223802813787805122575),(312,1450155),(314,8302016730051875758218),(317,3408064),(319,120407060537458),(320,792347518684199853932508037176),(324,1008903634921177121),(325,918844285683703957),(326,58035080966592741019230241),(327,54430523613206),(328,103372308143962051557654550),(329,11806208973588706730016),(330,9150593972434954092576),(334,117570065252510226595323919),(340,7859020125214430339211),(341,11289920815357093109778),(342,1000285777286429109445917474850),(343,247603725516224686323537100806),(344,99517816004722),(345,85214298890262),(346,1017933924591100018),(347,1008911880251637793),(348,247615514018885623579934867470),(352,1349350269887736214376938461898709597021224982),(355,58830449360938),(357,129207314809039),(358,15100797081),(359,18136064199188913963876374),(360,1540294300586934342),(361,139104932561010),(362,581901642305443149554521661462),(363,9187523489386238115992),(364,11806479192865622065184),(365,12765561280205473407007),(369,15089887047994768236578),(370,6491138615640113003696900110884896),(374,563013731606028348),(375,1058459725644292241),(376,819754099772031030),(384,702645112874147868),(385,7545848691664692194682847879233561),(387,777502511240898437642916806682),(390,124806650757288),(391,2028399433919380983149711151349784),(392,1058472913676066855),(393,13208413748962376736809),(394,562985691509096480),(395,71032915243979706371031154),(396,12618090917005437296662),(397,267897818497450872452845121608247792125835546718191622),(398,93702598165047054264844328),(400,67707889196797708955017238),(401,8782716688776668839248514517295126),(402,7600495455912849563670),(403,1121498023584948377),(404,1058470171138973835),(405,8265006138415519318049),(406,96721149830542548432846878),(410,589433529093262897542433812401564720250903),(414,139103993348269),(415,309519770017737199617038344214),(416,111833718681880553656836146),(417,53175488817531951890484530488921219104),(418,262466865186225991416331493382),(419,2028481148541181603076424155406370),(420,1139539363686375538),(421,12214255646),(422,9298023791147810037793),(433,14698496147),(435,981886975428763675),(436,1630431714076123171),(437,168796671310351851357447636595587059949602),(438,1058466323251191922),(439,9335174026812368273522),(440,113647624244424871515144248),(443,2535548817784198423388617124937762),(444,139104596959389),(445,626446022704158281875865084041),(446,442401),(447,986403780672331923),(448,13577366647034033479697),(449,12765664862996902928415),(450,1121520566324584562),(452,1058456975187476648),(454,70730425516595134570651674),(455,1824024376250146892),(456,109407312994335),(458,1135030811692597264),(459,856717076402198422209696505882),(461,1499200),(463,117269494144196338226921506),(466,35738154893360),(467,1441187618913452064),(468,64475265903537215234865257122017591328),(469,1441187618644951072),(470,2332729673507765100705650724560918),(471,12765561280206010277919),(472,35738154893344),(473,56630151036942),(474,113652235457531251960594505),(475,55497419007054343473973257905663180870),(476,3858483556694910338239653052761086873103908870),(477,29922832695026112912244742),(479,10551947470167238508575),(480,1805998431794724936),(481,76473265746556739791331473),(483,560805281235548938996540526222769631019040),(493,1765467132310904838),(494,12027736546106405347334),(496,129207784562827),(497,563016481593065532),(499,1711436585058926652),(500,128108541304966),(504,20771641892936388287938569776889348128),(506,1787947744971800582),(508,196828017057827),(509,1540279456575709215),(510,7018293135022669957784852675117087),(512,4237642504136567911243672469065987764974460962),(513,4612122918173140279328),(516,1013415479542808592),(522,16617317566374689056132723329823137815),(523,7084387457061372788762),(524,12175328519691929477130),(526,37783211917454912755327005),(528,16926990841650492131721241),(530,23575640055607891937320966),(531,247613398214215838445227622410),(533,12765561280206480253002),(539,299616248522722925113529073690),(541,2515288693821595278891962281033762),(542,15100780697),(544,9297996782740225589302),(545,113813212414094),(546,129207784546474),(547,10551893412126692425745),(549,51509958133621389988142747642973274122),(550,123623216746345976574361610),(552,517970588104065103),(554,136129065260280725194123635321606821298194),(555,104584702257691367454269459),(556,1504246261309063238),(557,1504246261309063182),(559,1504245711217672206),(560,103366958025214777635758155),(562,15385107038258567012407),(570,4464508426040528871457),(571,524949145984545636301342449809),(573,6490985159134950370192605347315744),(577,247617025176164644919093821456),(579,62569475050789542951002254),(580,203424281813093),(583,86446239720617418101612566),(584,1823976541990764550),(585,1049461872507076811),(586,1841990940500246534),(596,61147003124510512802469198710606266440),(597,120410819158130),(598,8265069192108837552161),(599,307039356319764441765379637276),(600,120410684416114),(601,1787984033285242952),(602,1824012830304206920),(603,1747451636638908488),(611,76473561164685044417454226),(613,436892599731879950),(614,1585335794821406800),(615,8634085138376321482785),(616,981890282486972449),(619,103371201177208933120147526),(620,579425458704555253046377447483),(622,187),(623,53332488683552),(625,188022394601542),(626,1837523629186318408),(627,188022394601494),(628,188022394503190),(629,188021991850006),(632,2398324453952576544793),(635,1008919578443710518),(638,20771621605574722358410737808524582946),(640,927847082864812096),(642,10551947470165694996494),(643,1010265462141132823407404638240),(647,30512035821975053840924863109280808301809214152731),(648,1558296054712647754),(649,104575662474892219838054423),(650,1558296054712582170),(651,1558295504352788506),(652,4594454426481904971312435668162447631014182944),(657,8043645209524696244251),(658,8043645194136902647841),(667,15052993577442286829597),(669,3579082731497109848095),(671,8634058125027579117706),(672,8670987648569691291822),(675,3579078226246335963158),(676,106394622720033416733753376),(677,56831271426894235342291425806948884514),(678,29319845686869884500394006),(679,1504255607157899278),(680,12765628834750780792858),(681,12765628834200420605963),(682,1135035763991093344),(683,11437526317883373985814),(684,355801414938869777),(690,1585320401323098192),(691,1751918947952836614),(692,1769933346462318598),(693,1585320401054597152),(697,123708950970513),(699,1349331213576606419231832020547063060069867543),(702,194620672491619),(703,194621209395299),(704,11806479192865622130736),(705,129208120270962),(706,15705358563),(707,15436898419),(708,15705333875),(724,515045625596326953935000191002),(725,1044962122311278798),(728,159),(735,7626493056676983223126425174900808),(738,1035941174596657182),(741,1121512869139513513),(742,63140865398124028221031242144504447048),(743,36272091640008665385730100),(746,1540294299177181203),(750,9150449853955188408377),(751,6979977264),(752,63144820480378256014618095235453386786),(757,931042139757982528364947710013),(769,1288059732145463310),(772,235301998436383),(773,1008919578443186230),(774,1711502556964683836),(775,7600878292668978028559),(777,18438295717155610491609113),(780,563003285037121565),(781,202317388120144),(782,202317388120112),(783,202317387923504),(784,202317119488048),(785,7564079388915934544008),(788,20771621588241142665477075745131331618),(796,465561775549407417097021425625013097349151),(797,103375628089504462939537415),(798,55497419007053436558229603100800909382),(799,134155586912370),(800,247617025508246573941046968348),(801,134154512908402),(802,124258908258418),(810,1585320401323024416),(811,8486511185786645037089),(812,13724918087124272185396),(813,931043344219167655751412285492),(814,13724936103172250435636),(815,139104933027954),(816,136905641074802),(817,6368939089060312379133258705018920),(818,139104664330354),(819,139100368904306),(820,37782953631507184999530530),(823,9298167925029865488417),(824,1139547061006008435),(825,1540284404378034201),(826,13577366647034503503951),(828,13761721467540317995042),(831,12322861933834692386830),(832,1693419988130267224),(833,1693419988130267192),(834,1693419988130136120),(835,299613227610234533879222730786),(836,120410416455795),(837,954876934013198478),(838,136904767873081),(844,4612203982416274448410),(845,1711436585663037532),(846,1711436585663037500),(847,1711436585662906428),(848,1711436585126035516),(850,9335174026808475754610),(855,562985691509030944),(856,432),(857,53332220174368),(858,8295815045245809864730139389345824),(859,14942425704640249831496),(860,9298194907592080949304),(861,7505387883296789250697935456788507),(862,15053106169082507141192),(863,1441187618913386528),(865,2914878328410294370321),(866,7084369466306188484638),(867,14351814606019314769930),(868,1035941727305842822),(869,14351832620417824284678),(870,34456525915544701768908806),(871,14315123789751604543522),(872,2312442301262406305528384630046738),(873,307045703955139225257006268448),(874,309521583517151596751725486114),(875,15089887040847405711394),(876,9298275992726473170974),(877,3449143),(878,8523382166934332252302),(879,3514655),(880,3547451),(881,145657469609199642671983077534381105168402),(883,139104597393612),(884,3514649),(886,1837523630058840140),(888,1837523629186359375),(889,1012665177679282912195445588002),(890,3383583),(893,34760233285619041287200806),(894,12987052816778052313120),(895,262473514573395310948597170186),(896,14499591230488700059682),(897,247613398103517349159771635746),(898,14794739135668052885538),(899,23575307942155871548686342),(900,4125806661722910743014263376384913609589063714),(901,139104932528242),(902,3186983),(904,16617317566374991472163176655391703046),(906,3350823),(907,3186987),(908,7084261372214187917342),(910,66528238952536),(911,247607352588871973286095110160),(913,127008761233447),(914,3186995),(915,8276094658304262959723742994096157),(916,2535548817784198423395765091368994),(917,563016481593032760),(918,3187015),(919,3383607),(921,436884902009831455),(923,3547447),(924,1135043460975263849),(926,94905288935630121780789279),(927,3416379),(928,53332488683599),(929,11806208974138932191257),(930,123617277192009961460531234),(931,52174227224088951577941800193437548550),(932,2515266397298923009767857142906908),(933,7505387888133931411227947395670043),(934,183),(936,9150512907648506642489),(937,916146359718113004726369271838),(938,14315123814493904920648),(939,58035302350015978734583834),(940,3547457),(941,8670987639222433071242),(943,3252597),(944,475425196851330895593882255386),(945,3285347),(948,1035908187906162790),(949,14462706763836066160646),(951,309521583406471128460841713695),(954,113652604860811277862076457),(955,9150404794861318799392),(957,371),(958,3514703),(959,1540297598517370905),(960,247615513981974117185715519494),(961,3187027),(962,4464512930189375045664),(964,139104932905173),(965,14020088509751536082989),(966,481935743771099215),(968,3514711),(972,136904701190297),(973,130306826453197),(974,4612231017761222754369),(975,8265123235304366096417),(983,1612398074918617126),(985,1666447868322136114),(986,1116972981198831736),(988,1288059732145463322),(989,27808651491856696322809878),(990,193),(993,16711614581),(996,1121523315976560841),(999,1657393389329047629),(1000,3416427),(1001,3481963),(1002,62870636635070971071570060),(1003,428),(1005,563003285842886688),(1008,981897974974726225),(1009,10551947470165694996502),(1012,13356005718149586182223),(1013,13651153631026661179442),(1014,129660356669010269345890318),(1015,3449203),(1019,48383209693215),(1023,74960485185570012660121622),(1025,12765709902292852490266),(1026,1139547610359275727),(1027,13651113095329869160503),(1028,562985691509047338),(1029,292766414593589277),(1033,129204025663563),(1034,14698561563),(1036,1585320401054203921),(1037,2312442299146564760276648040136722),(1038,11437499272096421175334),(1040,1008911880251736097),(1041,16712007737),(1042,123709286514833),(1046,113808983597131),(1055,3357573164031870754841),(1058,563016481593188412),(1061,8265069192110717206586),(1062,11806461178467179749408),(1065,539804123671144490682269941792),(1071,1058466322848489614),(1076,16926990787607296603275286),(1080,134698295418968),(1081,7600923335263932358715),(1083,74960485185573316563566622),(1087,2398324453952106733582),(1091,15100747921),(1092,8670983144970063831185),(1103,579425458704447166655320440862),(1106,1585320401054588960),(1109,819735405792378934),(1111,837749804301860922),(1113,864771402066083904),(1116,981883686357368922),(1118,1008886590141939808),(1122,11806208973589243494429),(1123,563008783803605040),(1126,15100805201),(1128,1134987379708313724),(1129,13208413755560050876454),(1130,562985691508891665),(1131,931042135182645053182674739233),(1133,927828391167139870),(1134,1657384043480358991),(1135,1657452761279111185),(1136,129207314800794),(1137,108207347195519275251580986),(1138,1117019716348870822),(1139,109412398879115155631464527),(1140,7600896314770914394139),(1141,297137347494716228791800496162),(1151,916146359718113031114648567858),(1161,1008911871862104089),(1164,68727262240828),(1171,1040455772226838663),(1175,8265006119717513207839),(1176,1008911880251703329),(1184,8634112177563386011744),(1191,120406858727446),(1202,66526963695648),(1206,1504317188130594886),(1211,9298167939323516395550),(1212,777474102996887604790609461278),(1214,13429788191944845393964),(1215,544971292731113504),(1216,1058472919313989746),(1217,1504255607157899334),(1218,196819561537571),(1219,113813011112078),(1221,1135036313881641130),(1224,35738154827808),(1226,5801383230797183359292692140400662),(1227,837768498281513018),(1228,810742502202261534),(1229,409860003831472142),(1230,3449209),(1231,36574286156377732552253472),(1232,864790096045736000),(1233,2312442302471332147667059121340448),(1234,8264979067335235330075),(1236,111229698818180833809653831),(1237,29319698112917294823981078),(1238,1040455772562309254),(1239,8486484160886587252763),(1241,413),(1242,1630361895557636173),(1243,66528238829624),(1244,6641625099887354978334),(1245,53332220182560),(1246,2089335806503787918600783807037446),(1248,111229440257538819161980958),(1249,3481959),(1251,66527433523256),(1252,129207314825423),(1253,309512515282083774287235506198),(1254,1058473471284396146),(1255,127008760971335),(1256,116562259992721),(1257,3547423),(1259,1139539913509036205),(1261,13651153631026661310514),(1262,932355637073027214),(1263,856725237389638869256136818714),(1264,109412029908202684592807978),(1265,98967590600871),(1266,1855536377958367264),(1267,124523823969265791388745760),(1268,16643981366),(1269,1013423728900579470),(1270,12986944727089064566861),(1271,11437526296992653131814),(1272,68726658039856),(1273,30225396254380090508771338),(1274,14020088512500382261301),(1275,8634112154473641828406),(1276,247615513981987629636415406086),(1279,725165861937872960),(1280,1121520566325100658),(1282,1040445326933483655),(1283,1139547610023583932),(1284,139104932765880),(1286,3514721),(1287,3481935),(1288,11585118260681968443421),(1289,921139219441970303187357958226),(1290,8670879544034477555811),(1291,136903225057464),(1292,32040223802813787805122570),(1293,9150404799259365212192),(1294,2580767),(1295,4612122917622981591071),(1296,1053929182612791326),(1297,420),(1298,120410416455834),(1300,8301989711202151415872),(1301,9150593972440189042721),(1302,35737886261265),(1303,50583642456090),(1304,247604330274300416515931127814),(1305,2629943),(1306,123709286916241),(1307,94909679837260135241580603),(1308,17594266599438),(1309,3449175),(1312,3383639),(1314,16926990841650492131721238),(1315,63228093358106),(1316,1117015865104736310),(1318,3416445),(1319,9150593972441799458873),(1320,2434136759790973803798492227059736),(1321,1135030259722166361),(1322,11584848044704326213661),(1323,30790016974870),(1324,18136064257745605194104854),(1325,1139547610090455154),(1327,1585320401323032608),(1328,3416411),(1329,104576326593708772664172570),(1331,104576031409769848825667615),(1332,124259109585010),(1333,52174531574135881825911143057186021425),(1334,16712106041),(1336,37782916774058281973399612),(1337,11437499272096421175318),(1338,123708950913169),(1339,9298140911124588765262),(1340,10551803340134145040406),(1341,8486340029205837258813),(1342,1630414673927823458),(1343,1139547611365736648),(1344,1612355193964904486),(1345,416),(1346,1657391190574424112),(1347,8633787858466026315806),(1348,123708950945937),(1349,202317387866183),(1350,8670987641972487217325),(1351,8486340030308973068315),(1352,424),(1353,3481969),(1354,16980582581),(1355,139103993151661),(1356,9335173992173523943454),(1358,1040445877024596103),(1360,7859263322892843270280),(1362,113812741693455),(1364,517946396431958042),(1365,32438948806682),(1366,3416435),(1367,1058466322848465038),(1368,120410818691186),(1369,139103926132850),(1370,68726658236496),(1371,16980541501),(1373,34760011924690155161772054),(1374,76171477279255118197964914),(1375,16980082805),(1376,16980476085),(1377,11585073225236054728730),(1379,931043344219167655751412547668),(1380,13355960682153647882282),(1382,16980541613),(1383,9298140884736309698590),(1386,139104932765884),(1387,98967590625448),(1388,981870484633411611),(1389,86871619592215),(1390,12886204480),(1391,8265123242997524987979),(1392,3449191),(1393,103375628089504463544025158),(1394,68726658138172),(1395,12885426206),(1396,563013182521401386),(1397,8634112159971199967296),(1398,544988887400448032),(1399,123707273224246),(1401,136905574105288),(1402,1008905284121591904),(1403,544988887132012576),(1405,27808651527870649867649046),(1406,66527366414392),(1407,86445058993852977741291542),(1410,17594266632214),(1411,1058466322915647686),(1412,3473533),(1413,16712106153),(1414,1396146674501730335),(1417,1139547610761756872),(1418,921139219441970303187357696050),(1420,1504253408134668358),(1421,1504258905759932430),(1422,563003285842837578),(1423,1657393389329195085),(1424,127007620407462),(1428,1053962723422486732),(1429,129207314825421),(1430,1139547610627539144),(1432,7505387856700126030729720984199195),(1433,1117015865373171770),(1434,63779392733266),(1435,75263971181233261386203250),(1436,1630371791766306890),(1440,53332488618016),(1441,123709018054801),(1442,1058470171944280203),(1443,12987070831177366765585),(1445,37781108803955435071840278),(1446,1040455772629491847),(1447,1103511116020621519),(1448,123617129618052973334986786),(1449,76171514055635930872676467),(1450,1139539913509298381),(1451,11585325462549315379253),(1452,8670956117324985655441),(1453,252569993078367505851036745734),(1454,517973337956999210),(1455,30225285546889652440727562),(1456,129207314800787),(1457,120410751975539),(1458,3246942239185514520602),(1461,32989308665882),(1462,9187537021625127215218),(1463,409860003831472150),(1464,68726658187306),(1465,139104932503705),(1466,940931153109499728499986358304),(1467,436899196801646618),(1469,1843233),(1470,355801964828868625),(1471,436884901942657053),(1472,129207314784371),(1473,856725237389638863760793190426),(1474,1017933374499733618),(1476,792729752825872427),(1477,517946946456313882),(1478,10884029392041627942946),(1479,1693419988130259000),(1480,1843281),(1481,16617195854583186365523331486006263823),(1483,3506301),(1484,206716307021912),(1485,108211921663782136115421222),(1486,11806208971389213605905),(1487,113648177664765879021682744),(1488,108207347222540873015803968),(1489,8671010159418250674290),(1490,13651108587333000847410),(1493,15100797085),(1494,9150404801458388541468),(1495,68727262240860),(1497,11806461178465904492561),(1498,1058472919582482546),(1499,2066283061724913590298),(1500,113813010128967),(1502,936862535235526801),(1504,14697521179),(1506,960671696029278924051612762146),(1507,916146359718113023418067058738),(1508,15101231311),(1509,1612355193965133894),(1510,12986944727088460570656),(1512,136904701657257),(1513,61146921947822517541241761887934545954),(1514,981884780364947479),(1516,9187500967539139477657),(1517,1585333595798208544),(1518,9334831712004035788945),(1521,11806479192865622130720),(1522,8043618185727237677083),(1523,13208332681418425622535),(1524,981883686357368946),(1525,9334867740801054752921),(1526,6789217058629136621718),(1527,3514715),(1528,1504258906900783178),(1529,56630755057686),(1530,1396146674501828639),(1531,5906153494),(1532,14698496027),(1533,309519768837001462063827255318),(1534,100066162573335),(1535,17044175241230),(1536,9150449851753615007760),(1537,1098995421160906905),(1539,1053955570891857998),(1541,13651108582384392953911),(1542,1139531116543623282),(1543,1139547610627612876),(1545,9298212975316300472413),(1546,1139547607003398258),(1547,9187500967539676381337),(1548,35738154696721),(1550,10551893412126692392977),(1552,614089291478410359668556226624),(1554,9335174024061777281193),(1555,120410080493651),(1556,96768433111182),(1557,284756435243629658348332335110),(1558,9187239745015581425809),(1559,9334831710354567012497),(1560,103371201222221288081719318),(1561,123705595469969),(1562,292766964819165209),(1563,61356343022191452939870230),(1564,129207314391179),(1565,8265069188805604884512),(1566,517946396499173398),(1567,708177872841491411418101317646),(1569,127008761258150),(1570,6862891436128740794384),(1571,10551893411576601034759),(1572,864774697848676383),(1573,103908211294240),(1575,101709188038688),(1576,11806479223652350386217),(1577,343),(1578,63228026224662),(1579,16617195854583186365523331486006304786),(1580,12765664862993681342475),(1581,563003285842821152),(1583,34759975017691208860557334),(1584,120410079911963),(1585,9298140900131283918875),(1586,14698102859),(1587,202324166148200),(1588,10551803340134145040398),(1592,837753100084912186),(1593,14698496083),(1594,1504258906900783118),(1595,13892706439),(1596,8043600154838469697559),(1598,66526963794000),(1600,58034269170230913495998497),(1602,203417369329699),(1604,1035941176878358592),(1605,123158188392481),(1606,139103992914077),(1607,93698613920561147794612262),(1610,9150422813657874776121),(1611,864770298728800320),(1612,1139544856949137563),(1613,34758794281953104350142493),(1614,8043708259925788049435),(1615,1558308699096301594),(1616,292766415130460189),(1617,103375628089504462335557650),(1618,7084387426824400338976),(1619,34759974887085171942883359),(1620,1585320401322639377),(1621,139104931954745),(1622,67706930294907139951525921),(1623,1585320401323098189),(1624,9150449851754554531870),(1625,123616354697175890575892514),(1626,96718677800160054364004384),(1627,65893320177534707198853134),(1628,864777999537807390),(1629,15100780689),(1630,66527366488120),(1631,1540287703315791951),(1632,435807790716356108556700885127),(1634,544988885588303904),(1636,1657384043010334737),(1637,67706930159792552986853409),(1639,9150593980134220038176),(1641,1630361895557537869),(1642,1612345298024603689),(1643,8634112156672665083962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba436f874f002d 0x291439a872f026a 0x242417d82a314e6 0x22dc4a4891d11ea) (w 0x1d5200bc0e902a6 0xb441f680210e5a 0x1f5c26f89bb0f22 0x2b8c3c184b68043)) (q (w 0x283c58c853508e6 0x2a4426f89bb1476 0x17145fb41539446 0x1541d942d181a2) (w 0x32fc615807b0302 0x28ec5078b1908e6 0x137c4dd80f513a6 0x2fcc3588a231522))) (q (q (w 0x1244389437387aa 0x24221c3c20506eb 0x251a1c5c2a30942 0xd140c0442d934a) (w 0x2fbc36f8b77193e 0x102c288445d8fae 0x14461ce8a6a88e7 0x4d45ff45a794e6)) (q (w 0x814387856900f6 0xa8c53982eb05fe 0x2fb22d7c6b10e6e 0x11cc376431f863e) (w 0x3f414844738abe 0xa4651d8c311476 0x18e20b4c0f702d1 0x2fc432a8479086a)))) (q (q (q (w 0x3dc2d380e28b7b 0x255449c890b11ee 0x2a0c39f891f1176 0x6222e2c6b10e6e) (w 0x17de44788a11962 0x159c38387551951 0x189607b8c5e8c03 0x1bb407780f50929)) (q (w 0x8601083ad16ee 0x3dc454837311e5 0x24f2316c0f711f2 0x24432a46338d66) (w 0x191c59a409182de 0x18e617982108c6f 0x18ca329c62d05a1 0x223a168c2d10c5a))) (q (q (w 0x2aa419b83a102f2 0x235448443a18546 0x18b644a8953106e 0x1cfc4d9874f0685) (w 0xefc48b43439506 0x1daa319c9531206 0x741f786c18ad2 0x21aa374cc5502d6)) (q (w 0x31644cd46eb95de 0x23dc4768be50042 0x2ab464287d717de 0x10b2010c4a11506) (w 0x8407b87b9075a 0x1b7c5568489190a 0x8625087d71506 0x26b2389ca490c15))))) (q (q (q (q (w 0x1ee45c1400b8016 0x254417e81bc8e37 0x1bfa0dec8f510ea 0x126c27a805712ce) (w 0x1eec16783f30866 0x14b42a68afb0a8e 0x23e43698900859f 0xd5c0b643f391f6)) (q (w 0x25544af89590a5b 0x16dc02d45479176 0x1cb60d188b11242 0x19bc4bb835715c9) (w 0x49c432473b911e 0x1d564bb8402824f 0x22a4476852d11f9 0x18a23aec8ef11f2))) (q (q (w 0x6c4479476589fa 0xa1460041b181ee 0xc723b3c6bf074e 0x5bc376476b971a) (w 0x1e0e5cc89668ee3 0x23b4435808511e9 0x21647b88f91152 0x245447686fd0aed)) (q (w 0x1f5c5068bcd121a 0x114c13545779216 0xf6c174426b9006 0x293c2b48357074a) (w 0x1ec13588bb123e 0x25c07b8bff188e 0x115c35887370272 0x1e4436f827b14c2)))) (q (q (q (w 0x9ae0ba8a2b0fae 0x2e1406b8445041d 0x1cf40388297046a 0xf6e4438830841f) (w 0x88a229c0f71201 0x183c4358887018e 0x1e4e21e88548f1f 0x25a44af8a530581)) (q (w 0xbf409c80f71396 0xf406581048583 0x8ba065c1210236 0x3cc1a9821b0472) (w 0x10dc4bf8aa9103a 0x23cc3a88b6f1336 0x241c64e8943127e 0x5d448d893b116a))) (q (q (w 0x82082c6b10e6e 0x32d44a2411b8b26 0x246c483894311e6 0x177439589168f2b) (w 0x10f40ae472b922a 0x16a62d484688f53 0x43c5d983530559 0x1b32087c5670922)) (q (w 0x295c03a8077057e 0xab61d88a39160a 0x79a0e2c2b10389 0x240a0f3c12b049a) (w 0x2dba158c97b0582 0x101405442c181ee 0x316c14d836a8153 0x25fc2bb83b114ae)))))) (q (q (q (q (q (w 0x177448584ff08f2 0x30ec483891511da 0x1b3a3e2c90d115a 0x13c14187c78d8e) (w 0x266c5b7835306a2 0xa8c5b58aab01c6 0x4e44b388cb1202 0x20428184148f97)) (q (w 0x105623c89648103 0x331447947df8f96 0x1f143ef89430fcb 0xa0c11747df8e9a) (w 0x3cc4cd897f00f6 0xa8c21b8a4506a6 0x293c45d895512ba 0x4e43ef893911ee))) (q (q (w 0x23d221bc74d0f8a 0x1f164a88947198a 0x2bfa21bc74d086e 0x1b7c41880f71976) (w 0x23b42ee87d70422 0x3dc577878e8fbf 0x266c5b787590fcf 0x10dc3a687df0d62)) (q (w 0x31e444388368fbf 0x23d417e8a730422 0x254435887370e9a 0x10de21b87df1212) (w 0x1f7e142848113cd 0x24542ee81891215 0x10dc227811a8fe3 0x2ccc3f8411b8e9a)))) (q (q (q (w 0x141414e87e2901b 0x1b3c38487f313a6 0xbe45db429d8546 0x9841a98351053a) (w 0xa8c09c8593050a 0x1d3408d87c484c3 0x220421e8a1a8237 0xa7648a82851016)) (q (w 0x210444380ff176d 0x240409c82a3053a 0x13e4360429d922a 0x4dc09984eb0046) (w 0x1ee407b8b0d07f6 0x1bd43978a410942 0x164c14283ab0e9e 0x4aa282c8ad089e))) (q (q (w 0xf2c25081d71512 0x20c4246808d08d2 0x23b42ee80010a0a 0x10dc3a6811b053a) (w 0xd541df86ea853b 0x1416358877713a6 0x16a40eb888702e1 0x2344f583cb0942)) (q (w 0x4e4282848d0002 0x46c3a68437053a 0x1cbc5ea8a7282e3 0x23d414283ab0e9e) (w 0x20dc65d81bc853b 0x254447a82fd053a 0x1d3408d81711212 0x25c07b822c8237))))) (q (q (q (q (w 0x5d4195842d0e9a 0x213a0b8c11b0346 0x21520dec831110e 0x8b214ec5251866) (w 0x66c0cf81bd0272 0xbf461e443781ee 0x3dc21b890912a2 0x46c0b8874d012e)) (q (w 0x1bdc33e84648237 0xa8c31283bf176e 0x148c48e839b11de 0x46c1cd4171920a) (w 0x247c27a8c54886f 0x10dc04b80f70ae2 0x24744948171031e 0x2045b7411b8236))) (q (q (w 0x11e41e386208103 0x13fc15f836a82e3 0x15dc4bf83b114ae 0x2454456890d0d66) (w 0x242c23c8c5b11da 0x259422942bf8bba 0xe7a1e3cb6f08f2 0x93c363835306a2)) (q (w 0x255452788f70762 0x2dbc03d83c71176 0xafe3a682bf1336 0xafc47982c1120d) (w 0xafe3a687c50e9a 0xdd21cfccbb106d 0x1b4452b831d01e6 0x103413e82830176)))) (q (q (q (w 0x1774488897f109a 0x1d64486891511da 0x1ac44e981d50e6e 0xdd613d87d106d2) (w 0xdd44cd87e716dd 0xa021bac6b10eb2 0x23d417e8211073e 0x1ac43ac817512a2)) (q (w 0x20d2140c2bf0e9a 0x1d444298211110e 0x943a6828106ea 0x46c2c98175057e) (w 0x943a6880c8503 0x1b5c37642bf8236 0x1d9c294881906a6 0x232c4b385491082))) (q (q (w 0xdec090437592ba 0xac45d680d90386 0xbcc066835706aa 0x32c3224121818e) (w 0x2eb414b80d90386 0xdd409082cf0672 0xbcc17c82f5018e 0x4e42e8844f02ea)) (q (w 0x1bdc39f802512ba 0x1f8c37a87ab0e9e 0x45a683290f6a 0xafc3a6890101ee) (w 0x32e08d85830502 0x29a442082ef0791 0x7f414b82851886 0x32c4348a450756))))))) (q (q (q (q (q (q (w 0x1f8c37a874f0002 0x160c140890101ee 0xafc09c811b0e9a 0x45c0e1837a8197) (w 0x1f7c07089031802 0x26cc5b787db010a 0x293c06382fd05e6 0xbf445580cd1492)) (q (w 0x32c15f874d004a 0x160c1408329169a 0x29240c440858236 0x26741b8411791ee) (w 0x7f437c8297139a 0x3dc43483bf176e 0x48609c8583022e 0x32c09080850001))) (q (q (w 0x1d3408d8025057e 0x2ec3688bf4810b 0xa0c41880c3080a 0x844000873704fa) (w 0x2034358897f0762 0x22b448a88ed0bba 0x1d34140811b121a 0x48616089008197)) (q (w 0x3bc27286f30dc5 0x2dbc5bb852708fe 0x22a447e853b12ca 0x293c182830911f2) (w 0x45a140c13905fa 0x1d3409082810582 0x1b8a140c0cb010a 0x21ac5b7835501de)))) (q (q (q (w 0x23e44548aef11fa 0x4e417e83050612 0x2bbc650886a8563 0xa0409082b10582) (w 0x2163a680850196 0x23d417e8bd5019d 0x1d34042890912a2 0xe6c16088ee810b)) (q (w 0x214065c905123a 0x48614e879e810b 0x2e140fe80091745 0x295c39b8297161a) (w 0x942c18a4f0d62 0x21404b80f70236 0x15140fd89b48013 0x125425e87bf0f4e))) (q (q (w 0x299c135807b0922 0xe3422b8bff188e 0xcac21688bb099e 0x3dc049815b095a) (w 0x1e4435889d3012e 0x9ec3e887d717de 0x9ae0d18b7b02ea 0x9aa140cab31049)) (q (w 0x1d34004811b0b26 0x24c09080850346 0x26042819b02ea 0x2734621828b0465) (w 0x10f442741218b06 0x275c0e28be88337 0xa6413741c58b06 0x160439e833b04fa))))) (q (q (q (q (w 0x714337835718a2 0x1b7c39f874f030a 0x2c3439a87310e5e 0x48466581fd0412) (w 0x41778b4d0652 0xadc2168955149e 0x24c41958a2b0f3e 0x63c2e880250b06)) (q (w 0x68c08d81750126 0x1d3404b80f70012 0x15e432241c5810a 0x8e42098499058e) (w 0x1f5c5f787070aa6 0xa5c1508b0d0036 0x2ffc3588a570e6e 0x10b445d8a4f099e))) (q (q (w 0x68c0ba832b0f3e 0x82604b80f7033e 0x121c1ef806b008d 0x23454e846914ea) (w 0x63c04c848d0186 0x71410481750126 0x214004844f0e9a 0x13a2004c0010236)) (q (w 0xae40bd807b084e 0x13d44f685650a4e 0x115c4d987ab08f2 0x274c3eb879117de) (w 0x7ec3f440478d62 0x125414087c11256 0x1e403e807b1066 0x24944ef840d0fda)))) (q (q (q (w 0x115c023891f004a 0x274c3c88bef0fa2 0x246c35887d704f6 0x22c408d818f0b26) (w 0x24a4291891d1242 0x832023c0850012 0x2ffc1c8807313ba 0x1d3404b80f700d7)) (q (w 0x160c15b891f09ea 0x148c08d8175004a 0x11c04280091252 0x10bc06f805c8133) (w 0x11a4235844313a2 0x3dc5ff839100e6 0x247c27a839b012e 0x24c0c78931056e))) (q (q (w 0x11c04c8b7b02ea 0x21400485231252 0x11bc29c8a5e8013 0x1abc4bf8902808f) (w 0x21639b86b080bb 0x242c23c89651229 0x5c206fc9070133 0xd441d8411b8fba)) (q (w 0x1b8455685110e12 0x1ac413d827d0506 0x232c48082a301c6 0x1d3420a817192ce) (w 0x1a5406f85d10b26 0x41c987e4838b 0x7160e289430413 0x259c480834312f5)))))) (q (q (q (q (q (w 0x22a420089028467 0x9ae17e867d11f2 0x233c4b483510ed5 0x11045f183b10546) (w 0x1cdc13e828304d6 0x13fc3a787dd101e 0x26cc358805d0a06 0x164c3a682330d66)) (q (w 0x9ae0e280df0ba2 0x41c9834311e5 0x714135893b128a 0x1daa0e2c0df0ba2) (w 0x9ae1a983510506 0x293c151884d01c6 0x1d3c39b874d11ee 0x257449c89b30d62))) (q (q (w 0x37c0e288bb12aa 0x2ccc4dd41c58b26 0x11c376428b88f2 0x2c1403e87ab0286) (w 0xa7651c81511366 0x8ba158c4f502a1 0x9f4141807b00fa 0x46a15cc0e31472)) (q (w 0x240208dc74f0526 0xa4e4b388cb0572 0x243a681b10562 0xae20e2c099038a) (w 0x1d3447b82b181ee 0x2640e288bb12aa 0x250c10489388133 0x281402c40998132)))) (q (q (q (w 0x8262118001038b 0x207ec0f701f9 0x82404c42bf940a 0x140414a40998012) (w 0x2d92167c099123e 0x148409189ab1772 0x1d3447784f501ee 0x108c04c891f1252)) (q (w 0xec204cc009059e 0x1a5411942cf849a 0x5c64a1891502e2 0x1ddc1d88887018d) (w 0x20a2119c86b06aa 0x5740604329910e 0xa940a040c1910e 0x28e452b815b02bb))) (q (q (w 0x20c406082cf160a 0x23b42ee80f70d86 0xce628588ad120e 0xca19dcaef0465) (w 0xce419d837181ee 0x17443a6859302e2 0x1a20b8c0990012 0x310c472803503ea)) (q (w 0x7c420f82131302 0xe4c2c182b50eb6 0x12ac0668316806b 0xffc2d540699562) (w 0x160c09683c90ada 0xec45a1824c856b 0x17743618831146a 0x4a4582433b920e))))) (q (q (q (q (w 0xbf41d8437590d6 0xdd6149824d06ea 0xa4c1ba803315dd 0x6c403482b50676) (w 0x26400481710e9a 0x2c3418884ea8067 0x1e543a7872f1482 0x126401988f30ea2)) (q (w 0x6c403482b5157a 0x2404c81710e9a 0x5645a78c988067 0x108c2b88bc90a42) (w 0x8240194159800e 0x102442840338012 0x4c403e85ae82e3 0x23bc07b8b051472))) (q (q (w 0x241445885930736 0xcc149c91b1252 0xcee019839a8623 0x30845a289271165) (w 0x1264258816b0002 0x1a407b82b5157a 0xc442c1833b11de 0x26601980090132)) (q (w 0x1c1b182bf1165 0x2401980990846 0x293c07b8c3c8067 0xcac3a68099812e) (w 0xcc15ac1750346 0xcee01e8aa08623 0x272402c8b63004e 0x4b409043758846)))) (q (q (q (w 0xd62c180350426 0xf2c1cc89270419 0x6c418b849902d6 0x30e413f88bd006a) (w 0x2084498818f0012 0x160c01981a302ea 0x7142a041218622 0xc442c181210846)) (q (w 0x4860198b7b0012 0x16ba096cb7b0065 0x1fdc1fd83d7094a 0x1e441cd809701ee) (w 0x164c48d81c58fae 0x247c27a89051162 0xdd401981211252 0xadc498818f0012))) (q (q (w 0xfea106c1750066 0x25c18b849918a6 0x30e413f8c81006a 0x24c4049818f0012) (w 0xcc48f84f502ea 0x4b410681211252 0x242c23c8aec8067 0xa7201ac907122a)) (q (w 0xa8c52a412181ee 0x4b648a89011102 0x250c48a82b11201 0x2c62106c9671196) (w 0x2372109c43f1352 0x9aa188c58d0b1e 0x23cc39983ab0546 0x105449d88b50ea2)))))))) (q (q (q (q (q (q (q (w 0x288c36d89b30e9e 0x9ac42643178b26 0x293c4bf82a304d7 0xc5c45d895511ee) (w 0x1d3c36d820d01be 0x164c3a689b31446 0x5d404c832a81bf 0x37e15a80de8133)) (q (w 0x1bf427284ff0a0d 0x87c18e420d808e 0x1c545a88683103a 0xa8c324878b041a) (w 0x29e403d86c6841b 0x84c25784b718d2 0x834359865509fe 0x164c37e839b11de))) (q (q (w 0x22c42c480090a16 0x249449489051242 0x1f743d5891b123e 0x1b7c4d9880f1002) (w 0x288c36d87d70efa 0x712106c03301be 0x247c48d820d09ea 0x37c45889051252)) (q (w 0x202446740df8b26 0x127427141c583c2 0x1e0c23484af0796 0x13d44f2846d08fe) (w 0x20043d5896517b6 0x8363eb87911366 0x126427983dd09d5 0x50c28f894f0eda)))) (q (q (q (w 0x1ee4301801b0246 0x257448080f702d2 0x1f5c3c886df1196 0x83210fca230db6) (w 0x12e40b082d916fe 0x1e0c3a7850b0dba 0x25944d9880109ea 0x1f7c182882f005e)) (q (w 0x13d407e88a9022e 0x2fd207ec9b31446 0x23dc527820d8546 0x1d34406821f01fa) (w 0x242c98a230db6 0x37e15a80df089e 0x23bc1c8872302d1 0x1ac427a87370e9a))) (q (q (w 0x37c4828929123e 0x88a06fc0330b12 0x1d3c0948355044e 0xac44a140fd9366) (w 0x5d451588cb12ce 0x87e3a68901122a 0x328a111c0fd1201 0x1db43c384f307ba)) (q (w 0x48c0988143129e 0x1ed407b87b9002a 0x1f5c36f879104fe 0x113c00382231102) (w 0x25743a68901043e 0x5d44658a2b122a 0x2406f850b0b26 0x88e0798182843f))))) (q (q (q (q (w 0x1c4a145c28b120d 0x1d3410f828b06e2 0x242c1b888f68517 0x1d3410f828b05b3) (w 0x1ff42e1865a8517 0x311c03d84950076 0x20041a9833117fe 0xa843eb86df1366)) (q (w 0x81201dca570532 0x1b3c3c3870d0c76 0xe9413e828305c6 0xea18bc7d70f22) (w 0xa64586831706ae 0x293c5118a570db6 0x25c07b88bb12aa 0xa2c19584ad0346))) (q (q (w 0x142c2c981750e9a 0xee10f80df0012 0xa2e5828123129d 0x2dfa18bc4ab146d) (w 0x1b7443584b902c2 0x4455808d04fe 0xc14236882f153a 0x26cc08b8af70fbe)) (q (w 0x1c47688f91152 0x37c01d874d09ea 0xa2a08bc21f0012 0x45c1bac0f709ea) (w 0x1d3416c8009043e 0x10140af4117843e 0x27442358579181a 0x2a7404481fd0b66)))) (q (q (q (w 0x1f4445e82e907ca 0x9ec13f82970db6 0x3dc5278a571446 0xadc26781a3012e) (w 0x1c3a681171042 0x2406f80330076 0x2261cd803b82ea 0x25e51c81451609)) (q (w 0x25c07980ed0929 0x13d407b8150822f 0x12ba0a2c91b11de 0x10c420285791672) (w 0x9fc594851b03d2 0x12641e68741097a 0x65c27a83fb0fee 0x1e443e881451042))) (q (q (w 0x142c48d87d704f6 0x24840ba800901be 0x247c01989251252 0x51601d808911de) (w 0x23bc48f83751251 0x546004803b0112 0x303433285ef098d 0x1cc2bc86dd0bae)) (q (w 0x146c5ff806b080a 0x2428f81230292 0x9ec3e880f7124a 0x1f5c3c883fb0932) (w 0x23bc494891f09ea 0x5140a88821056e 0xcc06f803b0112 0xddc34d406b82ea)))))) (q (q (q (q (q (w 0x16c545867b0f16 0xbdc035892b0be2 0xfec24c819105fe 0x1fdc3ee880f0f22) (w 0x22c406f89b30fae 0xcc49289051242 0x3dc494891f09ea 0xec04488ef02a2)) (q (w 0x221c07e860e8077 0x17740638bad18d2 0xec3eb83b10dbe 0x574483406b8e9a) (w 0x295c51c8b05115a 0x3fc07b815b187a 0x1b8419c812c8113 0x2401d874d0d62))) (q (q (w 0x219c43c82b081bf 0x37c43983550466 0x1ae01d874d00d6 0x1ac57781c70111) (w 0xec004850b0ae2 0x1e3c634406b8e9a 0x91c418408990d6 0xec3a685dd0422)) (q (w 0x3fe07b80ce81bf 0x1d3c04480fd175a 0x2263eb86df1366 0x232c3bb839d01c5) (w 0x31c17e888712ce 0x22457780ff0ea2 0x1d3401d8ab301be 0xaaa044c03300d6)))) (q (q (q (w 0x1c9418e82050006 0xd9414186cf0e1a 0x25fc42689a30316 0x245447685dd122e) (w 0x1ac2c9890d115a 0x26cc3a78a230db6 0x1b8a001c0890e9a 0x22a4035c2bd0172)) (q (w 0x3f452a8a7911f2 0x26445d682210252 0x1f5c36f824d0762 0x2aa06fc6b10dc2) (w 0xc06f8aef06e2 0x2244d9874f008a 0xe3a6803b0066 0x11647780f70ffd))) (q (q (w 0x5c2044c0030525 0x51609482430ab2 0x180a0a4c1cb0501 0x21bc0a4883300f2) (w 0x1e64778905028a 0x241443781290f71 0x14840fd8a7c828b 0x2c1404b81230f82)) (q (w 0x1e449580f70293 0x9ec36f87d10112 0x249448d88ef0fae 0x164c00188b1120a) (w 0x1d3401d80330012 0x177406081d88007 0x1e63a6803b122a 0xd543a7848d0ecd))))) (q (q (q (q (w 0x2bbc43589b30ada 0x31c21e8bac8113 0x22407b80fd019e 0xec3a6800300f2) (w 0x22604686dc80f3 0x23b457780df11f9 0x1d3401980790076 0x244442289168183)) (q (w 0x3ec12680fd122a 0xec3d4872a81bf 0x1e43a680c101be 0xbf405540df8066) (w 0x3dc06f80cf02a3 0x37e01980790182 0x57602680bd0e0d 0x2c141568a570036))) (q (q (w 0x243445689a31472 0x54406780f7089e 0x1e406f80c101ee 0x21ba03cc0030066) (w 0x3dc36f843d14f2 0xa8c01d87d7008a 0x1d3403c88ef120a 0x2ce42bc8b4c808b)) (q (w 0x148413f84051166 0x1f4c36f8123028a 0x2c243eb8b050002 0x11407b83491256) (w 0x1c03c892511de 0xec01980090006 0xe01d8b7b0e9a 0x63c21e8573035d)))) (q (q (q (w 0x241c1fe890a8013 0xe344a3403b9212 0x251c56f8c9e808b 0x3061aa819880f3) (w 0x20206fc12300e1 0x21cc0ef887510f2 0x4b45618aa901fa 0xb74095803b08f6)) (q (w 0x1f5c5f789b30e9e 0x1d2201dc6b10dc2 0x27841898a5704a6 0x335c2bb897f109a) (w 0x245448885dd121e 0x242448688ad120e 0x2b844d9874f05ba 0xc13d87d11446))) (q (q (w 0x24da01dc03b02b6 0x14dc1154081820a 0xd7c0f786d7096a 0x4ae5c48000820b) (w 0x1aea096caa900e6 0x48c3a5415f8932 0x13fc326836a82e3 0x1fc44bf884d173e)) (q (w 0x1d340c8c8ed0bba 0x24244d9874f1002 0x243445689151216 0x12a20cbc6950006) (w 0x195437e84ff08f2 0x23ec47988f90c16 0x1eac34a89e90e9a 0x66600189b30fba))))))) (q (q (q (q (q (q (w 0x6be4a887cb1285 0x327436583110d9d 0x58c55441d982ea 0x7c10d81d90302) (w 0xd441a981fd03ba 0x21344f78279019e 0x40d7897f05fa 0x1d3c0cc82dd0546)) (q (w 0x1f5c36f89b30fba 0x28620b1ca230db6 0x25fc326825305ca 0xe4c47b809f1552) (w 0x257449c81d50002 0x58c4a3842d12aa 0x1b7c4d988010e9e 0xc51186db0fae))) (q (q (w 0x666077845c82c7 0x3b4027835300bd 0x1d344808aa91716 0x265409c899b0032) (w 0x1b7c0ba88cb12a2 0x640cc41d98fae 0x23d45f2899b16de 0x252436741999152)) (q (w 0x6020f4c1390d96 0x7c10d81e9025a 0xd441a981fd03ba 0x21344f78279019e) (w 0x664151897f05fa 0x26cc3a781d90e9a 0x288c36d87d70dbe 0x10d41a2401f889e)))) (q (q (q (w 0x64523838301de 0x9f4141826e825b 0x27c4bf8aa90c9a 0x25744cd874d11ee) (w 0x7c4a3842d12aa 0xc4d9880102c6 0x60200fc1970ba2 0x1b1c365819780f6)) (q (w 0x3cc1d883510d9e 0xae4288827d0506 0x250c3a6890101c6 0x1b7c48a88cb12ce) (w 0x66635886e10fae 0x2fe411a8aa913d1 0x24540cc84230bda 0x12a20ccc5d10b0e))) (q (q (w 0x1acc3ee84ff0a06 0x11e448689b3006a 0x6642e88695120e 0x766001890f003e) (w 0x186c418846d16b1 0x6ca10fc7dd0fbe 0x26cc10f41b3850a 0x150421185e30bde)) (q (w 0x161c48785b703b2 0x766001801f0332 0xa0c079835116b5 0xae442689ef04fa) (w 0x22fc47d82a312fe 0x26cc3a7893d12c2 0x12a210fca230db6 0x1acc32a86fd09fe))))) (q (q (q (q (w 0x12a2115c31108f2 0x13fc281834702c2 0x25fc426818906a2 0x8ac49d88f30ea2) (w 0x1d3410f85b7130a 0x7c0cc85d10d2a 0x26cc3ee87ab0e9e 0xc0ec8a2315c2)) (q (w 0x8ce09188e08313 0xb2a121c8fb1552 0x16dc123c61b08da 0x17bc11a874d0486) (w 0x62421185e30bda 0x161c0ec89b30fba 0x626001801f0332 0x10140b5817d0765))) (q (q (w 0x48c28f85210932 0x1bc430d41d987aa 0xd3c35582e30bde 0x2134323864d0c96) (w 0xe4c47b809f12fe 0x255445d89390002 0x7c0cc89570b6e 0x26cc40087dd0e9e)) (q (w 0x91a04fc0030312 0x27c21185e30bde 0x255c4d985b70fba 0xc2c381990312) (w 0x6bc48a401f803e 0x1a5401d88ec813f 0x1b1c04b403b803e 0xf6425b84e501aa)))) (q (q (q (w 0xa0c10b859b136a 0x16dc2bd81dd04fa 0x87c469878509fe 0xc4423c86b30caa) (w 0x27c37e803b02c6 0x1f743d5874d0102 0x1f445118ae11366 0xee001801f04f6)) (q (w 0x22b448a81911211 0x26cc400874f121a 0x1c1c5ce822e8103 0x3b455482370472) (w 0x240409c899b01e6 0x232c4a88973132a 0x26cc3a7817512ce 0x1c1a04fc7d70dbe))) (q (q (w 0x11ac02484050176 0x126039844f0a7e 0x32dc5e5814d0796 0x23ec45488f513ee) (w 0x288c570817511fa 0x1a54040809f0fbe 0x26cc01d844f0e9a 0x27c6628003003e)) (q (w 0xec227874d0102 0xee001801f0d2a 0x2ec2b3849f096d 0x85c53383cf136a) (w 0x2fbc49c804515be 0x22ec4ac89470fae 0x293c108404592aa 0x11400080490726)))))) (q (q (q (q (q (w 0x266c46983cb0046 0x22ec4ae89571796 0x251c21689591216 0x288c570803b1282) (w 0xc00f827b0fa2 0x9f408284ae8077 0x25fc426831309fe 0x23b461d86fd136a)) (q (w 0x243c66b8907006a 0x243445689151222 0x2b844d987ab0e9e 0x45c3d340359446) (w 0x3f410b89b50a86 0x24042bd86550982 0x25bc4b98943199e 0x1164d987ab1196))) (q (q (w 0x9f4141802301a9 0x177c5e58217136a 0x234c37e84790caa 0x23f447988f913ee) (w 0x26143e889b30f56 0x33145118ae10b6e 0x1d3401a8045043e 0x7c13d87d10d2a)) (q (w 0xd601d850b0006 0x11648a8cc511d9 0x126428d841b0dcd 0xa8c31886350c8e) (w 0x25bc4b989010af6 0x9aa024ca230fde 0x23ec151897f05fa 0x26cc3a78961117e)))) (q (q (q (w 0x2592040ca230db6 0x2ef4000409f88da 0x27dc5e583cb013e 0x2044d987df105e) (w 0x33140018a2315c2 0xd43a680450092 0xd601d8003003e 0x41c987b911ed)) (q (w 0x25044ac890b02e2 0x1fbc3e8803b006a 0x1f5c511827b0dbe 0x240200fc003003e) (w 0x1f1a01ac3430726 0xd441a9804f05ca 0x174481884d060e 0x233c61f8b6f0e9a))) (q (q (w 0x5d44a98c6312d2 0x1f5c36f89b30e9e 0x1ac43708a230db6 0x11636586ce8077) (w 0x1a0a024c39311ed 0x203c27f85030802 0x26cc38e87dd1002 0x245c48785b70c92)) (q (w 0x27e48688ad122a 0x8ac4a281c10075 0x25ec4d987ab0fba 0x27c2e8858712e2) (w 0x259c1a189e88077 0x25241a188f48177 0x22a4281840081ab 0x14d417e871d11f2))))) (q (q (q (q (w 0xec404087dd101e 0x19241ab89b30ede 0x27c01d80bb0e9a 0xee2e8801f0006) (w 0xd5c000899f0091 0x255c4af86490b6e 0xc01d890b12ba 0x17e42ec403b803e)) (q (w 0xbf40884049846e 0x25ec39c874d1206 0x1af2040c9b31002 0x1ad42f880bb8206) (w 0x25bc4b983e7020b 0x203c3ee89671196 0x230c1f841119366 0x19240c5869d108a))) (q (q (w 0x1abc5f182210222 0x1d3c407808106ae 0x7c001809f1366 0x12f438140818076) (w 0xed43c58221136a 0x1f441d883e30316 0x1d3c400880f15c2 0x9ec1ab86af166a)) (q (w 0x257c32489b31446 0x22ec4aa895d12ae 0x2044a089591216 0x7e001801f0076) (w 0x48c09c851f12a1 0x1264153829f0dc6 0x232c4b38b350c62 0x176201dca230fde)))) (q (q (q (w 0x187a040c23704b6 0xe7435485ef1722 0x14444f4409f869e 0x24544b3809f1322) (w 0x1ac437089b30fba 0x32ec440409f8ba2 0x27c10888c51082 0x27e4d9874f122a)) (q (w 0xb1c00c80510921 0xcc41978b050302 0x7bc3fe8b15054e 0x1b7c1a883530dae) (w 0x44651187ef0fae 0xebc2028bf912a1 0x18ac26286e31662 0x218458a8303054e))) (q (q (w 0x210417188870ffa 0x264401d8285058a 0x232c4b38cd50222 0x1f5c5f789b30e9e) (w 0x15ec51187ef15c2 0x93c14181108077 0x25cc2bd803b0762 0x25ec13d87d1013e)) (q (w 0x259c465896f122a 0x216a01dc01f0006 0x10ea04fc87b087a 0xe74542862104ba) (w 0x4462db83050612 0x4440b1cabf173d 0x26cc40087dd069e 0x243c01d88ad121a))))))))) (q (q (q (q (q (q (q (q (w 0xf6a0b8c5d10006 0xec44c88c95050a 0x2a142fa8a308313 0xbf41828309073a) (w 0x22b448689b30fba 0x238c01181630312 0x5c44888cd711a6 0x7c4878189069e)) (q (w 0x2b844d988010076 0x216a0b1c0031446 0xc2c42c88490222 0x64621e887a82e3) (w 0x10f443388790221 0x5c62e881710322 0x8440c8ccbb1075 0x191c5c7419990f6))) (q (q (w 0x26cc40081990d4e 0xd540b88355069e 0x31a20b8c9b30fba 0x1f5c36f80c104de) (w 0x6be2f78c668333 0x209c0cc8cbb0601 0xc1442c828504fa 0xca210fc3090616)) (q (w 0xa9c02f4239850a 0x77c129804f0032 0x30453c8c6914aa 0x1ac437087d70dbe) (w 0x90c21e82388487 0x5c41d88991043e 0x7c001803b0ba2 0xe3c438417182c6)))) (q (q (q (w 0x7bc2f785f30d5a 0x2164424885b150a 0x8c125421f90ba 0x92e3808bcb048f) (w 0x219c43c857b11a6 0x288c5708a7b10fa 0x87c21e830905fa 0x1f741858309073a)) (q (w 0xd441aa834f1366 0x91c2cd421f86a6 0xa0c469857b0e02 0x21f443388790b6e) (w 0x6bc356424794f6 0x16dc5c786470ada 0x83412382110322 0x1b6c4d988010fba))) (q (q (w 0xd541a78a2315c2 0x87c127835306a2 0x234c040824a8323 0x2164424885b0af6) (w 0x234c4b0408190ba 0x413b86e303fa 0x77c11a8073054e 0x3046348a550486)) (q (w 0x1f5c36f82390252 0x1ac43708a2315c2 0x9e41d88309060a 0x1d3457741af9322) (w 0xc2404081af043f 0x264442683050616 0x58c0b881910762 0x26cc3a7803b003e))))) (q (q (q (q (w 0x9ec3e88a2315c2 0x8441ca40818006 0x26cc3ee824d0222 0x1744467896912e2) (w 0x44442681568223 0x26cc3a7803b003e 0x28c2088c0810006 0x233c4b482fd0612)) (q (w 0x245c1a983510046 0x334c2f9861a82af 0x130c1f784e482c7 0x93c35c8b8f05c6) (w 0x26cc400835102ae 0x234c4678969122e 0x25c44ba857b1796 0x28c20abca2315c2))) (q (q (w 0x2134182830904fa 0x58c0ab83b11322 0x15ec4698bcb0046 0x233c39c811112ea) (w 0x1f44040897112d2 0x9ec3a787dd15c2 0xec00189b31446 0x259c2e880348047)) (q (w 0x166a01ac9150002 0x193c27285b91516 0x2b9448c86b5136a 0xd44b985f10af6) (w 0x2a4c4e187d30442 0xd5c58486af0762 0x259c465896f122a 0x17f41c781ee806b)))) (q (q (q (w 0x1e740c583090bf6 0x16dc3a788010d06 0x22b4487871d1366 0x3ea01dc649121a) (w 0xbf434a8243043e 0x1abc01a83570762 0x26cc407869d0be2 0xd401d83570c92)) (q (w 0x7e0118003003e 0x148a011c74d09b1 0x1b8a01ac1230a42 0x2c145b580b9053e) (w 0xd40af851e8077 0x24aa040c1230a46 0x4462f780fb8d52 0x288c3f780811209))) (q (q (w 0x2472040c27b0fa2 0x11a458380731336 0x55c236829482af 0x2b844948ba10796) (w 0x148a0afc91b1446 0x12ca0b1c12311c2 0x247439082db0a4e 0x119c0308287080a)) (q (w 0x86c0b1818100e6 0x12040ab83cb1502 0x186c12c846d08fa 0x24144908103150a) (w 0x298c55541578b6e 0x108c11a891d0a46 0x24142f185e5080a 0x105a0b8c7d717de)))))) (q (q (q (q (q (w 0x5c42f7815702c6 0x247c115891b02be 0x248c49489050b0e 0x1b7c4d987dd0f56) (w 0x288c57087d717de 0x55e00f85d10006 0x41c980f711dd 0x246a0b8cb0502bf)) (q (w 0x21bc2118b43192e 0x5c42918129006a 0x16dc482861b08da 0x26cc3ee89231252) (w 0xd600f81570006 0x147c35184c90ce1 0x17920abc1230a46 0x4441a78071046a))) (q (q (w 0x161c01a85ef02ae 0xc00f892b120a 0x2d7413c812a806b 0x33543414111950a) (w 0x1a8c1a786470076 0x1cc08885ef01f6 0x16740fe80810302 0x2b8401a8aeb124a)) (q (w 0x16dc3ee88010dbe 0x24ac4d987d71446 0x24a448289211162 0xd6001801f1246) (w 0x192434e83310681 0x13d434040fb8246 0x14e429a835b0d0e 0x22c4086869d13ea)))) (q (q (q (w 0x203c4008649120a 0x2d44132410d9366 0x13fc28185fd09ca 0x2484458810d163e) (w 0x20045c785b70fba 0xc491871d1366 0x7c49480350c92 0x27fc3ba830e821b)) (q (w 0x1fac42882a3053e 0x17ec2fe849901a6 0x4a443780fb0a3e 0x248445881230a46) (w 0x20043ee8649120a 0x288c3f789b3101e 0x27fc2b840d3923e 0x394088c86f01f7))) (q (q (w 0x26cc4078905123a 0x247c35886e117de 0x111c20440e58fae 0x1820abc91b0257) (w 0x3940ab8187090a 0x604085807310a2 0x43448f80d3160a 0x248c2c3871d171e)) (q (w 0x24a401a86490d2a 0x1f5c36f89b31002 0x19240118003003e 0x7c4828929006a) (w 0x143c32a401f8006 0xb241b5402388f2 0x17744bf884d173e 0x1b4c27f874d11da))))) (q (q (q (q (w 0x243c48a88ad121a 0x26cc400874f1212 0x1a9a01ac003003e 0x6241a786a90bd6) (w 0x200401a80d39216 0x245448789b30fba 0x2f9201acc630006 0x7fc4f740e58e9a)) (q (w 0xd4419880f303d2 0xbf442680cf04b2 0x1d3c09c88b712fe 0x39451186db1366) (w 0x39609c89511296 0xd2085c1cb1049 0x1b4a01ac00301ca 0x2454486855b1666))) (q (q (w 0x26cc3ee880101a6 0xc48a8917121e 0xa144f240d3803e 0xfec30186ed0e0e) (w 0x50c00083931202 0x250c00387b5002a 0x259c098813517e2 0x1b7c4d984051196)) (q (w 0x3963eb87910efa 0x41088393018d 0x15c408581c71082 0x126425580e512ba) (w 0x2fe4440851f04fe 0x31e094812312de 0x3965d680ff10d5 0x43652780ff11ed)))) (q (q (q (w 0x3dc000839307e5 0x34c06384f5129e 0xc00f80350246 0x4341b88aee82af) (w 0x4a40ab874d01ca 0x7c01a80d3018e 0x5f405f40358006 0x5541e440c78766)) (q (w 0xa0c13e822e82ab 0xcd20abc0e300f6 0x1ac410880750d8e 0x3dc5824171960a) (w 0xd43a68901030f 0x216c443883a8313 0x1d4087419192ae 0x1ee427a83f2821f))) (q (q (w 0x1b7c01a8189003e 0x6be001874d0fae 0x23ec07381710321 0x6045828961117e) (w 0x20ba073c7d70dbe 0x23e4454810f03a2 0x1ee4077810d0ae2 0x60400c81af17fa)) (q (w 0x1f5c582874f0dbe 0xd40ba874d1366 0x274201ac18901a6 0x34e030882f06da) (w 0x43e48082270761 0xd5c4a881390e9a 0x1b320b8c035122a 0x2c345fa81370402))))))) (q (q (q (q (q (q (w 0x242447685dd0f72 0x4de00f8003121e 0x2dac03880ef1035 0xc245f288f9160a) (w 0xd5c02e8be3196a 0x1b6c0c5874d026e 0x1f5c511874f0dbe 0x1a5400f81711366)) (q (w 0x3194063405d806a 0x10cc02a806c818f 0x1a72036cb1b08be 0x50209bc5910b1e) (w 0x50652b8a39017a 0xd9405e85570da1 0x288c1d88a570db6 0x243400f803501ee))) (q (q (w 0xc4878915115a 0x61c3a685dd11da 0x54205ec74d11da 0x3dc05f894311c2) (w 0x1a54465896f1202 0x2f41ab83b10a16 0x17400180350e9a 0xfb42714171803e)) (q (w 0x147c22684990d7a 0x2f6c4b2894f02fa 0x22a4577810d1492 0x4d40728171196a) (w 0x1eac3a781230252 0x4dc3eb87910dbe 0x2f41ab89b3101e 0x17601a805d0e9a)))) (q (q (q (w 0x2c1418280b91035 0x43c1138b6b00e2 0x884407813700ba 0xd5c35789b30762) (w 0x7c01a874d017a 0x17611987b8806b 0x14ac059882d0f75 0x2f601a80ca8173)) (q (w 0x1d3424c81d711dd 0x2abc09183cb1392 0x31a065c02d11c2 0x31e28588b10246) (w 0x113c030836d1451 0x57c145402d805a 0xd405e892909ea 0x2144063812a81cb))) (q (q (w 0x22c448d80bf01d2 0x1f5c36f850b1246 0x106c4ff815481d3 0x12ac3bf852110a2) (w 0x4a440a886f0932 0x992086c91f0246 0x247c074810d0f72 0x1f5c36f879101ca)) (q (w 0xd44828929017a 0xee200fc003003e 0xf5422b831901ea 0x1e443be86df08a2) (w 0x7a01ac7d717de 0x7c5bd80bd856a 0x145440986a081cb 0x2fcc27c878081d3))))) (q (q (q (q (w 0xecc0bd807d00f6 0x13e462b410d8a2e 0x4342868cbf02d6 0x1e4422b85310a5e) (w 0xf543eb8bef0dbe 0x101c1c78ac6821f 0x200451785150936 0x1efc3eb8bef1366)) (q (w 0x1182095c7630ff2 0x4ac58c810d071e 0x2fbc3c8877d0f7e 0x432095c3d50fae) (w 0xf542a8840d1632 0x17841c7847482ab 0x4ac1ab810f0f9e 0x2f2c0aa857f0f7e))) (q (q (w 0x1e7c49c83d50b6e 0x68c4aa88bb02ea 0x26cc40787dd0e9e 0x2b843eb8bef0efa) (w 0x15fc5f3415f9446 0x12dc3df804f0ace 0x13e41c784d3030a 0x1cc0c2417189aa)) (q (w 0x6261e584e108d2 0x62e1de84390951 0x1d7c25984f9158d 0x62c0c8c5450f46) (w 0x16dc28b8515097a 0x2f2c0468a148317 0x6260c48467035f 0x6244e886651805)))) (q (q (q (w 0xf2c0d741898932 0x2bf20d7c46308ce 0x12e41d184a909f2 0x6bc23689d10c42) (w 0x62c2028189145e 0x68c0ca85d10106 0x1b7c4d988010fba 0x288c57087d717de)) (q (w 0xf043d240838b6e 0x10e430d41898a8a 0x12f40c8818b8be6 0x20043ee85170a2a) (w 0x6463eb8bef1366 0x6143c0801b1501 0x6be26a84f909a6 0x6bc11e86470c7d))) (q (q (w 0x7fe4aa88bb0932 0x87e27c84ef0311 0x138c26283d10311 0x7fc517821f047a) (w 0x25640c8840b0826 0x65433780830b0a 0x255415b89310126 0x1b7c4d988010346)) (q (w 0x288c57087d70f22 0xc32b8a2b0b6e 0x2a12041c175003e 0x8f457e86970746) (w 0x5c42418ab48313 0x128c298818909f2 0x67c28b8515097a 0x26cc40087dd0346)))))) (q (q (q (q (q (w 0x2b843eb8bef0dbe 0x133a0b8c5b71446 0x1bfa074cae501d2 0x62427c8483156a) (w 0x15c07485310a5e 0xd5c038823502e2 0x57c22785b70106 0x1f74400880f17de)) (q (w 0x3940cf89b30fae 0x242c00186570f3e 0x255445d81751456 0x20e00f81a3085a) (w 0x2c6a072c4f908e9 0x103c0bd80f50636 0x1df41fc815517e6 0x288c57087d717de))) (q (q (w 0x4ac2bf40e98946 0x1f5c5f7877d02aa 0x4ae5118ae1130a 0x1f3c20781af01d1) (w 0x261436f89b30fba 0x28bc5118ae10b6e 0x5563eb8bef0a2a 0x20e00f8b7b0105)) (q (w 0x1b5432084c10311 0x20043ee80e50f9e 0x332a0afc5b71366 0x8c44e883c9007e) (w 0x46408f8aa101b2 0x106c0208007004e 0x7642908af5095a 0x63c28f8beb17ba)))) (q (q (q (w 0x5d415b88211262 0x704267403f8246 0x1063378587108a 0x13bc1f3818b09c9) (w 0x139c4ac814309f2 0x332c24c8423002a 0x10413f851f0a42 0x57c25680070b6e)) (q (w 0x5dc01f866f06ae 0x1f7428581950246 0x1f5c3c889b3101e 0x5d44108a2b0cae) (w 0x1060d189551176 0x30ac313847111ad 0x61462384eb00f6 0x1b7c4d988010fba))) (q (q (w 0x39607287d70f22 0xd8c28d833b1995 0x5ec1d9840516c6 0x250461c80e501c2) (w 0xadc4108931031e 0x16dc0d189551176 0xf545118ae11796 0x15fa072c1750cae)) (q (w 0xe3c59487bf0ba2 0x116401e84710c46 0x146c0a584051996 0x13ac03984990a3e) (w 0x1b7c0c7818517e6 0x24c43eb87910efa 0x288c5708bcb056e 0x5d4410827f07aa))))) (q (q (q (q (w 0x1254208857e807b 0x13bc1c786f10f7e 0x2c6c1d984710416 0xf40bd80f501de) (w 0xf545e5857901ca 0x1df44d988011272 0x288c57087d70f22 0x22ec0ba8a2b0cae)) (q (w 0xc485804112aa 0xf6041801f0346 0x1c432d83530cf1 0xa84383804f0b6e) (w 0xb9c0c282010532 0x293c07b8557161a 0x113c3a6809911ee 0x26cc400819f007a))) (q (q (w 0x288c36d87d70dbe 0x22ec0ba8a2b0cae 0x68c485804112aa 0xf6001801f0106) (w 0x5d432b819502bd 0x2660d189551176 0x3dc15084250309 0x332c00a874d11ee)) (q (w 0x12b400380bd04fe 0xd5c5b580710132 0x208445d8041007a 0x67c0ba890b1456) (w 0x1b7c041850b0346 0xf6001801f0fae 0xf601e8b7b003d 0x146a020c8cd1635)))) (q (q (q (w 0x13ac24c856f12da 0x20c0bd80408107 0x1e443be818f07aa 0x28ec65140418fae) (w 0x50c03687870ef2 0xf540bb81790262 0x32fc074810c80db 0x1eac27a803513da)) (q (w 0x1f5c5f787911366 0x2661cb8c7c8107 0x14ac29485b70b7d 0xf2c1e8849b0132) (w 0x2ffc3fb83fb00e6 0x1d3447780f70522 0x1e445f78083095a 0x26cc3eb8a231002))) (q (q (w 0x2484458891d0a46 0x13d40ba80031246 0x7c01e8929123e 0x13d43fb837c8107) (w 0xc6448929123e 0x1b9a04cc01f007a 0x234221866f155e 0x1a0400086470c92)) (q (w 0x248c48281690b32 0x247c27a8175056e 0x7c3a688ef1252 0x2361e5803d0006) (w 0x2724657818b1249 0x16dc38e84bf0b7e 0xfec24c808d0e5a 0x20043c886db07a2)))))))) (q (q (q (w 0x288c3fb87ab0fba 0x13d449189b30fae 0x23bc0418929123e 0xc00f80990e9a) (w 0x43c0aa4083807a 0x2b845d085b70256 0x247429180351446 0x248c49489211162)) (q (w 0x7c01e8c891236 0x10449140358006 0xf4001891b006a 0x64a01ac083003e) (w 0x15cc00f808302ea 0x7c0418035031e 0x266c00c8156803f 0xf647b82b9006b))) (w 0x41c984790041 0x1712020c5930fc2 0x10421680790e9a 0x20c7d717de))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,1117019714067316767),(2,1805962143481282566),(3,14698537099),(4,8301967183855884673057),(5,69823804938906642385535142),(6,106393737087166692446355488),(7,98967590600843),(8,626452067739111748440538898577),(9,1053922586415644778),(11,4422040718792915483331486751645721),(15,136352328269855),(16,37222805907839945487623500226755821599),(17,3925385819705525377156455075451391926396510235),(18,1058472921126355058),(19,14161666199),(20,1040418382992457758),(21,128649974784033),(22,71032693923594764045664320),(23,13892722831),(24,5111707018196975146580953457221654),(25,9150643533478849101855),(26,16617195842199554141928505982599815191),(27,156546505979496175667890609727859991953425),(28,139104932528309),(29,19109822904841900322993826641530314778),(30,304923242726543642457979319839864943542303),(31,5132004293057245105170601558138907),(32,38386002177844787696795803370911957023),(34,2028387053007461865898507810070534),(35,12987070831176561827872),(36,13356005718149585920045),(37,309515236545769524621889232925),(44,1058466322848497798),(45,309521583664761591881644916769),(46,86446867058562751019614239),(47,32038157726939636452900870),(48,1058466322915647630),(49,932350685579051024),(50,168796671310349374268959795590715549147164),(52,71032915284526946693070962),(53,1193225991038563485151610531389329626622017559),(54,155186373676203131736270024878639024398342),(56,32989308600346),(64,475425194379431181811578036251),(66,311),(67,16980582514),(68,8523382166934332498065),(69,932325396946477086),(71,15503515783),(72,3925385788800913608117984531881167433670844439),(73,105563720744993),(74,1342130966025822218),(75,123615579906890551083130902),(78,29319698121950884975083542),(79,1035951616198672408),(80,136901345615986),(81,55497297305169081291326929475465396247),(82,34712057846536005809471313895814696332731686862872),(83,65892287042749350055206967),(84,936862533691777099),(85,76171477274726773383766071),(86,62870636662092568835793031),(87,4612203985716554121238),(89,309514329630138465305336471574),(90,563009333223759931),(91,116009685147786),(92,4198810400709563766922617561538582),(93,1010270297844447314020462764125),(95,282281462117691515710375976982),(96,292766414190927901),(97,1013423729169260689),(98,9187537018878160076914),(99,4442323106632987652985682024194075),(100,98416425255046),(101,581898014790569430470571065375),(102,1058472916428152946),(103,19647221536770239666315286),(104,69521499696976103322411030),(105,581898014790524409870815772688),(106,4422015941553539122365721855090720),(107,1058472919582457970),(109,14020088505352482938909),(110,8276094731445308154166524625813526),(111,85216178167850),(113,2028436574538595664740951072702495),(115,4665404849845334543729540785758234),(125,1013396238089584704),(126,2398342472198974070813),(127,2398342472750273396767),(128,1139512972521398418),(129,1657384043413250121),(130,4103507275493608906704057511201968763124858912),(132,1058459725644046478),(133,123709286490257),(136,8301899608416835862556),(137,70726772624412777812230184),(138,11437229051168694591495),(139,1012658830597341971164761939978),(141,68457675924644693035218498172202795040),(142,7416419864085382987921),(144,2535548817783681856009406697963551),(146,16617317571323727469869560439018577935),(147,3205006984895945534208767428935710),(150,470969905621178988249440804485897151242255),(151,563012631691485213),(155,208915598712892),(157,827043686533867342118183862342),(160,122514779394514645811241173380281888104470),(161,15089702383366206349318),(162,708159737773470411592571289631),(164,4036732989058965424496084658378625555399696406),(166,517972787932028935),(167,936862535436583047),(168,76171477274726769692713015),(169,2535583481012140433784462708883488),(171,16616952418620175685494819693216784390),(172,76473229073770265364086942),(174,23575935203518019092471814),(176,247617327407619541427951116322),(177,71032029719199367100096539),(178,409845160357314579),(179,58830448975883),(180,11437499272096353927199),(181,5503500310),(182,2535598340524221206903788415500320),(183,1012735900725259662927052660759),(185,136904701427881),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(195,30238717501466),(197,1657383493724512333),(198,114859759342597481028821024),(203,10551893412126692425739),(204,17614299346060539164616153832834195485),(205,1013412181276311576),(206,65893541556454353273356319),(210,74960116142554318387806238),(211,11806208973589176360985),(212,1008911880117485601),(213,1139547610090717298),(216,581898014753648958112138518551),(217,436899745752350737),(218,36271648783040158756298792),(219,14942272545964605792262),(222,1013412174632255504),(224,9298217483321558556787),(226,1134942844185034787),(228,1598832848935682120),(230,557129238669591904271804588063),(231,4611978784842451255321),(233,1135036313881780394),(234,10551947481160811274251),(235,3025581310300999901210),(237,80273610948643),(242,9186996507748172447766),(243,41875103907943641952497364479131246614),(244,4421711386238358975924283461820422),(245,100953792304873442019762240),(246,13578425000093626638381),(247,14905419600110310195234),(248,1135036308512653446),(249,99515601338502),(251,465525387689567027416577501579270093455375),(252,6644457523),(253,194621209362531),(257,1414163272303001611),(258,1324114368224616454),(259,15033171998),(260,129208120205519),(262,11437499272096421175327),(263,234984163611756619906005992062235605587249794872762394),(264,35737886253073),(265,911224822743391332763997691981),(266,9298217483321558556807),(267,13355924648407215857675),(273,10551785325735635435527),(275,18136064266755552825303066),(278,34759015656392787813941270),(279,1115125743146102711470055765401584230054576134),(281,129207314800667),(285,1193230081073897613502191620003070664092303370),(287,15772000427),(288,1058472916629209118),(290,2332739577330310856690096788619295),(292,1008893187613794337),(294,1135012671697158205),(295,35737886392352),(299,63228496027733),(303,37782326473739374294351901),(304,172866049626291123854322721713044879661772491586789393),(305,927841585306673206),(307,1058470170803470504),(308,555396320233986056471815510634630555992074),(310,16913375373),(312,1450155),(314,8302016730051875758218),(317,3408064),(324,1008903634921177121),(325,986336699053498390),(326,58035080966592741019230241),(327,54430523613206),(334,2535548817783681855997861691645974),(340,7859020125214430339211),(343,247603725516224686323537100806),(344,247611886540355916105133588511),(345,85214298890262),(347,1008911880251637793),(348,2028436574538595664733254357082134),(351,127007486197895),(352,409860005374984223),(355,58830449360938),(358,15100797081),(359,76169411023201239434723360),(360,38219848648653857460217650634821992479),(361,139104932561010),(362,581901642305443149554521661462),(363,9187523489386238115992),(365,12765561280205473407007),(369,15089887047994768236578),(374,563013731606028348),(375,1058459725644292241),(376,819754099772031030),(390,124806650757288),(392,202316918300751),(394,562985691509096480),(395,94909679837261784509022267),(396,12618090917005437296662),(399,9187293788211378331798),(400,67707889196797708955017238),(401,8782716688776668839248514517295126),(402,7600495455912849563670),(403,1121498023584948377),(405,8265006138415519318049),(406,96721149830542548432846878),(414,139103993348269),(415,309519770017737199617038344214),(417,309519770349819128640803627040),(421,12214255646),(422,9298023791147810037793),(435,981886975428763675),(436,1630431714076123171),(438,1058466323251191922),(439,9335174026812368273522),(441,2332732150294759442166792338014239),(443,2535548817784198423388617124937762),(444,139104596959389),(446,442401),(447,986403780672331923),(448,13577366647034033479697),(449,12765664862996902928415),(450,1121520566324584562),(451,30829084315358019092299782),(452,1058456975187476648),(453,8043618148895544500275),(456,109407312994335),(458,1135030811692597264),(464,52176093448425660340653438063232688143),(467,1441187618913452064),(468,64475265903537215234865257122017591328),(469,1441187618644951072),(470,2332729673507765100705650724560918),(471,12765561280206010277919),(472,35738154893344),(475,55497419007054343473973257905663180870),(477,29922832695026112912244742),(479,10551947470167238508575),(481,76473265746556739791331473),(496,129207784562827),(500,128108541304966),(506,1787947744971800582),(508,196828017057827),(509,1540279456575709215),(513,4612122918173140279328),(524,12175328519691929477130),(526,37783211917454912755327005),(528,16926990841650492131721241),(531,247613398214215838445227622410),(533,12765561280206480253002),(534,8265123232001669980187),(542,15100780697),(544,9297996782740225589302),(546,129207784546474),(549,51509958133621389988142747642973274122),(554,136129065260280725194123635321606821298194),(555,104584702257691367454269459),(557,1504246261309063182),(569,8276079805139522476525978659733537),(571,524949145984545636301342449809),(580,203424281813093),(583,86446239720617418101612566),(585,1049461872507076811),(586,1841990940500246534),(597,120410819158130),(598,8265069192108837552161),(600,120410684416114),(603,1747451636638908488),(613,436892599731879950),(614,1585335794821406800),(615,8634085138376321482785),(616,981890282486972449),(619,103371201177208933120147526),(620,579425458704555253046377447483),(622,187),(623,53332488683552),(626,1837523629186318408),(629,188021991850006),(632,2398324453952576544793),(635,1008919578443710518),(638,20771621605574722358410737808524582946),(640,927847082864812096),(648,6368961373795884011951493940174897),(649,104575662474892219838054423),(651,1558295504352788506),(652,4594454426481904971312435668162447631014182944),(657,8043645209524696244251),(662,2535598340524221206903788348391456),(669,3579082731497109848095),(671,8634058125027579117706),(675,5111746643762880135263422631075872),(677,56831271426894235342291425806948884514),(678,29319845686869884500394006),(679,1504255607157899278),(680,12765628834750780792858),(681,12765628834200420605963),(682,1135035763991093344),(690,1585320401323098192),(691,1751918947952836614),(692,1769933346462318598),(693,1585320401054597152),(702,194620672491619),(705,129208120270962),(706,15705358563),(707,15436898419),(708,15705333875),(723,52178486666293329288804682820804288534),(725,1044962122311278798),(728,159),(734,3925396716716939080327383695711189663538741279),(738,37222562533781193536744851707485487135),(741,1121512869139513513),(742,63140865398124028221031242144504447048),(743,36272091640008665385730100),(746,1540294299177181203),(763,614076294640216583453972627486),(768,3925067284006893389602117074591432444448161798),(769,1288059732145463310),(772,235301998436383),(773,1008919578443186230),(774,1711502556964683836),(777,18438295717155610491609113),(780,563003285037121565),(782,202317388120112),(783,202317387923504),(786,34759975017691210404069407),(788,20771621588241142665477075745131331618),(790,76170370253894177144913985),(793,708177872841491424612240850975),(795,134697892724818),(796,101709187899409),(798,55497419007053436558229603100800909382),(800,247617025508246573941046968348),(801,134154512908402),(802,124258908258418),(809,313097000129772400314103021027011087040543),(810,1585320401323024416),(811,8486511185786645037089),(812,13724918087124272185396),(814,13724936103172250435636),(815,139104933027954),(816,136905641074802),(817,6368939089060312379133258705018920),(819,139100368904306),(820,37782953631507184999530530),(823,9298167925029865488417),(825,1540284404378034201),(826,13577366647034503503951),(831,12322861933834692386830),(834,1693419988130136120),(836,120410416455795),(837,954876934013198478),(838,136904767873081),(844,4612203982416274448410),(846,1711436585663037500),(847,1711436585662906428),(850,9335174026808475754610),(855,562985691509030944),(856,432),(857,53332220174368),(859,14942425704640249831496),(862,15053106169082507141192),(863,1441187618913386528),(864,252563344724350982228952563718),(866,7084369466306188484638),(868,1035941727305842822),(869,14351832620417824284678),(871,14315123789751604543522),(875,15089887040847405711394),(876,9298275992726473170974),(877,3449143),(879,3514655),(880,3547451),(883,139104597393612),(884,19109721470517611150461989022739849226),(886,1837523630058840140),(888,1837523629186359375),(890,3383583),(893,34760233285619041287200806),(896,14499591230488700059682),(898,14794739135668052885538),(899,23575307942155871548686342),(900,4125806661722910743014263376384913609589063714),(901,139104932528242),(904,16617317566374991472163176655391703046),(906,3350823),(907,3186987),(908,7084261372214187917342),(909,57494912166266088324436146938387357722),(911,247607352588871973286095110160),(915,8276094658304262959723742994096157),(916,2535548817784198423395765091368994),(919,3383607),(921,436884902009831455),(923,3547447),(925,5111721883151362227547025577353246),(926,94905288935630121780789279),(927,3416379),(928,53332488683599),(929,11806208974138932191257),(930,123617277192009961460531234),(931,52174227224088951577941800193437548550),(934,183),(937,916146359718113004726369271838),(938,41875225666765682281068367620868407326),(939,58035302350015978734583834),(940,3547457),(942,4746559272451342255168236735086624),(944,475425196851330895593882255386),(946,170161124192868127677012247563640565563426),(947,792356585627828941550120304672),(948,1035908187906162790),(949,51509653890049997393332488773183012898),(952,55497297305167872033461416269214638103),(957,371),(958,3514703),(964,139104932905173),(965,14020088509751536082989),(966,481935743771099215),(968,3514711),(969,1013429773462618136),(972,136904701190297),(973,130306826453197),(975,8265123235304366096417),(983,1612398074918617126),(985,1666447868322136114),(988,1288059732145463322),(990,193),(993,16711614581),(996,1121523315976560841),(1000,3416427),(1001,3481963),(1002,62870636635070971071570060),(1003,428),(1005,563003285842886688),(1008,981897974974726225),(1015,3449203),(1019,48383209693215),(1025,12765709902292852490266),(1026,1139547610359275727),(1027,13651113095329869160503),(1028,562985691509047338),(1029,292766414593589277),(1034,14698561563),(1038,11437499272096421175334),(1040,1008911880251736097),(1041,16712007737),(1055,3357573164031870754841),(1058,563016481593188412),(1061,8265069192110717206586),(1071,1058466322848489614),(1083,74960485185573316563566622),(1087,2398324453952106733582),(1091,15100747921),(1092,8670983144970063831185),(1103,579425458704447166655320440862),(1106,1585320401054588960),(1111,837749804301860922),(1113,864771402066083904),(1116,981883686357368922),(1118,1008886590141939808),(1122,11806208973589243494429),(1123,563008783803605040),(1128,1134987379708313724),(1130,562985691508891665),(1133,927828391167139870),(1134,1657384043480358991),(1135,1657452761279111185),(1136,129207314800794),(1139,109412398879115155631464527),(1140,7600896314770914394139),(1141,297137347494716228791800496162),(1151,916146359718113031114648567858),(1161,1008911871862104089),(1164,68727262240828),(1175,8265006119717513207839),(1176,1008911880251703329),(1184,8634112177563386011744),(1211,9298167939323516395550),(1212,777474102996887604790609461278),(1214,13429788191944845393964),(1216,1058472919313989746),(1217,1504255607157899334),(1219,113813011112078),(1221,1135036313881641130),(1224,35738154827808),(1227,837768498281513018),(1228,810742502202261534),(1229,409860003831472142),(1232,864790096045736000),(1238,1040455772562309254),(1239,8486484160886587252763),(1241,413),(1242,1630361895557636173),(1243,66528238829624),(1244,6641625099887354978334),(1245,53332220182560),(1246,2089335806503787918600783807037446),(1248,111229440257538819161980958),(1251,66527433523256),(1255,127008760971335),(1256,116562259992721),(1257,3547423),(1261,13651153631026661310514),(1264,109412029908202684592807978),(1265,98967590600871),(1266,1855536377958367264),(1272,68726658039856),(1273,30225396254380090508771338),(1274,14020088512500382261301),(1275,8634112154473641828406),(1276,247615513981987629636415406086),(1280,1121520566325100658),(1283,1139547610023583932),(1284,139104932765880),(1286,3514721),(1288,11585118260681968443421),(1289,921139219441970303187357958226),(1291,136903225057464),(1292,32040223802813787805122570),(1294,2580767),(1295,4612122917622981591071),(1296,1053929182612791326),(1297,420),(1298,120410416455834),(1301,9150593972440189042721),(1302,35737886261265),(1305,2629943),(1308,17594266599438),(1312,3383639),(1314,16926990841650492131721238),(1318,3416445),(1320,2434136759790973803798492227059736),(1323,30790016974870),(1324,18136064257745605194104854),(1325,1139547610090455154),(1327,1585320401323032608),(1331,104576031409769848825667615),(1334,16712106041),(1336,37782916774058281973399612),(1337,11437499272096421175318),(1339,9298140911124588765262),(1343,1139547611365736648),(1345,416),(1347,8633787858466026315806),(1348,123708950945937),(1350,8670987641972487217325),(1351,8486340030308973068315),(1353,3481969),(1354,16980582581),(1355,139103993151661),(1356,9335173992173523943454),(1362,113812741693455),(1364,517946396431958042),(1366,3416435),(1367,1058466322848465038),(1368,120410818691186),(1369,139103926132850),(1370,68726658236496),(1371,16980541501),(1373,34760011924690155161772054),(1376,16980476085),(1380,13355960682153647882282),(1382,16980541613),(1383,9298140884736309698590),(1386,139104932765884),(1387,98967590625448),(1388,981870484633411611),(1389,86871619592215),(1390,12886204480),(1392,3449191),(1394,68726658138172),(1395,12885426206),(1396,563013182521401386),(1397,8634112159971199967296),(1399,123707273224246),(1401,136905574105288),(1402,1008905284121591904),(1407,86445058993852977741291542),(1410,17594266632214),(1412,3473533),(1413,16712106153),(1417,1139547610761756872),(1418,921139219441970303187357696050),(1422,563003285842837578),(1424,127007620407462),(1429,129207314825421),(1430,1139547610627539144),(1434,63779392733266),(1435,75263971181233261386203250),(1436,1630371791766306890),(1440,53332488618016),(1442,1058470171944280203),(1443,12987070831177366765585),(1445,37781108803955435071840278),(1446,1040455772629491847),(1449,76171514055635930872676467),(1450,1139539913509298381),(1451,11585325462549315379253),(1455,30225285546889652440727562),(1456,129207314800787),(1457,120410751975539),(1461,32989308665882),(1462,9187537021625127215218),(1463,409860003831472150),(1464,68726658187306),(1465,139104932503705),(1466,940931153109499728499986358304),(1469,1843233),(1470,355801964828868625),(1472,129207314784371),(1477,517946946456313882),(1481,16617195854583186365523331486006263823),(1483,3506301),(1485,108211921663782136115421222),(1490,13651108587333000847410),(1493,15100797085),(1495,68727262240860),(1498,1058472919582482546),(1499,2066283061724913590298),(1504,14697521179),(1506,960671696029278924051612762146),(1507,916146359718113023418067058738),(1508,15101231311),(1512,136904701657257),(1513,61146921947822517541241761887934545954),(1514,981884780364947479),(1516,9187500967539139477657),(1518,9334831712004035788945),(1521,11806479192865622130720),(1522,8043618185727237677083),(1527,3514715),(1528,1504258906900783178),(1529,56630755057686),(1530,1396146674501828639),(1533,309519768837001462063827255318),(1535,17044175241230),(1537,1098995421160906905),(1539,1053955570891857998),(1541,13651108582384392953911),(1543,1139547610627612876),(1545,9298212975316300472413),(1546,1139547607003398258),(1547,9187500967539676381337),(1548,35738154696721),(1550,10551893412126692392977),(1554,9335174024061777281193),(1555,120410080493651),(1556,96768433111182),(1557,284756435243629658348332335110),(1558,9187239745015581425809),(1559,9334831710354567012497),(1561,123705595469969),(1562,292766964819165209),(1563,61356343022191452939870230),(1565,8265069188805604884512),(1567,708177872841491411418101317646),(1569,127008761258150),(1570,6862891436128740794384),(1571,10551893411576601034759),(1572,864774697848676383),(1573,103908211294240),(1575,101709188038688),(1577,343),(1581,563003285842821152),(1584,120410079911963),(1585,9298140900131283918875),(1586,14698102859),(1592,837753100084912186),(1593,14698496083),(1594,1504258906900783118),(1595,13892706439),(1602,203417369329699),(1604,1035941176878358592),(1605,123158188392481),(1606,139103992914077),(1607,93698613920561147794612262),(1613,34758794281953104350142493),(1615,1558308699096301594),(1617,103375628089504462335557650),(1618,7084387426824400338976),(1619,34759974887085171942883359),(1620,1585320401322639377),(1621,139104931954745),(1622,67706930294907139951525921),(1624,9150449851754554531870),(1625,123616354697175890575892514),(1627,65893320177534707198853134),(1628,864777999537807390),(1629,15100780689),(1630,66527366488120),(1632,435807790716356108556700885127),(1636,1657384043010334737),(1637,67706930159792552986853409),(1642,1612345298024603689),(1643,8634112156672665083962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251a03cc07d02ad 0x22ec4aa8939007a 0x132c2a1403d9216 0x45c260817d0f4e) (w 0x25244dd8b410572 0x2f9409a8139116e 0x26cc3ee408386ce 0x8c3dc408d8622)) (q (w 0x22b448488ed0133 0xe0c5c9899a817b 0x1b7c47a88a908ae 0x3963eb8bef0f22) (w 0x2f407280830f71 0x1df436f89b30f56 0x26ec27984ed0fae 0x3960108936817b))) (q (q (w 0x122407280bd0079 0x1043a68a230fde 0xeaa020c5930d2a 0xa8c39e40bd8506) (w 0x11e43708907128a 0x39613187e10d62 0x3a64848c5b122d 0x240c63180351609)) (q (w 0x7a201ac953119e 0xa0c13e80f305ea 0x2e2c07182b90762 0xd5c50f88b711ea) (w 0xd6074808d006a 0xd449b8a1f1289 0x1d3401e80e501d2 0x11e448340358082)))) (q (q (q (w 0x251453b84028083 0x2f2046c04108f2 0x7b41d440bd85f2 0x6dc2b387cd03de) (w 0x88a072c133031a 0x3dc2a6410d80fa 0x75405e810d01ca 0x1d644e98a93149a)) (q (w 0x297c3db87b10f5a 0x245c48388ed0a56 0x3962c9890d115a 0xac2087ca1f1205) (w 0x251462d88cf12d2 0x19dc072810f18b6 0xae2046c087011a 0x3dc4848949116e))) (q (q (w 0xd4046893711ea 0x23da046c74d003e 0x23448589470582 0x15745ba408d8e9a) (w 0x2f8c2da868c81cb 0x43e1ab8ab51232 0x241c47680991875 0x1eac48688ad1212)) (q (w 0x1f5c3be86df1366 0x55c04181808133 0x1f8449b88f5021a 0x1b7c06a88b71292) (w 0x1c4447940838fae 0xb4427680ef190a 0x122425080f7193e 0x2dbc4cd81390032))))) (q (q (q (q (w 0x2fbc3f780990106 0x2340ba87d71446 0x245a041c5d10e9a 0x24240208c5b010e) (w 0x1b7c0438632811b 0x3560468a1f0fae 0x24dc47a8bd50571 0x35408cc8b71292)) (q (w 0x7c041808d811a 0x4e438d40838e9a 0x4643eb8bef0dbe 0x234041874d0132) (w 0x1d3401e874d003e 0x14d43288160807b 0x23637683728107 0x1f5c3be867f1471))) (q (q (w 0xc4439380648133 0x26cc3ee87ab08f2 0x4dc046406587aa 0x12540328357008e) (w 0x175404c807d00f6 0x26cc40787ab07aa 0x284a032c7d70f22 0x3443fa849909da)) (q (w 0x48c0be86cb0a3e 0x288c3f788b5120e 0x1bb404e408d8d2a 0x4c40be8143084e) (w 0x1aca04ec07b00fa 0x1041ea80bf0122 0x26cc3d5890d121e 0x2b841fc87d70efa)))) (q (q (q (w 0x50458240919446 0x30ac237872681a3 0x5ac03d81f7092a 0x1ee408684f30baa) (w 0x194c1ea80f70c06 0x22b4487890711da 0x26cc3d58175121a 0x3563eb87910dbe)) (q (w 0x1ff422a858b1629 0x25c098821d05ea 0x3dc3dc816917ea 0x1b6c3eb86df0546) (w 0x25d204bca230fde 0xa7208cc9630686 0x3dc04b8357026e 0x125204bc9b3101e))) (q (q (w 0x175407a8143032e 0xf54023829d0dda 0x23ec47c89030ca6 0x1eac0ba83f9012e) (w 0x1f5c3c886df1366 0x2642095ca2315c2 0x5064d987dd0a32 0x27431785790425)) (q (w 0x260c26d84d3160a 0x191c3358b63080a 0x1e645b982f1159a 0x13dc27680990caa) (w 0x23b4454860b04c6 0x1f743d588f311f2 0x1fbc3eb877d1366 0x30bc43640999446)))))) (q (q (q (q (q (w 0x2dcc4188125132e 0x212c5be86550f32 0x1eac48688ad120e 0x27600f81231366) (w 0x77410e801b070d 0x2740b480cf0262 0x3dc30187b9009a 0x288c36f86db0132)) (q (w 0xf400f85930fae 0x1e6c35140998e9a 0x18d432384990dce 0x22a4032409d8c62) (w 0x1872032c8fb11e6 0xeec37685a70bfe 0x24f449d857b0b2e 0xbd424a8097011a))) (q (q (w 0x4c40ee821d0036 0x1ee40b480cf009a 0x35403280f70c06 0x1b7c36d86e105a2) (w 0x1f5c51186b10fba 0x19dc0ba80991366 0x1d3401e850b003e 0x230c5b888ce80cb)) (q (w 0x1dc2046c1df03c6 0x182c131829d008e 0x23e447688a91206 0x1df44d987ab11e6) (w 0x32cc37640998fae 0x1864023814101a2 0x243445689170082 0x34607b89b30f56)))) (q (q (q (w 0x3440b481dd012d 0x3dc1928a230db6 0x306400d8706812f 0x25140b4813106ae) (w 0x13404b8907116a 0x1b6c04c86030f72 0x164c3eb8a230dbe 0xf4285801f0cee)) (q (w 0xd0a092c0650e9a 0x5064d9874f021e 0x100c35780bd0209 0xd5c60c8706820b) (w 0x251400d804d0262 0x5a430187b9116a 0x1b6c06a80990256 0x4943eb8a230dbe))) (q (q (w 0x1d3400f867700ca 0x266043809881ab 0xc440ab81df0389 0x3dc51c807d01a2) (w 0x372068c9b30fba 0x33c35784031966 0x24ec48388b5128a 0x1eac3c8808701a2)) (q (w 0x3dc14589b30fae 0x142c33b85930132 0x7c06a874d007a 0x296c25881008133) (w 0x3940b740d18356 0x240c02381530dda 0x23b447c850b01a2 0x203c3d5874f1152))))) (q (q (q (q (w 0x16143eb877d1366 0x22a41ea80bf0362 0x34628588fb11e6 0xbac10e81dd070d) (w 0x3961518a730262 0x26ea080c04d0036 0x4961c88a39154a 0x1912095c3eb0791)) (q (w 0x392064c0270192 0x7242be4153826a 0x5a20abc3ef02ab 0x14cc12f415f8e6e) (w 0x5be21e887482c3 0x47a015c02b12b1 0xa5c1798645016e 0x10c0fe82eb05d2))) (q (q (w 0x10a420f83c91886 0x309c31a40438b06 0x2ba459c8333080a 0x2de09188fb13ee) (w 0x2a0c3e88c650bb5 0x32a403f411f8be2 0x125437286bd0caa 0x16540c5407f87ea)) (q (w 0x32a46518543136a 0x50c38387870f4e 0x1e444d987dd0f56 0x4a454187d10fae) (w 0x4e405f8131026a 0x13c12a805e82e3 0x2e2c55480ed03be 0xdb41e440198032)))) (q (q (q (w 0xd3c038405f90be 0x1acc011809081db 0x1eac456890d120e 0x1f5c3be86df1366) (w 0x60402a854e8123 0x132c20c405580f6 0x1eac0be80230a9e 0x1b7c3be80551366)) (q (w 0x644cd40238fae 0x242418c890682ef 0x31120bccc53121e 0x5d458288e9183a) (w 0x22a0bdc7d70dbe 0x2c72045caaf16c2 0x2d1c48b417d8942 0xeda0c2c9091062))) (q (q (w 0x11e432a83d50622 0x3a20c4c4f309da 0x25dc5a040418082 0x534615418b91b6) (w 0x26d431a8c7509e6 0x1acc32a8a87042e 0x2234449889b0546 0x28343be8899110a)) (q (w 0x1f4451187ef0fae 0x11b405441919506 0x14f406d40a98002 0x29c09740db8be2) (w 0x29e432835d112a 0x20c9c2730001 0xbbc0004195951a 0x30e0618000832f))))))) (q (q (q (q (q (q (w 0x20cfc8890001 0x2d1400041ab96da 0x7161918000835f 0x2056c0ad0001) (w 0x26e400041c99982 0x7665a6800083ab 0x20f6c4770001 0x12840f240018112)) (q (w 0x171c53f868e8113 0x2e186800a83cb 0xa42be82a313b5 0x1b640fd41f78b26) (w 0x27d40f780490f16 0x1adc3df81f70be2 0x17042e1880f0fde 0x16c4d98a230fa6))) (q (q (w 0x164c44987411612 0x13d44518899110a 0x302c2c1405b9142 0x7f452c41f78af2) (w 0x17e084805e83f7 0x226c16e8cb11979 0x1ef400f88971142 0x32ec43241098b62)) (q (w 0xec40ffc71906aa 0x42416e8cb1111e 0x2dec3de801f111a 0x2472105c5b10212) (w 0x241410680cb077e 0x1ef4358873713a6 0x83600c81808197 0x29cc08b87730046)))) (q (q (q (w 0x246c04386b300aa 0x22c448285d10196 0x1cdc4e9891f1242 0x1ef43eb877d0d62) (w 0x58c3dc40238416 0x30944d040cb8f7a 0x85e19e8b550072 0x1ef410b85870e15)) (q (w 0xefc2de42178416 0xbcc10b891b010e 0x223c48285d10046 0x1eac48f89231162) (w 0x1df435889d31366 0x82c3de87d70f22 0x1a940508c148047 0x9541618a50842f))) (q (q (w 0x58c10e87571552 0xb7410b8a7302d2 0x248445889050cee 0x82c35887370f7a) (w 0x146c0ce416381ee 0x10142af8499042e 0x32245f88bf302d6 0x208407b8163095a)) (q (w 0x1df4011892f1226 0x223c491891f0fae 0x572011c20b0f7a 0x1ee43018bf50402) (w 0x274c446890f0422 0x5760ee86b10e6e 0x2b544cc83270b95 0x70c017831f1852))))) (q (q (q (q (w 0x21940708adb1972 0xa8c4628a7317ea 0x9e464781fd02ba 0x1ef41d8824f069e) (w 0x1ac439b89b30e9e 0x74300415d889e 0x13cc09984a102d6 0x13447083211212)) (q (w 0x1ee430180f70246 0x22b4486888d1216 0x1ac44e989b30f56 0x17fc6644163889e) (w 0x122419081e90dda 0x23840a18707085a 0x13409881dd0036 0x180c07b81690246))) (q (q (w 0x135a0a1c44f0f72 0x11b4017859500c2 0x25f42b589c10c3a 0x1fe43ec86ed162a) (w 0x26441a987050dae 0x225c44d851113ca 0xa8c0a188851132 0x57417c82f502c6)) (q (w 0xb742c3833d16aa 0x8c34a86770ba2 0x1ef413d8aad0e7e 0x274c4d987dd0f56) (w 0x1f5c3c886b10e6e 0xd3c16940618416 0x8c0308cab0762 0x1942e240618416)))) (q (q (q (w 0x28c18c40658f7a 0x236c35986550312 0x226444b889b1126 0x174416e8065110a) (w 0x26cc3ee87ab0046 0x1843eb87910efa 0x10b2030c20b010e 0x68c07b822d007e)) (q (w 0x30b44cc403f8f7a 0x22426840a3863e 0x9c11681230a3e 0xa8c0c780a301c2) (w 0xe8430f4027867a 0x17b42f182350bde 0x236c5f88c75080a 0xfc44b80271126))) (q (q (w 0x24c415b80230b0e 0x9ec39f88210656 0x1f5c3be89b30fba 0x82c3de80610cae) (w 0x1844988821042e 0x8e2d8820b0f7a 0x9e3de80cb111d 0xfe2c8858b0c61)) (q (w 0x1ac44e985b1004d 0x28e2d8815c80c3 0x56444680f7091d 0xbec42782cd038e) (w 0x1ac44e9833d0146 0x1842c38b550ae2 0x281a065c0230416 0x28c2888991069e)))))) (q (q (q (q (q (w 0x1ac437082a3007e 0x1840658a230fde 0x8c10585d116aa 0x148a030c587067a) (w 0x3dc3dc816b1782 0x2b9c3de86b113a6 0x28e03087bd1912 0x1ee40bc8bc102d5)) (q (w 0xf5435889d301ee 0x2232065c90f120e 0x18406580e18b62 0x1c644438ada80c3) (w 0x1ac439b80ff14e6 0x6c0ee804482b3 0x11630181690f72 0x114432843d108d))) (q (q (w 0x14444c8835306aa 0x274c0ac82fb05ea 0xfc35886e10e6e 0xbe451187ef0546) (w 0x28c03085b102b2 0x2dec01185d10f7a 0x8e10580870046 0x242c446816301a9)) (q (w 0x1862d887bd120a 0x28e35889d3004d 0x316c29a811704d1 0x1404023865500aa) (w 0x223c0acc0a31236 0x22c4491891f1256 0x1eac01185d10f7a 0x1df435889d31366)))) (q (q (q (w 0x288c3f7803f0fae 0x8320aec0610546 0xd4407986cf0d96 0x1ccc12780cf04b2) (w 0x1fbc01f86b113a6 0x50a067c2a31446 0x35405e80cf05ea 0xd0c45188cf12be)) (q (w 0x1cdc3f7803f02ba 0x288c3a787dd13a6 0x17443de89b30d62 0x18603082a30046) (w 0x166211821500b1 0x179a030c5b100c1 0x2d411a84050bde 0x225c4bb8809163a))) (q (q (w 0x128434c8139111e 0x33e151866f0f3e 0x3dc2028c7302d5 0x1df448f888f1306) (w 0x9b465640f38fae 0x8d409185e503a6 0x3cc1ab88091716 0x33c0e084ad07aa)) (q (w 0x195c19582a30cde 0x1842c380230f7a 0x32ec0f540618b62 0x284443780a31236) (w 0x24141518061111e 0x8c4958b970efa 0x2dec3de86b10dc2 0x842051c0610b62))))) (q (q (q (q (w 0x10f4418884f05f6 0x242407b8aff1512 0x1842c3805902bb 0x245c5cb86df0146) (w 0x74441841638046 0x30d44c8884f050a 0x15c43de81cd049a 0x58c0cec90702f3)) (q (w 0x28c0308023111a 0x318c00c8b0482c7 0xfc1a188a3187e 0x1ac451189d30fde) (w 0x174402c80198546 0x58c05185870046 0x220c14283948383 0x233c4a280fd01c6))) (q (q (w 0x1fbc01f83431146 0x58c15181c11446 0x28c03080230ba2 0x2dec03040a38b62) (w 0x1b7c02e40618146 0x8c48b8b970147 0x19a4202842a81c7 0x11f40c684670b9a)) (q (w 0x1f6c295846d08fe 0x614484802f18b6 0x22b4030867701c6 0x2e5c5068bef121a) (w 0x2f44078023122e 0x241410589b30e9e 0x2443dc40e38f7a 0x22345cb86df01c6)))) (q (q (q (w 0x184011890b122e 0x274c3be81588123 0x26cc35887d70f56 0x248c48f892b111e) (w 0x17443de88b11242 0x17445140e38046 0x89a0acc6b113a6 0x1ebc04541638466)) (q (w 0xb7c0b1889b065a 0x4dc11082f50cc6 0x5641ab86af17c6 0x1d3c2e880590af2) (w 0x1ac437089b3101e 0x228a045ca2315c2 0x274c16e80230c66 0x742cf418d8d62))) (q (q (w 0x13f438386150383 0x89c02689af1832 0x1abc5118ae11472 0xbd44078357026e) (w 0x70e4d9874f17c6 0xa840e18755112d 0x198c0f082df05c2 0x2f8c09b822105ea)) (q (w 0x22c0c683570d5e 0x19dc2e887bd089e 0x24407180610046 0x1b844d9880f0e9e) (w 0x1aca045c20b0d62 0x257c4b889450312 0x26cc3ee87ab0ba2 0x62628587d70efa)))))))) (q (q (q (q (q (q (q (w 0x1c1c30a81c11279 0x2b8446a84fd0572 0x203c09b86af1446 0x89c09a8a3905ea) (w 0xd5c4d9874f17c6 0xa8417082df03c2 0x1ac437082f50cc6 0x1d3c5f186af0442)) (q (w 0xd5c4d9880f026e 0xb8c06e84028383 0x78417081c1112e 0x4dc11082f50cc6) (w 0x6241ab86af17c6 0x203c3d5874f0ba2 0x1e4435886e11366 0x62c44b40dd8fae))) (q (q (w 0x1ef404580dd007a 0x18410580230cee 0x932045c09101c6 0x8444c882fb0336) (w 0x8c0cf8831050a 0x2fa048c7bd120a 0x142c04889070362 0x243c456806105ba)) (q (w 0x1ac44e9815c8123 0x67406ec7bd120a 0x1ef4482888d0122 0x2f8a048c08b0046) (w 0xb40ac835702c6 0x22c03080230f7a 0xb604889b30e9e 0x1ef449180c71235)))) (q (q (q (w 0x25a415c8944818f 0x2c1406381c1119e 0x174416e802d0362 0x184011820b0cee) (w 0x221c423402d8122 0x228c1ab81cf065a 0x8c3de802d111e 0x2444d9874f0116)) (q (w 0x4bc0888850805b 0x1ef4495891d107e 0x1e4c56c40c78ab6 0x73c5f182270272) (w 0x26cc3a7818d06ae 0x8c030808b018e 0x211a063c02d0122 0xd5c0e7832d1866))) (q (q (w 0x31c44788a3014e 0x26cc3a78091005a 0x16c404580230f7a 0x140462d891c805b) (w 0xbc02f408b9256 0x17e2d887bd056e 0x14438380150d91 0xb6c5ff84a3080a)) (q (w 0x14ac07b8523075e 0x2fbc458891f111e 0x1e7c195844f0fae 0x1ef415b802f0136) (w 0xf140f6899880a3 0xbb43238af31616 0x1682048c0a10346 0x1c1c100801d051e))))) (q (q (q (q (w 0x2ffc03882a1009e 0x225c07b842d0e7a 0x2b8435886e11176 0xd5c04883571446) (w 0x24c43cf809b00a2 0x195c195866f056e 0x82c01187bd0126 0x184016805f089e)) (q (w 0xf5407940518b62 0x17ec31e405f895a 0x152c2af84f3016a 0xf540d188db099a) (w 0x1904595812a80e3 0x198434e869f0bf6 0x24609b850b0c8e 0x2dac175820100d9))) (q (q (w 0x12ec0488643052e 0x3dc3fb816b0932 0xd5c09b8071112e 0x1eac2e8850b00be) (w 0x1ac439b89b3101e 0x19bc3eb87910efa 0x195c1ea809302b6 0x288c57084ad07f2)) (q (w 0x3dc03e89bc80bf 0x248448f888f18ea 0x173a036c7d70efa 0x17bc27985e916ae) (w 0x1d042668405080e 0x236c1768bf1016a 0x26cc3d581a3159e 0x1f5c3be86b10dc2)))) (q (q (q (w 0x16e4284407186ae 0x1ec24a859b0f2e 0x2ffc62381f90936 0x1cf422b87f702d6) (w 0x1c444b80f7085a 0xfe402f879f00da 0x24c4256810707aa 0x1ef432b832b0cde)) (q (w 0xb403080230cee 0x1e4435886e113a6 0x288c57087d717de 0x8e2d880510416) (w 0xb2004c0090125 0x1082011c02316f6 0xcfc48e402d85f6 0x287439e4051923e))) (q (q (w 0x17bc538405f877e 0x1862f685e5080a 0x14644780f700a1 0x223c48e80f71575) (w 0x223c090892a80db 0x1c6458891f1236 0x157c279821d0149 0x1fdc0b48bf5015e)) (q (w 0x41c48f888f01ee 0x1cdc4d9880f1262 0x288c3f7803f0d62 0xd0c48d407b8546) (w 0x288c3f7803f128a 0x3ac5fd407d8546 0x3dc05f409185f6 0x2b841fc88a312e2)))))) (q (q (q (q (q (w 0x184c3a140939446 0x1d3c451886305f6 0x28cc5fa409b9366 0x1437740a1874e) (w 0x80c07880f9027e 0x1ac43708a5716d6 0x29e07b8b4a800b 0x228444b84f50bed)) (q (w 0x8c01985b1015f 0x69205ac7bd05ba 0x1b14446888f03fe 0x1ef401982dd1142) (w 0x2d605a85b10046 0xd4410d81dd0ed5 0xec4127881d06a6 0x1fbc01f86b10e6e))) (q (q (w 0x80a05fc2a31446 0x1c3c2b4870106a6 0x170c3268c8f040a 0x1cfc39b80f901e2) (w 0x1ac452b89c7136e 0x13d415187bd04f6 0x1b142c98897018f 0x223c44682dd1142)) (q (w 0x8c0198899110a 0x16c405a8b7b0f7a 0xcc2d88240816b 0xce05a80230f7a) (w 0x241464d837910dd 0x2d6019866d0f7a 0x268405a82f30071 0xcc3de8bd1067a)))) (q (q (q (w 0x20545db40b58046 0xa8c3bd86350932 0x38e2bc87bd120a 0x247429181771489) (w 0x241415185d101c6 0x1f0c31840e38f7a 0x241415180330ef6 0x38c17985790f7a)) (q (w 0x2d63de888f016a 0xb7430480a300c9 0x28e05a80658ba2 0x8c19e8bd11532) (w 0x329c45c40e38066 0x2dcc01940eb932e 0x31c400b884e8223 0x2f438440178f7a))) (q (q (w 0x2ab43a78949116e 0x1cc439783530272 0xa8c53980a1176e 0x3ac15d8111002e) (w 0x164c2e882dd01ee 0xcc5e886950cee 0x2232075c33d0046 0x164c07180eb017e)) (q (w 0x211a071c023016a 0x2f44032899916e6 0x1960198023067a 0x1fbc01081431211) (w 0x1b7c22787dd0e6e 0xd44d986b11446 0x164c16e87bd0c12 0x128461b40358046))))) (q (q (q (q (w 0xe44cb88b90712 0x8c0198bd101ee 0x2662075c2f3067a 0xbec03280eb0072) (w 0x2f4419e80e305e6 0xe605a80330046 0x1962e386071625 0xc32071c593017d)) (q (w 0x2dcc3cc869300ca 0x38c17982fb108e 0x8c5c080a3111a 0x19601c80b50066) (w 0x26cc01a874f0179 0x2d403282bb006b 0xd417a81c48147 0x1a4a01ac0f70d62))) (q (q (w 0x8fc01a40e383ca 0x5a01ac0b500ca 0xb7401180330f32 0xd445568708802f) (w 0x1cc44a488b706a6 0xa8c53982d50142 0x19dc2c985d1002e 0xf2c10c80f70d2a)) (q (w 0x208c011803302e6 0x28c01a830d0b92 0xe405a80330046 0xbec05f401780ca) (w 0xd62c98b73108e 0x164c2e48823017d 0xc3464681268143 0x226444280350142)))) (q (q (q (w 0x19400b888d112a 0xcc01180b50072 0xae41048938802f 0x247c485802301ee) (w 0x225c4aa88bb0f7a 0x44457a4035802e 0x8c0198bd1067a 0x247c216802d10ae)) (q (w 0xb648582a30f7a 0x3dc25082b90489 0xd44a3802d0af2 0x22ec4aa88970546) (w 0x174400b890b123e 0x266200bc5b10f7a 0x24c45b989a10346 0x1ef42d88bd1067a))) (q (q (w 0xb600b80230066 0x2e040718c8d182d 0x8fc1e1403596e6 0xa343cc830d0c0e) (w 0xadc498882116e6 0x8c01987bd0b62 0xde40d44039802e 0x2cd2032c66d16e6)) (q (w 0x288c3f786310716 0xb601c802c8143 0x2f44032833d15e9 0x1ef400b80230066) (w 0xd44104039805a 0x8c01985b11262 0x5e01c87bd002e 0x5c4a3877b03ed))))))) (q (q (q (q (q (q (w 0x8c016890b0072 0x99c211800a802f 0xcf45e88a9513c6 0x99c13a85b28017) (w 0x2f4454a800f13c6 0x2b045e88ad6801f 0x2c0078605088a 0x2c841e4400b867a)) (q (w 0x2c2c2b682290cd6 0xc345c085c90d26 0x8c00b8a950016 0x214647400f8066) (w 0x2c8416682f303fa 0x171c2b682d70d26 0x2a5c335841f0792 0x1ef400781f5159a))) (q (q (w 0xb740118033002e 0xb654a830c801f 0x2c2c01ac6470141 0x3c00b800b0af2) (w 0x2c01680230066 0xb600b80230066 0xb42bc80351599 0xcc00b800b001e)) (q (w 0x25c483400b8046 0x1ef4482888d1216 0xcc33b80230b26 0xbe4384400f8016) (w 0xd0c1a980bf119e 0xa8c01f833700e2 0x164c2e887bd001e 0x1b8400586770046)))) (q (q (q (w 0xcc51187ef0d62 0xb617186ec802f 0x2c02c850b002d 0x24c405689ac802f) (w 0x124c00b818f056e 0x9c456b85ad0576 0x178c2d88bd10326 0x1644c58611046a)) (q (w 0x8c00580330f7a 0x318431a40179702 0x288c3f782a31552 0x242c06a888c806b) (w 0x17201cc7bd120a 0x16c43de888d0656 0x108c2f48235006a 0x3a01ac6b113a6))) (q (q (w 0x257a007c7bd0656 0x1c41a188a3012e 0x164c2e887bd00fa 0xfc00586770046) (w 0x288c3f7800f0546 0x2f64347405d8066 0x24c431886470f32 0x16c4007805d0546)) (q (w 0x15e428587bd006a 0x8c00580170c22 0x3e0198a230fde 0x5e3de832b0071) (w 0xe2007cb81001d 0x5f448440358b62 0x9a02ec90b122e 0x274c00585d10032))))) (q (q (q (q (w 0x33a013c5b10d62 0x16c43cf40718b62 0x9c038c07103ee 0x1fbc00580230f7a) (w 0xbc24b40859446 0x171c2d1846308d6 0xc9c05086470d22 0x178c2f4884f0af2)) (q (w 0x17425084050ce6 0x1e44042890b1212 0x2c308800f0fae 0xcaa02ec0330046) (w 0x14449540858b62 0x3dc250803080a3 0x242a018c8a312a6 0x22c48f40418082))) (q (q (w 0x1042e887bd0032 0x3c020c5b10016 0x16c400b408b80ba 0x33c0fb879e812f) (w 0x288c3f780708147 0x2c00780230f7a 0x17602e808b012e 0x15340c18077036d)) (q (w 0x16c40f7888d01ee 0x1d644e986bf06ca 0xa143db82f505f2 0x14ac0c284810366) (w 0x242c48b89091062 0x1ef4456890d120a 0x3c02e8197004e 0x1ef40cb8c8b0016)))) (q (q (q (w 0x46c4af402780ba 0xfc1a18511119e 0x1f405f86e10fde 0xa8c4d986b11446) (w 0x288c3f780a280bb 0x16c400580230f7a 0x9c038c041012e 0x824011400f801e)) (q (w 0x24142d88050804f 0x146013800b0f7a 0x24242d880211119 0x113c011859305ba) (w 0x174400c407d804e 0x1f402880270016 0xfbc09d40278b62 0x45a028c77309ca))) (q (q (w 0x1df435889d300aa 0x13cc0aa40558fae 0x51c28f84990c6a 0x14e40288055111e) (w 0x21bc260877d0fde 0x1acc3eb8a231682 0x24ac48d85010c32 0x17444588921123e)) (q (w 0x1f6151850b0b26 0xd403e85d100b9 0x2c01385930cee 0x1043de80230066) (w 0x2d846654027804e 0x9c3de85b1057e 0xd60118423000e 0x1af2020c7bd0109)))))) (q (q (q (q (q (w 0x87410280a50e2a 0x5a45fa83d7079a 0x24c4447807b020e 0x247c49088b10b62) (w 0x26cc40782a31256 0x1eac26686b10e6e 0x24ac48d85011366 0x164c3de8905123e)) (q (w 0x9c00580330cee 0x286202ec0350046 0x1402982f505f2 0x22641ab880916d6) (w 0x17442d8866f110a 0xa8c0d181ad0a16 0x2fd410e8bc480fb 0x25444b871702d2))) (q (q (w 0x22ec15185d10b62 0x2dac029873712aa 0x257c1ab88090d62 0x17404b82a300fa) (w 0x3c128800b0f7a 0x57a01ac035004e 0xebc61487a103fa 0xadc144888f005e)) (q (w 0x24742d8852b0942 0x1ef4482891f1256 0x8fc01a80270016 0x208c37d4053801e) (w 0x7f403085790b4a 0x128401783571852 0xadc337828912ee 0x16c40d1823f0f3e)))) (q (q (q (w 0x10b40fd8c2880bb 0xa2444b802f01ee 0x10411f87bd056e 0x1744af83570b62) (w 0x1ef402980410546 0x3c00580330046 0x1c2007c035004e 0x21b2007c00f006a)) (q (w 0x1a3c21e8647083a 0xcc17982fb109e 0x1b02013c7bd120a 0x29040bf84eb0266) (w 0x6c03a874f0dea 0x13c427d887f0756 0x20c44278285006e 0x9c0f38cbb087a))) (q (q (w 0x22b4227859301ee 0x245c3de8905121a 0x82448484a10016 0x9e0708023001e) (w 0x14bc298815703ad 0x12843128523048a 0x24ac48e888f00da 0x164c2e887bd1242)) (q (w 0x8c104844f0016 0x30c42140358546 0x228c0188261080a 0x1744467896912a6) (w 0x3c104800b0cee 0x9c01a80230066 0x29c0b788548063 0x584432403780be))))) (q (q (q (q (w 0x225442384a1087a 0xd40188091006e 0xa8c011800f0412 0x22013c5b1004e) (w 0x3c01385b10f7a 0x3dc0a987b8804f 0x1ac44e98737021a 0x1ef4482891b111e)) (q (w 0xc601380230b26 0xd648381791119 0x72c5c08b530ad9 0xfc28840378ae2) (w 0x2fc4c886e10fde 0x93415186b11446 0x17443de8035006e 0x2c01980230b26))) (q (q (w 0xde0188027001e 0x9c007800b0069 0x2c2e880190062 0x2e2d880370062) (w 0x2e0058b7b001d 0x2cc05c848100c5 0x3e48f892b123a 0xe1459b81950791)) (q (w 0x6ac0ec83e103e2 0xdbc2c187c900b2 0x2c16e80330033 0x26448540278046) (w 0x246a018c7bd120a 0x248448f892b053a 0x1e449c40359162 0x26451c88bb12aa)))) (q (q (q (w 0x9c01880f70f7a 0x8c00585d10052 0x3dc0138031006a 0xcc1b785d10052) (w 0x1ef416e80230016 0x3dc0bd40278b62 0x15d44438029038e 0x171c2d582d70b62)) (q (w 0x2f44062841f0792 0x9c012806900b2 0x160c1b785d10f7a 0x2c16e80230066) (w 0x33404781f2804b 0x2ed429083891302 0x6bc07980430796 0x6ac0c7858300d2))) (q (q (w 0x3dc2568931056e 0x1ac439b85d10052 0xb74011800b0032 0x9e01980250f7a) (w 0x200c3a084f313f1 0x148c29583af188e 0x274c5f780270f3e 0x248448f86b10fae)) (q (w 0xdbc33780411162 0xcc0128019095a 0xa407b87bd05ba 0x9e00580230ba2) (w 0x35c290823501bd 0x2c0c780690086 0x1ac439b82dd0046 0x10b41074031804a))))))))) (q (q (q (q (q (q (q (w 0x1ac437080310f3e 0x3dc01381a306ae 0xa415b89310cde 0x160c1b785d10f7a) (w 0x8c019800b0032 0x16c4012804105ba 0x2e012818f0ae2 0xb743de801f015d)) (q (w 0x1fbc543809c8047 0x64444e40259446 0x4a013c00b112e 0x22f43b481db020a) (w 0x1f743a788b311a2 0x10141bf40139366 0x2bac0258b3910de 0x247c4958ae7124a))) (q (q (w 0x71417a8b5e8053 0xb1c2eb82350bea 0x48c0268521080a 0x2f407b86030f72) (w 0x335c4888905111a 0x26cc3a787bd121a 0x2a0c3e886b113a6 0x2fd438c40318016)) (q (w 0x1cdc2458a1705e6 0x31dc0a740338d62 0x11a41f48692806b 0x180c5fa807305e6) (w 0xdc012889a806f 0x303c1e48033006a 0x1cdc4e987bd0d12 0xa8c011800b0d62)))) (q (q (q (w 0x1ecc01440258062 0xa6046803f15d6 0x39420282371591 0x4d400d86c9045e) (w 0x180c3dc816900e6 0x1ac439b89d301ee 0xa8c01f8a830fa2 0xdda019ca230fde)) (q (w 0x100c32880490206 0x2a1c44f88a31442 0xcc01bc89b112e 0x2340148119017a) (w 0x26cc3ee874f0026 0xfc0038a830fa2 0xa651187ef0546 0x1b2c328821d0d9d))) (q (q (w 0x1243dc816917ea 0x2b9c4928aeb09b2 0x274c16e88b11256 0x2a0c3e886b10e6e) (w 0x288c3f782a3007e 0x15ec0248b148067 0x39417a87f5045e 0x1ee45fa86cb026a)) (q (w 0x1cdc4e980f70c06 0xfc54187d10d62 0x10e51187ef0546 0x1d3c04680bd006e) (w 0x2a0c3e889b30fba 0x288c3f782a3007e 0xa2019c0330232 0xc40128033002a))))) (q (q (q (q (w 0x8c33b800b0f7a 0x2bac0408186804b 0xa600587bd124a 0xa406a89410139) (w 0x288c3f787bd004e 0xc600580170546 0x17c402a80bb0ca9 0x24ac48d888f124a)) (q (w 0x1eac4588923123e 0x24e2019c9b30fba 0x35407b88bb0572 0x1fbc151803f0f7a) (w 0x50445140379446 0xcc01b889711b6 0x5c151803f0062 0x288c3f787bd004a))) (q (q (w 0x1972012c0230016 0x130c0a681b70ff6 0x180c3dc829b07f6 0x1a545d284a10142) (w 0x1f5c3c886b113a6 0x22b433b8a230fde 0x2c4888cd7121e 0x2a459c40319212)) (q (w 0xc448b818501d2 0x335c488890b111a 0x2a0c3e889b30f56 0xc601280230016) (w 0x6c0ee80431299 0x2f43018169077e 0x274c4d9874f0052 0x19dc00586b10e6e)))) (q (q (q (w 0xa8c01280230ea6 0x2c51187ef0062 0x1fbc3de8bc68063 0xa2019c00b1446) (w 0xc43de8027007a 0x4d41164025804a 0x77410e844b14a2 0x1cdc07b816917ea)) (q (w 0x1fbc151803f0d62 0xe8c00240279446 0x223c44283570c52 0x19240248651004e) (w 0x18c46058a830fa2 0x15ec31a84a5007e 0x9e1518a230fde 0x1e7c013809d0cdd))) (q (q (w 0xa8c0ad81071816 0x10441089310af6 0x1ef401284cf0cae 0x16c40058a230fde) (w 0x126431b86e6804b 0x382013c51f144a 0x335c0138123030e 0x32c44640278016)) (q (w 0x20c417d8a2c8053 0xa40dd81bf109e 0x24140128571004e 0xd844f940278f7a) (w 0xbd413e8b5e8053 0x15c0148ca51322 0x9c48b8ae91672 0x335c4888905017a)))))) (q (q (q (q (q (w 0x1d3c3de890d121e 0x2c54187d11366 0x2274402801e804f 0x16c4012800b0f7a) (w 0x39c21e8a8e8063 0x2fc44d82fb10b6 0xb742d880310af6 0x1ef457580250ab6)) (q (w 0xac449f40378016 0x71c42d404b913a 0x226c0738a8f05f6 0xb74025857b017e) (w 0x1fbc151803f0ab6 0x1ef457581e31446 0x69c43e404b8016 0xbec42d405390ba))) (q (q (w 0x6e4029857b017e 0x2bac01b804b0376 0x1d3c3de8571013a 0x2c51187ef1366) (w 0xde01382a3004a 0x126428e80f70565 0x2bac59c8635080a 0x1ef44958ae7124a)) (q (w 0x2a0c3e88a230fde 0xdc01382a30016 0xbec07e809e8097 0x211a029c0bf1136) (w 0x73c0248651008a 0x1ac439b89d30136 0x18c401f8a830fa2 0x1161518a230fde)))) (q (q (q (w 0x9341d88a6d0ecd 0xb743de843d110e 0x2f402289b30e9e 0x18c432389b30e9e) (w 0xa8c51187ef0af6 0x12c08c802500a6 0x16c4013800b006e 0x180c0a68042804f)) (q (w 0x38201bc6b113a6 0x10e012802701ba 0x116c30b8c4b0d59 0x129c323823b009e) (w 0x1df431a8631097e 0x278451187ef0fae 0x175c2f985f50bde 0x11654187d1081a))) (q (q (w 0x145c22d84bd0de1 0x1b5c0b3804f0aa2 0x17d4022829b16be 0x241c4f0840d0bae) (w 0x1f5c5f7877d0086 0x24344568a830fa2 0x24244888cd7121e 0x26cc3a780bd004e)) (q (w 0x10e3de89050016 0x30c0148c191061 0x239c2028057120e 0x10c48b8ae91672) (w 0x24444828909017a 0x1ef4486890f19ae 0x2a0c3e889b30e9e 0xa601380250016))))) (q (q (q (q (w 0x21dc44a8a8912f1 0x10e16e87bd003e 0x26cc3a780bd006d 0x2e9445b88950cee) (w 0xcc02980310086 0x1fbc35886e10b62 0xa8c01380251446 0x1fbc5e340318052)) (q (w 0x2a2443a40339446 0x2e9444a862d01fa 0x46451187ef00a6 0x9401382a30066) (w 0xa400580310f7a 0xa8c5e340318b62 0xae2019ca230fde 0x23fc3a980f707f2))) (q (q (w 0x1fbc151803f15c2 0xa401880331446 0x16c43de800b004e 0x9c5bd8024804f) (w 0x9e0018ae6804b 0x3dc30181010f71 0x164c573802982d2 0x1cdc4e98905004a)) (q (w 0x9a018c7bd0d62 0x1a2407140278f7a 0x2fd404482f3123a 0x1ac439b888f01ee) (w 0x260a019c2a30b62 0xf2c04e88dd0ba6 0x16b42d9891d0b6a 0x5a407b81fd0112)))) (q (q (q (w 0x1f741518589111e 0x1df435887371366 0x249451187ef0fae 0xcc48d85b1123e) (w 0x2414018802716f6 0x9e012800b0f7a 0x943de800301c1 0xce3448b2c8063)) (q (w 0x1f241d680379212 0x223401c80f7089e 0x942c9800b0b12 0xc42d8890b115a) (w 0x12840b286e88073 0x162422787c9006e 0xaba01bc8ad0b26 0x93c152829b04fa))) (q (q (w 0x30740de82fb17ea 0x13401b8907021a 0x9407b86030f72 0x22b4358873713a6) (w 0x26cc3a780bd121a 0xc401c80e10016 0x16c46584031804e 0x2fc16e87bd0006)) (q (w 0x1f0c40340378b26 0x288c3f78689112a 0x2294016811a8073 0x38c21880391126) (w 0x1eac0148885112e 0x1ac439b89d31366 0x288c3f782a3007e 0x2fc17a82fd05e6))))))) (q (q (q (q (q (q (w 0x9c01880370b26 0x20aa016c5b1004a 0x224c443869311be 0x1f745e48029108e) (w 0x1ac439b89d31366 0xdc0168a0905f6 0x9c01880bf05e6 0xb62d880250b26)) (q (w 0xc60c785710081 0x32c444b8885018d 0xb743de80031456 0xfc01380250b26) (w 0x1fbc01680310546 0x4f424a40039446 0x274201cc4730a26 0x11a429f80670552))) (q (q (w 0xe426b83cb08d6 0x3dc07c80f1112e 0x13442508089190a 0xbc00187c90066) (w 0xac12488211262 0x942c482dd0f7a 0x1f5c5f78791004e 0xb401882a3007e)) (q (w 0x240058a230fde 0x2f72004c02d0f7a 0x3dc57a822d0246 0x332a01cc18f0346) (w 0x7545ee81c90296 0x19400880391332 0x2084124818f0f3e 0x84c21340119262)))) (q (q (q (w 0x131444b813d1306 0x1e3453380f1193e 0x201c0448369081a 0x12b45e880110942) (w 0x16243de802b0006 0x26cc3ee8027004a 0x1f443eb8bef0efa 0xc4151803f1506)) (q (w 0x2c51187ef005a 0x16c40168b7b0012 0x2ebc39489188007 0x74175816b0c56) (w 0x22bc05887070036 0x13448484f3000e 0x180c3dc83ad024a 0xe0422781d901ee))) (q (q (w 0x164c2c4890b002e 0x1ac439b89d30fba 0x245c488890d115a 0x26cc3a780bd0006) (w 0x1ef444689050016 0x9343064009804a 0xbec427843d0d1e 0x245c3de890505e6)) (q (w 0xb3c54488308023 0x26cc40780110422 0x244448b85f1120a 0x67400587bd003e) (w 0x1ef4482888d0012 0xa444740098006 0x274c01285930f7a 0x5e00486b10e6e))))) (q (q (q (q (w 0xd5c2f887c30d39 0x26cc40780291146 0x464358873713a6 0x2fc17980030016) (w 0x2400b80370b26 0x1ea004c5b1004a 0x5a433b81fd139e 0x1ef4458888f003e)) (q (w 0x2c35887370b12 0xac42280aa802f 0x19bc01883570016 0x6e00187bd0012) (w 0x2fd4002850b0e75 0x246432886290746 0x1fbc01f86b10e6e 0xd5c410815b1446))) (q (q (w 0xa8c337880903be 0xac00b801b0cee 0x9400587bd0cde 0x2dec00480310006) (w 0x382001c5b10012 0xec2004c7bd003e 0x197c3de890514da 0xc004865f156e)) (q (w 0x137c2618658802f 0xfdc55a401b975e 0x6c394847f1376 0x5b41b087450ffa) (w 0x22b448580090cee 0x6e3de8905121a 0x32ec41880110421 0x24442f887bd120a)))) (q (q (q (w 0x2c4d9880f122e 0x19dc0b6824d111a 0x6c004890d115a 0x24144d9874f017a) (w 0x2c48889170f7a 0x9345d580170006 0x6c004867702da 0xc4d9874f017a)) (q (w 0x1ef4482890d115a 0x2c4888017122e 0x7c57340098062 0x16c401140118f7a) (w 0x266414687d4802f 0x1a8c333806f0892 0x191c0c786e7159a 0x28ac65884f5136e))) (q (q (w 0x208415b8931112e 0x5c00185b105ba 0x6e3de801f0016 0x6e00d8003010d) (w 0x200ec5b11145 0x1cec15b8357062e 0x16c435886e1069a 0xac27a86850c8e)) (q (w 0x2ac0a889b31002 0x7c00b81090022 0xc004801b0f7a 0x1ef400f82070016) (w 0x16c402d88968047 0x6c00481090046 0x5e00b87bd003e 0x243de80f7001d)))))) (q (q (q (q (q (w 0xccc08a400f8036 0x134279811f00fe 0x180c09281230262 0x2400780f70f72) (w 0x24ac49289211162 0x274c4d987ab123e 0x2c00d86b10e6e 0xfdc272400f8f7a)) (q (w 0x19d402380550a6a 0x3c48d86b30caa 0x249449088b10012 0x1f743d5891f1256) (w 0x1ef4005801b1366 0x1c7a007c7bd15ce 0x2b942dd835906b6 0x158c2af8ab513e2))) (q (q (w 0x11a450089d08047 0xadc0058585005e 0xf2c24c8c890f7a 0x68401187f707f6) (w 0x5c004800302ea 0x24ac49289211162 0x3c3eb8791123e 0x1ef4491800b0036)) (q (w 0x300a011c7bd15ce 0x600086610956 0x11ac2e784f30721 0x126c202840b06b2) (w 0xebc4018ae5175e 0x43cf85230a56 0x5c33b8003005e 0x36c43787d717de)))) (q (q (q (w 0x249400489b3101e 0x8c00d892b0016 0x5d415b891f1892 0x23aa012c00f0f7a) (w 0x13cc572835906b6 0x14e40da40278abe 0x89401387f70aca 0x14044638675099a)) (q (w 0x19dc00480251236 0x24ac49288b1002e 0x26cc3ee87ab123e 0x1ef4005801b001e) (w 0x1ef457380230b26 0x210c06c811c801f 0x5403b80130192 0x13b420d81710792))) (q (q (w 0x1c1458ab10a42 0x1ee431982f30246 0x1ef430180f701fe 0x274c2c2800305ba) (w 0x233c4b889750d62 0x26c07e888312d2 0x6c004800f02ea 0x142c04940078016)) (q (w 0x1ef4003803d128a 0x5d4007801b0006 0x8041e9859e800f 0x1d1c089861512d6) (w 0x13f429685351432 0x1b84046840304fa 0x1abc5118ae10d62 0xbd44078357026e))))) (q (q (q (q (w 0x26cc3a78be305f2 0x2f8c11381350027 0x24001800706ae 0x1d3c00780170cee) (w 0x1e005801b1366 0x1e003801b0039 0x1f044b582df1735 0xb8c29682030c2a)) (q (w 0x1b84046801309fa 0x1abc5118ae10d62 0xbd44078357026e 0x1c4d9874f17c6) (w 0x6c00b8677001e 0x1e00580030012 0xa142408bd31321 0xbd400084f31086))) (q (q (w 0x3dc07f8633024a 0x26407e809b1106 0xc16e87bd02ea 0x164c00b86770012) (w 0x274c3ee88cf000e 0x26cc3a780bd0d62 0x6c00e801b001e 0x40288c068027)) (q (w 0x21f442e883d1376 0x14ac29c86171826 0xb8c296853d0a6a 0x2342018c1909fa) (w 0x1f5c3be86af0cee 0xd5c4d9880f026e 0xc0e783b105ea 0x1c00b800b0036)))) (q (q (w 0x3c004801306ae 0x6c00480030a8e 0x3c00b86770016 0x1e2d8866e8003) (w 0xe8c27e82990009 0x2b942b0852b13e2 0x6b40d1808d0be2 0x26cc4078357026e)) (q (w 0x81a002c02b000e 0x1d9417a829917ea 0x22ec4aa855512be 0xac3588737000a) (w 0x5c33b800f0002 0xc00587bd0036 0x18012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15033909303),(1,12483190839),(4,12482723895),(5,15772106807),(6,106393737087166692446355488),(8,16644522048),(12,9187537021627274805362),(15,136352328269855),(16,37222805907839945487623500226755821599),(23,13892722831),(25,76473745623136725877981299),(26,114363102470279),(29,19109822904841900322993826641530314778),(30,554663031657942712200563261471),(44,1135036313882026191),(53,1193225991038563485151610531389329626622017559),(65,20771560760819373519776645701028945954),(67,16980582514),(76,4685791277847899815895538187108383),(77,623969537978075116901144911904),(91,4126130629480051173269579957498389705605431323),(96,292766414190927901),(104,2776755873386424866066712439681071240496545823),(105,581898014790524409870815772688),(106,4543769840549461799902350890237983),(118,103907808591898),(125,1013396238089584704),(126,2398342472198974070813),(133,123709286490257),(135,792356885387082334173909180448),(150,470969905621178988249440804485897151242255),(155,208915598712892),(162,708159737773470411592571289631),(164,4036732989058965424496084658378625555399696406),(166,517972787932028935),(168,76171477274726769692713015),(192,1288047087694594062),(204,17614299346060539164616153832834195485),(210,74960116142554318387806238),(231,4611978784842451255321),(245,100953792304873442019762240),(260,129208120205519),(299,63228496027733),(394,562985691509096480),(421,12214255646),(446,442401),(472,35738154893344),(500,128108541304966),(513,4612122918173140279328),(542,15100780697),(544,9297996782740225589302),(586,1841990940500246534),(597,120410819158130),(603,1747451636638908488),(622,187),(662,2535598340524221206903788348391456),(669,3579082731497109848095),(681,12765628834200420605963),(707,15436898419),(708,15705333875),(728,159),(772,235301998436383),(796,101709187899409),(836,120410416455795),(837,954876934013198478),(855,562985691509030944),(856,432),(869,14351832620417824284678),(879,3514655),(934,183),(942,4746559272451342255168236735086624),(944,475425196851330895593882255386),(958,3514703),(964,139104932905173),(990,193),(996,1121523315976560841),(1000,3416427),(1003,428),(1015,3449203),(1029,292766414593589277),(1055,3357573164031870754841),(1083,74960485185573316563566622),(1130,562985691508891665),(1136,129207314800794),(1164,68727262240828),(1219,113813011112078),(1224,35738154827808),(1241,413),(1242,1630361895557636173),(1257,3547423),(1275,8634112154473641828406),(1286,3514721),(1289,921139219441970303187357958226),(1291,136903225057464),(1297,420),(1308,17594266599438),(1345,416),(1368,120410818691186),(1369,139103926132850),(1386,139104932765884),(1390,12886204480),(1392,3449191),(1395,12885426206),(1399,123707273224246),(1410,17594266632214),(1461,32989308665882),(1463,409860003831472150),(1469,1843233),(1508,15101231311),(1522,8043618185727237677083),(1527,3514715),(1575,101709188038688),(1627,65893320177534707198853134),(1636,1657384043010334737),(1642,1612345298024603689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x1600180870021 0x1ef435889d30289 0x156c57380fb000f 0x246a007c7bd0002) (w 0x2ac40e581eb1792 0x2c1448e81230ae2 0x223c00380f7107e 0x1df400080090006)) (q (w 0x2b743de88510fae 0x2f22003c7bd001e 0x52428f891b0956 0x20fc582891d0246) (w 0x2494458800901ee 0x1f4400080031256 0x1ef4428800b1506 0x1c2c9800f15ce))) (q (q (w 0x2192002c7bd000a 0x21dc0d2810b06aa 0xc559801f0b62 0x2c0048001000a) (w 0xc04387bd05ba 0x16c418a88a2800f 0x243de801f02a2 0x3e0058007000a)) (q (w 0x21f443c88670a59 0xc07e843d1106 0x19dc00280010012 0x460058007001e) (w 0x227444288990a59 0x212429640139146 0xd5c0e7813710ba 0x26cc40780110136)))) (q (q (q (w 0x1c00786770026 0x2c0018009000a 0x60008b7b0b62 0x7c000874d1115) (w 0x100a001c5b10f7a 0x23dc48188f50a56 0x43de88ef11da 0x2b5409180ec800b)) (q (w 0x20bc017868b11c2 0x17b42f782351992 0x1e02c84230bc6 0x23d4582812d0301) (w 0x2fbc3ee800717ca 0x222c30489b30dbe 0x23bc47688a911ee 0xc22780010f7a))) (q (q (w 0x16c43a685d10b0e 0x26d412b84b6800f 0x60400680f50d96 0x26039802f1472) (w 0x166c3498615189d 0x288c57083cb07d2 0x285c31c882e8017 0x2c234400d8916)) (q (w 0x1f444c384050bae 0x3401a80091506 0x1e2434483c907d6 0x22a447687bd11de) (w 0x1b7c4fb88fd11f2 0x447d87d7141a 0xc0038a830fa2 0x284c24a87fc8013))))) (q (q (q (q (w 0x128407785270aa6 0x2dbc51187ef0a76 0x2465b88f5029a 0x22a447686770d2a) (w 0x2fbc4fb88fd11ee 0x1c00188fb0fae 0xea004c0011116 0x11041ab80b719aa)) (q (w 0x222c0048903000a 0x23e445487bd11de 0x23b447d89f711fa 0x288c3f78ae10002) (w 0x16c40038a830fa2 0xc04380078e9a 0x1446a80d28013 0x23b43de88ef000e))) (q (q (w 0x400489031116 0x1c00186770eba 0x43de80091206 0xbc46a882e800b) (w 0x222c0048903000a 0x43de88ef11da 0x2462002c5b10e9a 0x1abc201810f0106)) (q (w 0x1d3c019890306ae 0x162447e87c91366 0x23dc47c88a90412 0x1c01088f4800f) (w 0x1ef447788ed1116 0x164c001844f0002 0x1e2d8874d000a 0x240a004c003010e)))) (q (q (q (w 0x19dc004800b8eba 0x1400380190f7a 0xe3a680010006 0xa002c00106f9) (w 0x662001c00106fa 0xec41298283057a 0xd54060899116d6 0x23bc2e880078252)) (q (w 0x21ac47c88ed0f7a 0xd2c000800315de 0xa0c01d40098002 0x23b43de88ef0ec2) (w 0x3600088f91152 0x19dc00680870015 0xd54445801f0252 0x23bc0018aef10d6))) (q (q (w 0x2447e88ed0f7a 0xdf43a685b10002 0x35447b40038002 0x43de88ef1116) (w 0x342004c74d0006 0x23dc00f803d0132 0x43de88ef1116 0x16c4004874d0006)) (q (w 0xec4141806a8007 0xd544058b0516d6 0x222c43580070252 0x23b445488f915de) (w 0xc00087bd11de 0x137400285b10e9a 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h43 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,Z937,(R u98 Z1841 98),Z2773⟩,⟨⟨Z328,Z3959,Z328,Z328⟩,Z1199,(R u56 Z2031 56),(R Z3092 u59 59)⟩,⟨⟨(R Z561 u107 107),Z4048,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1404,Z2239,Z3488⟩,⟨(R Z748 u31 31),Z1549,Z2513,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),Z1887,(R u56 (R Z2884 u55 55) 56)⟩,⟨⟨Z392,Z3979,Z392,Z392⟩,Z1247,(R u43 Z2076 43),(R Z3201 u61 61)⟩,⟨⟨(R Z617 u108 108),Z4071,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1437,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3547⟩,⟨Z786,Z1620,(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨Z184,Z3916,Z184,Z184⟩,Z1058,(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z643,Z4111,Z643,Z643⟩,(R u95 Z1476 95),Z2351,Z3593⟩,⟨Z813,(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3938,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z1985,Z2994⟩,⟨⟨Z512,(R Z4026 u23 23),Z512,Z512⟩,Z1344,(R u43 Z2185 43),Z3339⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1513,Z2450,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,Z2736,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z1855,Z2789⟩,⟨⟨Z333,(R Z3963 u23 23),Z333,Z333⟩,Z1210,Z2042,Z3112⟩,⟨⟨Z571,Z4055,Z571,Z571⟩,Z1412,Z2249,Z3495⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1588 95) 127),(R (R Z2539 u97 97) u114 114),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z998 82),Z1898,Z2921⟩,⟨⟨Z402,Z3983,Z402,Z402⟩,Z1259,Z2089,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z621,Z4077,Z621,Z621⟩,Z1441,Z2331,Z3560⟩,⟨Z790,(R Z1630 u31 31),Z2636,Z3756⟩⟩,⟨⟨⟨Z194,Z3920,Z194,Z194⟩,Z1069,(R u98 Z1943 98),Z2966⟩,⟨⟨(R u65 Z446 65),Z4012,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),(R u98 Z2151 98),Z3318⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,(R u95 Z1485 95),(R u63 (R u43 Z2388 43) 63),Z3602⟩,⟨Z817,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3943 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z3001⟩,⟨⟨(R u43 Z519 43),(R Z4032 u23 23),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1366 u31 31) u59 59),(R (R u43 Z2195 43) u59 59),Z3437⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,Z1521,Z2459,Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1796 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1868,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z342,Z3967,Z342,Z342⟩,Z1222,Z2055,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z597,Z4060,Z597,Z597⟩,Z1420,(R Z2297 u61 61),Z3501⟩,⟨Z778,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2561 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1271,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,Z1453,Z2337,Z3574⟩,⟨Z796,Z1644,(R (R Z2645 u119 119) u123 123),Z3761⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3925,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,Z1959,Z2972⟩,⟨⟨(R u65 Z452 65),Z4016,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),(R u43 Z2171 43),Z3324⟩,⟨⟨Z659,Z4131,Z659,Z659⟩,Z1501,(R u63 Z2396 63),Z3615⟩,⟨Z821,(R u43 Z1754 43),Z2700,Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3947,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1157 95),(R u56 Z2014 56),(R Z3015 u114 114)⟩,⟨⟨(R u43 Z528 43),Z4036,(R u43 Z528 43),(R u43 Z528 43)⟩,(R Z1391 u123 123),(R u43 Z2227 43),Z3451⟩,⟨⟨(R Z722 u110 110),Z4157,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1536,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3665⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R u56 Z2755 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1877,(R u56 Z2878 56)⟩,⟨⟨Z346,Z3973,Z346,Z346⟩,Z1236,Z2064,Z3196⟩,⟨⟨(R Z613 u108 108),Z4065,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1430,Z2320,Z3521⟩,⟨Z782,(R u95 Z1600 95),Z2604,Z3733⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,Z1043,(R u34 Z1916 34),Z2947⟩,⟨⟨(R u1 Z420 1),Z3998,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,Z2117,(R u63 Z3268 63)⟩,⟨⟨Z634,Z4105,Z634,Z634⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3582⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),(R u56 Z2653 56),Z3765⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3932,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),(R Z1979 u55 55),Z2989⟩,⟨⟨Z486,(R Z4020 u23 23),Z486,Z486⟩,(R u82 Z1332 82),(R u43 Z2177 43),Z3331⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,Z1507,(R u63 Z2402 63),Z3619⟩,⟨Z827,Z1765,(R (R Z2722 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨Z309,Z3953,Z309,Z309⟩,Z1182,(R u56 Z2019 56),Z3085⟩,⟨⟨(R u43 Z532 43),Z4042,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1399,(R u43 Z2231 43),Z3463⟩,⟨⟨Z726,Z4166,Z726,Z726⟩,Z1542,Z2488,Z3683⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2762,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z938 u23 23),(R Z1850 u108 108),Z2778⟩,⟨⟨Z330,Z3960,Z330,Z330⟩,(R u56 Z1200 56),Z2033,(R Z3093 u59 59)⟩,⟨⟨(R Z563 u107 107),Z4049,(R Z563 u107 107),(R Z563 u107 107)⟩,Z1406,Z2240,Z3489⟩,⟨(R Z749 u31 31),Z1550,Z2525,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z982 18),Z1892,(R u56 Z2885 56)⟩,⟨⟨Z399,Z3980,Z399,Z399⟩,Z1248,(R u43 Z2077 43),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1438,(R (R Z2327 u110 110) u125 125),Z3551⟩,⟨Z787,Z1623,Z2623,Z3745⟩⟩,⟨⟨⟨Z185,Z3917,Z185,Z185⟩,Z1059,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4007,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z645,Z4112,Z645,Z645⟩,Z1478,Z2354,Z3595⟩,⟨Z814,(R u98 Z1735 98),(R u56 Z2665 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3939,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨⟨Z513,(R Z4028 u23 23),Z513,Z513⟩,Z1355,(R (R u43 Z2191 43) u59 59),Z3341⟩,⟨⟨Z695,Z4143,Z695,Z695⟩,Z1514,Z2453,Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),Z1782,(R (R Z2747 u119 119) u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1860,Z2799⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,Z1211,Z2044,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,Z1413,Z2276,Z3496⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2551 18) 34),Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),(R Z1900 u97 97),Z2922⟩,⟨⟨Z403,Z3984,Z403,Z403⟩,Z1260,Z2096,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,Z1442,Z2332,Z3561⟩,⟨Z791,(R Z1631 u31 31),(R (R Z2641 u119 119) u123 123),Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3922 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1070,(R u98 Z1950 98),Z2968⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,(R u98 Z2152 98),Z3319⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,(R u95 Z1487 95),(R u63 Z2390 63),Z3604⟩,⟨Z818,Z1746,Z2693,Z3791⟩⟩,⟨⟨⟨Z275,Z3944,Z275,Z275⟩,(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),Z3003⟩,⟨⟨(R u43 Z522 43),(R Z4033 u23 23),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R Z1367 u31 31) u59 59),(R (R u43 Z2196 43) u59 59),Z3439⟩,⟨⟨(R Z719 u110 110),Z4153,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1525,Z2460,Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R Z2751 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3875,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z963,Z1872,(R u56 Z2871 56)⟩,⟨⟨Z343,Z3969,Z343,Z343⟩,Z1225,(R Z2058 u120 120),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z603,Z4062,Z603,Z603⟩,Z1424,(R Z2299 u61 61),Z3505⟩,⟨Z779,(R u127 (R u95 Z1597 95) 127),Z2594,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1274,(R (R Z2112 u97 97) u107 107),(R u63 Z3265 63)⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,Z1464,Z2339,Z3575⟩,⟨Z797,(R Z1658 u128 128),(R (R Z2646 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z1962,Z2977⟩,⟨⟨Z460,(R Z4017 u23 23),Z460,Z460⟩,(R u82 Z1323 82),(R u43 Z2172 43),Z3325⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1502,(R u63 Z2398 63),Z3616⟩,⟨Z822,Z1756,Z2706,Z3806⟩⟩,⟨⟨⟨Z300,Z3949,Z300,Z300⟩,(R u95 Z1166 95),Z2016,(R Z3016 u114 114)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,Z1394,(R u43 Z2228 43),Z3456⟩,⟨⟨(R Z723 u110 110),Z4160,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1538,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3670⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),(R u56 Z2756 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),Z1880,(R u56 (R Z2880 u55 55) 56)⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,Z1239,(R u43 Z2065 43),(R Z3198 u61 61)⟩,⟨⟨(R Z614 u108 108),Z4067,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1432,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3524⟩,⟨Z783,Z1606,(R (R Z2615 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨Z159,Z3912,Z159,Z159⟩,(R Z1044 u23 23),(R u34 Z1917 34),Z2948⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R u34 Z2119 34),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z637,Z4106,Z637,Z637⟩,(R (R Z1471 u31 31) u61 61),Z2344,Z3585⟩,⟨Z810,(R u34 (R u1 Z1669 1) 34),(R u56 Z2654 56),Z3769⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3934,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R Z1982 u55 55),Z2990⟩,⟨⟨Z492,(R Z4022 u23 23),Z492,Z492⟩,(R u82 Z1334 82),(R u43 Z2179 43),Z3333⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1509,Z2435,Z3620⟩,⟨Z830,(R u43 Z1766 43),(R (R Z2724 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨Z315,Z3955,Z315,Z315⟩,Z1196,(R u56 Z2021 56),Z3086⟩,⟨⟨Z539,Z4044,Z539,Z539⟩,Z1400,(R u43 Z2232 43),Z3464⟩,⟨⟨Z729,Z4167,Z729,Z729⟩,Z1545,Z2499,Z3684⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1828 98),(R u56 Z2767 56),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3861,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z940 u23 23),Z1852,Z2787⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R u56 Z1202 56),Z2039,(R Z3094 u59 59)⟩,⟨⟨(R Z564 u107 107),Z4050,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1407,Z2242,Z3491⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1583 95) 127),(R (R Z2537 u97 97) u114 114),Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z983 18),Z1893,Z2912⟩,⟨⟨Z400,(R Z3981 u23 23),Z400,Z400⟩,Z1251,(R u43 Z2080 43),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1439,(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z788,(R Z1628 u31 31),Z2624,Z3746⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4008,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u63 Z3274 63)⟩,⟨⟨Z646,Z4113,Z646,Z646⟩,Z1479,Z2355,Z3596⟩,⟨Z815,(R u98 Z1736 98),Z2671,Z3786⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z2997⟩,⟨⟨(R u43 Z516 43),(R Z4029 u23 23),(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2192 43),Z3385⟩,⟨⟨Z700,Z4147,Z700,Z700⟩,Z1515,Z2456,Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R (R Z2748 u119 119) u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,Z1866,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z336,Z3965,Z336,Z336⟩,Z1214,Z2046,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z588,Z4057,Z588,Z588⟩,Z1414,Z2281,Z3498⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2557 18) 34),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3900 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R Z1901 u97 97),Z2932⟩,⟨⟨Z404,Z3985,Z404,Z404⟩,Z1265,Z2097,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z625,Z4085,Z625,Z625⟩,Z1447,Z2333,Z3564⟩,⟨Z793,(R u95 Z1635 95),(R (R Z2642 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1071,(R Z1955 u110 110),Z2969⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3321⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,Z1490,(R u63 Z2392 63),Z3613⟩,⟨Z819,(R u43 Z1751 43),(R (R Z2696 u114 114) u120 120),Z3799⟩⟩,⟨⟨⟨Z287,Z3945,Z287,Z287⟩,(R u82 Z1121 82),Z2011,Z3004⟩,⟨⟨Z524,Z4034,Z524,Z524⟩,(R u95 Z1368 95),(R u43 Z2224 43),Z3445⟩,⟨⟨(R Z720 u110 110),Z4155,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1530,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3651⟩,⟨(R u18 Z890 18),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨Z88,Z3877,Z88,Z88⟩,Z964,Z1874,(R u56 Z2872 56)⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,(R Z1234 u120 120),(R Z2060 u120 120),Z3177⟩,⟨⟨Z605,Z4063,Z605,Z605⟩,Z1427,(R Z2300 u61 61),Z3506⟩,⟨Z780,(R u127 (R u95 Z1598 95) 127),Z2597,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),Z3993,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R (R Z2114 u97 97) u107 107),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,(R Z1468 u31 31),Z2341,Z3578⟩,⟨Z804,(R u34 (R u1 Z1663 1) 34),Z2647,Z3763⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z1965,Z2978⟩,⟨⟨Z469,(R Z4018 u23 23),Z469,Z469⟩,(R u82 Z1325 82),(R u43 Z2174 43),Z3327⟩,⟨⟨Z663,Z4133,Z663,Z663⟩,Z1503,(R u63 (R u43 Z2399 43) 63),Z3617⟩,⟨Z823,(R u43 Z1763 43),Z2707,Z3809⟩⟩,⟨⟨⟨Z302,Z3951,Z302,Z302⟩,(R u95 Z1172 95),(R u56 Z2017 56),(R Z3017 u114 114)⟩,⟨⟨(R u43 Z530 43),Z4040,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1395,(R u43 Z2229 43),Z3460⟩,⟨⟨Z724,Z4161,Z724,Z724⟩,Z1540,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3680⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R u56 Z2757 56),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),Z1881,(R u56 (R Z2881 u55 55) 56)⟩,⟨⟨Z380,Z3976,Z380,Z380⟩,Z1241,(R u43 Z2067 43),(R Z3199 u61 61)⟩,⟨⟨(R Z615 u108 108),Z4069,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1433,(R (R Z2324 u110 110) u111 111),Z3525⟩,⟨Z784,Z1617,(R (R Z2616 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R Z1046 u23 23),(R u34 Z1918 34),Z2958⟩,⟨⟨(R u1 Z423 1),Z4000,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨⟨Z638,Z4108,Z638,Z638⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3589⟩,⟨Z811,(R u34 Z1719 34),Z2655,Z3771⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3935,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),(R Z1983 u55 55),Z2991⟩,⟨⟨Z497,(R Z4024 u23 23),Z497,Z497⟩,Z1341,(R u43 Z2181 43),Z3335⟩,⟨⟨Z674,Z4139,Z674,Z674⟩,Z1510,Z2446,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,(R (R Z2726 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨Z318,Z3956,Z318,Z318⟩,(R u56 Z1197 56),(R u56 Z2025 56),Z3087⟩,⟨⟨Z543,Z4045,Z543,Z543⟩,Z1401,(R u43 Z2233 43),Z3465⟩,⟨Z735,Z1546,Z2511,Z3686⟩,⟨Z917,(R u98 Z1829 98),(R u56 Z2768 56),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,Z1854,Z2788⟩,⟨⟨Z332,Z3962,Z332,Z332⟩,(R Z1203 u23 23),Z2041,(R Z3096 u59 59)⟩,⟨⟨Z565,Z4053,Z565,Z565⟩,Z1410,Z2243,Z3493⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1586 95) 127),(R (R Z2538 u97 97) u114 114),Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z985 18),Z1894,Z2920⟩,⟨⟨Z401,(R Z3982 u23 23),Z401,Z401⟩,Z1254,Z2083,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z620,Z4076,Z620,Z620⟩,Z1440,Z2330,Z3559⟩,⟨Z789,(R Z1629 u31 31),Z2630,Z3749⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,(R u98 Z1938 98),Z2965⟩,⟨⟨(R u65 Z443 65),Z4011,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),(R u34 Z2137 34),Z3317⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R u95 Z1484 95),(R u63 Z2385 63),Z3601⟩,⟨Z816,(R u98 Z1739 98),Z2681,Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3941,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2998⟩,⟨⟨Z518,(R Z4031 u23 23),Z518,Z518⟩,(R (R Z1364 u31 31) u59 59),(R (R u43 Z2193 43) u59 59),Z3432⟩,⟨⟨Z714,Z4149,Z714,Z714⟩,Z1516,Z2458,Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1794 u97 97) u107 107),(R Z2749 u119 119),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,Z961,Z1867,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z341,Z3966,Z341,Z341⟩,Z1216,Z2052,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,Z1415,Z2285,Z3500⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2560 18) 34),Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,Z1268,Z2100,(R u63 Z3235 63)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1452,Z2335,Z3572⟩,⟨Z794,(R u95 Z1638 95),(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z1958,Z2971⟩,⟨⟨(R u65 Z450 65),Z4015,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R (R Z2166 u108 108) u110 110),Z3323⟩,⟨⟨Z657,Z4130,Z657,Z657⟩,Z1500,(R u63 (R u43 Z2394 43) 63),Z3614⟩,⟨Z820,Z1752,(R (R Z2699 u114 114) u120 120),Z3800⟩⟩,⟨⟨⟨Z288,Z3946,Z288,Z288⟩,Z1126,Z2013,Z3007⟩,⟨⟨(R u43 Z525 43),Z4035,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u95 Z1372 95),(R u43 Z2226 43),Z3446⟩,⟨⟨(R Z721 u110 110),Z4156,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1535,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2753,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,Z1875,(R u56 Z2875 56)⟩,⟨⟨Z345,Z3972,Z345,Z345⟩,Z1235,(R Z2063 u120 120),Z3194⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,Z1429,(R Z2302 u61 61),Z3517⟩,⟨Z781,(R u127 (R u95 Z1599 95) 127),Z2598,Z3732⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,Z1032,(R u34 Z1911 34),Z2946⟩,⟨⟨(R u1 Z417 1),Z3997,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R (R Z2116 u97 97) u107 107),(R u63 Z3267 63)⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,(R (R Z1469 u31 31) u61 61),Z2342,Z3579⟩,⟨Z805,(R u34 (R u1 Z1666 1) 34),(R u56 Z2652 56),Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z1971,Z2981⟩,⟨⟨Z472,(R Z4019 u23 23),Z472,Z472⟩,(R u82 Z1329 82),(R u43 Z2175 43),Z3328⟩,⟨⟨Z664,Z4135,Z664,Z664⟩,Z1504,(R u63 (R u43 Z2401 43) 63),Z3618⟩,⟨Z824,(R u43 Z1764 43),(R (R Z2721 u55 55) u61 61),Z3813⟩⟩,⟨⟨⟨Z305,Z3952,Z305,Z305⟩,(R Z1178 u119 119),Z2018,Z3071⟩,⟨⟨(R u43 Z531 43),Z4041,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1398,(R u43 Z2230 43),Z3462⟩,⟨⟨Z725,Z4165,Z725,Z725⟩,Z1541,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3682⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2761,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),Z1886,(R u56 (R Z2883 u55 55) 56)⟩,⟨⟨Z383,Z3978,Z383,Z383⟩,Z1242,Z2070,(R Z3200 u61 61)⟩,⟨⟨(R Z616 u108 108),Z4070,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1436,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3546⟩,⟨Z785,Z1618,(R (R Z2619 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨Z176,Z3915,Z176,Z176⟩,Z1053,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4005,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R u63 Z3271 63)⟩,⟨⟨Z640,Z4109,Z640,Z640⟩,(R u95 Z1474 95),Z2348,Z3591⟩,⟨Z812,(R u34 Z1720 34),Z2656,Z3773⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3937,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1095 18),(R Z1984 u55 55),Z2992⟩,⟨⟨Z498,(R Z4025 u23 23),Z498,Z498⟩,Z1343,(R u43 Z2183 43),Z3337⟩,⟨⟨Z681,Z4140,Z681,Z681⟩,Z1512,Z2448,Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2732,Z3827⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3958,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u56 Z1198 56),(R u56 Z2028 56),Z3091⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,Z1403,Z2235,Z3467⟩,⟨(R Z747 u31 31),Z1547,Z2512,Z3688⟩,⟨Z926,(R u98 Z1837 98),(R u56 Z2769 56),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
