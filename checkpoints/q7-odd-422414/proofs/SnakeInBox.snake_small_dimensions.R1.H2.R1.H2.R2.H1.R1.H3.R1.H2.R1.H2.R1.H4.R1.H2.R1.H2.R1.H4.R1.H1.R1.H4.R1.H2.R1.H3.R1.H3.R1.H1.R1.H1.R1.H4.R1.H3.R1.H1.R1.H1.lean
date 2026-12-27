import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033909306) (lf 155655) (lf 155655)) (lf 12685025453) (lf 14295916693) (lf 3383707)) (node (node (lf 113811198697607) (lf 138554572243056) (lf 113811198697607) (lf 113811198697607)) (lf 1396146674501828630) (lf 1135030266232520916) (lf 3277139)) (node (lf 32437673615379) (lf 102266796621982) (lf 59930564976683) (lf 3383707)) (node (lf 352291) (lf 7315497035) (lf 68727329415221) (lf 113260301500446))) (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 15101255893) (lf 3522847)) (node (lf 5570256915) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 6862900449933387776138) (lf 1736904) (lf 62129722712109) (lf 15033565200)) (node (lf 1368103) (lf 114363102478478) (lf 1135043461982863540) (lf 13825064995))) (node (node (node (lf 1812062219) (lf 15034171482) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 1008923978503880856) (lf 3277107)) (node (lf 30238650343447) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3539307)) (node (lf 52229017165847) (lf 1035941177416278150) (lf 62129454063665) (lf 117657945423896)) (node (lf 3825606697) (lf 132505178546321) (lf 14020102025498824769596) (lf 16912769148))) (node (node (node (lf 94567664820362) (lf 15704342629) (lf 94567664820362) (lf 94567664820362)) (lf 4094074931) (lf 1810525) (lf 3408193)) (node (lf 118209782145159) (lf 8389107765) (lf 66527500754985) (lf 3342709)) (node (lf 18144022437905) (lf 58829979623499) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 129205167055019) (lf 133605361361107) (lf 8658034801) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 16443482325) (lf 3375385)) (node (lf 97317584773263) (lf 12282290327) (lf 6376087639) (lf 3424599)) (node (lf 50031738740763) (lf 1441184869865881632) (lf 1630362445917274154) (lf 3506559)) (node (lf 1400995) (lf 7315628109) (lf 112434676543674628493180980) (lf 10604027934))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 16711950551) (lf 3260709)) (node (lf 12013723795) (lf 136901614280857) (lf 128658297348258) (lf 3309923)) (node (lf 103914654638235) (lf 56630687899719) (lf 110016382146554406048989228) (lf 131951059927056)) (node (lf 10847144904496058220550) (lf 62127843434573) (lf 1693423836756607080) (lf 14631067738))) (node (node (node (lf 5033517067) (lf 131956025983066) (lf 5033517067) (lf 5033517067)) (lf 63225878437907) (lf 51133398278171) (lf 3424567)) (node (lf 30238650327059) (lf 12550824107) (lf 128108608413863) (lf 3285391)) (node (lf 10551960966121102983190) (lf 7047028807) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 12416524455) (lf 1080987069898621072) (lf 139104127525053) (lf 13825851470))) (node (node (node (lf 17043571204103) (lf 16912449637) (lf 17043571204103) (lf 17043571204103)) (lf 12416622771) (lf 12839352759550854397980) (lf 3547567)) (node (lf 7896026205551489900678) (lf 139100906021045) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 2214830105) (lf 58829979607051) (lf 134706483716275) (lf 126454307012636)) (node (lf 8633913990596238000266) (lf 120410953375891) (lf 3187075) (lf 15033876534)))) (node (node (node (node (lf 89070240874630) (lf 14362001475) (lf 89070240874630) (lf 89070240874630)) (lf 97318524477583) (lf 52232641470487) (lf 3293467)) (node (lf 7674638256168252850316) (lf 3825655833) (lf 6376054815) (lf 3359067)) (node (lf 120407060603027) (lf 1441222253261226016) (lf 129207851638955) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 12322848423588720623686) (lf 136905641320629) (lf 133051511095326))) (node (node (node (lf 84122371432583) (lf 15034138710) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 16711868569) (lf 3211559)) (node (lf 7748434236364146507923) (lf 1531963) (lf 860261) (lf 3457383)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 132507057873069) (lf 85772107743256)) (node (lf 127005338427527) (lf 123709085573321) (lf 16712114409) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 1835109) (lf 10403045515) (lf 10403045515)) (lf 133603213615283) (lf 12765570287955624935450) (lf 3359035)) (node (lf 47830836371463) (lf 4094124085) (lf 1044962122311188646) (lf 3482023)) (node (lf 88521357615247) (lf 15638012103) (lf 132506990739632) (lf 136349643374616)) (node (lf 15637815465) (lf 63228026200147) (lf 139104060407996) (lf 1425509))) (node (node (node (lf 9961593089371192508422) (lf 136354877866086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685090997) (lf 123709890977949) (lf 3293509)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 136904835915977) (lf 3187075)) (node (lf 123705863954585) (lf 120410416439435) (lf 134156727763122) (lf 136349911810076)) (node (lf 7315234859) (lf 1089988771796639890) (lf 3285391) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 12617996332616565440534) (lf 3408159)) (node (lf 1812111379) (lf 3825639449) (lf 15101206689) (lf 3244381)) (node (lf 120407194820747) (lf 811075) (lf 129207784521898) (lf 102264245534736)) (node (lf 1417385) (lf 114912858300615) (lf 139104933028053) (lf 1425571))) (node (node (node (lf 900812294115631238) (lf 131955757547606) (lf 900812294115631238) (lf 900812294115631238)) (lf 797232803100295312) (lf 16711950537) (lf 3244331)) (node (lf 1237015) (lf 32439015923739) (lf 57731273482279) (lf 3359083)) (node (lf 1302559) (lf 118211393151111) (lf 138554371817644) (lf 100065759117336)) (node (lf 1384489) (lf 123709085573265) (lf 68727329366077) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 16242180210) (lf 13624369291) (lf 13624369291)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3522875)) (node (lf 118207768879251) (lf 68723570860085) (lf 66528037642343) (lf 3178869)) (node (lf 720663361889681550) (lf 1646729) (lf 1990771) (lf 11678220316)) (node (lf 10994520700901422022666) (lf 102157552558725185994768402) (lf 25636634718) (lf 16241770610))) (node (node (node (lf 113810124972175) (lf 136355146301546) (lf 113810124972175) (lf 113810124972175)) (lf 31339772796967) (lf 139103322218709) (lf 3457359)) (node (lf 32437539397651) (lf 1532063) (lf 1117020816129196200) (lf 3416479)) (node (lf 123705863938193) (lf 128656686538890) (lf 68727597867123) (lf 11678236702)) (node (lf 7315365933) (lf 7852499029) (lf 3449251) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686285) (lf 1810645) (lf 3211535)) (node (node (lf 113811198828687) (lf 136355683172466) (lf 113811198828687) (lf 113811198828687)) (lf 1396146674501730326) (lf 1008927827197329564) (lf 3342675)) (node (lf 50029859659795) (lf 4094107697) (lf 58830516477995) (lf 3408255)) (node (lf 417827) (lf 5167996941) (lf 68727597867093) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 16711868629) (lf 3178789)) (node (lf 5570453523) (lf 136901614297269) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 1286173) (lf 1630279) (lf 68726792478765) (lf 9664503824)) (node (lf 56628540153895) (lf 114363102445710) (lf 1117027414004367540) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 1117010369560772760) (lf 3309875)) (node (lf 47830836387863) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3178861)) (node (lf 17044242358287) (lf 1035945575462789254) (lf 13577380161132188991568) (lf 119856968712216)) (node (lf 7046832169) (lf 132506252353681) (lf 14020102025498287898684) (lf 12215238710))) (node (node (node (lf 94568470126730) (lf 16107044965) (lf 94568470126730) (lf 94568470126730)) (lf 7852171315) (lf 68725718605909) (lf 3440961)) (node (lf 6715326495144419672198) (lf 8389107757) (lf 66528037642313) (lf 3252619)) (node (lf 2214846489) (lf 58829979639883) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 129204361715851) (lf 120410819158163) (lf 1056889) (lf 113261912113206)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 14832803989) (lf 3522841)) (node (lf 6493974569610265067656) (lf 1515577) (lf 6376087631) (lf 3473751)) (node (lf 85232590831888008332066826) (lf 1441222253529727024) (lf 1630361895557480490) (lf 3539327)) (node (lf 1466531) (lf 1695823) (lf 112434676557187076642734132) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 97318524526737) (lf 15101255833) (lf 3309861)) (node (lf 12013756563) (lf 136901614182553) (lf 133056343859362) (lf 3342691)) (node (lf 86322065875085) (lf 56630687948871) (lf 110016824868412175078228012) (lf 133050571571216)) (node (lf 127005338443943) (lf 62127843434569) (lf 13872528070710125199416) (lf 1835043))) (node (node (node (lf 10403029131) (lf 133055537627226) (lf 10403029131) (lf 10403029131)) (lf 92487031301390908245950482) (lf 50033349713947) (lf 3473719)) (node (lf 47830836371475) (lf 12550824091) (lf 127008828350631) (lf 3375473)) (node (lf 10551960966121102983182) (lf 7047094345) (lf 132507057856721) (lf 128653061865496)) (node (lf 15637749927) (lf 1728595) (lf 139104597410012) (lf 14362722390))) (node (node (node (lf 43432789811215) (lf 128658296356966) (lf 43432789811215) (lf 43432789811215)) (lf 12685058227) (lf 12839492372788570325020) (lf 3178821)) (node (lf 1253401) (lf 139100906021037) (lf 136905372803303) (lf 3449251)) (node (lf 2214830097) (lf 99739700883462732043010058) (lf 134706483585203) (lf 128653330300956)) (node (lf 1417261) (lf 133605092909203) (lf 3195139) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 1835075) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 1540282755446358086) (lf 3391773)) (node (lf 7674638256168252850312) (lf 8120639543) (lf 6375989279) (lf 3391835)) (node (lf 120407060603019) (lf 581699) (lf 129758144512202) (lf 9663963152)) (node (lf 1384611) (lf 12322848423588720623630) (lf 139104664576213) (lf 136350046027806))) (node (node (node (lf 92918464454791) (lf 14362124374) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 16711950549) (lf 3309863)) (node (lf 15944596496403) (lf 33539064487979) (lf 893029) (lf 3178857)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 139104127639725) (lf 86871619387416)) (node (lf 127005875298439) (lf 132505178595529) (lf 136905574121656) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 15436873830) (lf 11476787339) (lf 11476787339)) (lf 133602810945683) (lf 12765570287405265141786) (lf 3391803)) (node (lf 47832447049751) (lf 4094124077) (lf 127558852591782) (lf 3359091)) (node (lf 10805829787) (lf 1712329) (lf 132506990543024) (lf 138548666662936)) (node (lf 1400875) (lf 63228026216531) (lf 1139544861982818492) (lf 15436464230))) (node (node (node (lf 113809185431691) (lf 138553901154406) (lf 113809185431691) (lf 113809185431691)) (lf 16443220149) (lf 139103053766869) (lf 3342661)) (node (lf 1269787) (lf 851282596235411612) (lf 136904835915945) (lf 3219847)) (node (lf 123705863954577) (lf 129206509461643) (lf 1099011914909499570) (lf 138548935098396)) (node (lf 4094042157) (lf 1744981) (lf 3293443) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 14430134471) (lf 3440927)) (node (lf 3422740499) (lf 8120639541) (lf 123709823778976) (lf 3277149)) (node (lf 120409073901723) (lf 630857) (lf 1941613) (lf 113259361976336)) (node (lf 1482921) (lf 114912858300559) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 133055269191766) (lf 900812294652502150) (lf 900812294652502150)) (lf 1466419) (lf 15101141145) (lf 3309867)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 57731273252903) (lf 3391851)) (node (lf 18144022454295) (lf 127007486173319) (lf 138554573168812) (lf 102264782405656)) (node (lf 3288670247) (lf 132505178595473) (lf 68727329235005) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 16644833400) (lf 13624500363) (lf 13624500363)) (lf 8929061901273753084066) (lf 120960977617050) (lf 3277117)) (node (lf 118207768879239) (lf 68723570860077) (lf 62129454243913) (lf 3228021)) (node (lf 1318945) (lf 1663051) (lf 64329148555347) (lf 100066027552796)) (node (lf 10994736873683535806474) (lf 102158438002440724053245970) (lf 8658067577) (lf 16644423800))) (node (node (node (lf 113811198713999) (lf 138554169589866) (lf 113811198713999) (lf 113811198713999)) (lf 31339772796951) (lf 123709890928797) (lf 3490127)) (node (lf 50029725442067) (lf 1499311) (lf 1117024664621220008) (lf 3441021)) (node (lf 123705863905425) (lf 128657491845258) (lf 66528306159701) (lf 100066161770526)) (node (lf 11879686315) (lf 1745107) (lf 3482023) (lf 113262180548666))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 2007253) (lf 3244303)) (node (node (lf 6420178585566483398790) (lf 138554706460786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1396146124410372118) (lf 1135028616763703452) (lf 3359063)) (node (lf 32437673615371) (lf 4094107681) (lf 1630362445917470794) (lf 3441023)) (node (lf 811043) (lf 6241787981) (lf 68727597867061) (lf 119857371365406))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 7583703081) (lf 14430150809) (lf 3195173)) (node (lf 12013707411) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3228003)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 68727060930637) (lf 126453501706256)) (node (lf 56628540137479) (lf 113813011087502) (lf 1135043461982617780) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 1794139) (lf 3359031)) (node (lf 47830433718279) (lf 12685107379) (lf 128108608643271) (lf 3244397)) (node (lf 52228882915351) (lf 1646665) (lf 13577380161132188991536) (lf 15033630744)) (node (lf 7046897705) (lf 1008921229322158224) (lf 139104664527069) (lf 12483674170))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 68725718605901) (lf 3473729)) (node (lf 7896026205551489900690) (lf 8389107741) (lf 66528037642281) (lf 3375481)) (node (lf 2214846481) (lf 50033081278475) (lf 1666395641519685682) (lf 15033663516)) (node (lf 6862972516324592599178) (lf 133604958691475) (lf 1056881) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 11879702699) (lf 1761367) (lf 3244315)) (node (lf 7674566190327676371080) (lf 3825655861) (lf 6376087583) (lf 3490135)) (node (lf 85232590957988797898440714) (lf 1441222253529727008) (lf 130307900334283) (lf 83572547584016)) (node (lf 1859747) (lf 44535523106831) (lf 139104933028083) (lf 128653464518686))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 16711868617) (lf 3326245)) (node (lf 14161240211) (lf 833265998702641304) (lf 133056612294818) (lf 3359079)) (node (lf 103914386186381) (lf 47834057990151) (lf 110016824881924623227781164) (lf 136349106503696)) (node (lf 127005875314855) (lf 62127843434513) (lf 1693423836756607032) (lf 1835171))) (node (node (node (lf 11476770955) (lf 136354072559706) (lf 11476770955) (lf 11476770955)) (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3506487)) (node (lf 47832446984211) (lf 846779546229620890) (lf 127558852821190) (lf 3408241)) (node (lf 10551960966121102950414) (lf 14027399367) (lf 132507057660081) (lf 131951596797976)) (node (lf 12416589993) (lf 50033618231379) (lf 139104597409980) (lf 14631157850))) (node (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 123709890978005) (lf 3227973)) (node (lf 10330428900450345598996) (lf 139100906021021) (lf 132506789404873) (lf 3473785)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 134156727894226) (lf 131951865233436)) (node (lf 3288703019) (lf 133605361344659) (lf 3227907) (lf 126456051843126)))) (node (node (node (node (lf 1006706695) (lf 16107044931) (lf 1006706695) (lf 1006706695)) (lf 11745452199) (lf 1540282755446358038) (lf 3490077)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 15101305041) (lf 3440987)) (node (lf 120409073885339) (lf 614467) (lf 129758144512170) (lf 11678122000)) (node (lf 1417379) (lf 12322848423588720590862) (lf 139104664576181) (lf 138549069316126))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 15101239449) (lf 3326247)) (node (lf 46731190542357) (lf 33539064487963) (lf 958565) (lf 3260777)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 139104396091565) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 114912858284177) (lf 2072701) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 15705309290) (lf 13624270987) (lf 13624270987)) (lf 133603213631667) (lf 121510733439179) (lf 3440955)) (node (lf 47832446984199) (lf 4094124061) (lf 127008761233574) (lf 3391859)) (node (lf 10805829775) (lf 15638077641) (lf 132506722107568) (lf 86871887822876)) (node (lf 58827831877675) (lf 50033618214931) (lf 1139544861982818492) (lf 15704899690))) (node (node (node (lf 96216999387271) (lf 131957099724906) (lf 96216999387271) (lf 96216999387271)) (lf 16443154581) (lf 121510733455517) (lf 3244363)) (node (lf 32437673631771) (lf 1532087) (lf 136905372803273) (lf 3375485)) (node (lf 88521223381137) (lf 129207314768011) (lf 133605831098546) (lf 10603487262)) (node (lf 3288702989) (lf 6241820755) (lf 3326211) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14430036119) (lf 3473695)) (node (lf 5570224147) (lf 8120639529) (lf 1859683) (lf 3342685)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 68727060930667) (lf 117657408552976)) (node (lf 1482925) (lf 114912858267791) (lf 139104664330421) (lf 12482723875))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 16711950489) (lf 3211569)) (node (lf 47830433718291) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3441003)) (node (lf 18144022454287) (lf 127008023044231) (lf 1974385) (lf 10201096216)) (node (lf 3825541159) (lf 132506252353737) (lf 14020102025498824900700) (lf 16644333688))) (node (node (node (lf 86321394720907) (lf 16913268860) (lf 86321394720907) (lf 86321394720907)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3350935)) (node (lf 118209782145171) (lf 68723570860061) (lf 62129454243881) (lf 3277173)) (node (lf 18144022470681) (lf 50033081294923) (lf 64329148555315) (lf 102265050841116)) (node (lf 129204361732267) (lf 120410953392339) (lf 8658067569) (lf 16912859260))) (node (node (node (lf 113811198697611) (lf 133057014022256) (lf 113811198697611) (lf 113811198697611)) (lf 30239992635415) (lf 139103322218653) (lf 3342673)) (node (lf 32437539397643) (lf 1499295) (lf 1925227) (lf 3539325)) (node (lf 725166411895472272) (lf 5436448843) (lf 66528306159669) (lf 102265185058846)) (node (lf 12684992683) (lf 14832804051) (lf 3514795) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 1745045) (lf 3211543)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 12416639155) (lf 1135030266232471708) (lf 3408215)) (node (lf 50029859659787) (lf 3825606689) (lf 1630362445917470762) (lf 3473791)) (node (lf 1368227) (lf 7315529805) (lf 112434528969722038816768052) (lf 15033679902))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 15101255881) (lf 3227941)) (node (lf 10403111059) (lf 136901614297257) (lf 133606435250403) (lf 3260771)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 68727060930605) (lf 128652524994576)) (node (lf 10846928731713944436742) (lf 1712209) (lf 2039929) (lf 14630469667))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 51133398278219) (lf 3408183)) (node (lf 47832447000599) (lf 12685107355) (lf 128108608643239) (lf 3342701)) (node (lf 10551681742394114621454) (lf 5436416071) (lf 13577380161132188794928) (lf 10201374744)) (node (lf 11879653543) (lf 1080978823360086160) (lf 139104664395965) (lf 1425475))) (node (node (node (lf 17043571204107) (lf 16643981413) (lf 17043571204107) (lf 17043571204107)) (lf 7852236853) (lf 68725718605853) (lf 3522881)) (node (lf 7896026202252887867526) (lf 95509714816837451367415836) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 18143888220177) (lf 58829174300683) (lf 1666395090623021106) (lf 10469810204)) (node (lf 8633913991695816810658) (lf 133605361377491) (lf 3162371) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 52232641470535) (lf 3277083)) (node (lf 7674638247921714299016) (lf 3825655849) (lf 6376054863) (lf 3539287)) (node (lf 120407194837147) (lf 1441222253529661472) (lf 130307900137643) (lf 85771570872336)) (node (lf 368681) (lf 43435743043599) (lf 136905641320661) (lf 131951999451166))) (node (node (node (lf 7305658333200028598407) (lf 119861129461846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 14430052505) (lf 3162407)) (node (lf 14161436819) (lf 1116994424628740264) (lf 827491) (lf 3424615)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 139104396091627) (lf 138548129792016)) (node (lf 127005875364007) (lf 12396716465226405969936) (lf 1693423836756508728) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 138553095848026) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 12765570287955625000986) (lf 3522871)) (node (lf 30238650327047) (lf 1548349) (lf 127558852821158) (lf 3457393)) (node (lf 10551960965571011592206) (lf 1646791) (lf 132506990739664) (lf 133051108442136)) (node (lf 11879653513) (lf 63227757764691) (lf 139104597278908) (lf 1835182))) (node (node (node (lf 43432789794823) (lf 133056342933606) (lf 43432789794823) (lf 43432789794823)) (lf 16443154611) (lf 139103322218715) (lf 3260741)) (node (lf 10330428900450345598984) (lf 139100905971869) (lf 132506789404841) (lf 3539321)) (node (lf 123705863954589) (lf 129207314800843) (lf 134156727894194) (lf 133051376877596)) (node (lf 4094009387) (lf 981902380739747986) (lf 3260675) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 16241279043) (lf 1543626759) (lf 1543626759)) (lf 11745452175) (lf 1540282755446259734) (lf 3359007)) (node (lf 1204243) (lf 66524279136281) (lf 15101304993) (lf 3490139)) (node (lf 120407194820755) (lf 680003) (lf 129758144315562) (lf 100065222246416)) (node (lf 1482915) (lf 12322848423038629232654) (lf 134706483601589) (lf 1425443))) (node (node (node (lf 110511187435657) (lf 128657222615126) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 16711852185) (lf 3162411)) (node (lf 86321931657363) (lf 33539064422427) (lf 1892455) (lf 3342697)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 131957302050988) (lf 11678187544)) (node (lf 8486322021408760414342) (lf 132506252353743) (lf 68727329366109) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 16107962480) (lf 11476885643) (lf 11476885643)) (lf 133602945163411) (lf 120960977617098) (lf 3506491)) (node (lf 84023517546404981246148614) (lf 8389107771) (lf 1908841) (lf 3424627)) (node (lf 10671579279) (lf 1908937) (lf 1085497268139327664) (lf 10469269532)) (node (lf 58827831861259) (lf 63227757748243) (lf 1056863) (lf 16107552880))) (node (node (node (lf 113809185431687) (lf 133056611369066) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 139103053766813) (lf 3342667)) (node (lf 50029859676187) (lf 1532079) (lf 136905372803241) (lf 3391869)) (node (lf 123705863938201) (lf 119860593516682) (lf 2007157) (lf 10940039198)) (node (lf 7315267629) (lf 7852433491) (lf 3350935) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 15034073166) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 118211594469526) (lf 3490079)) (node (lf 3422773267) (lf 8120639513) (lf 63229100089443) (lf 3318163)) (node (lf 120409073868939) (lf 1745097) (lf 62129722712141) (lf 119856431841296)) (node (lf 98967590600866) (lf 114363102478534) (lf 1135043461982863572) (lf 12483584058))) (node (node (node (lf 1006739467) (lf 138552827412566) (lf 1006739467) (lf 1006739467)) (lf 63225610018867) (lf 16711753881) (lf 3162419)) (node (lf 17044108140551) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3457387)) (node (lf 18144022421519) (lf 963883583378350214) (lf 62129722695729) (lf 113259898847256)) (node (lf 7046766631) (lf 123709085524113) (lf 14020102025498824900668) (lf 16912449571))) (node (node (node (lf 95118293082253) (lf 15435874405) (lf 95118293082253) (lf 95118293082253)) (lf 3825639475) (lf 120410617757850) (lf 3375425)) (node (lf 118209782210711) (lf 4094074909) (lf 66527500755017) (lf 3309941)) (node (lf 2214846493) (lf 58829174317131) (lf 64329148424243) (lf 113260167282716)) (node (lf 129204227498123) (lf 133605092925651) (lf 1056893) (lf 102266795671606))) (node (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (lf 1396146674501828646) (lf 139103053717661) (lf 3162451)) (node (lf 50031738724379) (lf 1433759) (lf 59930565173291) (lf 3359103)) (node (lf 319523) (lf 6241755211) (lf 68727329415253) (lf 10603749406)) (node (lf 15906218155) (lf 16443416787) (lf 3547567) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa444c2270e29 0xc82445c17f030a 0xd341d0488d86a6 0x1c04356488f874a) (w 0x185e38086168d5b 0x136442d48918cbe 0x1c0432f489390a6 0x225e0848148912b)) (q (w 0x1ba2333c5ff0ccd 0x226e33188998dd6 0x200244ec2270621 0x129c266489f8212) (w 0x10be21783209143 0x1762451c4d90b51 0x229e2fe88a58e12 0x22ae0a688a98c3e))) (q (q (w 0x22b630086ff0bb1 0x1c0437248af8dca 0x17e437485ac9163 0x22ce35686e48dd3) (w 0x22d626c88a3097a 0x18aa328c7010ca1 0xc740c886710d3e 0x22e645785ac916f)) (q (w 0x130c45dc5fb0d61 0x22fe45788a2917b 0x115a458c8b10c89 0x72c27d48c186de) (w 0x231644683a29187 0xc82463c7010d95 0x17fc31043b5876a 0x232637186c48c43)))) (q (q (q (w 0x232e0c8852b0c4e 0xc7429588c90cd9 0x17642ff870a8a57 0x233616a876c9193) (w 0x1d8a467c3230745 0x1df2468c30d05aa 0x52a0f0c77903c2 0x12343c348d38212)) (q (w 0x59439048d59082 0x23661dc83a291af 0x188c31fc6f10c7d 0x9fa125c1910496) (w 0xb5c18548db8526 0x161416c85be91bb 0x9a412c48df8bb6 0x7f40ff85cc91c3))) (q (q (w 0x2396328865e91c7 0x2232473c52f0a9d 0x23a622d849b07f6 0xc7434c86e30cd9) (w 0x6bc267466d88d2 0x23b62c6857091d7 0x42477c1770f0d 0x180437a48f18f4a)) (q (w 0x23d6368867891e7 0x192233dc6a10cf5 0x1be433045f98bf2 0x23de18786498dee) (w 0x4247cc4890f09 0x1a4247dc1110226 0x1be432946918e02 0x217247fc61911fb))))) (q (q (q (q (w 0x1ea400849018bbe 0x240e34886f48f53 0x42482c47710b9 0x1eb400847c18f82) (w 0x1e7e3cf80108f5b 0xe7a483c3b10641 0x1c142ec4909866e 0x10ec21a83208e0b)) (q (w 0x2326464864e9217 0x10ba486c4790641 0x124441f442f884a 0x124440d490f8f2a) (w 0x123c3c149118f02 0x1912488c9110926 0x22c414149138e02 0x245e44d85ac922b))) (q (q (w 0xa0c48cc9130cbd 0x24762fe864c9237 0x11bc48fc88d0935 0x1a2637586889243) (w 0x249620b89238c36 0x1b94493c7010d09 0x24ae2fc861a9253 0x24b63f282931079)) (q (w 0x187a497c6f90ded 0x225434245fd8bfa 0x1fa4149885a8c3f 0x9342f886408d0b) (w 0x1e940cf45f18c52 0x1e96335831c8c83 0x17de0c885f70c59 0x1e1a316c37108b9)))) (q (q (q (w 0x16342b749318922 0x24d625385149267 0x1a4a49bc3bd1219 0x24ee34389398df2) (w 0x20f249ec5e30f25 0xedc440493f8bc6 0x23d430e4941905a 0x13ac41a461d872a)) (q (w 0x178442d49439072 0x251e2f1885a928b 0x25260d584ef09a5 0x252e3bc84910f95) (w 0xe8c1cf80550109 0x2536492814c810b 0x20ba47cc8f90f05 0x23e647c8491091a))) (q (q (w 0x21124a7c37108ad 0xb543b9495187a6 0x225437f495385ae 0x1da244ac5d9061e) (w 0x202a4aac80505aa 0x1f724abc76f05aa 0x13024acc75905ca 0x124441e495b89b2)) (q (w 0x24c4418495d8f26 0x258624f878c92bf 0x127c42a49638f22 0x15524b3c85912cb) (w 0x13e20e3c1c70396 0x25a62a9855106aa 0x215a384c6a10e11 0xd5c2aa4945928a)))))) (q (q (q (q (q (w 0xd4c1e4496b86a6 0x17ec36743c98746 0x25be38086b892db 0xcec1d149718dca) (w 0x1b5e37586d692e7 0x1b4a35cc8c70d71 0x73411c48c78e02 0x1704324830c92eb)) (q (w 0x25e64b786f492ef 0xc824bdc8c70d95 0x1be4323497d87ba 0x23cc369497f8daa) (w 0x260637285ae91e7 0xafa4c1c92f0dcd 0x261e186898591ca 0x188c4c4c6f10bcd))) (q (q (w 0x1e4a4c5c1910006 0x1be436a498d8af2 0x158c4bf82808dab 0x180437285ac92ff) (w 0x16b24c7c5d70da6 0x159420882811162 0xe2208c5d7131e 0xa4c43c403986b2)) (q (w 0x26364c68794931f 0x179e2f485e70005 0xa022f4c34d0685 0x1b9411d86010c8a) (w 0x1b3649786cc8c8b 0x264614188b10b5d 0x17a61d285e90741 0x264e14882930ea1)))) (q (q (q (w 0x25fa4cac2930f85 0xecc190497f848a 0x17fe2ff8658932f 0x12aa32cc5790b81) (w 0x194437a44ab831a 0x266e28d85be9333 0x15442a983550789 0x14c02a8518933b)) (q (w 0x9142bc8410933f 0x268e14983109343 0x16ba4c0c4d91301 0x14bc28a49a589b2) (w 0x17ee2fd8664934f 0x26a640f84930f0d 0x261e2eb82d5130d 0xc442fdc5fb0d9d))) (q (q (w 0xb3c2e749ab8a8e 0x14bc2e549ad8aee 0x26c61228986935f 0x115c4d9c4730641) (w 0x26de20285a2936b 0xc344dcc9190501 0x19fc37886229377 0x15dc2e749bd8322)) (q (w 0x270608e845a937f 0x172a35fc6d10d7d 0xafa4e1c5d104e6 0x146c2e549c5848a) (w 0x1aee37c86ba938f 0xecc1d149c98c8e 0x27362a685369397 0xaf24e7c49f0a15))))) (q (q (q (q (w 0x13b42a749d18bfe 0x275620485d093a7 0x19fe33586f10cfd 0x241a4ebc4d70979) (w 0xdbc22f49d988da 0x277626b85ae93b7 0x1f5a44ec5d71139 0x175c4d249df9112)) (q (w 0x278628e85c2934b 0xd024f1c3310745 0xc821a0c41f069e 0xf9c22f49e587f6) (w 0x27a628e854693cf 0xe92357c6eb0d5d 0x1441d046eb866e 0xac016841e93d7))) (q (q (w 0x27be201832093db 0xcbc1cf49f186a6 0x154c0e884f893e7 0x101419049f58a9e) (w 0x1084213832093ef 0x27ee19c841e93f3 0xc844fec40308b5 0x280621c832093ff)) (q (w 0x1582501c34f0641 0x1b4e24f86010da6 0xc82502c3fd0641 0x27c422e4a0788da) (w 0x282e35f85089413 0x170a506c3b7073d 0x151a507c6010dea 0x19aa300c6010d96)))) (q (q (q (w 0x19ae18e80031312 0x262611e82431315 0x171e2e382730b49 0xc820c9c1930021) (w 0xd4c24d4a11877a 0x285616785d09427 0x20da50bc4050b95 0x1c6a50cc825091e)) (q (w 0x1f2a50dc71d091e 0x209a50ec7c9091e 0xafa50fc839091e 0x12243e64a218bfe) (w 0x10242b64a238f96 0x289e1b7839e944b 0x107a514c46f0b9d 0x24641884a2b869e))) (q (q (w 0x1f6c4ca8a2d8502 0x17c40c84a2f8f86 0x82428685368be3 0x28c62e785cb0ada) (w 0x28ce24880c30291 0x52a51ac6f90c31 0xb5c0b282bf11fe 0x28e62bc88b8946f)) (q (w 0x113451dc9390e05 0xd943354a3d8bb2 0x129c2b64a3f86ba 0x115c02c83789483) (w 0x24ac0a64a4388b6 0xb941864a458502 0x245c1864a478bbe 0xae42b349178bc6))))))) (q (q (q (q (q (q (w 0x147428242b98a16 0x292e27585549493 0x114444b8a350d25 0xf3433546938212) (w 0x1c1c2ec4a3587aa 0x1ac4527c6d1149b 0x87426b85548d63 0x294614f83110b5e)) (q (w 0x1142500c4331401 0x14e2529c36301ee 0x29562aa854f040a 0x522453c8a70d2d) (w 0xcdc20f4a5781ea 0x27ae02c89ea94b3 0x15c252dc7030bb1 0x23241404a5d8476))) (q (q (w 0x247648e868c9193 0x52252ec57714b9 0x24ac1404a5f9152 0x1f72531c14914c3) (w 0x1ac4554a658a5e 0x176c53287d694cf 0x248c0a64a658bc2 0x24940a44a69882a)) (q (w 0x1764384868c924b 0x225a535c4170e13 0x1be452d4a6d9152 0x1c0a538c6f714df) (w 0xc7237bc6f70df2 0x1bd42df46738ce6 0x1ac425e47018e02 0x16ba358c7d709b2)))) (q (q (q (w 0x1f5c26c84bd1166 0x19242e147038fa6 0x22ce4fc87ce8c93 0x1f12539c4330f9d) (w 0x293c3674a7585ae 0x1364527c5430d9f 0x1f6c3e78a0d0fae 0xd0c1cf83a714e6)) (q (w 0x1f4c28d88b31446 0x29e6350868c94ef 0x283a53dc0d314d5 0x17643e286ff05ae) (w 0x170a507c77905f2 0x1c2a37bc5d90dee 0x283c22482d71442 0xbe420987c50bb2))) (q (q (w 0x14bc35087dd0d1a 0x1de44ca8703114a 0x15c424e823b14f6 0x146c3e184050ada) (w 0x1f4c3e4832b0916 0x1bfc16b87008893 0x1f7417a87c50bb2 0x122c28d85770b26)) (q (w 0x1f4a346c7cd0f92 0xb5c51046b18d62 0x17643bc870b0212 0x1c0e3ee870185fa) (w 0x9543e286b10a5e 0x15b42b8849d0476 0xcac24584490d1a 0x22cc3e58a730fb6))))) (q (q (q (q (w 0x1f4c3e68a770f92 0xb0c2ff870a8d1b 0x26642e14a738bb2 0x47c3e282dd057e) (w 0x3cc11d80ab0022 0x15c43cc88fb0eb2 0x118423984090fba 0x146c346845f08ae)) (q (w 0x23ee45f87d68d1b 0x15b24ccc2f90ef1 0x29f62868a77880a 0x19a4327468d8d1a) (w 0x31c14b88c88c9f 0x1c0638087c494ff 0x10142b8823b04aa 0x2a063e688b31446))) (q (q (w 0x2a0e1d08029073d 0x17644ef86010dfd 0xe9c1db83b90fae 0x1f6a300c51b1506) (w 0x1f3c30084490866 0x22cc3e58a231502 0xe92224c68d0f9a 0x18064fd8339004a)) (q (w 0x1de438581091441 0x1f1412c82fd0bb2 0x173c16782c504d6 0x1f3c11d8799121a) (w 0x1a342c98571000e 0x11243ee88b31446 0x115a224ca7d0f9a 0x112653e84490806)))) (q (q (q (w 0x112622484a714ed 0x1f6c346ca010f9d 0x1de2224c44914ca 0x2a0c1a146ff80f2) (w 0x11241904a21873e 0x299606981488893 0x1cda53ec7090825 0x27942244a8182f6)) (q (w 0x2a1626c84bc8893 0x6b627981ad099d 0xcfa543c3e10641 0x1334544c4cf005a) (w 0x2a3619d84d49517 0x230e26688c309a9 0xb04329ca6f0ca5 0x135401383a294df))) (q (q (w 0x16342e54a8f8676 0x2a4e4ac85c09523 0xc7254ac10908a1 0x9bc2d246718ce2) (w 0xc3254bc56d0aea 0x14aa54cc29f02d2 0x6fc274452b83ee 0xc720dfc4bd0986)) (q (w 0x1a8434b467f8cfe 0x2a6e08f845e8d2f 0xa024ccc9990f89 0x23ec3e94a9d81a6) (w 0x2a7e21087ce91f7 0xbd43804aa18642 0x1cdc380ca7f0f86 0x1f34551c7cf086a)))))) (q (q (q (q (q (w 0x1f2c2b8823b1182 0x100c2e587dd1542 0x1a343ed89f70892 0x2a8c3ed4aa58642) (w 0xe9c33c83909547 0x1ac438389f50da2 0x1f3422b835b0bb2 0x2a943e4832b1546)) (q (w 0x172c3ee8aa10f96 0x1f6c19084490806 0x15b424e87d30d1a 0x19e64fb85710476) (w 0x1b4607b80ff1331 0x962383c653057d 0x4840f282fd033a 0x117c16480570156))) (q (q (w 0x23041b784750a2e 0x2a8623985ca9333 0x2a8e3e784211439 0x288a552c169130d) (w 0x19e45518999153e 0x11243cc89f70ae2 0x16c1bb46798642 0x1f3a1bbc5150a26)) (q (w 0x1e6651188c108da 0x164c4ccc4790b95 0x176c3ee87cf153f 0xc8434687db0cf2) (w 0x28ec22744498892 0x28ee07f86798bb2 0x1ac2551c4030935 0xcac1c846b18656)))) (q (q (q (w 0x2a0654089de954f 0x11242538a770641 0x2aa6275854e8893 0x52a555c06b0295) (w 0x112230ec06b0c3a 0x6342544aad93ca 0x9760c5825c8953 0x12b20dac1870369)) (q (w 0x6240f244ad831a 0x79e0c481e683cb 0x6da0f4c18903d1 0x62c12d41b7830e) (w 0x9660c5825884b7 0x171a470c18b11c1 0x6040ed45c78812 0x228e2f088a283b7))) (q (q (w 0xdb22c4c4b50b11 0xc541b5436d862a 0x139e25884e686d7 0x162a274c4b109d1) (w 0x12d42c3458b896a 0x9360c1824c8b0f 0x14b20d3c17f034d 0x12cc294452d8966)) (q (w 0xf6618b83d88a53 0x7621edc31707b5 0x5fc0d441d98302 0x128e0c284a28353) (w 0x1292250c1850941 0x123444b44a5830a 0x22d62f088b4912f 0x28fa125c1830495))))) (q (q (q (q (w 0xc5c51a4315862a 0x1876249861c946b 0xa2f9c5f30005 0x17ac00145f58bea) (w 0x17b62f680028bd7 0x642001c5ef0005 0x18940c845ef8c46 0x189631381908c47)) (q (w 0x642313c6290321 0x19bc18e41918c56 0x176638585d8863b 0x1852309c6f90c25) (w 0x19a430546158d42 0x18a637886a28c17 0x18da315c6f10c5d 0x1bcc2f5462f8de2))) (q (q (w 0x188e37986228bd7 0x1b6a31bc6e30d49 0x1b8c2f646698dc6 0x189637186248bdb) (w 0x1ad2337c6c90d4d 0x1b2400146a18d92 0x189e36486268007 0x184218ec6c90639)) (q (w 0x1a7c2f946118d3e 0x19c634f86708be7 0x17d231ac65d0c69 0x61c00845f58cba) (w 0x65e0cb8010830f 0x420c6c18d0021 0x62c00841898312 0x6560ca80108317)))) (q (q (q (w 0x4232ec7770021 0x1ed4008469f8f72 0x463de80108d47 0x67a004c009033d) (w 0x3c0cf400d801a 0x67e18c84a2801f 0x1292250c3190941 0x12bc0cf43198632)) (q (w 0x128625784a0833f 0x237218cc4af0631 0x124453244a38bbe 0x1a4e2468692894b) (w 0x19e2352c49114f5 0xc8c1cf46a78da2 0x10640a183968d6b 0x24e434488f508a6))) (q (q (w 0x1b2652d8705149a 0x1f6a0d9c1b304b1 0xd8c55346db8bc6 0x1bc647e82be8dc7) (w 0x8140cc84f90aa9 0x15b227cc9f50a72 0x101455686f38952 0xc0c2d546f98642)) (q (w 0xc841fd86f88e17 0x34004818a8df3 0x1de40848a328eef 0x56c0bb816f0e6e) (w 0x1ee616a830c8f6b 0x15ba3dec29f148d 0xc4246ec3ef015e 0x22b432f4a3f853e)))))))) (q (q (q (q (q (q (q (w 0x1b3e367854694cb 0x1f0a15bc2b70a11 0x31c3bc8a7b85fa 0x229453c84150186) (w 0x17cc3214aa78e6e 0x2abe16b82be8c87 0x24a62d689290829 0xb54558c0f5057d)) (q (w 0x1bc637886189567 0x15d2512c3fd1449 0x114255ac56f07fe 0xd8c45286970da2) (w 0x2ade11385468da3 0xe7c55cc05506f5 0x26643814abb8746 0x95428287c50a36))) (q (q (w 0x29fc52687c30d7e 0x28043e587370fb6 0x15c411d8421086a 0x1f342028363093a) (w 0x100c3ea838b1486 0x1ed2381caad0642 0xbcc14f830d1122 0x14dc1db849b02b6)) (q (w 0xb14104826b0f8a 0x1f744cc85cf059e 0x1f2c39b87db0e02 0x100c21084351402) (w 0x1c0c3e48aad0642 0x2932380c5710476 0x1f543eb8a490d7e 0x1de451b87148f6b)))) (q (q (q (w 0xe8c0a9806500ee 0x3cc3da83b70936 0x4a40904a378f8a 0xedc12c849b05fa) (w 0x1f742e78a3104d6 0x2ac0c5833b146e 0x116c4a7835b0596 0x8ec38087cd08ae)) (q (w 0x2ab419084030ae2 0x1be438187c9093a 0xc8453b8321080a 0x1c0610485368df3) (w 0x26664cc87038b9e 0x1be619083fb0df1 0x288a518c15308b5 0x2a9251bc3e107be))) (q (q (w 0x3cc3ac87c5132a 0x43c17c82fd0476 0x1cdc3ed857108b6 0x28042028a231296) (w 0x1be451b8421086a 0x151a37cc3210806 0x26561d383b91112 0x114251bc2e30bed)) (q (w 0x119c07f85c31206 0x138c45b490385ba 0x119c5294a7789ca 0x2a9624e850494a7) (w 0x222414f83ad1355 0x5dc0bc87370e2a 0x299418849ab82b6 0x2af624e8574955b))))) (q (q (q (q (w 0x29d255fc1790935 0x226c2d74a7585ea 0x87426b83111583 0x134a561c5530a9e) (w 0x22da562c4d70342 0x147437b4ac783aa 0x295237bc7d50fae 0x14743674ac989d6)) (q (w 0xb5c08a87c48d9f 0x2b2e523830d0eb2 0x58c3ac810f0ef1 0xa7c5658acd82d2) (w 0xc8421986da9597 0x146c1bb46f98df2 0x24a60638928959f 0xc32353c3d30d4d))) (q (q (w 0x146c2a94ad194ca 0x141a183a295a7 0x2b5e1bd8ad580aa 0x22441864ad99442) (w 0x105430f831095b7 0x1cdc3bc829f0186 0x5e40bb816f1112 0x914531461f82b6)) (q (w 0xb9447b85c094c7 0x14ea47bc57908ce 0x1cda56ec51903fe 0x1bf40bd86670f7a) (w 0xb9447b85c11112 0x1ef60ad857908ce 0x28e247bc027030d 0x1042294adf853e)))) (q (q (q (w 0x17bc18a85e70726 0x138c3e480bd018a 0x265420a8221044a 0x29e42be830b0a86) (w 0x197c36589390cf6 0x22b452d88a51172 0xf4c3cb87c70fa2 0xb3c28d829f074e)) (q (w 0x2b7c3ee85cf0b96 0x1f5c4f783f30936 0x1f2c21a8737080a 0x1be43ec83210842) (w 0xa5c49443938fb6 0x173c1678ad09253 0x1ef43ee829f132b 0xf4c30f875902b6))) (q (q (w 0x1f2c39b83930fae 0xc842108435080a 0x1be43ec87db13de 0x30c0b08a688727) (w 0x245c53a87c282c3 0x187e14f85791252 0x187c4cac9950fb9 0x126c1e1871502da)) (q (w 0x1f2c39b83d3053e 0xc842108435080a 0x1be43ec87db13de 0x14bc1bb43938726) (w 0xc344d685ac8c3f 0x1a3c49386670dca 0x141435f868a94eb 0xd8c195849f0826)))))) (q (q (q (q (q (w 0x2b7c4ca4ae187a6 0x101439b8995853e 0xc841c9815b086a 0x1be43ec87db13de) (w 0x228c4b88a488727 0x233a4b8c579093e 0x299456548cf80ca 0x58603581609597)) (q (w 0x2b42454c8a91555 0x1f7451482cf159a 0x2b2e22d829f1596 0xfec21a84050e6e) (w 0x27bc19083930f9a 0x1ef43ac43938fb6 0xa7c4d88a7a8f7b 0x126c1dc871502ce))) (q (q (w 0x252c3ed86f90fb2 0x271c2824167943a 0x197c2bc896f0fba 0x261c18689170aba) (w 0x59c0ad829f05aa 0xd6c37c87d90fb6 0x43c3ea87c50eb2 0x1e6439b80f30236)) (q (w 0x252c50e845708b6 0xfec21a84051446 0x27bc19083930842 0x149c29288b6821f) (w 0xa7c0b68aac82cf 0x149606188aa8727 0x1664293c7030b95 0x1e66079845a8e07)))) (q (q (q (w 0xc824c3c5990b95 0x29ee08789c78866 0x2b361e5835b08ad 0x1522571c2d71129) (w 0x113a2fdc3110bf6 0x1cda572c0f708ce 0x56c0bb8889147e 0x2b9e13985d0947f)) (q (w 0x5dc38a81610e6d 0x9cc2d1416182f2 0x28fe0bc8a3e95d3 0x1cda575c4d70a9d) (w 0x2bb62158adf95be 0x1742577c3631479 0x2a92574c5cb15d2 0x19fc1ed4aa58a36))) (q (q (w 0x2bc623f83208cff 0x285a579c3cb0899 0x2ba65748af58806 0x16f257bcaf50641) (w 0x1b142944af98a3a 0x2bf627684cc95f7 0x12742b14aff866a 0x2c0e19a84cc9603)) (q (w 0x2c161a8834d0a9d 0x2c1e2a983550aa1 0x2a5a584c3570a9d 0x129c2894b0b894e) (w 0x16bc1328588961b 0x164c1ef856c8b13 0x16262c485a8961f 0x1332588c5950add))))) (q (q (q (q (w 0xf62589c561093a 0x28e2b185610146 0x150c2a483890a55 0xdfc282452b89b2) (w 0x17dc35b437f8712 0x2c5e2e2854e962b 0x1126585831f0891 0x13b4515828909a5)) (q (w 0x15e457c4289866a 0x2c6608989e695f3 0x2b762538add1619 0x2c6e26a8351099d) (w 0x239a575caeb0979 0xc4258ec35306ae 0x2b41f84b1f8cbe 0x10ec56f4b2188ba))) (q (q (w 0x1f3c08787cf0fb6 0x1f3a087c7dd0fb2 0x5843bc4adf94f6 0x284424d416182de) (w 0x2c961ab8a549647 0x1c14333889914a1 0x56c21d87370bb2 0xc7c3ed8b231422)) (q (w 0x2a02593c7cf0df2 0xb5c186830f053e 0x2a063e787db02b6 0x2ca6112829d0945) (w 0x17643338a811425 0x2c9e3e786f9164e 0x24bc2e1851b1611 0xc7c50882dd14b6)))) (q (q (q (w 0x11c43ac84610df2 0x1f743e7810f164e 0x1ac43e94b098f8a 0x160c59481668d63) (w 0x24bc2e185c10b0a 0x1f5c2ec8a5b0cce 0x11c43ac82dd1612 0x1f1c3e88b2708c2)) (q (w 0x1f143ee87db0f2e 0x1f3c08786f9068a 0x25ac10e8ae29613 0x1be418f8b2302b6) (w 0x2cae1a788a0964f 0x283a596c6f909da 0x1cdc2a780c30a36 0x1a2421d8357082e))) (q (q (w 0x2cb43e9832b0e0a 0x1f2c3ee8b2708c2 0x1be418f8a110f8a 0x2c92507c10f0f9e) (w 0x2c9e37c831f1422 0x283e50787cf021e 0x2b74224835b15e5 0x7ac0dd85f68893)) (q (w 0x146c29d88df0a8a 0xc6426086ab06ee 0x1ac419584d9093a 0x1f4427e84490fa6) (w 0x1f743ed838b0f2e 0x43c2ac87c50f96 0x1c143578b090f9a 0x25b452d892f1272))))))) (q (q (q (q (q (q (w 0x2bce50787d7149a 0xd8c28e82b708a1 0x1f7457987d50dee 0x24e458487cd0f8a) (w 0x283c3eb8a5b0d76 0xadc2308a12856f 0x283c2ec86671502 0x1f3c3e2810f0df2)) (q (w 0x11c454942b78fba 0x31c53546f788c2 0xcac20947c58656 0x1cdc3e287d2941f) (w 0x1be43e5843b165a 0x43c15b82f50f86 0x2c9c3e742b78f9e 0x2b2a15bc10f056e))) (q (q (w 0x23ec39b8b130796 0x1b5c21d834f06ae 0x24bc37b85790e0a 0x1bde3ee857914b6) (w 0x5843de47c58fb2 0x1f2c1e987cf0fb6 0x16f456787d482c3 0x584509846115f2)) (q (w 0x1f341e98561093a 0x2b7c18f859f0f8a 0x1b5c3e587cf0716 0x1f5c52d892f0e0a) (w 0x1f743ec8579056e 0x16e44d541618fb6 0x22e4523830d0eb2 0x199c3e787db053e)))) (q (q (q (w 0x10ec39b815b0bb2 0x1f5c3ee8a130f9e 0x1f3c0b086f9056e 0x1d644ac8a988b73) (w 0x199c3ed843b0e6e 0x58437c87bd8bb2 0x1f163e785b908e2 0x17bc3da8629033d)) (q (w 0x170c3ea82e306c6 0x160c3e981670892 0x22e426c84e50b0a 0x10ec39b829f0b5e) (w 0x1f6c3cb87c70fa2 0x24e438288990fba 0x15643eb8a5b125e 0xadc3e786f9068a))) (q (q (w 0x1f340b085b908c2 0x89418541618f8a 0x16142c18167053a 0x2c8a0b3c5c30b82) (w 0x109c37c42b78842 0x43e3e78161021e 0x15920b0c4ed14a9 0xd6c22e44498796)) (q (w 0x1e5e5098a7a8b73 0x1f3435384270f95 0x243423e846f0eb2 0x1f3c087879708c2) (w 0xde422e46a78fb2 0x290c1f8800b015a 0x15dc1678a2886f3 0x199c14f88b9061a))))) (q (q (q (q (w 0x15dc45c47978bb2 0x10ec39b8995053e 0x1f643e787db02b6 0x1a9c24b8adf0d4e) (w 0x1b443ea46a78f9e 0x1d642308b1d0da3 0x284c23787cd08fa 0x43c3e786a70df2)) (q (w 0x31431a81a68f6b 0x105c35582a1052e 0xcac18c85af0982 0x22843e986b109b2) (w 0x1a9c2ac87db09fa 0x1c1444c86af0d12 0x1f2c39b86d10fae 0x109c21d834f06ae))) (q (q (w 0x1f3423e875908c2 0x1a9c37c8a1308de 0x3163da810f0f9e 0xa8645c89ad0619) (w 0x1cdc2ec8667053e 0x1f3c37c87db0876 0x3140ad810f0d4e 0x3163e780c5092e)) (q (w 0x43e21f84370641 0x76a21fc4750641 0x1542260c6250c72 0xb40da46358a72) (w 0xc8231cc4cf099a 0x13d419046a78846 0x1b4621686a68d63 0x2c0a3dac4f10999)))) (q (q (q (w 0xd3c54547c589e2 0x3d416047d1899a 0x2656590845691f7 0x116a4d5c2d70619) (w 0xb5c18749ad8222 0x166c15185b2948f 0x166c17485ce94d7 0x2a2e31881a89503)) (q (w 0x7662f7862f03b1 0x18be38286d70ac1 0x1742062c68d0189 0xc7c53d4a9385e2) (w 0x283e1e98a0e9533 0x1f2c1e9843d154d 0x1c245074aa78852 0x2b2e4d98a908e13))) (q (q (w 0x582567c2350aad 0x8242e74af386a6 0x2c2616582589607 0x15c413480ab050e) (w 0x3040a44b138b66 0x2c9e02f808a9643 0x15b2596c5350b99 0xd6c35a48dd91ba)) (q (w 0x249c3488413089a 0x23041fd89948d23 0x2cbe19b84cc8d6b 0x2cc61cf834f1441) (w 0x792599c3fb1181 0x188c31e4b3583fe 0x98c2c542298452 0x2302131c5610ace)))))) (q (q (q (q (q (w 0x17da31ec40907fe 0x1c0c1904b37844a 0x26cc4c383208e07 0x14e02983a0930f) (w 0xe8a599c4031665 0x2ae619b89091572 0x2cda59cc31f0905 0x68c25f4b378442)) (q (w 0x34c0a64b3b89c2 0x2cfe12f824a967b 0x161a5a0c0270369 0x29f2338c6710dbe) (w 0xd5c4614a7d8646 0x2d162c7856c9687 0x13d452a4b4787be 0x27ca5a4c3210766))) (q (q (w 0x2c7457b49f38766 0x7342aa4b4b8a5e 0x2d3e0698896969b 0x1bca545c1bb1515) (w 0x962379c40507f6 0x15dc2b84b5184d6 0x22be45785ae96a7 0x116a5aac33b0749)) (q (w 0x75c2854b5787c6 0x26b61f689ac96b3 0x1ed25a1cb430999 0xcbc19047b58662) (w 0x2d7619983a296b7 0x29f25afc3d30829 0x104a53ec3a307a6 0x10941904b6187a6)))) (q (q (q (w 0x1f2c292877896c7 0x1e43bc816316cb 0xd3c39b83a300ca 0x241c53d890b13f2) (w 0x1f3c06287c91532 0x2da62bc891696cf 0x241c1d1834f14f5 0x3143e487cf1532)) (q (w 0x30c1e98a6896d7 0x10a457687da94d3 0x2bb63e78a690f96 0x1be421385250f95) (w 0x19457685258fb2 0x1cdc3e787cd16d6 0x8744b58a7a95db 0x199c51f83110fae))) (q (q (w 0xa7c2bc85ad0dde 0x1cdc0ad8a010fb6 0x2a64483849b02ee 0x1cdc5b580650a4a) (w 0x56c0b781770ef2 0x1f3c54c89070936 0x14963ee80c50f92 0x28fe2bc83d31251)) (q (w 0x1f5c4c0c8ad1301 0xf2c3484b6b8fb6 0xc442d2865f0ae6 0x8e4517819b0476) (w 0x1554298850d043a 0x22843e98b6b0a9e 0x31c14b8a3f0fb2 0x2d9c5b282fd0f86))))) (q (q (q (q (w 0xd5c3ee87cd08c2 0x1f2c48587370fb6 0x11c455d8a0113f2 0xd3c1cf83a300ca) (w 0x2a64483852514f6 0x5b406287c90f9e 0x2d9c38a890b0e6e 0x24ec20c42398f9e)) (q (w 0xe4c39b4525889a 0xe4e3ed87cf0876 0x2a6448384850935 0x8e406287c90f9e) (w 0x29f457686fe890b 0x1f6c2a9843d13be 0x170c2bc821d0a36 0x1bd44ac85c1061e))) (q (q (w 0x1f2c1e986910cbe 0x1f3c54c89071166 0x1f3423380c50f92 0x56c11c87590fba) (w 0x167c37b4485890a 0x2a6453d8a010fb6 0x15ce24285590f9e 0xd5c1a78a2714a9)) (q (w 0x15cc54c890714f6 0x121406287c90f9e 0x8e421c87bc890b 0x1f3c24287d90df2) (w 0x121655387ce8473 0x5cc38a88890725 0x126c0ad8a690ef2 0x10ec39b84850fae)))) (q (q (q (w 0xe8c03284270f96 0x1f3c54c8907069e 0x28f21c9c0c50f92 0xf4c1ad839308c2) (w 0x109c1a787cb073e 0x1f2454c89070642 0x1f343ec87cf018a 0xd3c58e8aba8727)) (q (w 0x241c1c98adf090b 0x3143e487cf1532 0xa7c3ed43938472 0x1be421d87370872) (w 0x22843e984d9115e 0x1f2454c89071576 0xd3c1ab87d7018a 0xe4c37c84390fb6))) (q (q (w 0xe4c37c84850f9e 0x3143e48a99120e 0x1cda1c9c7cf0472 0x1a343ed890b0f2e) (w 0xe4c237849b02b6 0x1f3c54c89070472 0x172a062c0c50f92 0x10e4486423993e2)) (q (w 0x173a2b9c49b0727 0x1a3436d459f8b2a 0xfec52140c5818a 0x17cc36f468d8642) (w 0x1b6e07f844e8d23 0x16aa36fc4a71185 0xa7c3fa46f78d0a 0x1c5625385188dff))))))))) (q (q (q (q (q (q (q (q (w 0x23123acc37b0749 0x27ec19c879787f6 0x40408285f48f7b 0xa6c170830c8f93) (w 0xb4414c830c8f9b 0x222610784d28fa7 0x22ce20283fb0ad9 0x2c4c22d49fb894e)) (q (w 0x28be27584cd095a 0x1ad251ec26b0b9d 0x2b422b4a3f86de 0x30c4a64a6988ba) (w 0x29f60d584ce929b 0xa7c54cc2d716d1 0x20e04183a2954f 0x24ee229893b0825))) (q (q (w 0x174256fc3b90935 0x6da576c201040a 0xd5c19041b78396 0x9442c8856e9627) (w 0x2d9e100855296cb 0x4bc098820700c1 0x81e1988320825f 0x26c442c89f70ae1)) (q (w 0x107c19780ab01e6 0x257c4d483e9014e 0x4443b2878702be 0x26c646a811d1002) (w 0xa4434284310e89 0x26c63f4895f1362 0x1f3a5b5c51b15e9 0x257c19c83a50102)))) (q (q (q (w 0x29c3d64b6d9352 0x22ec5754b6f88b2 0xce403b83a295d7 0x2dce4d9845a96e3) (w 0x257c06e80e10f59 0x2dde17d87ce96eb 0x2dba5bccb2509f1 0x23544d4895f0c02)) (q (w 0x27c402884588c03 0x2dbe1b8839f074a 0x154a300c9f10c01 0x9142b14b7b8426) (w 0x25ee4bd854296fb 0x2dfe46089f1144d 0x2db43d680511411 0xfa44d4839f074a))) (q (q (w 0x26a45ad895f11aa 0x14646a895f07ba 0x1eb404083530745 0xc8419783e906e2) (w 0x23544d4805107ba 0x6844c8405192be 0x264626684d509ae 0x244c26986e513b9)) (q (w 0x2a40c5828113da 0x264425685710476 0x108c3a2885b052e 0x2dfc2eb8425080a) (w 0x2dbc5ba87e90172 0x257c52c88d5066e 0x68448a49dd9352 0x216c26982970b5a))))) (q (q (q (q (w 0x15dc19086d106ae 0x1fa405c85d70ae2 0x3643a280a916ea 0x277446280250f5a) (w 0x296446a833716de 0x133248ac9a912be 0x277448a84ad1626 0x26a44af833716fe)) (q (w 0x18041cf491591aa 0x23544af8b6f083e 0xbdc40046019352 0xa0412289dd8f9e) (w 0x16bc377864f1413 0x2db642d85d709ae 0x216c14b80b91411 0x2dbc5ba87e90da2))) (q (q (w 0x26a42178745083e 0x21725c0c95f11aa 0x16b428d857915ea 0x244c35f86e50a0a) (w 0x21545c085d70c96 0x1b4442d829706b6 0x107c5b78b750fd2 0x2164300842f0e8a)) (q (w 0x26a446a8b7f12ce 0x2e0648a885312be 0x269428d854f10ad 0x244c35f86e50a0a) (w 0x2e044468a090c96 0x214c42c896716da 0x2e45bf8855122a 0x1b4442d829706b6)))) (q (q (q (w 0x107c5b78b750fd2 0x26a4300842f0e8a 0x62a300c95f11aa 0x15d446280a9004a) (w 0x12a45b786011166 0x26a44af8b7f083e 0x2352012c91511aa 0x9419783211666)) (q (w 0xc84379895f1352 0x26a4012832f122a 0x2ddc4d8460192be 0x1eb446a840308b6) (w 0x26a44af80250672 0x66411689688c97 0x170416e87648de7 0x1d924d8c46108ea))) (q (q (w 0x3cc07a845908ea 0x2826211895e88b3 0x75412084e11379 0xb0415f84bd0146) (w 0xb742ff86ad118e 0x26c43b286fd0dea 0x111449885d708ea 0xfcc3d5885111aa)) (q (w 0x282442d894f0af2 0x217454d880108b2 0x259c3258371136a 0x245442988d510aa) (w 0x26a4012832f0646 0x1e1c300885912be 0xc844d488d51666 0x257c4d48025065e)))))) (q (q (q (q (q (w 0x2172012c7cf00a2 0xa444dd40519492 0x116616a80a38bae 0xc4223ac2911459) (w 0x2a40c546019236 0x117c502845c8c97 0x15b41378258918f 0x148c2df48d58aea)) (q (w 0xa4448d830c922b 0x15d248dc5d705aa 0x9bc2ba493187ce 0x15d24afc3e70ada) (w 0x257e1f3895f04b2 0x180223ac5d708e9 0xbfc01249678522 0x13540e581b4804b))) (q (q (w 0x5a448d49a9899a 0xb540b5830e9237 0x26ee0b6889c9363 0x1f3a03fc07f12e5) (w 0x28ac4ff4025804a 0x146459a85128f9f 0x27fe1ab84d2937b 0x231a502c33709a9)) (q (w 0x231e1d283a1069a 0x1582504c3371351 0x146c28b4561893e 0x1b542b24a2d86b6) (w 0x2db6122827e966b 0x1e5e19b879714b1 0x106e1fd841b1189 0x11725b7c96b0641)))) (q (q (q (w 0x2a6e54d83f107fa 0x39e002800b01cd 0x272a4c1c9830b7d 0xd441d143338666) (w 0x133a4e5c3b314aa 0xb6415e4b7589d6 0x31c4b342d9847a 0x126a4b3c16d0bae)) (q (w 0xcc44ff4b7793de 0x2e06500802496ff 0x11625c1c3311219 0x127c4234b85848a) (w 0xd0e1a88342970f 0x288e47c82ff1445 0x2ce07d80b30249 0x153a07dc49f0ac5))) (q (q (w 0x1b4446e4b8989ea 0x14642e784551717 0x15b42b782c9058a 0x2c4c2d94b8d8b1a) (w 0x2bc5c68b1391c2 0x22cc2c6856f0ada 0x7342aa853a971b 0xd5c2d982ad0332)) (q (w 0x14540878321111a 0x2e3458982c916ca 0x22cc2b7856d015e 0x18761d6861c8593) (w 0x1052589c32b0729 0x3d43af4b8f81a6 0x1db25c8c7fb0f02 0x2e4e404878f01ea))))) (q (q (q (q (w 0x235a298c5310a29 0x291204ac15b012a 0x27442ec4a4581a6 0x17cc31d49d185ae) (w 0x34004879e972b 0x3432e479f801e 0x16aa5cbc00f0012 0x2c6c19f49839306)) (q (w 0x2e6e25384d49733 0x172a2d1c9d50b45 0x14d437949d59606 0x16862d185a08de7) (w 0x15422d1ca110aa9 0x1aac0cf4b038a5e 0xfac1a04b9d8bee 0x2e7e2c685cc8683))) (q (q (w 0x28d61b2835d1469 0xc825d0c5370b99 0x26cc24143bf877e 0x2e8e2048af1121a) (w 0x15125d2c1dd0a61 0x28440b04ba789b2 0x2b9c4d74ba9863e 0x2e8c2e84ae78a5e)) (q (w 0x13ac2a84ba38b9a 0x2c1c11687789757 0x285c5084bad8a6a 0x1e1c29a8bad121a) (w 0x2eb602c8120942f 0x2d325d7c4030905 0x28043c34b4d89ee 0x2ece29785cc9763)))) (q (q (q (w 0xc825dac36308a1 0x45422d4bb78782 0x177428e8a4e822b 0x2ee617785ce949f) (w 0xc82595c3571655 0x13cc2674bbb93f6 0x82409a8754977b 0x146c29d89030416)) (q (w 0xdd432e49038f2a 0xd3c5dd4bbf87da 0x14cc47189349777 0x15bc12781ad172e) (w 0x6b6253858d171a 0x2b74471c4ed0641 0x15bc55a8add8b2a 0x77c4d48b97049e))) (q (q (w 0x72c002805b03c6 0x2eec45084a709aa 0x2bc0d8865c83bf 0x2d942b6856f03ca) (w 0x6c40f2424f8b22 0x15bc05782510cba 0x165c56e42518ada 0x7fc2878b9704a2)) (q (w 0x228425384d50396 0x79256ec1df1776 0x4c25b2c1af05ea 0x3fc230875511de) (w 0x16aa477c453089a 0x23bc34a88990526 0x1e0c47c89290e66 0x2efc1f580ad0f0a))))))) (q (q (q (q (q (q (w 0x1de40d881e10cba 0xf2c2ed8b650ef6 0x9d42ca8a970f2a 0x1e4c2bb859704e6) (w 0x13540ce824f04a2 0x2eec45084d7094e 0x2b74586835b03be 0x6ce0d9865c83bf)) (q (w 0x6cc00382571351 0x285c2a941b389aa 0x2e5c0ee877883c3 0x129c26a81cb03be) (w 0x2d0a0eecbbb1142 0x14545dd81ad0a5e 0x9620d6c4a703ba 0x77e0ce81af05ee))) (q (q (w 0xc7c2d2856f0ef2 0x228426a81cb09f6 0x6b429d819d1776 0x93e25381dd0a2a) (w 0x13c4190858f0591 0x9462538bbb1142 0x1df40d980591205 0x288c3c2825104aa)) (q (w 0x15b40ef83e10802 0x163c5128ab5168e 0x67412784f10642 0x22843c7853b0bba) (w 0xd6c28a8bbb09aa 0x1e5425381dd0a32 0x27ec4714059835a 0x1665dd88a100b2)))) (q (q (q (w 0x238c5cb82531569 0x228426a81cb0a62 0x16425381dd1776 0xc7c2c786de835b) (w 0x2a5c27883208367 0x15b45cb85330366 0x13540e580af04a6 0x77428a8bbb1142)) (q (w 0x1660d68059094e 0x6ce5cb85330b49 0x6cc0ce85950a75 0x15bc55a832109e2) (w 0x77428a81ad00b2 0x2eec45084d50396 0xdbc1d04059894e 0xee403d83a0835b))) (q (q (w 0x127c45e8a4c8367 0x15ac057825c83bb 0x23cc2df41df84de 0x11e429b85d4849f) (w 0x16602c879084a3 0x9562d9840516dd 0x1e1a12ec15d1641 0x1674190427591ae)) (q (w 0x27c44fb85ce8593 0x109c50343eb86a6 0x2bd459987008803 0x11bc24d83b7120e) (w 0x14ce2068a228a63 0x2a822b5c2051399 0x177c523459d8b26 0x1c062468a948d2b))))) (q (q (q (q (w 0x1dda3bcc5dd13d1 0xecc5c44777801e 0x19662ed8658917b 0x2e3a46bc5dd13c1) (w 0x12245af48ef8922 0x1b8e24586e291e7 0x2aaa481c48d15c9 0x122c52949cd8926)) (q (w 0x234e24688d293c3 0x12124f4c48b141d 0x176c3e6448586a6 0x27de2488b3c8f9b) (w 0x19c233fc3170cfd 0x122c3844671896a 0x283e0b48b848e13 0x22fa22cc16908b1))) (q (q (w 0x176c51c48bf8bc2 0x25de2ef8976942f 0x149249dc4891275 0x12444a645258912) (w 0x1b2624986c8929b 0x29d2511c5e31585 0x178c5284a258bc6 0x39400380e89473)) (q (w 0x3a62448b6081cb 0x2bba523c5e115f1 0x177c5714a518916 0x27462ef89d094a7) (w 0x14aa53ac48f15c1 0x1814038452b8bc2 0x16942b746058bda 0x1c0904a95956a)))) (q (q (q (w 0x8cc2d14aa1800a 0x22842538a889557 0x2b0e24f84be9513 0x6da56ec36f118d) (w 0xc62016c02d0992 0xcac43944c98d56 0x16c2f44ae1905a 0xc8c1ad893a95c7)) (q (w 0x2c6c27d4ae58742 0x13644434aef899e 0x16c0f24af990e6 0x69a0f2c5150a26) (w 0x2c542734b0d8c62 0x9ce13985b289cf 0x220a29dc53b0a29 0x4258ac86f09b2))) (q (q (w 0x2c6e004800d001e 0x17a2590cb9909a9 0x20c259ec00506e6 0x2d1e42c884111e6) (w 0x2d7e41d8579107d 0x7825b0c3630a15 0x1ec04741e18a6a 0x14d42d08b2c96cb)) (q (w 0x34007818c965b 0x3c0c34b858012 0x1cac1d68828830f 0x2e660f781d8971f) (w 0x2cc232dc6270cb5 0x13642d54bbb8932 0x2d560408b54977f 0x1b3646b86cd0ef1)))))) (q (q (q (q (q (w 0x17325e0c96d0ef1 0xd3c4f745a18b42 0x2c325e2c41f1787 0x29c432c4bc78c46) (w 0x2b4c2df4bc98bb6 0x2f2e122828095a7 0xb5c122824f0ac5 0x10043a1424f8bbe)) (q (w 0x94248848d0e82 0x1ccc17f8736979b 0x175c3004737979a 0x2f36213890c8c03) (w 0x2f3e00780090311 0x18e25e8c0f50ec5 0x16342d9463989d6 0x207c1b1884097a7))) (q (q (w 0x2f460848bd097ab 0x2f5e06980c10e81 0x3400780090f59 0x4c4025806097b3) (w 0x4243aa4bdb826e 0x30c3f24bdd81fe 0x15525efcbd70e72 0xf9c3e74be18776)) (q (w 0x2f9648389ea97c7 0xa0a5f3c5dd1499 0x3d412e4be981a6 0xa440b1830c97d7) (w 0xafc02381da97db 0x9940c84bef857a 0x251a5f8c4b5037a 0x2d1a5f9c9010b36)))) (q (q (q (w 0x177c3244bf594f2 0x178c43f46498946 0x58c3c54bf78bca 0xa4c5564bf98e92) (w 0x1f945ef8a62955b 0x82c102809094c7 0x2ff62ef85c297f7 0x28da5ffca031419)) (q (w 0x2cdc3704a3785c2 0x2e72600c2650b0e 0x2a325cec5790b0a 0x63c0d44a8d8362) (w 0x9145b6801d17de 0x300e32889131796 0x29da602c01d0351 0x237c2a281d50b06))) (q (q (w 0x25b4283837f0b7e 0x1984332896f125e 0xb5c25186490cbe 0xfb44e045838a3a) (w 0x237e03b89728c93 0x29a253bc6bf0a0d 0x67454a4c0786de 0x20403e88f09813)) (q (w 0x30361b78a829817 0x303e03983710741 0x194a608c1050bcd 0x87452946538bbe) (w 0x23a4287815b12d2 0x20bc23880f308ba 0xb5c32982c10212 0x177c4c04c1383a6))))) (q (q (q (q (w 0x305e27585b2982b 0x244447c888f150d 0x306e238845c9833 0x20f44968b5f0b59) (w 0x307621e85df0b6a 0x2bea5dec1ab1779 0x306c3b046258c4a 0x3cc08480f5105e)) (q (w 0x30642ec85ff0582 0x15bc2b88511042e 0x74c3c182d70bbe 0x23ec3b04511906e) (w 0x305441c8c130ca6 0x20dc0e982d7106a 0x238c5774653907a 0x194c2538215099e))) (q (q (w 0x85c0d64215906e 0x244447c8653920e 0x16442cb892d042a 0x85641b87830336) (w 0x16d42c8c4050b49 0x2fb421e87408b4b 0x1694456865f11f7 0x169616b85df0fca)) (q (w 0x244447c863d0ca5 0x18f410a85a48c7b 0x20dc3c188310a22 0x195444c8c1c842b) (w 0x194432f8bed0e82 0x177c41d8245057a 0x20c410a87e505ae 0x18d210ac1d30f06)))) (q (q (q (w 0x20e44a18bab03fe 0x29dc5f34511896e 0x13141d145a58a3a 0x18d61db8555098b) (w 0x146c38e83c30aa5 0x1afc186850702ca 0x8344568a4d0cbe 0x169441c849d03a6)) (q (w 0x12740e982d70bbe 0x25cc02d88f08c7b 0xf8410b89070742 0x194e48888f907da) (w 0x20e41458c171259 0x20c432985a50c7a 0x12a424e81d30f06 0x834288494389fa))) (q (q (w 0x15bc4a185708a23 0x1d824a1c7fd042a 0x1184238897702be 0x16c02b83ef08ba) (w 0x2a540ce81e90016 0xb5c2da8ab50aea 0x25e42df49778ffa 0x18d441c851d0a0e)) (q (w 0x18f4488820d042e 0x24b44bb849d0952 0x13f40e982d70bbe 0x8544a188310aee) (w 0x2b4a31ac7fd0f06 0x177c45686f5041a 0x2d24488463d85ae 0x18f62da8a110c7a)))))))) (q (q (q (q (q (q (q (w 0x241c54182170bd1 0x22b4284891106b6 0x14742df86f512de 0xb5c2ef863d1072) (w 0x2af210bc4fd03a6 0x25bc45685070ca6 0x144428e85bf0dea 0x20c431a858f042e)) (q (w 0x74c16b85df0b6a 0x15dc3fe821509fa 0x5042ec42159286 0x177c4968bcb061a) (w 0x5063f2883b05ae 0x1ff40e98b8113a1 0x17fc2fc865f0282 0x91415e86550ca2))) (q (q (w 0x1f940e982151076 0x5063c187fd05ae 0x2dec4fa8b050745 0x288418f8bfe842b) (w 0x8742514217876e 0x1bf41a686670aaa 0xc8447185bf1142 0x146c2b78ab50aee)) (q (w 0xb5c2ef8935094e 0x8542868216869b 0x242c3a04217876e 0x1446456865f17da) (w 0x20c410b86359222 0x15bc2ef82d70f06 0x23e4538463d869a 0x146428d836f0b7e)))) (q (q (q (w 0x177c1db8217042a 0x1e0c418863505ae 0x18f42bb85df05ae 0x302429d4215869a) (w 0xd3604088f0842f 0xdbc1f68c0b1831 0x260c5a9891111f2 0x23e41b785170a36)) (q (w 0x20d426c8c151222 0x85441c8217094e 0x16d43f2883d125a 0x20c210ac2d70bbe) (w 0x43c3a042179402 0x85c10a45178522 0x193c5b64215906e 0x18cc31d8c028a77))) (q (q (w 0x7406480470be6 0x9fc5e582bd057e 0x18d612289130ca2 0x93c25c853b0df9) (w 0x24b45af89830b7e 0xb5c2ef85b5107a 0xafa127c7e51076 0x23e20a2cbcb028a)) (q (w 0x93a25cc91106de 0x12ac28a851b042e 0x30743a04217906a 0x93e32f86e517da) (w 0x1e8c40886351062 0x20ec3c182d70bbe 0x10f441845158fca 0x145e28b892c8a77))))) (q (q (q (q (w 0x20dc10b84b70a2a 0x131210ac2150fca 0x85e1db854f16f6 0x20c45d483b716ed) (w 0xdc41a644c582b6 0xc841a78b31118a 0x2ad41f68907069b 0x12a448888f90aea)) (q (w 0x177c418851109fa 0x14563f2878305ae 0x144616b85df0a21 0x85a31acbe511e1) (w 0x15c42ba85771336 0xc34330892f150e 0x177c2da8ba9098a 0x237c1b888f0842f))) (q (q (w 0x241c113871d0366 0x12741f083ed0b06 0x20cc408856f0ae2 0x1bea262c5df0f46) (w 0x13142bb85bf0dd2 0x85c41c851d0bbe 0x18d2262c2d709fa 0xd6c230845d1506)) (q (w 0x25bc4978a4911ae 0x23ec483865f0cc2 0x15c424e83e107da 0x23ea2c1c5df0ade) (w 0x15dc2df86fd0cce 0x1474262883d0b06 0x244447c82171072 0x1e0c16b85df0a22)))) (q (q (q (w 0x145c3f2883109fa 0x85610a87e50a2a 0x232432f813b0619 0x51210bc8ad0e0e) (w 0x93c12289130ca2 0xb5c2ef8831042e 0x1f9441d82450f06 0x1f940a082150a2e)) (q (w 0x242c41841418ffa 0x8560b18741028b 0x85e2ba8ab507dd 0x93e2e1850108a1) (w 0x28420a0c2ff0281 0x26e45f643ef8866 0x1f943a08bdf0522 0x140606785e6898b))) (q (q (w 0x684288c1d30435 0xb5c2ef84c48a2b 0x50411d87fd028a 0x14ec49641418f06) (w 0x50617f8140898b 0x145e17782f10c81 0x20c229dc4ef1605 0x2c1c4d9458388fa)) (q (w 0x163445c883c8c6b 0x232231ec0250aee 0x20da329ca5f056a 0x12741ad850d0a0a) (w 0x117441746558a36 0x245a374c0f30212 0x1634496883d0aee 0x145c2cf86408df7)))))) (q (q (q (q (q (w 0x23c44838b5c8a2f 0x116c1b883e10642 0x13fc18c459f88ba 0x136454282c10a8a) (w 0x17bc354883505a6 0x179c2f983230676 0x23c40338069005e 0x167c0798113028e)) (q (w 0x90c45689ad1222 0x225c140882f047a 0x244c32886ad12da 0xc4432f86650c2e) (w 0x2f4c38e85e5107a 0x73411781cf1072 0x145c0dc823103a2 0x84c418847d15da))) (q (q (w 0x20cc408821d041e 0x15643c1883f0f46 0x172a017c7e50522 0x24420dcc56f0caa) (w 0x11740a481290a62 0x1e0c44b882f0dd2 0x16342d6883c83a3 0x22640e881b90aee)) (q (w 0x197c331861712de 0x1d041488bdf17da 0xb3c3c188310fca 0x13fe500883c83a3) (w 0x20c40e885178bc6 0x194c5328bec83a3 0x1f943a0829117be 0x2dfc10c88c48b3f)))) (q (q (q (w 0x26b41a68443069e 0x167c48888f9120e 0x16342c9883d0bc6 0x20fc41881d10b9e) (w 0x160c3fe81410f06 0x7460a0883f028a 0xf8422e8be50241 0x22b448888f907da)) (q (w 0xc3432f896f0372 0x1ff43b082d5125a 0x50441f81d10ae2 0x20c421e883d0bc6) (w 0xb540a0883f0df6 0x6e63fe81d10ec2 0x20c41a6c43b1219 0x6e60a0883f0372))) (q (q (w 0x14c4320c3eb0935 0x180c038808702fa 0xb0412180430bd6 0x124c22c86010032) (w 0x9740a3891111f2 0xc2432f86170ca2 0x3d416a87a31022 0x1d843a088310522)) (q (w 0x145416040718f06 0x9740a3891b00ca 0x3d416a86170ca2 0x197c28b8bec810f) (w 0xb54038821d010e 0x1e0c3b087411062 0xe0c05a867e80e3 0x49c09280b30db6))))) (q (q (q (q (w 0x1a4c30c86131272 0xd1441788f9112e 0x1c4230890d08de 0x6e43a08bdf1062) (w 0x7443b082d501ea 0x1f943fe88330ab2 0x1c63c18141107e 0x17ba043c3f70b15)) (q (w 0x82c03040b38c56 0x914038883a80c3 0x1c63f287fd0476 0x1f945ef80a30b3d) (w 0x13fc41840a38e82 0x28e3c180a30bc6 0x2d607a86f117d5 0x28a422d85770891))) (q (q (w 0x3cc08486d5105e 0x20c45e58a630c8e 0x87401784751076 0x1e0c5ef80e5107e) (w 0xb3c3f287410522 0xbe05182d50ec2 0x4d431e817900c1 0x2ac05285e30262)) (q (w 0x77c46a883d0016 0x173c2e885690b1a 0x1d04148883f03a2 0xb543b082cf0fca) (w 0x50403881450146 0x6c410d40618ffa 0x127c03281d3106a 0x20dc0a382c311e2)))) (q (q (q (w 0xdc41b780f30222 0x20bc488845b08ae 0x298a072c783112e 0x15941e580e50f32) (w 0x20bc2e785770ac6 0x17f447e86d5112e 0x20ec5e5864d0c8e 0xb543b0802f00c2)) (q (w 0x2f7c14880a3059e 0x1f943fe81450e82 0x1c43c18141107e 0x18607a8984805f) (w 0x28e10e84c50611 0x324067803f0bcd 0xfe07a8a570296 0x396012846f11f1))) (q (q (w 0x49c0fa803f0bdd 0xafc32b86150bfa 0xc3c186828f051a 0x1f943d188331022) (w 0x168a01fc0f508c2 0x20e4486847909ea 0x178c2f28831107a 0x1d8403080a3007e)) (q (w 0xfe07287830b06 0xfc16a85830ec1 0x1d8416a80b4807f 0x39401f87410b06) (w 0x1f943fe8071005e 0x8543c18141107e 0x10cc591402f8f06 0x1862038136807f))))))) (q (q (q (q (q (q (w 0x1c624d8435077d 0x173a051cae705e5 0x91438340b58b1a 0xbe17f802e81cb) (w 0x49632f86511389 0x12fc261834909d1 0xbe01787ca824f 0x17bc0a0c1011821)) (q (w 0x51e0648500828b 0x21e2b180870acd 0x17dc31486e10942 0x129c5c641b18bde) (w 0x74605782588373 0x154a0efc5930b9d 0xf0c24d41f58a5e 0xc2659583208587))) (q (q (w 0x17421c1c3c3157d 0x2f7c3c143f788fa 0x11662018b6e8893 0x231a23ac3b70aa9) (w 0x131628c899f00ae 0x13a65db86b10aa9 0x13fe01782fb0f95 0x2bc2280c49f0acd)) (q (w 0x14565e980b506ae 0x14b228bc3c113a5 0xf042aa43818702 0x166c5d0453189da) (w 0x160e1cc88c28ad3 0x178c26c870b174d 0x18062428ad68b3f 0x1c2301c47d137d)))) (q (q (q (w 0x2f04332407182f6 0x1856149875a8c27 0x2f82314c6430499 0x1834086463d89de) (w 0xc5c20c410d8bda 0x27c314460d8626 0x88c18846298306 0x1292329c28f0c87)) (q (w 0xb9a32ac0d314c2 0xa342f742e78cb6 0x1b4037810c8cb7 0x8241008baa8ccb) (w 0x1a4e03289f68cff 0x1102356c3d31205 0x11062d9840306ae 0xeec27b82370aa9))) (q (q (w 0x264c37f87388d63 0x2f7c06387328db7 0x345e746e9881a 0x1cb414987168de3) (w 0x1bf61498ad08df7 0x1e4a361c5e70d85 0x16a237ec77b0dfa 0x1f9a37fc4b50962)) (q (w 0x19aa385c82f01a6 0x12b4267471d8206 0x4ce02f81328e83 0x1f7a3d1c26f0eed) (w 0xbc4099482f8212 0x35e30380d68267 0x18f2303c34b0ce1 0xcac261463d846e))))) (q (q (q (q (w 0x19c602185f28987 0x20aa30ac6150ee1 0x16ca419c7e30526 0x159a155c2ab09e6) (w 0x22da471c24507a6 0x20563d98863102a 0x19aa45bcaa50aa1 0x4ec227466b879e)) (q (w 0x114a47dc3d311e6 0x1bc2481c10706d2 0x2efc40641fb83f6 0x85a378c8051012) (w 0x234c3ca42178eee 0x2e1410b4917901e 0x243d44217801e 0x26f23d4c00f001a))) (q (q (w 0x1ddc499491b86de 0x79629781e4925b 0x213a48bc917109d 0x21f249ac80f0212) (w 0x2d0a4a1c881142e 0x250c43f4977866e 0x3400481869287 0x61e0c48518801b)) (q (w 0x2fc2105c20b00c5 0x9dc374497982fe 0x260e2478b128dd3 0x2e9a246c48d1205) (w 0x11e44cc49038bc2 0x139e25884e6930b 0x7624ccc19d1659 0x6045cc41d98302)))) (q (q (q (w 0x267e0c28b9c9337 0x18924dcc4911489 0x60c4c446258966 0x124e24988a89313) (w 0x59a244c48911f5 0x122c5da41678bca 0x22a62c989848917 0x2ab247dc4b5133d)) (q (w 0x177436749858bc6 0x13a611a84e88d9f 0x26cc164c2c90b9d 0x26fe28e8854933f) (w 0x110a4fac0c314ad 0x285c57c4a459546 0x11ec0304a61915e 0x1e3c0ae876c80c3))) (q (q (w 0x1da407f884482bb 0x2996237849a94c7 0x29864578a611629 0x1d343c789f50ed9) (w 0x250e530894293eb 0x27d641c89f51011 0x2ac20aec15d0e99 0x3d430e4a6185ba)) (q (w 0x3cc5b98bd08c3b 0x2a9607f848a94e3 0x2cf2556c2fb0189 0x11dc22d407380e6) (w 0xe601c80f09563 0x19c60c880170ce1 0x1dc209ac26d0269 0xbec3ed426d88ee)))))) (q (q (q (q (q (w 0x14e02d8052957b 0x190a02dc3d30a01 0x7f44cc4501853a 0x2a520f2c1e5134e) (w 0x6240cb818b134e 0x197c1504643831a 0x172431a42a1915a 0x9be1378a3c8b93)) (q (w 0x31231ac1ed0495 0x2b42ba4a3d85fe 0x12a454b40ad8156 0x2b4e24f8b60952b) (w 0x303a335c3d70cd5 0xf844834aed8776 0x1e34248883695df 0xbf417d894a906f))) (q (q (w 0x241c5ae832095f7 0x2c5659989069627 0x92596c90b0e65 0x175c53d4b3d93f2) (w 0x2bec0128427004a 0x58c39f4a7b85f6 0x1f744ac8b6895f7 0x2b0444e49598fb2)) (q (w 0x227614f85d709b2 0x1e2c3c889710f1d 0x25c64b8883a9583 0x197647884910cb9) (w 0x20d641a84910f15 0x23c641c84910f1d 0x22d4372840f0da5 0x1e444b1898d1146)))) (q (q (q (w 0x2a6a207c95d0922 0x20da08fc00b023e 0x1004012440f881e 0x141435c85428da7) (w 0x25ec2b046b98bae 0x28a22b0c5d70a3a 0x2ba40ce8209136e 0x28fc29b48b588de)) (q (w 0x942378ae9116a 0x25ee08b8b568a6f 0x2de208cc1190c59 0xedc5008bbb0972) (w 0x12e4592462d804a 0xedc24d8b31140e 0x2de251fc8f9004a 0x1cca54dcb3106de))) (q (q (w 0x12443be8791154e 0x27ac22e4aa789fe 0x12443be49eb86e2 0x2cf448847fd8ffa) (w 0x2d2614989a0964b 0x2d4e53d84910ef6 0x1f92553c15b154d 0x1f9653d877b0922)) (q (w 0x5f25abc4910f21 0x18b632e862d11be 0x25c2547c4ad151d 0x23c45478835081e) (w 0x197455381150c5a 0x243c500895d1216 0x9424d8b3d106e 0x115c1ad8b25129e))))) (q (q (q (q (w 0x12445a987908c5b 0x2a3e53d802f0ffa 0x243c54789c10c59 0x2cf40128a0112ba) (w 0xd3c0b08b428c5b 0x23c4248897082c3 0x58441a8a9b1582 0xfec4ca844306b6)) (q (w 0x28044ae890b0c5a 0x12b44878025164a 0x1ad20b0cb3d106e 0x1ad6592862d8972) (w 0x267c17782e91541 0x134427684ef0012 0x25c64b9833b004e 0x1e444b1857712fd))) (q (q (w 0x124437489931452 0x2a8401787fd0252 0x25fe3f28a7b004a 0x28a403b84051625) (w 0x25fc08a82c702fa 0x12b44858971106a 0x58429b849b116a 0x2cf40128a010d6a)) (q (w 0x271245ac45b164a 0x191c2e788fd059e 0xa5c20882810aee 0x1ba43c88733048a) (w 0x270401787fd0922 0x116c07988b50cba 0x257448587e514f6 0x280435a816113d6)))) (q (q (q (w 0x191e5928b3d004a 0xe8c04482130109 0x110c003834f12d6 0x126c32383fb07e2) (w 0x280435a81610a6e 0x945928b3d1216 0x147424f86b8810b 0x2d7c2bc8b5682c3)) (q (w 0x160c22b4647921e 0x2141db84ad0762 0x19722c1cb25004a 0x230c19d8399023e) (w 0x241c1d8858307c6 0x9404283b7095a 0x158208fcb25167a 0x136441d8161159a))) (q (q (w 0xedc47883a7081e 0x243c5928025010a 0x2cf441b895d0c8e 0x12445a4879082c3) (w 0x20d408f802f0ffa 0x243c3f28a7b02c2 0x18b208fcb3d12ba 0x280408f8b25167a)) (q (w 0xedc29b411f804a 0x47c5928085167a 0x23e2042cb81004a 0x216042811f967a) (w 0x1f920b0c15b1445 0x25bc282440f8526 0x22cc2d7849d0dca 0xd6c52a832109ae)))))))))) (w 0x2a1c28d85d708ae 0x103c41b8ba902c2 0x124604280250936 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600871),(7,98967590600851),(8,1116972981198831736),(18,1835103),(22,128106460790951),(23,117660227911766),(28,455612715245090992391564951686),(31,1121528813467697312),(40,109417084843005536044335178),(41,114363102224523),(44,1058472916629209118),(45,111829881547431942942285874),(48,8301994203254759858316),(56,123709823328401),(57,8671005660219421368459),(63,1040445877024710791),(65,936862535235526815),(66,133055672205407),(67,921139219441970303187357696050),(74,67707520536664406315245599),(81,626470506329994810984576155804),(86,133605830647955),(89,10884029392041627942946),(90,1139547611231649980),(98,1425502),(107,118477903405421912725274630),(114,38689869402176441069002778),(115,963870386017198219),(116,1540294300586926150),(125,13651113095330943262770),(134,1825580289944514897476308764278790),(135,2039961),(138,990912328639144093),(140,990912328437588107),(143,14631026783),(146,11843327642267988451354),(147,891425031574052344718489354278),(151,66496823744058005491155082),(153,76472675437228434505547921),(154,66497856869826268782346380),(160,117570471193471488694116358),(162,16616688732437931716369072554770653190),(163,117570471175457090184601610),(174,8855148809893817745441),(176,8892393607400078123064),(179,517282369375258677201055587897399556145186),(195,8670987639219748421766),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(207,194621209362531),(211,1324087979945549830),(212,1324114368224616454),(214,1058466322915647630),(216,4125806661722910743014263376384913609589063714),(217,1013423729169260689),(218,819750800968704134),(219,1049465169229701254),(220,9335174031210683621558),(223,7302553858654636807934968194465862),(227,132505111175335),(232,950361788171845811),(236,30225285546889652440727562),(237,1342130966025822218),(238,38689869460746878073749542),(239,1139544311153205436),(240,9335137965575863779358),(242,626472622208528154501192302766),(243,1053944579064430763),(244,1053944578930204810),(250,1139543212648169648),(253,98967926169768),(259,127007821783239),(261,130302598029450),(266,117653515804703),(267,8966099522201434030248),(276,277328793864097631546246447120),(284,139104597410001),(293,282280554095039643588122443794),(294,11289920815357093109778),(295,517286689427102108695301729244003095109658),(296,626471413208890032881357258924),(298,1121528813937164464),(300,837769598330101906),(301,1089973376620331187),(302,86441664338046867269173273),(305,921139219441970303187357958226),(310,9335169515515353694236),(311,139102986346675),(313,1121523863249158325),(314,123155906691105),(324,8892371093253520957623),(336,76472675234545006568472608),(341,1121530463137374361),(347,1085491220020125856),(348,7505387856700126030729720984199195),(353,1085491220019675281),(356,1139531665427103925),(364,11585118260682304167978),(371,2515266397298923014271456770277404),(388,133606435250388),(394,2028466290842674116885172300431366),(396,194621209395299),(398,14794739153262386675778),(409,1085481323139809415),(416,73450730012249808406995078),(417,1049465171377447046),(422,139103322218649),(437,12175256455500821782538),(438,12175328519691929477130),(443,1062978719844090062),(444,73148646153823890047664334),(447,1630361895557636173),(448,13429788193594314154028),(449,1085491220019650705),(457,139104932864221),(474,116562259992721),(479,123709286916241),(484,8855446075509857976462),(492,12470404365078758055954),(493,12470512451469814947858),(501,16980254908),(503,136905372737745),(507,1139540463197847709),(512,123709890978007),(519,963857189796831289),(520,299616552599009877521965965362),(525,118211661652110),(535,1761433),(543,121510733349021),(544,75264635291046463315312792),(548,7896026205551489368087),(556,16175046832),(570,1085495068646301872),(578,1139543211507310793),(580,856757874586225719177164103711),(581,12765628834750780792858),(582,12765628834200420605963),(584,343044673596334833813394272963142962061407),(585,4722722284834474115089),(592,194620672491619),(593,1441220604195176496),(594,10551929453568162258970),(596,15705358563),(597,16242229475),(598,16242262243),(604,1058463573800632415),(608,262473513392650549699564290058),(609,13208332681419566997542),(610,8670987648569691422859),(612,224308023345251),(627,297137347494716228791800496162),(628,1121528812594897041),(636,76171477306278366437572808),(639,14362820694),(640,11806492734449621663761),(648,792729752825872427),(650,9335174031207529119901),(651,1085497268072161425),(658,27808651550416138681237526),(659,1139544862251368668),(660,13429734148749316948012),(661,4103505916690493054526937070523963172245274690),(662,13429788193594314162220),(664,1085494517279621265),(665,14630510679),(667,626472622208523642104666775647),(669,9335137998015349260457),(692,76473745650166568704188588),(693,130307833077937),(697,1139547610023592096),(707,13724918087124272185396),(708,931043344366755122988932989012),(709,13724936103172250435636),(712,138555110105268),(718,1139544312226996437),(719,931042135182645058132356423741),(720,9335169527061367193780),(721,1085495068646342832),(722,4612194984015730294826),(732,120960977158219),(739,136355885326525),(740,9335137990317962666160),(748,28992077918),(755,14351864145614343323654),(756,8486466158039661658246),(757,14499438098204019736582),(758,14647012050793696149510),(759,14315123789751604543522),(760,2312442300355490579888528234397714),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3449143),(765,38689795660247137419395104),(766,3514655),(767,3547451),(768,5132046387553455102183249538572491),(769,1139534413400612981),(770,193138594659002634868287946758),(771,2434178864865653283477311055216692),(773,3547417),(774,1540282755446235158),(776,3318043),(777,11843372707404541722672),(778,1116992773615460380),(779,3383583),(782,279798327746243231345021263889),(783,9335137998015014060238),(784,3547423),(785,14499591230488700059682),(786,277331515939561726010775109666),(787,14794739135668052885538),(788,282270278373146871828672757766),(789,3186983),(791,4722888963654916227154),(794,2312442299146564760276648040136722),(795,3252579),(796,75264524642109965081100456),(798,1085494517682217105),(799,3186995),(800,1139534415548350624),(801,74962367019223544285446278),(802,1697955469567909910),(803,76171255823710503226482783),(804,1094495670428459155),(805,98416425255046),(807,3547447),(808,3383611),(809,11806492698165737947153),(810,26296202859679909463449626),(812,14020088512500852293692),(813,117269494108169190139822114),(814,7895918112562423578719),(818,14955417426364607916704153666395979791),(819,3547457),(820,3252597),(821,19109680895795185690677187267669344262),(822,247616118703174372530829410332),(823,3285347),(824,16616688715104353277841031299877453839),(825,15052993570294320398402),(828,4722789871818260496410),(829,3514703),(831,1121528813870096557),(834,136354475720761),(836,3449175),(838,1053963273782280392),(840,13761568335255637671942),(841,10552181672741024563231),(842,1441220604195110944),(843,3514715),(847,1089951383434608754),(848,3285353),(849,1080944184179867760),(850,576508585757302815),(851,16711868616),(854,104576695600647841765384221),(855,3449191),(856,1121528812259319953),(861,3416427),(863,3481963),(865,13466420430076284846086),(868,316940156329556390618482655263),(870,37783101309053563100954672),(871,4612194984015461744688),(872,2040023),(873,121510733471839),(874,3416435),(875,3449203),(877,136351656902713),(879,74962367014719950362837190),(881,100949254004974105169363023),(884,711652309847171095),(885,1040449725315760270),(888,7626800101776549144912080545464376),(889,9335169526511208620205),(891,931005871208383144263899054184),(892,133605763907758),(893,1116992772810154000),(894,614073271440088721703009779742),(895,206716776947813),(896,12765561280205473407007),(897,9335174029561348980936),(898,28186771550),(899,4722789854223926706202),(900,4722884453457749270607),(901,8043744286519219970071),(906,1094503917571096746),(910,136128068440738034159215693611858126782470),(923,121506236194840),(928,1089999768255258790),(940,8634058125027579117706),(955,98968060395688),(956,13577366650333239574576),(971,1040449725315334286),(972,120960977616923),(975,837768498281513018),(977,134702188298408),(978,14315123807345938333762),(980,981883686357368922),(982,123155101335686),(986,1121523315976560841),(988,11806492700365767835677),(990,968387729405624455),(992,1134987379708313724),(994,1121523315976626377),(996,123615100291544634567647238),(998,1441220608355901472),(999,986406529988247702),(1000,1044962122311319758),(1001,11806492700365566509081),(1010,117658348150838),(1022,963872585442648122),(1034,594245071879327059109264850984),(1047,6863008500583537827867),(1049,1117005969499996217),(1050,1035945572643422303),(1051,1053959971152937055),(1092,1044962120431968431),(1093,196819561537571),(1094,1736913),(1095,113813011112078),(1096,2629919),(1097,1117019166458388585),(1098,576512433376854048),(1099,10551947470165694996502),(1100,3449209),(1101,3088705),(1102,36574175471426181462695953),(1103,1008908577219534875),(1104,1094503917638443206),(1105,1693419988130340967),(1106,28723642462),(1107,23287824478),(1108,9335147007963584798933),(1109,4722789838828884639758),(1110,27717009502),(1111,576527279736995896),(1112,3088695),(1113,16309305557),(1115,109416679050727388246532170),(1116,576527280542302264),(1117,3481959),(1118,1121528814205788361),(1119,544999334170386526),(1120,1058466873409683663),(1122,116562125701262),(1123,986402131404865678),(1124,4722789852024635015190),(1125,2515288693821595256373964144181282),(1126,1080949679992578107),(1127,114363101405199),(1128,792347517355773034457127649312),(1129,10551947470165694996494),(1130,8966135548799832473746),(1131,14020088508102268911676),(1132,1013423728900579470),(1133,1396182408629731366),(1134,9003105606939157643476),(1135,1040445877024596103),(1136,837771247731761298),(1137,111829881506892948957519927),(1138,2629947),(1139,1139543212648366288),(1140,1013430877135569050),(1141,1044962122311065775),(1142,1139547611231568050),(1143,1540278906819895327),(1144,1080981568917209183),(1145,1540294300586926102),(1146,3481935),(1147,91819019985034),(1149,37783396502000237560561704),(1150,3416379),(1151,2580767),(1152,16913268865),(1153,13577348635934797389872),(1154,1008927827263987836),(1155,123709286916303),(1156,1040449725382910154),(1157,1843353),(1158,139103322218696),(1159,1135024764445753439),(1160,117661569892447),(1161,3383607),(1162,114852675792886373519163437),(1163,708177872841491411418101317646),(1164,2629943),(1165,71032730817082911062605962),(1166,2810167),(1167,123709823811744),(1168,1139534415481438368),(1169,2810143),(1170,28412966809682179250143254),(1171,3383639),(1172,316949224343168704206558650393),(1173,2547999),(1174,76473745663672969002844328),(1175,3416445),(1176,1094498968963571890),(1177,1139547611231699122),(1178,9298140900131283918875),(1179,1139543211977187537),(1180,3416411),(1181,3357699279667662995482),(1182,136350046101534),(1183,136353804197974),(1184,9298172437973059895374),(1185,5111781311528574055189794104524856),(1186,136355549806721),(1187,16644833409),(1188,1085494517078286505),(1189,117659422408799),(1190,3210048738393644539918),(1191,990912328639307915),(1192,8486484121853924925523),(1193,138548934582331),(1194,1035930179346415677),(1195,1089973374874959933),(1196,76171255643565418619535392),(1197,13208413754460270542886),(1198,1117010365936238687),(1199,73450582456316567458594962),(1200,8633787858466026315806),(1201,8929278060856559296542),(1202,1053965465825370211),(1203,28715198197040638696038417),(1204,9150670557827942449320),(1205,16174882992),(1206,3481969),(1207,3383659),(1209,1040445877024571527),(1210,833263249520951440),(1211,9150666051479267893455),(1212,1819518574713471015),(1213,990912328840241299),(1214,120410953375944),(1216,4722911480553876996152),(1217,12322888959833724805134),(1218,544987235649716256),(1219,1139547610761879752),(1220,2028404386284037923462673126735878),(1221,2028404384168011861222355525255174),(1222,9298275992726473170974),(1223,1117021357562339383),(1224,571996609764141094017264181270),(1225,136349642858551),(1226,8929215044004330766538),(1227,132505379938511),(1228,9335169527061702738093),(1229,30225396254380090508771338),(1230,8892393616199191494800),(1232,309521584070567438007828676663),(1233,11806492734450561318944),(1234,13872496541113814605880),(1235,1139543212648317098),(1236,8523413684433464967302),(1237,11806492736649853075488),(1238,1094495670428213395),(1239,1139544862318485724),(1240,11806492700365230940177),(1241,139103053766856),(1242,1139531116342493384),(1243,136355885498548),(1244,26296202859679909463449614),(1245,11806425166162566520849),(1246,8670987639222433071242),(1247,1053965466496540781),(1248,990912328639144083),(1249,139104060407989),(1250,11585073225236054728730),(1251,16711950536),(1252,2974007),(1253,9298244509316563935374),(1254,10551893412126692425745),(1255,13355960682153647882282),(1256,563001634427650090),(1257,1085497268072218825),(1258,139104597278893),(1259,1612416766616289350),(1260,1013431426891784399),(1261,1058466323049865370),(1262,1835066),(1263,131953073455153),(1264,104576695564619044209549341),(1265,1040445877025054862),(1266,1728712),(1267,1094495120404332698),(1268,12618090917005437362255),(1269,990912328505090187),(1270,118211594215559),(1271,1810632),(1272,1810641),(1273,1085485721589465289),(1274,47524769157510176551841460063268749344),(1275,10551929453568162258958),(1276,1843415),(1277,133606435250389),(1278,120410819149978),(1279,127007083511974),(1280,2040033),(1281,1736903),(1282,1040455773166624934),(1283,123709890977992),(1284,69823804979453883109982342),(1285,1914089222441615402),(1286,1085491219147604166),(1287,34760122461037210118594582),(1288,132506252378321),(1289,123709823721632),(1290,139104060407869),(1291,563016481593081912),(1292,1053959974374162527),(1293,963883579619401744),(1294,117661570023519),(1295,1080981572138434655),(1296,8486466158589753508040),(1298,12655605966224876830752),(1299,1058466322915647686),(1300,1139544861244612796),(1301,118211594494102),(1302,129204025663563),(1303,5050924178894851949597395089244358),(1304,990912328638931103),(1305,10551929440923711389721),(1306,2028466291749516073564784185065478),(1307,15089999657227509891106),(1308,113650834045464184061427737),(1309,38689094629935189986861085),(1310,1302622),(1311,623994626066929597993777872991),(1312,1099011915513651410),(1313,1053963273782313166),(1314,74961702814824861019668632),(1315,114852565094406983399596124),(1316,13356005721448725102666),(1317,1121528813870252208),(1318,28455207006),(1319,4612194984016132948048),(1320,4722848418613416312911),(1321,563001634427633696),(1322,1135039612953886928),(1323,86441664356061815668711446),(1324,1040449725517127830),(1325,27918336094),(1326,133604756594739),(1327,4722789838828884672534),(1328,11585118260681968443421),(1329,8486484144393913065499),(1330,1139534415481405600),(1331,38689094571355955815170065),(1332,120960977551507),(1333,1139547610493149365),(1334,38689094625413994817773590),(1335,4722789854223926640666),(1336,76472306623941944652587035),(1337,4722789853673566847002),(1338,34760602292582301121044559),(1339,1914089222441812010),(1340,3514711),(1341,1499231),(1342,1044962122311000233),(1343,38690090763120168722120729),(1344,1139547609687875765),(1345,114363102478471),(1346,13208413754460270772294),(1347,133605361344712),(1348,73450914556265487358607560),(1349,1765467132310904838),(1350,1040455772629491847),(1352,1139547611231781084),(1353,1139540462862180509),(1354,76171477315285565692346578),(1355,9298276039463033012434),(1356,4612231017208178212896),(1357,623996742093014357411175727311),(1358,11437373169657520209951),(1359,1139544312227045589),(1360,837756402579759239),(1361,123709354016928),(1362,104576031414278396255363101),(1364,1121528814205984976),(1365,8892375602350840471697),(1366,1499230),(1367,1414199006430904346),(1368,1139531116342124698),(1369,1414162721943052317),(1370,133605831123122),(1371,13577380161132188794897),(1372,8634116677871190278351),(1373,1053962173532463302),(1374,16644497528),(1375,1013430876397346961),(1377,13208386729564038815782),(1378,127006881423399),(1379,145657470096019569166547312004427082432546),(1380,9298280541963685781712),(1381,9335174031210750632136),(1383,8892393620597372199057),(1384,576512433376919584),(1385,109412029908202684592807978),(1386,69521130771167260804972683),(1387,579425459663930110651060019400),(1388,70730646931632093585334472),(1389,1292603465826500640),(1390,1058466322848104590),(1391,1013430876330262673),(1392,9298194954321929101383),(1393,69521130766643865874161798),(1394,515045625596326953934933082138),(1395,1139543212648267957),(1396,1139547061408858332),(1397,128457260727661745998151750),(1398,1085487920612253835),(1399,8966131050149685371087),(1400,139103053611165),(1401,1135039612953878729),(1402,16980476117),(1403,16980476104),(1404,9298276032309361516649),(1405,927825091356794911),(1406,1085494518957547718),(1407,1085494518957662409),(1408,1666456664482406450),(1409,1139543212648366256),(1410,132506990485703),(1411,132506990485680),(1412,819754100241686674),(1413,76171477315286115515269330),(1414,1765440743427858438),(1415,1139544311555875029),(1416,1139544311555596466),(1418,1058469622188744911),(1419,9335156015712461103312),(1420,8966104026352293486731),(1421,1116991675178483832),(1422,139104396075209),(1423,1855553418979311648),(1424,8523413693231168536710),(1425,1085491220020101280),(1427,53199119357155448965939336),(1428,11806479223655571611689),(1429,133606435250377),(1430,123705661571096),(1431,1044962122311327951),(1432,1035945575999725770),(1433,129207314849999),(1434,1878064824006098994),(1435,15089945614031377539106),(1436,1008927827197239452),(1437,13208413748962376736809),(1438,1761375),(1439,282280554205729115229634494482),(1440,819750800968704143),(1442,1121529913046376658),(1443,12618662940687090761750),(1445,16980517099),(1446,1121528812326559913),(1447,86441553801713007995387935),(1448,851282596369686674),(1450,1040445326933483655),(1452,13355924648406880313355),(1453,118211728761031),(1454,936862535436583047),(1456,13355924648408021327914),(1457,14430044313),(1458,62871780364736984255660168),(1459,1085497266528559277),(1460,4612231017208245321760),(1461,16980287597),(1462,11437499272096421175334),(1463,16174973104),(1464,968388282986668167),(1465,1139531116342476954),(1466,1121528813870399654),(1470,13651113095330338922551),(1471,127007486189734),(1472,2039903),(1473,9335092956520846581959),(1474,124806650757288),(1475,8634058074443668545626),(1476,1121528814205796553),(1477,9187577560622266269908),(1479,8929151952371149840465),(1480,7600896314770914394139),(1481,8855274911783164182555),(1482,11031450212346624032774),(1483,810742502202261534),(1485,1094503917571063974),(1487,1139547611231781052),(1489,139104060244156),(1490,1085496717980590253),(1492,9298244509318174744777),(1493,1121528814205984944),(1494,7490215850328657715346),(1495,123160135155868),(1496,16711401502),(1497,1139544862318485692),(1499,132505379938449),(1500,1139544860908757149),(1501,8486515701484189466785),(1502,1121523315976298665),(1505,1810631),(1506,121510464995478),(1507,247604330274300416515931127814),(1508,4612231017210527318076),(1509,11437499272096421175318),(1510,139103322218711),(1512,981870484633411611),(1513,1139547611231748280),(1514,1008926177123721291),(1515,963853886832238615),(1516,123157383315624),(1517,66497856829283426775498896),(1518,711654509138894875),(1519,963870386016215063),(1520,1085495067438088337),(1521,1094495120403939478),(1523,233104854622302),(1524,11437373169657520111647),(1526,11806492700915456532505),(1527,94911671576630870917136428),(1529,134705208270977),(1530,15828396409512552742934),(1531,16644964481),(1532,1035914785915191329),(1533,8744693534779314937998),(1534,1711436585126035516),(1536,2434178864865948503441732438204450),(1538,1324114368224616471),(1539,1058466873409659027),(1542,1058466322915647623),(1547,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c32e86490601 0xd3c5bf88c50432 0x24444f58a7b0886 0x1ba41404027810a) (w 0xb2c360802f0c9e 0x12742b885050476 0x242c01388b3080a 0x9422d845706b6)) (q (w 0x103c3f2808514f6 0x242c013456192ba 0x23c428e856107c2 0x257441b80850922) (w 0x12460128b3d121e 0x252c17b89ab0ff9 0x23c44d286ef0cce 0x103c24888351536))) (q (q (w 0x942eb849b02b6 0x2cf4487895d1222 0x29a4541865c8923 0x14122c1c91113d6) (w 0x68424e82831392 0xd5c1a78b7f099a 0x6741358bda8c5b 0x2ac165812104b2)) (q (w 0x253c0428a7b0ae2 0xf84203840511d2 0x12441dc89070932 0x2cf44888085004a) (w 0xf8428d85608243 0x103c042802702c2 0x5864ae80250936 0x25ac46282131295)))) (q (q (q (w 0x12a44598321069e 0x2444042890b02c2 0x58659e8025106e 0x116c2ba80ad1611) (w 0x2044a542cb94f6 0x12a416583ed0cba 0x242c1b888c5004e 0xc841a785270b2a)) (q (w 0x2cf448885831152 0x94090808502c2 0x5863748448804f 0xb2e1db88a9120d) (w 0x48459e8911004e 0x945008085004a 0x23045778582804f 0x9c59e89110972))) (q (q (w 0x9e08f8085004a 0x28fc47840858da6 0x16f40d0851d16fe 0x1b9c327892f0506) (w 0xa5c41b85ad0dde 0xd3c39b8161144e 0x29ec2eb84971216 0x11bc48787e508c2)) (q (w 0x11b4190891113b2 0x4860428025004e 0x9c012846f0c8e 0x2142074449810a) (w 0x1124500895c881f 0x2a6a224c025010a 0x12461a78a2715e6 0xd3c1cf835b0c59))))) (q (q (q (q (w 0x2694322856e892f 0x147424b88350952 0x15dc41b849111e2 0xd3c0908161144e) (w 0x243c3f28a7b1216 0xc8448889d908de 0x1124012802708da 0x9e042895d081e)) (q (w 0xd4454b84551419 0x11bc5d48a550952 0x2804013408588da 0x1c32013c11f004a) (w 0xf84521411f82d6 0xd46247882c8243 0x103e0b4816d0e1d 0x112637c82ff004d))) (q (q (w 0xba08fc11f0e61 0x2cf4299849785f2 0x28c425cc02714f6 0x126c0b8844307f6) (w 0x281c59e8025004e 0x6322b0c0250972 0x922c1c4a900fe 0x125c213c561084e)) (q (w 0x125e299802714f6 0x20fa299c2270d99 0x123c3af435186a2 0xbfc50e448f8ec2) (w 0x18b621385bd804e 0x234049820300c5 0xd3c0aa88c480c7 0x9c3168561063e)))) (q (q (q (w 0x1fc04189a88407 0x15840138a7b0662 0x29243ea407f8c5a 0xd6c24e87d70fba) (w 0xc4432f896f08de 0x277c2388737081e 0x45c1f6845b010a 0x1fc1cf83710b06)) (q (w 0x1e40418025144e 0x18b42b083310746 0x125c2eb8a7b0db6 0x10ec012407f804e) (w 0x124203fc07f0ac2 0xc7c0128b2308de 0x109c31684970ac2 0x115454a40858406))) (q (q (w 0xc7c1a78b31144e 0x1fc213862d0ac2 0x126c012407f892e 0x11bc03f44558406) (w 0x1fe24b802508aa 0x20c03c840f12b1 0xc7c013834f118a 0x11c403f862d0ac2)) (q (w 0x2032041c497004a 0x1dc40638a0f05f2 0x20c41e87f51106 0x109c0138a7b0db6) (w 0x125c012847100fe 0x80c012849b0e6e 0x18b429b84968107 0x1fe03f8085084e)))))) (q (q (q (q (q (w 0x158403f843b0105 0x1f4203fcb81004a 0x184c4dd408389d6 0x21603f83a7044e) (w 0x21443c889d10d5 0x175c11385fb15f2 0x3ac36d807f074e 0x1fa101c16d14f6)) (q (w 0x1d3a213c0250596 0x11563958877010a 0x1de416b82270e31 0x1bb4497896d0b7e) (w 0x175c2bc85ad0dce 0x124628e807f074e 0x124439680850ea1 0x14ca248ca7b0db6))) (q (q (w 0xefc50f8a1b05ca 0x123c50c83511422 0x1fc2308b3d074e 0x94238846d08de) (w 0x12e423689070972 0x16f21a8c07f004a 0xec4224448f967a 0x1126247807f004a)) (q (w 0x941db82930fe1 0x202224bca7b00fe 0x21f424b89a105f2 0xe2c01389410892) (w 0x1fc443f8b3d1072 0x1fc24783b714f6 0x46c4044533804a 0xffc2088b73048a)))) (q (q (q (w 0x149c24b887d0aee 0x1fc41908533084e 0x9c53d883910fe 0xedc1a88b3d0972) (w 0x1fc012848f0762 0x12444d088068237 0x9424783b908aa 0x2cf4017811b00fe)) (q (w 0x2121d8c29314f6 0x1fba042c7511326 0x1b6c1d884550922 0x9424783b914f6) (w 0x242c224811b00fe 0x21408d43b1804a 0x1cb443c8a7b0fea 0x9424783b90762))) (q (q (w 0x216012890b00fe 0x259c19d8ac50bf5 0x175c113820302da 0xee4397811b074e) (w 0x94483897b0f82 0xd4425c811900fe 0x221c14b8027091e 0x2143fb8b3d005e)) (q (w 0x242c042875314f6 0x9e01382f9004a 0x9c2938405120d 0x941a8848f076e) (w 0x281c090402780fe 0x9e5c08026810b 0x9c2478b150971 0x47a012c02500fe))))) (q (q (q (q (w 0x944564027881e 0x17842ed888080ff 0x46e01286fc8233 0x47e2ed85dd10fd) (w 0x80e0b2815f0e1d 0xd460128109089d 0x294a1d8c2d711ad 0x94453440f804a)) (q (w 0x5a43b144118916 0x57c3b144278e86 0x58c39844498f0a 0x1d140b68720889f) (w 0x123e113872688ab 0xa5614a81a30505 0x113a248c0251479 0x26fc42b444f82be))) (q (q (w 0x27e42018480892f 0x12e61b18a488903 0x14ce3c081650e35 0x213229bc5e31055) (w 0x2a943b245618bc6 0x1d940af87868b07 0x2f5438087868b7b 0x175e01288a710aa)) (q (w 0x2c1a2edc2330a61 0x2c3c24145fb8a5e 0xa6c2f74613894e 0x9451d87648c5b) (w 0x191e5ee82be8c8b 0x19262408bcd175d 0x11840128a3d0bad 0x1204324847d128e)))) (q (q (q (w 0x192423e8b4b1082 0x160c40f46498902 0x296c5e6893910aa 0x2fdc240802508c2) (w 0x297438345838c92 0x3fc16a83cb117e 0x1d9442b864510a6 0x184c0128bf710b6)) (q (w 0x2f3432484610b06 0x12045e688410902 0x8ec46487e88b07 0x2f142b880b901be) (w 0x294445c83cb0aee 0x215440f84610bae 0x216c3a2829f004a 0x2cac4c0885281bf))) (q (q (w 0x10bc3a2829f01be 0x2fdc42d885715e2 0x12042c1847d0c92 0x160c23e8841004a) (w 0x10a45d740df8902 0x10b42408af101be 0x9444a40df81be 0x177c2f188868b07)) (q (w 0x184e0128ad08baf 0x113c39981690ea9 0x19161488742889f 0x11ee23d8ba90641) (w 0x8d611a82370f3d 0x2172324c0250189 0x12744de4497892e 0x20045e684808cbb))))))) (q (q (q (q (q (q (w 0x9438240df81be 0x1ad601289848903 0x1c4235cc2f70f85 0x312366c75502d6) (w 0x9406f80c585ee 0x18de31b86c481bf 0x19e2062c0250189 0x14bc5d14679804a)) (q (w 0x1b4e5c2892c8d8b 0x1b32373c0251559 0x68410d42038406 0xa0c10e80650d9b) (w 0x18843278311029a 0x522376c0250cce 0x940a64149804a 0x104e0128412829b))) (q (q (w 0x53a0a5c0250295 0x94228414f804a 0x1136012844c88a3 0x106220bc025082d) (w 0x9420a4419804a 0x114e0128452882b 0xe421cac0250729 0x941cb4391804a)) (q (w 0x1be601288aa872f 0x295a37ec025142d 0x944644705804a 0x1cde0128a7e8e4f) (w 0x17623b0c0251171 0x9452d45d9804a 0x1f0e01288a48ef3 0x24a23eac0251499)))) (q (q (q (w 0x9453947d7804a 0x1f960128a5e8fbb 0x293a3fec02513a1 0x940ee4835804a) (w 0x18be012862e83bb 0x97241bc025117d 0x945e4425d804a 0x1c1e0128706907f)) (q (w 0x169244ac02517cd 0x9412745a5804a 0x1b3e01286ce849f 0x183244ec02514dd) (w 0x94533460d804a 0x39601280e4914b 0x2602453c0251285 0x944fa48ab804a))) (q (q (w 0x22be01288ae915b 0x29b245ac0251249 0x9415048b9804a 0xa8606188b4804b) (w 0x1dea45aca79082d 0x5f20b0cbdf02c2 0xa1c47048bf85f2 0x23064918418850f)) (q (w 0x1922461c06b0299 0x22440a548c98436 0x1a7a470c0f51362 0x3d40a5469f86e2) (w 0x23c61f48a5891d3 0x292a47cc53516cd 0x522102caa9040a 0x26605d80ed0132))))) (q (q (q (q (w 0x1902076c6210bb1 0x1bd40b3464188fa 0xb5c2ec807f0cce 0x242c42c49078bbe) (w 0x244603f865e921f 0x24bc3bc49238616 0x58c17f8790924b 0x24a63ec890f0e9e)) (q (w 0x11a2496c3590075 0x178c01249418d3a 0x16ca4a1c29f004b 0x1ed40e48321080a) (w 0x289a279c4f3099e 0x19e24a5c353069e 0xf044c3495987a6 0x259e07a865492bb))) (q (q (w 0x3a24b7c2450ca9 0x2ec43c9497194f2 0x25fe118864892f7 0x5f24c0c4ad0fa1) (w 0x1b0c296498585fe 0x240450085d68a5b 0x23c027820a8baf 0x8cc5b2404f8742)) (q (w 0x17962f28856811f 0x1b0e36889f9128d 0x220a480c5e31019 0x1f4571499f8bc6) (w 0x79e0f381e9000a 0x1fa24d0cb831575 0x2b624b7c85912de 0x7d4525855509ea)))) (q (q (q (w 0x23e41388bd8934b 0x4244b749b18bae 0x270c47c8bd89377 0x20224dec5d70ba2) (w 0x10e42f249bf848a 0x178c43c443997ee 0x27462f18b1a9393 0x23144b582130c91)) (q (w 0x84e1a7831f0872 0x277e4a38b4d1361 0x15341cd81c91191 0x9c44ef81e717b2) (w 0x14d436185b3058e 0x28bc5b985cf15ea 0x10142eb89b307f6 0xdbc10983210866))) (q (q (w 0x9d40a58786858f 0x152c1d1806502ae 0x2dcc0798af5058e 0xc8421985d707f6) (w 0x22cc42c41578426 0x186435d8505093e 0x2154254885302ae 0xdbc1ad8433145e)) (q (w 0x146c1fd84051366 0x175c109832115ea 0x4a40a8817c82af 0xedc24d890b0746) (w 0x10142e78157128e 0xc841fd8b731366 0x5f20a8c5d70426 0x126c485812902a6)))))) (q (q (q (q (q (w 0x175c20285cf128e 0x1e1c15087448253 0x43c418849104ea 0xc8c1cc81290866) (w 0xfec5b980f302a2 0x84c36189b30642 0x28042f241298bae 0x1792094c12917ee)) (q (w 0xfc20a8cbf7138e 0x26d453483fb150e 0x175c10986c31366 0x65c4e841298252) (w 0x1d420a9c1950326 0x5543c941578bc6 0x19421a8751129a 0x178c41e85e302b6))) (q (q (w 0x283419186c30642 0x175c486849b0742 0x5564a383b70426 0x25d405a82110e81) (w 0x10142018c1713be 0x13ac5a582050642 0x4a451083a1134a 0x1b0c1098155138e)) (q (w 0x9ac10b41938bae 0x72405a85710cfe 0x13ac26684d3095a 0x7a44644195982e) (w 0xb1426582870016 0x15c42b6867f0a9a 0x305c2eb80b51522 0x20045b687e8832f)))) (q (q (q (w 0xa2c2eb8a810546 0x14d433f85d48393 0x1a3c32781c917b2 0x13cc26780e90342) (w 0xe740cb84ad10b2 0x13ac60b81950646 0x4a442086c31062 0x10142eb8b4b13e2)) (q (w 0x2bd20e4c99707f6 0x1a42102c5d70a6a 0x270c5ec401f803e 0x175c2d984f70a96) (w 0x1e1c4dd88008423 0x192417f82f704ea 0x20c41388bd9054e 0x81410885cf0516))) (q (q (w 0x10144f881291082 0x84c4e38193132e 0x15b40aa85d70d86 0x10141fd81c90952) (w 0x271c0c989971696 0x54410985d702aa 0x2d2c0a841558426 0x2b5c0a8c2130bae)) (q (w 0x1b0c4a38bf7076e 0x64e0aa81290426 0x2f400f42059402 0x1b5c47980e904c6) (w 0x141200fc3d30d12 0x127c00f86bd16d6 0x1d1401e856d10b2 0x10141fd843706f6))))) (q (q (q (q (w 0x175c2da888d07e6 0x20c40c985e306b6 0x214c09488410d86 0x12a40aa87ab1026) (w 0x2b5c102815110aa 0x4a410986c302a2 0x277c2e7401f82aa 0x27bc1908405182e)) (q (w 0x175c4a385e50392 0x1dc200fc01f0426 0x42449e816f0bc6 0xbb445f40bd81fe) (w 0x24ea0b7c5d70b9e 0x13fc48083d3017a 0x1b9c12c419382de 0x267c1fd857104de))) (q (q (w 0x1541d183230326 0x2c5fb83b71546 0x544094856106f6 0x1b0c0aa835b086a) (w 0x100c2eb801f0866 0x15c42e782c5080a 0x2a8c1918193133e 0x158402a83b70746)) (q (w 0x10d40a8837b17ee 0x101420183fb0866 0xd6c09486c30bae 0xc8200fc01f02aa) (w 0x7e00f80558426 0x2312094c9d315ed 0x14c41a780898112 0x23c32441518642)))) (q (q (q (w 0x55a047caed0416 0x23c55d83230542 0xba427f890114e2 0xc7c20283fb0b9e) (w 0x4a429a89d102a2 0x18f449689f91696 0x237c5008bf7127a 0x5e40b9815b0bae)) (q (w 0x4a600f849b02f6 0x2a84047819b1259 0x5ec0bc817305e6 0x173c57a8535003e) (w 0x2b541bd8b73080a 0x4a424d89f91776 0x175c1fd831f1696 0x8dc027415197ee))) (q (q (w 0x54c4e880770066 0xdec0a889c105d2 0x2b545a585cf0a6a 0xc7c20283fb15ea) (w 0x27e45dd801f02f2 0x4a424d8bf70bae 0xd3c044896a8067 0x2fdc4fc80330886)) (q (w 0x280400f849b02f6 0x1ec119821a8067 0x23c324892d0046 0x1b4459881e70c02) (w 0x14bc1778a81021e 0x2fcc2e789df182e 0x175c4de853517b2 0x251c00f85e50d62)))))))) (q (q (q (q (q (q (q (w 0xee42f240238066 0x1922019c01f0776 0x8c22c804f8466 0x7e2f2801f0066) (w 0x152044c4851219 0x175c011801f08f2 0x8e40f801f8066 0x27a428d8aeb0d15)) (q (w 0xce24f832b14ea 0x1560eb81d50a59 0x179401986d11061 0x2e2a019c023128e) (w 0xcc42c858d1166 0xce4a385d71082 0x2bc14383570b65 0x1634499856d150e))) (q (q (w 0x25bc07a8764811f 0x8cc17f82750f0e 0x20c42e784770c92 0x2f6436889b114d6) (w 0x16cc29a828b039a 0xcc047854f0aaa 0xac4254885310aa 0x4a62eb89470bca)) (q (w 0x4a20a8c9b30d19 0x2e2421683790b8a 0x23c0a8831f06ae 0x175c42a84a90066) (w 0x214c2f28947003e 0x17942eb8b4b0562 0x83c324403393ba 0xd3c094c4d3011f)))) (q (q (q (w 0x26c42e784030642 0x12b42c68bd3039a 0x292c47386d10fa2 0x7c2eb803309d6) (w 0x214a019c5e5128e 0x8c28d8a750106 0x210442a84231062 0x7c4f88b4b1486)) (q (w 0xfec202856d10b2 0x251c2f28033176e 0xcc5db8af50bae 0x65a011c5e50bae) (w 0x290c0ca833f0052 0xfec5a584ad0952 0x2edc01184050846 0x27c44a3801f0bae))) (q (q (w 0xf142f2803306a6 0x8e00f803306a6 0xa60118a011391 0x8c00f8a010a6d) (w 0x546500899e8067 0x8c2f18a0110e1 0x175c57a8b2282a7 0x5560118499092a)) (q (w 0x26020abc3ef0045 0x4ba0c9c01f0ab2 0x96405582f30016 0x173c17d82f704de) (w 0xf0c0c9899f0ae2 0x10144fc854b0a6a 0x126459183fb080e 0x175c2978157092a))))) (q (q (q (q (w 0x2c8a097c02302aa 0x8c24a84991166 0x554297812f0952 0x29d449f41938bae) (w 0x4bc0a9819302a2 0x27e41fd8a430ac2 0xcc01481571646 0x175c0aa851b0a5e)) (q (w 0x8c24c8495003e 0x2f415f412f8c92 0x1b0416285ff1202 0x2a8c459849d0a0a) (w 0x290c2b08363025e 0x146c0148033003e 0x100c2e782cf153e 0x2d2c20285710476))) (q (q (w 0xfec01184330bae 0x1d4406387f482ab 0x8dc0b741578bc6 0x27440a984ef0aaa) (w 0x146c29a82e914ea 0x2f44808ae90b9e 0x1014343893908a6 0xd8c0978aa3086a)) (q (w 0x5441e980290066 0x1584210893f02aa 0x100c1fd8b4b1486 0x8c21985d7003e) (w 0x13540d786488053 0x55c25680e90646 0x27a40a9843511e6 0x108449f80330052)))) (q (q (q (w 0x290c2b0815502a2 0x7c20183fb1696 0xa601184330bae 0xce0fc81f10581) (w 0xc844fc83570fa1 0x5562378378817b 0x24e457484610899 0x29d41e986870a36)) (q (w 0x5542b0836313d2 0x175c4fc8153127e 0x272400f85370046 0x54c25680bc82a7) (w 0xa400f85d71696 0x8c500802302a2 0xd5c0148320803f 0x261205ec12f0a9e))) (q (q (w 0x27442ca85cf05de 0x1924555896b0462 0x14d4485832106ae 0x28042eb8029017a) (w 0x8c097849b003e 0xd5c094896a817b 0x175c05e890d069e 0x2c5c46e41298046)) (q (w 0x2c741ab81290952 0x2f4486846f179a 0x175c0978029003e 0xbec3f8401f8046) (w 0x10e44e38bf68053 0x126a00fc023003e 0x13d42aa4023877e 0x4a62978986817b)))))) (q (q (q (q (q (w 0x2c7a097c5351525 0x26cc2e7415180fe 0x55600f86f882a7 0x184a0abc3d30831) (w 0x1ee43b2416f803e 0x1fa0c9c01f1002 0xb3c0b74195803e 0x6be19484bc832f)) (q (w 0x1f720e4c0c30829 0x7c3bc41cd803e 0x1f0a0f8c6d503cf 0x7c3934205803e) (w 0x28ca108c2450417 0x29e420c421382c6 0xa1e49285be84c7 0x812150c01f0c5d))) (q (q (w 0x2cd43bc42a394f2 0x114c246871c854f 0xc9449c846508c6 0x1b243bc8a51065a) (w 0x12bc31742b186c6 0x61428542c5896a 0xc4c15842c78302 0xb1c1e986c9058a)) (q (w 0xac61b187790d76 0x114c0a7838f0831 0xb1e00f8582858b 0x1e0a174c8f50fa9) (w 0xeec2a942ed85f2 0x85417684fe85e7 0xbb650587d4842b 0x524189c5fd0409)))) (q (q (q (w 0xcfe2778554864b 0xba1ccc21d0d69 0x9ca017c7cb05ee 0x1afc3ea427184e2) (w 0x14742ee828684e7 0xed410383a2850f 0xe6e1a68070840f 0xa0c130809b0be1)) (q (w 0x199c327830d04fe 0x5442ec82250442 0x101e13085f087e3 0x167a216c19d0ad1) (w 0x168a219c5770a36 0x10d6486847909da 0xbb213cc279024d 0x7c2ec42ed86c6))) (q (q (w 0x118e1b184528873 0x2342232c9250b85 0x7544c54495803e 0x52c1608043002e) (w 0x23f43e185fd0fca 0xba437144cb8ef2 0x197c3728a3889e7 0xeac1d4867289ef)) (q (w 0x116622c849a8a5b 0x14c619588b50f85 0x1192240c01f0901 0x88c316446585ae) (w 0x14de187830d043e 0x116a2a5cbc30745 0x1ee22a6c457175a 0x8740a8454f82be))))) (q (q (q (q (w 0x37407086a28ac3 0x3860f8856281bb 0x126c1dc807b0a95 0x9cc28541f18772) (w 0x152e149880c84e7 0x12522b4c01f02a1 0x281a224c7ff0892 0x192224ac0710876)) (q (w 0x24a44fb41f183e2 0x20222e1c7f30f22 0x18922e2c8490212 0x7c13945d78712) (w 0x66429a896884e7 0x179612287dc8bbb 0x2f2a2f8c8ff14c1 0x31c300c417123a))) (q (q (w 0x2f2c48c89aa8c5b 0x1a1e00f88ae8c7b 0x136417d87f30526 0xee442c468b9106) (w 0x21bc19b83a30d1b 0x1a2e368807b0d16 0x14c0ff850f03d1 0xcdc0db81ff8436)) (q (w 0xe841d185550aa6 0x21f41dd823316e2 0x1ec17d82f70d16 0x2162287c649036f) (w 0xbec3f945558852 0x220c11387d90d6a 0x24a4287872b0aaa 0x221423083b08a1f)))) (q (q (q (w 0xf2c43b8ab108b6 0x212c20c876f035a 0x2d3c06980f301ea 0xbfc3f98791094a) (w 0xe8c191892905f6 0x1d3c21e8858835b 0xb5c03f865f17da 0x1e443ec82fb0fe6)) (q (w 0xfe42c343b18922 0x1bd416b84650b7e 0x11f442c455580fe 0x202c4ab82d7110a) (w 0x161e00f89290b06 0xf2c19188c10291 0x117422b83a501e6 0x1c0c1a981ac8d17))) (q (q (w 0x1bd43108a791106 0x17643e186b5110a 0x1a2c1b7840f00fe 0x24a417d87f301a6) (w 0x14f400f84910f22 0x1a2e2c3880b0c92 0xbec3f980d30df1 0x24a434580650fb2)) (q (w 0x1a2e00f84910f22 0xe9c5c78abf10b1 0x255c2e8851b0a8e 0x160c44286cb059e) (w 0x202c494840f00fe 0x1a2c2c3c587003e 0x143e28785868d17 0x1fca2c3c68b1076))))))) (q (q (q (q (q (q (w 0x188441d84a50dce 0x212c08485d90a1e 0x12443c889290b0e 0x6b2287c01f1016) (w 0x6dc03d883b0d1a 0x17bc1468a9c835b 0x1b403781411312 0x219440b85c3094a)) (q (w 0x12443c889290f6e 0x243c3a741b78fe6 0x51c39345878522 0xc3416882b50bde) (w 0x219440b81050b0e 0x12443c889290f6e 0x161e00f807f0cbe 0xafc2e1c2d10321))) (q (q (w 0x33c03689890be6 0x18843f2814b0192 0x1a2e00f85d90bfe 0x29e40d688290b0e) (w 0x17643e186f50c42 0x1edc432881700fe 0x7c24887911252 0x1f6439582fb0fe6)) (q (w 0x143c11282270442 0xb40ff41ad9016 0x2f8417983a10746 0xeec17d823300f6) (w 0x3b607688d2805b 0x6b443e802d0c91 0xbce0a2814a83ff 0x33c146828f05a6)))) (q (q (q (w 0x1be40a885830c42 0x1a7a287c01f0bb2 0x1f3c3de88c707d2 0x52c41d884b01e6) (w 0x188405c80d311a6 0x1e4449485d90df2 0x17ba2c3c01f0922 0x50c0a382bf05a2)) (q (w 0x1c9c0a0865a8287 0x17fc4c481430fca 0x160a0a1c01f0bb2 0x194c0a1821f05a6) (w 0x1a400f807f0cbe 0x219440b858700ce 0x12443c889290f6e 0x33c0a0814a8b0f))) (q (q (w 0x17bc2ec86f90c42 0xc44186821f05a2 0x1e443db8865102e 0x7c49486530922) (w 0x33c10f82f28cb7 0x176437c850f0c42 0x1edc4328817051a 0x7c24887911252)) (q (w 0x7c49486530cb6 0x19448882fb0fe6 0x192417d87f30b0e 0x7fc395801f1016) (w 0xdcc0f1851883ff 0xa4c1d8888283c7 0xc842978af485e7 0x17ec276888886e7))))) (q (q (q (q (w 0x12ac1b9852f160a 0x4a41bb4373934e 0x17ec2978bab0956 0x212c4d989ae8253) (w 0xb042d581090aee 0x197c33186511132 0x4a44418293061a 0x2c0c26b86c5059e)) (q (w 0xdcc0e9820d0bf6 0x7c24887911252 0x175a094c2fb0fe6 0xbcc4d5420d83ee) (w 0x1fc00f89290cbe 0xbec3f98129110a 0x4a6324887d003e 0x42442583dd1485))) (q (q (w 0x205c0db868b1076 0x1e4449487b710ca 0x193c31088290922 0x6de3f9801f0bb2) (w 0x142407985b91095 0x7b40fb82c105da 0x1aec2ec85ff03e6 0x1bc0a142ed8ef2)) (q (w 0x143c169828f00da 0x1fc32f830f0622 0x10c43a742f3803e 0x16bc060883b1106) (w 0x70c0e08897169e 0xbb452181b71096 0x1b9443b840307f6 0x7c2ec862100fe)))) (q (q (q (w 0x1e4441487f305e6 0x21943db89290922 0xacc18641b7902e 0x7c0dd81c104fe) (w 0x8740db8b6e85db 0x1f6417d87f305e6 0x21f40ff88290252 0x1edc4328817035a)) (q (w 0x202c24887911252 0x6b61b784c48253 0x126a0dbc0c11171 0x27ba0ffc47d02ee) (w 0x280a1b9c0f106b2 0x278a1d8c5b30b32 0x8b43bb44c5876a 0x208c02d881a8a13))) (q (q (w 0x143e40e8829104a 0x161e3a281630f0d 0x214a298c01f0a61 0xcac0ab459992ca) (w 0x3ee07d876a82af 0xf261d184990791 0x1e443c5896301c1 0x305c21b82ac81c3)) (q (w 0x6640ce84e90b1e 0xd1c1a48542855b 0x12660638416868f 0x126a2d9c5f10e09) (w 0x2261db8a650112 0x248a2dcc3cb0825 0x2bec3c045d7803e 0x194e00f8ada8be3)))))) (q (q (q (q (q (w 0x247a32dc32b0b71 0x1dc199468b880a 0x164c1f085708667 0x1a4655885bc8d1b) (w 0x26aa34fc58d0ad9 0x253c52146b18bbe 0x7c60bd81f08d7b 0x22b2280c5e30a01)) (q (w 0x604260415d82ba 0x178e0af88e08983 0x18f2360c2970c59 0xc7c262463d8bbe) (w 0xc5e18b866a898b 0x229a02ac18100a9 0x7c18741198232 0x17862f088aa861f))) (q (q (w 0x462232c5df08c9 0xab429c41198b4e 0xa4c3bd42ad9756 0x1b0e16d89148cd7) (w 0x2c8c1fd8b4b1485 0x1b8e2778a7c8d93 0x1be63a180c10fcd 0x1c7639d829f1019)) (q (w 0x1fea395c2970ec1 0x1d063c0881d0212 0x20023a7c10908c5 0x21043f48745036e) (w 0x224c37b476f8f0e 0x1bde4a2885710b6 0x1f7a3c8c66b0f25 0xa4c43f454b8a96)))) (q (q (q (w 0x2f7444e47b78fe2 0x2d41048a908f97 0x1f4614986b0816b 0x6dc39f47dd909a) (w 0x1e0440e87e30ff6 0x1e3c11387108f03 0x202e06c80b08fe7 0x254c3ae82e5101d)) (q (w 0x20a62ca8bb8902f 0x104a284c2310a11 0xedc02948318656 0x179600f85e480a7) (w 0x1c8241dc3cb0829 0x2c6241ec76502d6 0x27942b8437586ea 0xc82425c59504de))) (q (q (w 0x212c3bb8b85156a 0x212e0f684c08eef 0x216615f82bd008e 0x191e3aa82d50c8d) (w 0x8ae115822f172d 0x2c9a117c3890cd9 0x1a2a018c0750062 0xa8c479407588fa)) (q (w 0x219649781e68cdb 0x1f2c37a8939049d 0x93e5ee807f0ef2 0x21e23e5c429005d) (w 0x2942437c7ef1346 0x7c4ac4877803e 0x1f5600f87d49107 0x7c24948859176))))) (q (q (q (q (w 0x3dc5ee875c8927 0x274a07bcbd10ffe 0x30c19248898a6a 0x229e16a875e911b) (w 0x17f43f189cd0e2d 0x22ae3f287c301a6 0x14ea417c82f0fcd 0xcb420b48ad8462)) (q (w 0x1e3c0af876c917f 0xeb61d68ab69193 0x212443a805b10d9 0x216a43ec83910fa) (w 0x5ac3a8872d0736 0x1c1a048d182d2 0x237614f87308683 0x7160e281bd097d))) (q (q (w 0x2f619089970179 0x77a25fc4a70159 0x2ae406f41df88fe 0x27b414481b491c3) (w 0x16542e788e107ce 0x134c0e3820f170a 0x13b457f896b1112 0xfac1908b4b066a)) (q (w 0x1d140b48764836b 0x201c24f8804838f 0x2ccc4a583208513 0xba600f82e8866b) (w 0x1102189c313029d 0x11062c6810f1402 0x222639481650f1d 0x58c0b2890b0e19)))) (q (q (q (w 0xc264fd830891c3 0x215c42a859900a1 0x1e1402d878c80a3 0x2fd43e148f58f16) (w 0x1d440b187929203 0x1714109874c921f 0x29e420a49118f1e 0x1ac44488896922b)) (q (w 0x247e04086489233 0x542491c9971575 0x14fc2df4151844e 0x242c3b2430b8616) (w 0x14fc46e86fc8a7f 0x1f84265453f8ee2 0x60404d827b0fd6 0x1c1c3f2822304be))) (q (q (w 0xb5c2078613113a 0x171c2b845df8bbe 0x2e145ba45c796a2 0xac3de400d801a) (w 0xae5028a091682 0x37c55c8b2b13dd 0x2d4409a492593e2 0x2d843d8413584b2)) (q (w 0x207a12cc181030a 0x1552208c8550822 0x2cdc2ae85558dc2 0x147416c85070ffa) (w 0x17642ff88950d7e 0x1552494c2d7050e 0x4ec1404555966e 0xa3411e86b10e0e))))))))) (q (q (q (q (q (q (q (q (w 0xb5c2ec864f0cce 0x29840848468925b 0x155434e8245138a 0xb5c2ec85ff166e) (w 0x11a64968465070a 0x24a42ae86070a89 0x25b416c85070ffa 0x17642ff88950d7e)) (q (w 0xe1416b828707f2 0x2b1a16cc51d08ca 0xa3c1c282d90696 0x25b425186cf0a8a) (w 0xfe42ec8667112a 0x147423282d7050e 0x20ac4bb84fe85b3 0x140c2ad83910826))) (q (q (w 0x105a1c8ca790cf6 0xf642f98395002e 0x292422380a106d6 0x136c43883910ace) (w 0x20643dd86730692 0x1f0c53c867b10ce 0x1de436a88950d7e 0xa1c1fc853d023e)) (q (w 0x75c28e846505ae 0x2863418677101a 0xc6c1bf849f09cd 0x225435f85410142) (w 0x14742aa8b3708ca 0x644406853d023e 0x219c11287bb0442 0xd2617f87928143)))) (q (q (q (w 0x12b4050883508d2 0x19242ac8245138a 0x1eec16c89290aaa 0x17642ff88671032) (w 0xa1c1fc853d023e 0x21e428e846505ae 0xd243ed40a1901a 0x47c050892d0693)) (q (w 0x502050c80d0a7a 0x47e0a6814900d2 0x54600f816502a1 0x1d4030805f04a1) (w 0x18623e849b077e 0x4a203ac7d30289 0x6b448d412985ee 0x6b60ca865e828b))) (q (q (w 0x40c3f2809d08a5 0xdea128c7c30d2e 0x4a43ec405d80ba 0xe1e1c388ca8253) (w 0x3043f282b50501 0xa0a1c8c5d90c9e 0x23fc4744395852e 0x26c5ca43d994c2)) (q (w 0xb0415f803303b6 0x139e2e489ae88d3 0x22722a0c5fb0d89 0x32c162455d803e) (w 0x99430942c587aa 0x172659b8a37050e 0xdbc19c80810749 0x184c15a87268673))))) (q (q (q (q (w 0xae22ecc01f0fca 0x11dc1e5845d06b6 0x15e414346079562 0xdde1db83768c27) (w 0x1b3e2d583070a91 0x4a2393c23317c1 0x24c409447799736 0x1c5c03587e28f87)) (q (w 0x1cb4035882a8fb3 0x1d3406387f08fb7 0x206623789a08fcb 0x20d63a280c7168d) (w 0x1b2623780890d91 0x4a244ec46f08b5 0x2c1c5d145758aea 0x21604281289197))) (q (q (w 0x4a247fc0d3005d 0x27e45eb48ed91da 0xd2407a87709237 0x24b6485891a9253) (w 0x15a21a0c3410251 0x24ee3c889318fe6 0x202446688c90b05 0xc1c4574583803e)) (q (w 0x1c21d5c3ab0a92 0x16f421d820313de 0x138c1d548af889e 0x1fe00f807f0d96) (w 0xeae3ca84a30ef9 0x1c32452c01f1149 0x1cca388c71102c6 0x5b6388816d02ca)))) (q (q (q (w 0x7c1e985790c5d 0x1c460848aae8c5f 0x24f6083836508a5 0x2012162c1030589) (w 0x290249fc809150a 0x21622cbcb0b0b2e 0x25160e08245051a 0x4a21f3c3e70251)) (q (w 0x1654094425384a6 0x15be2b781288b2b 0x4a22b6c56d0251 0x129c09445718ae2) (w 0x12b62ac84ac894f 0x4a2188c01f0621 0x164c094458d8b1a 0x16b600f85ac8b27))) (q (q (w 0x16a22d7c01f0b5d 0x7c2d545a9803e 0xf7e1ef81288b57 0x4a21f0c3e10251) (w 0xfb409443e587ca 0x151e00f854687db 0x15122a1c01f0a85 0x7c2df4545803e)) (q (w 0x170600f85c08b7f 0x4a212dc55904b5 0x95c094458f8b1e 0xc3600f830c84af) (w 0x4a22a4c01f0a91 0x1564255494793ce 0x252e2ac89b68957 0x4a239bc01f0e6d)))))) (q (q (q (q (q (w 0x7c352494d953e 0x22a645481288d4b 0x4a24a7cb0f0251 0x7c3b048a19142) (w 0x162600f85888ec3 0x4a23ebc01f0fad 0x16740944953956a 0xde62ac83788b3b)) (q (w 0x1c224abc5591329 0x15645744709803e 0x1b7e36f812892b3 0x1f4a459c8b30251) (w 0x26b409447d3803e 0x257e4af812892c7 0x7724b2c01f1321 0x24cc09441dd803e))) (q (q (w 0x25a654481289267 0x4a24b7c5591331 0x2c440944975973e 0x16862ac85a09303) (w 0x4a24c2cbd30251 0x2b2c09448d591aa 0x1c1e00f87069317 0x4a24c8c01f17d9)) (q (w 0x1454094499597c6 0x6e60dc81288a2b 0x46a38ac7150251 0x7c37f411b803e) (w 0x1bc600f86f08dff 0x462072c01f01c9 0x290409441198ab2 0x7962ac81e49333)))) (q (q (q (w 0x4a245cc01f1171 0x2b409446438c86 0x37e06f8128815b 0x1bb2090c1210251) (w 0x7c33c46ed803e 0x85e10b81288cf3 0x153a34fc69f0251 0x7c2f1454f803e)) (q (w 0x132e00f84ca8bc7 0x6da1f8c01f07e1 0x7c3dc41b7803e 0x14de00f85368f73) (w 0x13ca158c01f0561 0xab409444f3803e 0x143e2ac850e855b 0x3821a3c01f068d))) (q (q (w 0x7c15340e18ab2 0x1a363468128854f 0x4a2361c01f0d85 0x156443e499f968a) (w 0x2d605a812890fb 0x4a2455c01f1155 0x20a409446d38da6 0xeb600f83ac9053)) (q (w 0x1caa127c01f049d 0x7c076472b803e 0x1e0600f878081db 0x1dba1bac3750251) (w 0x1ddc094476f803e 0x21be00f886e8eef 0x4a2492c9250251 0x7c2b041b5836a))))) (q (q (q (q (w 0x77e0ef81288ac3 0x4a2220c4410251 0xc2409444bf897e 0x171e2e381288613) (w 0xb62208c01f0821 0x7c18542d9803e 0x1d600f80748617 0x1552165c2cb0251)) (q (w 0x15644804555803e 0x7c1c84901803e 0x94600f82508723 0x1b3a2e4c01f0b91) (w 0x156441a401f803e 0x4a62cb81288ab3 0xb4c15d81ed061d 0xa3c146827b0bde))) (q (q (w 0x202215dc5ff0cce 0x89c2b44597919a 0x20d616a816e8d9f 0x5ba466c29102dd) (w 0x205c0b749a18526 0x197c4898bca9347 0x1f5424f8a76934b 0x26b616b85be9357)) (q (w 0x26c640381dd1009 0x8424dbc4d91585 0x26ee3a687f10522 0x15c44dec5770ec1) (w 0x271e037814e9387 0x1fa24e4c6db0df9 0xfec1bc49d193f2 0xb3c16343799486)))) (q (q (q (w 0x277e1cd871693bb 0x5824f1c90b0fd1 0x29e447989e30922 0x27443f3802f040a) (w 0x115c1fd895693cb 0x250c485873892af 0x27943f4846f0fea 0x279e50087e893cb)) (q (w 0x1ce43ad816913c9 0x27964f387e91216 0x1fdc4f389c90fe9 0x27263f4890b13ca) (w 0x15e432c822f0b7d 0x279648586da845f 0x1fd24f3c5a70dfa 0x84a4f3c9e71402))) (q (q (w 0xf2c3f3845b01e6 0x17f453c81c911e6 0x1dec0178bdf040a 0x279c3fb873908fa) (w 0x124448589f91392 0x277e4ef87e89393 0x15c21b9c40b06e5 0x12443bd440b8476)) (q (w 0x278e4f1873902c6 0x5ba4f3c3cb0ad9 0x278c3fb89e985ae 0x278c01249eb8fbe) (w 0x1ae43fa89eb08fa 0x280435cc90b0db6 0x27b6116864893d7 0x27d64d98535160e))))))) (q (q (q (q (q (q (w 0x28444cb8bb70789 0x17441008b0711f2 0xf1629a859d13ea 0x155c3a282910ac1) (w 0x26cc27a89f1021e 0x2b3a4fac53508de 0x20f44fa43c18782 0x14d44d984f50782)) (q (w 0x27524fac47708de 0x8042a889f50b62 0x16c629a89f50ba2 0x5bc0ad86c91001) (w 0xbfc0f049f58a96 0x8040b78bcb0276 0x16c44b782cf01ca 0x7861e284390c9e))) (q (q (w 0xa4c30a80f50691 0x9dc072864903c2 0x16c44b782f1059e 0xb3c13b89f5078a) (w 0xf142d8896f05d6 0x16c6468877083c3 0x25ba468c2f112dd 0xc841ab85570402)) (q (w 0x275429a89f10806 0x16821abc19d1296 0x1732201c19d05d6 0x155e42d8535137a) (w 0x155c23e87610b61 0x14d42e885cd0aee 0x168650885528aaf 0x71a4a5c535129a)))) (q (q (q (w 0x171c2b880a906e6 0x2edc2c985cb07fa 0xabc4a5883d16ce 0x155c17582f10402) (w 0x6640ce827706ae 0x1a140cec15b0a6a 0x6744c9890b04ee 0xfc49b8572833b)) (q (w 0x12442de403f82b6 0xd5e27a83c0855f 0x14d41ab8af1025d 0xd5c087845486af) (w 0x67401f819d055e 0xbc429a83f6807f 0x2eac1168638833b 0x1a242ac41998332))) (q (q (w 0x1b44087802f0902 0x14d413b8975033a 0x2bf20cec2f103c2 0x674468422d960a) (w 0xd5e3798648855f 0x14d42e8847d10b5 0xe64583437385e2 0x67401f83730642)) (q (w 0x14d417882af03be 0x2fa45b6877c833b 0xdce0698324855f 0xe663af88350ff5) (w 0x3fc3dc82d50249 0x496423876b100e 0x21a1e0c2d501c9 0x17dc36e86b704f2))))) (q (q (q (q (w 0x9e6146828f0c4e 0x15840b782cf1195 0x14f4401879d04f2 0xfc29a81eb0b6a) (w 0x31424086d70d5e 0xff645e89ee87ef 0xbac29a89ed1195 0x2d2c2d383f70512)) (q (w 0x100c2a5819687ef 0x232a0cbc53512de 0x115617585350ac2 0x254427ac431005d) (w 0x208a2abc84510ee 0xa443a4855707fa 0xbac2e8846108aa 0x2d2c1fb880510d6))) (q (q (w 0xfc29a8277032e 0xf043b4419783c2 0x2e1c13c42eb94c6 0x6040e98843134e) (w 0x271415e829301fe 0x16d429e82d50f72 0x914255803f03d6 0x1abc21c85ff0cce)) (q (w 0x65c17584810dae 0x1daa07fc1e1033a 0x2d2c07d43c1893e 0x3ee29a85cd0aee) (w 0x269c14983c104f1 0x3ec16781fd02de 0xbac07f87570ece 0x91424086af0dae)))) (q (q (q (w 0x16d429e84ab032e 0x7840ce803f03d6 0x15dc580819881f7 0x3fe29a85cd12de) (w 0x24a20c9c6850325 0xb3c33f89c51342 0xfc13b824501fe 0x10e42ff80fb033a)) (q (w 0x2ce207fc4810dae 0x12b436285d1077a 0x14d40cc8aa90cfe 0x172c21a8800832f) (w 0x198c44c85ab0aee 0x135c406854b061a 0x226c18641998aa2 0x3fc0cc41eb8b56))) (q (q (w 0x25bc20182cf0402 0x14d413b80fb032e 0x3ee0ce803f03c2 0x216c07fc29303d5) (w 0xfc29a855109ae 0x14d447c8974832f 0x65c05a819993e2 0x216a0cbc9ed01f6)) (q (w 0x172a0f5c03f1342 0x15dc0f585350332 0x2d20cbc0fb032e 0x10d42ee41998726) (w 0x66607d81970332 0x66410e803f058d 0x174410085a0807f 0x65c29a894d007e)))))) (q (q (q (q (q (w 0x274c1ab403f81f6 0x17342048a11121a 0xfc16789750ba2 0x102424180fb0a6a) (w 0xfc16785d10b9a 0xfe29a81e1033a 0x3ee1408c0504fd 0xc844b5804f04e9)) (q (w 0x27fa0cbc5bd08fe 0xbf44f14199869e 0x11f4248858683d7 0x1cd418a873e83fb) (w 0x31c258857b089a 0x1d8434b80cd01aa 0xf4c102866d0d0e 0x39c02581588403))) (q (q (w 0x802025c063011a 0xd1413b804b00f2 0x16c41ac85a7148a 0x113c0ad8a010db6) (w 0x9dc10a8027038e 0x71c22783bf03d6 0x243421389f9004e 0x11840e3847908de)) (q (w 0x16f41a6802783fa 0x18e44e86908097 0x1f0c05680a91329 0x15dc205407992be) (w 0x1d6c30e87168153 0x2b64f189eb092a 0x14bc2ce822d0641 0x2c744c540e7894e)))) (q (q (q (w 0x177405141598a5e 0x11bc2e880e702b2 0x2cfc53040a38a5e 0x197c2a780a30fee) (w 0x87410f822311fa 0x27342f186190c2e 0x1fac24a87170fb2 0x4e40b0838b13c6)) (q (w 0x3d44e8802f0196 0x28e3ef89eb0eb6 0x1fa405180ad0fe1 0x274409c81610fbe) (w 0xe3423485428147 0x3d416e88e900da 0x1fa431089eb0eb6 0x79c21c896d11fa))) (q (q (w 0x1f843cd87f7112a 0x1fa2056c7df13c6 0x2b40dc86df0876 0x4e40b084fd0fe2) (w 0x1fb445084d701a2 0xc8c4e8802f0656 0x2e944d440ad8146 0x266446a87a3000e)) (q (w 0x13b419083e112a6 0x1de445081cb015a 0xc8c19587ed094e 0x28e4e8802f0146) (w 0x2b61e783f90541 0x1fa2073c34b035d 0x9ac12d41af9392 0x72e2bc87d68373))))) (q (q (q (q (w 0x8120f5c2930619 0x18dc29441fd84c6 0x16ec15342018942 0x9141e980e51106) (w 0x98e43288d6845b 0x150a13fc51d1355 0x11c408a42a7874e 0xb7614985d8822b)) (q (w 0xbae20e84251189 0x141218ac0c70729 0xfe4600434b892e 0xa1c131816f058e) (w 0x153c4488704869b 0x23b21abc15f01a6 0x29e411d84150796 0xd6606382050416))) (q (q (w 0x12ec26b84d30f15 0x126434381a10646 0x193c3998297062a 0xc561028a790872) (w 0x1e0a1c9c7f3061d 0xad454e4315862a 0xe5614889910426 0xe5439e890b1025)) (q (w 0x1a3c33386210c9e 0x12443bf80d30c1a 0x204a1cac0c50ff2 0xe561ca881113f2) (w 0x4c621f81110261 0xb5c35889450d29 0x8741678540877b 0xf06149831103d6)))) (q (q (q (w 0xc82174c2e9072d 0xbec3f043978b1e 0x11cc3814395872a 0xfde4f88908879f) (w 0x23121cac3950f8d 0x52a1fec3370842 0x154a201c06d020e 0x11fc2e94409976e)) (q (w 0x3041924405880a 0x522205c7450f0e 0x84c40d441d8ca6 0xf744fe42138e7e) (w 0xc841ee89b48843 0x109e1b7894687bb 0xba21dc9f90b0d 0x113619183370d4a))) (q (q (w 0x1fc443f87d11011 0x2e43cb44559102 0x11ce069866c88d3 0x266223cc4df0b51) (w 0x1eba094c1290b2a 0x11fe0bf81850986 0x526140892b0291 0x5ba1bdc37b0dd5)) (q (w 0x19c447444838b2e 0x17f412081ed0382 0x1c1c2ae84830b06 0x218c3d98205064a) (w 0x165c3b688090f1e 0x12a2258c3951192 0x29c3e18341066a 0x9ec38340a78156)))))))) (q (q (q (q (q (q (q (w 0x165c40483250906 0x3cc32482fb0fe2 0x444464878f023a 0x21942e040ab822e) (w 0x280442b41178aee 0x120e2388856823b 0x215a25dcab10b2d 0x14a622d84c388de)) (q (w 0x1ca229ac3ed0156 0x5a40b5874d092a 0x116c241876d10ae 0xb5c0b780ab07da) (w 0x20243db85351102 0xb5c08b416984ee 0x22041f682570ae2 0x1fc408e8168822f))) (q (q (w 0x130c08b880882d3 0x5a4055845b08c2 0x220208bc0c507da 0x1e3c03583d90a52) (w 0x209c404876d05fe 0x215a035c15b0e52 0x1c01c806b02ee 0x16cc3b640398156)) (q (w 0x16ca035c15b02ea 0x4c40b4c76d1192 0x8ec03580f1006e 0x1c005864b014a) (w 0xe6c42b406b8f1e 0x1e3c069806b1102 0x29411d803905fe 0x2bc003800b0c96)))) (q (q (q (w 0x66c0dc87f11012 0x192408b825b04d2 0x26ea01cc8390dce 0x20e408b88090fca) (w 0xbf40ae406b8072 0x17f422d885708e2 0xe405780ab040a 0x192c3e7403980d6)) (q (w 0x2bc003800b00d7 0x2ac3e740a58156 0x1c005864b0072 0x6942f94039815e) (w 0x34c54e828512f2 0x5a43c74131872a 0x34c22d88090906 0x20e437387f10f1e))) (q (q (w 0x2e4c3db841c82bb 0x2ac421684bb00c6 0x1e3c069815d1102 0x6e412d864905fe) (w 0x276c11d86e70fe2 0x45c05780ab0072 0x12c201cc0a51072 0xbdc01c40a59726)) (q (w 0x1a4c1d140af8c92 0x1e3c08a89d91192 0x22d208ac5fd10ae 0x20e43f8878f01a6) (w 0x574191811482bb 0x4563f888391382 0x29e408a83cb11dd 0xbe441c87f10f1e))))) (q (q (q (q (w 0xd54268886c822b 0xa141d1849f0342 0x1b542fc83230ace 0x34c0f3848103fa) (w 0x1e3c1f488390796 0x2b74256887505fe 0xc8401481170156 0xbdc404415d87c6)) (q (w 0xbec3f88169848a 0x5ae08b806502ba 0xa40ae8169022d 0x5ac44481548053) (w 0x1fc4069802900f6 0x20e417f878f05f6 0x1eda014c64907d2 0x20241088277023a))) (q (q (w 0x18f208ec1170172 0x57614880c102c6 0x47405880b70e9a 0x12443c78809022e) (w 0xa455888810072 0x25c24880a50156 0x1b9c3f84039822e 0x2c617b80398072)) (q (w 0x81401c82f50229 0xbe44c8878e822b 0x65432f87f1059e 0xe417a842f0e9a) (w 0x1ac166411d822a 0x127c13981d3023a 0x2c408a8a0910da 0xe417a845f06b6)))) (q (q (q (w 0xa44ed8875095a 0x45c055800b000e 0xa624f8874800f 0x91439b8a0110fd) (w 0x1b9c485874d0fe2 0x20e408b80c51012 0x3743e7403990ae 0xe41f480ab0016)) (q (w 0x1d3406089ba80d7 0x292058c7f10f1e 0x1ac058880b016e 0x31440480ab012e) (w 0xe41f480af022e 0x26943dc40398922 0x25e223883080d7 0x3144048163036d))) (q (q (w 0x12443c780391092 0x2be485874c8157 0x223441c40ab8156 0xbd42e2816313f2) (w 0x12443c780ab0fe2 0xe6485874d0072 0x20242e282450291 0x2c601c88568157)) (q (w 0xa06ec3950bd9 0xe542f94003872a 0x45e1ca85f4822b 0xc7208ec3950a55) (w 0xe543d24169872a 0x6e61ca867282d7 0x17aa12bc3950bcd 0xe540b3425b872a)))))) (q (q (q (q (q (w 0xb361ca87c882cf 0x26220a3c395028d 0xe540a042f5872a 0x4361ca810c8283) (w 0x199217cc3950c51 0xe5448342fd872a 0x1561ca8054863b 0x50a1aac3950995)) (q (w 0xe541794143872a 0xf8e1ca852c85e7 0xb6220ec3950c09 0xe5403a42d9872a) (w 0x47e1ca811e80eb 0x1e3a117c395045d 0x2a410542ff85fe 0xbdc01640a98ec2))) (q (q (w 0x3de09c80f6805b 0x15721cac8e104e9 0x89c37d444781ea 0x10e433382c7061a) (w 0xfec4f886bc88bf 0x34c46084a487f7 0x223c1fd83208907 0xcd41b8807d0742)) (q (w 0x201c3e8887880fb 0x19221b8c87b0fde 0x301c0c3407d80fa 0x29a403e818d00fa) (w 0xfee1f3845a830f 0x1ef2258c42f0ea5 0x221456144bb8102 0x8142af89148987)))) (q (q (q (w 0xa5c063872b0416 0x16b42af82808997 0x242c3a944d18526 0x20c42bb89e68a53) (w 0xd9c5ac452b9146 0x17bc0a382fe86cf 0x1ecc431880905a2 0xaf402382be85ff)) (q (w 0x58c0578856808f 0xc92296c78f057f 0x9e229ac70704f6 0x127c16988bb0dae) (w 0xb1c3ea84810ad2 0x218c43a86b5081e 0x30405545578f66 0x1e5c27f45598522))) (q (q (w 0x2ac32a80b90ac3 0x2ae2e28809048a 0x13fa260c0430981 0xcc5fe45738862) (w 0x5408642db85b6 0x5602080ef0132 0x61a04cc2570bdd 0x4da077cc0d06de)) (q (w 0xba202fc05f05e2 0x26fc3f8410d8656 0x9562758254826f 0xa5c174c0c10291) (w 0x160e021841c852f 0x7aa14bc245052d 0xb222c7c9c511ca 0xc32164c2ef15e2))))) (q (q (q (q (w 0x99e2c5829904ce 0x1bc06bc25b01ad 0xc3620188d3112e 0xb4416981bb0451) (w 0x162e0f586b511b6 0x4461f4811113b5 0x1dca1f4c9f90e89 0x17c007453f8a7e)) (q (w 0xbac3cb400f816e 0x1244217843a80bf 0x113c24a8202816f 0x2440e7803a8407) (w 0x28ac190403b811a 0x24616b883e811b 0x1a8a0e7c0a1110d 0xc1410840398072))) (q (q (w 0x8942f742eb81ca 0x113e485816c8877 0x26b22cac07b0c91 0x17dc0dc459d8af2) (w 0x16a618389028b43 0x1e42185c30b0b55 0x107a2d5c6fb02ca 0xcec3ac441b8836)) (q (w 0x20ec22d4005800a 0x6400d81dc883f 0xdae18d836a8037 0x275a2d8c2450509) (w 0xb5c46645b3893a 0x129400a89f68b77 0x173623b87648b8f 0x39a2eec4a70c3d)))) (q (q (q (w 0x132651a81170992 0x17e434484d10829 0xf844cf44159132 0x214c298881e89a3) (w 0x179e08a86328bc7 0x227c42045eb8352 0x17ce18189448bdb 0x2db22facae7172d)) (q (w 0x181626b85af1162 0x16c2306c4eb0e4d 0x34c45c45b181a6 0x18762bb82a08c33) (w 0x79c36a813710f9 0x65432f83bc8c53 0x203a1dec1e711fa 0x18de42787f7169e))) (q (q (w 0x1ab43ad42f785ee 0x1d6a31cc9eb0fce 0x11cc3f4464b93d6 0x245904473805e) (w 0xc9406987e88013 0xd5a329c0f709fe 0x1f9c3b1884d0526 0xd3616b834c86af)) (q (w 0x214442b885d10aa 0x8cc20446638f56 0x199616b811a8813 0x1f8a2aac55505b1) (w 0x3ea051c0d30146 0x19943ca40b38166 0x19b637f88668ccb 0x192433382fb0325))))))) (q (q (q (q (q (w 0x4e42de86718872 0x1fa4122858a8ce7 0x964428880110b6 0x14f42f689cd1696) (w 0x8142fe81e70d76 0xbec21c864f0cce 0x1fa43e8885c8cff 0x1a3e400868990b6)) (q (w 0xbec21c86670cfe 0xcc100467f9082 0x2d2c42e859d0c5e 0x1d3c229885506ba) (w 0x200442d83d30212 0x19fc05b82151082 0x24e447e853d096e 0xce32481e7125e))) (q (q (w 0x176c16781df0641 0x216c3f4872103d6 0x19cc17d85ed139a 0x10e433382050bfa) (w 0x1a3a100c6490066 0x80421c866705f6 0x22dc53e42018c92 0xd8c27782370c92)) (q (w 0x20a40978855042e 0x2dc1c581970bba 0x4e40f386bb072a 0x175c545828286bb) (w 0x1eac342825b05ae 0x34c18989c700da 0x10e4327810913c6 0x17f40f38939058a)))) (q (q (q (w 0x2dc10a820514f2 0x192425b82fb0b3b 0x804400835d10ba 0xce42080330ce6) (w 0x8061e082fb0fbd 0x246c47989f909fd 0xbec3ef890b06bb 0x1776324820514f2)) (q (w 0xca339c71d0df9 0xe6c48d45dd8bba 0x1a3e3fa87db0cff 0x192417d892d035d) (w 0x17762ee80331172 0x1222348c7eb1095 0x126c49c8a7908c2 0xe541e181e7040a))) (q (q (w 0x17740ad80b7042a 0x2dba244c0330272 0xb3c21a85cf0b26 0x1f7c35a81eb043a) (w 0x1bc17c443585f6 0x246c0aa83250416 0x242c38e82fb0fbe 0x199c21a880f0f9a)) (q (w 0x8142fe84030872 0xcc2448649101a 0xe6c36d854e886b 0x13fa2eec7d90eb6) (w 0x1a5648d86938856 0x27ac2ee46ad969e 0x192a356c6ad0d6f 0xf6c31b80d313c2))))) (q (q (q (q (w 0x9441fa80030d02 0xdc41b1874f0916 0x1bc32482fb0d5a 0x10d408488b901da) (w 0x17f433382590806 0x81421c89390d76 0x1224184838b03ce 0x11f423d44358066)) (q (w 0xe5445783c30936 0x1224184843502b6 0x1be221ac0330272 0x242c3a1447b9216) (w 0x1762325c1630913 0xbec3f3829308f6 0x1ffc426864b0c92 0x230a019c033086a))) (q (q (w 0x10d632f87190c2e 0x1c62234c06508d1 0x75c0a1447b8736 0x2db406782d30376) (w 0x3b42c786b50bca 0x20943f188331172 0x1e843fd87411056 0x10e432781391042)) (q (w 0x17b4217840a8d03 0x102e09c8473035e 0xedc4e4844d1575 0x1b9c5a586810816) (w 0x1f44416440b8066 0x1ab63fd882b0fc6 0x20342a586fd101d 0x22e423480ec8dbf)))) (q (q (w 0x18e2375c6df08d3 0x11cc1e9863711de 0x199c35686eb09fe 0x10e449c85fd14f2) (w 0x102c37381e7040a 0x10bc39d440b8066 0x2594375c0c10c73 0x2b941d146fb866e)) (q (w 0x140416985c28dff 0x14de12b81150a6e 0x170e09788291709 0x34c0ef81b509fd) (w 0xe640b785d9059e 0x102c37387e31066 0xdac0330ff6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(2,8634116677870652866695),(3,1080984320984899696),(4,571996610354788217590283305126),(6,9187564043223227007144),(7,5131994377749018893908951772061841),(8,1116972981198831736),(10,26127463994128974080537096271970471788561473650703),(13,517972787932028935),(15,931042135182645058132087799841),(17,1013430876665806993),(18,1139531660124422176),(19,1139532211961094177),(20,8855491060922825105507),(21,69823804979453883109982376),(22,132505044115601),(23,14362787926),(24,435807790716356108556700885127),(25,74962293187201910008569887),(28,1080987614889164912),(29,515043508537341656271311437958),(31,139104395567159),(35,1414163272303001611),(37,9335047883686570516513),(39,16174686353),(40,896344759624742164817232420938),(41,1085491219147350155),(42,2515296122368783587787465577086982),(44,1058472916629209118),(45,111829881547431942942285874),(46,8634058122825804423309),(47,1040449725315358862),(48,626470204061668936626499461265),(49,9335038905074752634913),(53,34758794281953104350126102),(56,123709823328401),(57,8671005660219421368459),(58,435578046205519662110949182453532078579718),(60,8338914727845095194738),(62,14698537099),(63,544997682620997665),(65,9187564043226314358990),(66,70730462468694406227099762),(67,921139219441970303187357696050),(68,1139543211977072800),(70,118211728785558),(71,1450151),(72,563016481593065531),(74,67707520536664406315245599),(75,103366958025214777568649291),(76,247603725516224686323537100806),(80,74962034730071763123576887),(81,4766908536861892264854642502131735),(82,72542412077327681185513490),(83,8486488680432690946162),(84,7748177509188844838934),(85,2676403880956371528608055507274922307856105503),(86,517967839459205205),(87,131956495745048),(88,16107331696),(89,51509653890049997393332488773183012898),(90,1139547609687761010),(91,1761313),(94,1121528812595175600),(98,187),(107,212942008510136900825406062598),(110,1787947744971800582),(111,995415378846400626),(112,70730646661362233630933022),(114,517946946456313882),(115,13208332681419567013961),(116,1540294300586926150),(118,409860003831472142),(119,1058466873409667279),(123,981886983817388059),(125,93702598165047054264844328),(127,4464634540573118095392),(134,463918595677175822),(135,2039961),(136,8670956121173276205203),(138,1823976541990764550),(139,1841990940500246534),(140,9298240003512141242424),(141,9150404802557564420126),(142,500916249596007452945182747866694723174472),(143,963203790936997240536834424849),(144,8634067138824910782578),(146,4746623645332425819207001845456928),(147,891425031574052344718489354278),(148,9150643533480057020530),(151,1139543211641249949),(152,421969577030705656456758333513648002187274),(153,76472675437228434505547921),(154,544749839051600474697813344396),(155,8855274924974552252467),(160,14351832620417824284678),(161,136122750940485778154724214206602305159174),(162,8670987648569691291822),(163,14351814606019314769930),(164,16926990841650492131721238),(165,1288047087694594062),(166,1288047087694561294),(167,1288046537603203086),(168,62126165319697),(169,1139544860841803964),(170,17594266599438),(171,103367400792108542871592982),(172,9335174030111171895410),(174,4612203964823819771929),(176,963870386419859479),(179,63144820480378256494269480944506732578),(180,1805998431794724936),(181,1747451636638908488),(182,86871620321313),(183,4026990624),(195,8670960626971927199878),(196,94018043199622),(197,98416089710726),(198,124804368777350),(200,14905419600110310195234),(201,96723216163139477241561120),(202,413),(203,9335137991967364071457),(204,15503794342),(206,1139543208487002167),(207,194621209362531),(211,1324087979945549830),(212,1324114368224616454),(214,321),(215,12214755382),(216,4125806661722910743014263376384913609589063714),(217,1013423729169260689),(218,42041866001036592540192334457193365535),(219,3357573164031870754841),(220,1837523629186318408),(223,7302553858654636807934968194465862),(226,1612345298024603689),(227,123155772538913),(228,1540278906819698713),(229,37783396492984790827851801),(230,32438948806682),(231,76171477274726773384159287),(232,950361788171845811),(236,30225285546889652440727562),(237,1342130966025822218),(238,517972787932479526),(239,1139527816330846322),(240,1139543211574140983),(241,1058470171138973835),(242,626472622171607639805522198643),(243,416),(244,1053944578930204810),(245,1441218405239021600),(248,123708950913169),(250,1139543212648169648),(253,98967926169768),(254,47834259308566),(255,1139534414742790297),(256,6490997543674864377344016712679456),(257,1013430323286081569),(258,428),(259,1040448076047851662),(261,30790016974870),(262,277331515939638287204775952418),(264,517946396499173398),(265,86446092236734625036361754),(266,14362001441),(267,8043744285425212391538),(276,277328793864097631546246447120),(277,6641625099887354978334),(278,37783175023969513712836634),(279,63140865400600210235863960776782348316),(282,8892168412026620747834),(284,139104597410001),(293,282280554095039643588122443794),(294,11289920815357093109778),(295,391236205133313091577095618619),(296,409868250168680467),(297,99517816004722),(298,1121528813870055600),(299,1751918947952836614),(300,1630431714076123171),(301,1769933346462318598),(302,10551785325185745502233),(305,563012083009683516),(307,921124107869225121421245808665),(310,9335169515515353694236),(311,139102986346675),(312,136904768463029),(313,58830449360938),(314,123155906691105),(316,33801217365467661710479232388333880489371964375074),(319,4612203994514123972650),(323,563013732679901244),(324,8634112156672665083962),(330,11437526317883373985814),(331,299616248301339463385859964953),(336,63779392733266),(337,343),(339,1657439569421631592),(341,1121530463137374361),(342,5111783787106199814651092227203186),(343,767579045237236939775961128998),(344,37783175096029308653264927),(347,1085491220020125856),(348,7505387856700126030729720984199195),(349,71952335094390630085134960507564015639),(351,131948911796255),(353,1085491220019675281),(354,856757880895007686586643243027),(355,4026925088),(356,139101644169373),(357,9335106467318923386994),(358,15089702383366206349318),(364,20771621603098540048358049804645171234),(365,114859537981668596111482906),(366,4464377808454443851798),(371,2515266397298923014271456770277404),(372,16926990841650492131721241),(373,4243016879569996300310),(374,792375319070627035314632597536),(377,247611886318976968973818789919),(378,247605841542286926641138581510),(379,5801393134317350144945693674176543),(380,34456525915544701768908806),(382,1825612476385536330874805383479311),(383,39880612835046621321395870992745816074),(388,15772475506),(389,7708246677015855167254775164534840),(390,389298149470488493894053819065873750753298),(391,175925887369248),(392,175925618933792),(393,17044175241230),(394,7895918115859816964126),(395,2332724718724998253256490438705158),(396,194621209395299),(398,309521583996802982460778831906),(402,17594266632214),(409,1085481323139833991),(410,15772377295),(412,8670956121173276352647),(415,1085494517749383337),(416,8486470661086043594866),(417,1049465171377447046),(419,1657386792527667271),(420,16643981342),(421,896344759624742161510845661258),(422,2535598340524442599377111708090400),(424,12765561280206010277919),(426,145657469609199642671983077534381105168402),(427,614084152658035067495995891743),(428,76473745082632192691462169),(430,846818995811426836713417662495),(435,13355924648407215857675),(437,12175256455500754657290),(438,12175328519691929477130),(440,792357796619918102712984354848),(441,391843406298734618),(442,8670956121169920614514),(443,72846488553454371031695569),(444,8634067138824977891443),(445,70730683825120790692610186),(447,1630361895557636173),(448,13429788193594314154028),(449,1085491220019650705),(451,2515288693821595278891962281033762),(456,18438295717155610491609113),(457,96722920717973624549802014),(458,86871082541087),(459,136905640968306),(461,139103321661585),(469,96723363565939879458504734),(470,1657386792527716369),(472,1139547610493280440),(474,116562259992721),(478,37783175091530654948974624),(479,123709286916241),(480,96723400707168341942788128),(482,1139543211574141042),(484,8855369509365907325070),(487,76473745650166570784825544),(492,37781108803955435071840270),(493,12470512451469814947858),(494,1139531116678037704),(495,118211795902578),(496,120410819158130),(497,15053052125886106181711),(498,117112149532786),(499,120410953375858),(500,14429650968),(501,16980254908),(502,120410684416114),(503,136905372737745),(504,2312474499490454489182211777249312),(507,1040453024387555530),(509,990912328974418034),(510,1040455223410811022),(512,123709890978007),(513,10551947481160811274251),(514,1139540462392541341),(515,2312442301262406305528384630046738),(516,1085497266796880017),(517,5030634338628059519325150617272351),(519,68723436552224),(520,8634085146068473569306),(521,188022327492678),(522,15532703508846111809558),(523,188022327394326),(524,1540278906820018198),(525,968387732626915470),(526,23575307942155871548686342),(527,12618563858742213533718),(528,120410953392282),(531,8670956121173276180594),(534,9335174029561348718773),(535,1761433),(537,931042139757982528365619109949),(538,794813725584844326228759666710),(540,432),(541,117269973917168241633230882),(543,121510733349021),(544,9335174019114646044786),(547,270248416054075421),(548,96722109187342873920225336),(550,8523328116590299766815),(551,123705662504993),(552,1558296054712582170),(553,1558295504352788506),(554,792357796619945124310748626976),(556,1085491219214500000),(559,9150404794864540024864),(561,12765628834200420999194),(562,68726725247035),(564,69823399114991684550918175),(569,8265105215405412802591),(570,1085495068646301872),(572,1693419988130259017),(573,9335065913478040993808),(575,1612415116274950179),(576,420),(577,26297162157928485549760538),(578,1139543211507310793),(580,123709688594456),(581,12765628834750780792858),(582,12765628834200420605963),(583,1053921485226065969),(584,159),(585,355801964828901393),(586,123709756219537),(587,1135039063198007405),(588,1540278906014588953),(592,194620672491619),(593,1441220604195176496),(594,10551929453568162258970),(595,129208120270962),(596,15705358563),(597,15436898419),(598,15705333875),(600,138552894521368),(604,109412398870107956041179215),(605,968387731083411591),(607,1058472916428152946),(608,32040223802813787805122575),(609,517972787999858726),(610,1040445326866129038),(612,2194618929131117547133707317349356692469336431889643290630),(613,544998782669348889),(616,1121520566727778418),(627,76473561187229983072297136),(628,1121528812594897041),(633,3948067152569081397327),(634,136901412724822),(635,15201202598604196544537),(636,76171477306278366437572808),(639,14362820694),(640,1441218403963764753),(644,1085466478256726191),(647,7505070978810781986970028349177906),(648,792729752825872427),(650,9335174000970690699378),(651,1085497268072161425),(658,27808651550416138681237526),(659,1139544862251368668),(660,138553565610008),(661,7627032830268672713277070407032911),(662,131951999451169),(664,56630687948822),(665,927828394321231905),(666,18136064266755552825303066),(667,53171574250564517535711672885842100230),(669,9335137998015349260457),(671,1135043456009134108),(672,1139543212648005808),(673,1657386792527921232),(674,1657386792527921200),(675,1657386792527724592),(676,1657386792259289136),(677,1116994974383554617),(678,66499000698567076326113426),(679,1441184320109928477),(682,170161124192880507379894968313065742172194),(683,4868357695575536308212293714706464),(684,4868318102952823195197803130511385),(686,32989308600346),(688,8523328109441327415382),(692,3758489632),(693,130307833077937),(694,134155586912370),(695,134155586650226),(696,134154512908402),(697,136901681160278),(698,124258908258418),(705,23575640055607891937320966),(707,123155906756641),(708,113652751979878864227467348),(709,435612939698086789559169020407340656230416),(710,139104933027954),(711,36574249064727902658232346),(712,138555110105268),(713,139104664330354),(714,13892722831),(715,1080966175620202557),(716,1053968771675218019),(718,41210611579731567029480022315477770271),(719,931042135182645058132356423741),(720,247613398103517349159771635746),(721,1085495068646342832),(722,563012083009732650),(724,111225640025577860217905185),(725,9150404802563201769505),(726,206716307144760),(727,206716307046456),(728,93695994163116321102151711),(729,1612416774937829446),(732,188030649032774),(733,562982392705581081),(734,123155906789409),(735,1711436585663037500),(736,1711436585662906428),(737,76473450443706896271777906),(738,8855419042361449373723),(739,26127463994133792572641112112475806934302799896598),(740,8295815047059457006195102043095072),(742,1139533865859899420),(747,4026990640),(748,2176968032515577339926),(749,1085494517279613073),(750,435603471524762648187287794263781462499343),(751,450647957179610338971116322833),(752,66528037625912),(753,1035951073422663702),(754,517946396431958042),(755,1328580582980009990),(756,8486466158039661658246),(757,30829084315358019092299782),(758,1008926175780921371),(759,14315123789751604543522),(760,927828394858102817),(761,777461105199692869254003482673),(762,626470506329994801637519245342),(763,15089887040847405711394),(764,3449143),(765,1139543212648112304),(766,3514655),(767,3547451),(768,34759827362673827502284822),(769,1139534413400612981),(770,70424393622564383637299238),(771,503678055741790088286143465109240276279323),(773,3547417),(774,9187564043225038971025),(776,3318043),(777,4612231017211802509372),(778,1116992773615460380),(779,3383583),(780,3357699267022003896351),(782,134697892724818),(783,9335137998015014060238),(784,3547423),(785,14499591230488700059682),(786,277331515939561726010775109666),(787,14794739135668052885538),(788,4868357730336064831845895062315120),(789,3186983),(790,34759827362673827502284825),(791,4612231017210795745367),(794,2312442299146564760276648040136722),(795,5801393134317497750423480742182943),(796,118209982709784),(798,37783174879837282938126358),(799,3186995),(800,1139534413400637597),(801,74962293205176722878677106),(802,981868287690743863),(803,94906506713487256041439262),(804,174),(805,1013429768965857311),(807,3547447),(808,3383611),(809,554663031953063593589235515423),(810,26296202859679909463449626),(812,14020088512500852293692),(813,1540347077950365775),(814,8670879544034477555811),(817,623994323983093635090590687264),(818,76171477040524195503800350),(819,3547457),(820,3252597),(821,819742001720664094),(822,25234964581),(823,3285347),(824,1117015865373720608),(825,74960263689518299743150138),(828,50583642456090),(829,3514703),(831,9335065890931475734551),(832,337598992326523045658965520909663547424799),(834,136354475720761),(835,8121024568),(836,96723363845199348694999072),(837,134705275699360),(838,1139531116543623282),(839,5132063715993036397477368913125391),(840,450642212826580781818586660874),(841,123707541626966),(842,8301872549982680375319),(843,3514715),(847,1139547610090717298),(848,3285353),(849,1080944184179867760),(850,47833453879327),(851,16711868616),(854,792357796619792001923417751584),(855,3449191),(856,1441220604195176480),(858,66524144861216),(859,53174251895112627952549726246565830671),(860,1117016414861107254),(861,3416427),(862,1053963273782313099),(863,3481963),(864,36574249186331140179812377),(865,14020088509751536082989),(866,1139543212648104124),(868,1139543211977171104),(870,792729753094307879),(871,62126165327889),(872,2040023),(873,9335173996571838972018),(874,3416435),(875,3449203),(877,136351656902713),(879,9298276008123998036026),(881,1085494518957334697),(883,183),(884,711652309847171095),(885,7932937653115326554135),(886,1072108970797892674968132771862),(888,931005871798895159290219675704),(889,9335169526511208620205),(891,113648177709826071799971956),(892,8043600154838469697559),(893,38386042735236656774225579075260833823),(894,68727597850680),(895,62871780211568413543907354),(896,12765561280205473407007),(897,9335174029561348980936),(898,10551803340134145040406),(899,32989308665882),(900,517970588104056911),(901,8043744286519219970071),(904,11585118278274758623263),(906,1058472919582457970),(910,1116994972370288697),(928,8043708259925788049435),(935,104576031409769848825667615),(940,8634058125027579117706),(944,8121122872),(951,67707889516604968001536032),(955,9335043403177761505394),(956,1058472919313989746),(960,539804123671144490682269941792),(968,1116992773749678110),(971,1040449725315334286),(972,120960977616923),(975,837768498281513018),(980,981883686357368922),(982,123155101335686),(986,1121523315976560841),(987,1117024661197946937),(988,1441184320109936669),(992,1134987379708313724),(993,1017933926738837618),(994,1121523315976626377),(997,136904298643542),(998,1441220608355901472),(1000,11806479223651947700256),(1001,1441184319908610073),(1004,7600878292668978028559),(1005,9150512881256066441231),(1006,792356586586802898517040226336),(1022,68723436568618),(1034,594245071879327059109264850984),(1035,138550948626493),(1036,76473192207307015183794383),(1044,1139531664151781490),(1047,8043618185727237677083),(1049,1117005969499996217),(1050,32439351377949),(1051,66528239034471),(1053,188030649032726),(1055,563016481593065532),(1068,6368939089060312379133258705018920),(1079,96723216208173269390852128),(1089,517964540790104090),(1092,1080950781652107297),(1093,196819561537571),(1097,1117019166458388585),(1098,28455182449),(1102,1139534415481421978),(1105,1693419988130340967),(1106,355801964828868625),(1107,927827290380279867),(1108,9335133493865563725938),(1109,62266394973562410019053594),(1110,9335137998015349252265),(1111,10604478497),(1113,15168348274),(1114,235851083202582),(1116,409860003831472150),(1117,3481959),(1119,1540278906618298375),(1121,10551893412126692392977),(1123,986402131404865678),(1127,114363101405199),(1130,8338874179505261527154),(1131,14020088508102268911676),(1132,1013423728900579470),(1133,1396182408629731366),(1134,702645112874147868),(1135,1040445877024596103),(1136,123704722071583),(1137,111829881506892948957519927),(1139,1139543212648366288),(1140,10551803340134145040398),(1141,1044962122311065775),(1143,1540278906819895327),(1144,8523382168583599734931),(1146,7505070978810781734718419558088734),(1147,91819019985034),(1149,37783396502000237560561704),(1150,3416379),(1151,963870379506655255),(1152,1008926177660657686),(1153,13577348635934797389872),(1154,1008927827263987836),(1157,1843353),(1158,139103322218696),(1159,1116979579208007713),(1160,708174246064032567532456902743),(1161,3383607),(1163,708177872841491411418101317646),(1164,37782289436121743336136726),(1165,1013393482733314071),(1166,2810167),(1167,13892706439),(1168,1139534415481438368),(1169,8892384605701804777670),(1170,1040453024588947570),(1171,3383639),(1174,123698749366295),(1175,3416445),(1176,8855148803290304872478),(1177,1139547610090455154),(1178,9298140900131283918875),(1181,74962256073004392680521758),(1182,12765556771658379026443),(1183,886437612163849164542370693178),(1184,15052962048396000591900),(1185,1139531660124225561),(1188,1085494517078286505),(1191,1139534964968824946),(1193,124259109585010),(1194,1035930179346415677),(1195,990912328907702387),(1196,1139547061006073971),(1197,13208413754460270542886),(1198,76473745654671269923790993),(1200,8633787858466026315806),(1201,990912325082046578),(1203,215419400557778545337688121373),(1204,71032952232058840738758770),(1206,3481969),(1208,1932107468168159302),(1209,1040445877024571527),(1211,9150666051479267893455),(1212,1819518574713471015),(1213,10604183582),(1214,120410953375944),(1215,16174686377),(1216,1139534962686836850),(1217,12322888959833724805134),(1218,1139547610493157490),(1219,1139547610761879752),(1222,9298275992726473170974),(1223,1117021357562339383),(1224,1441184869798633497),(1226,986406526230118514),(1227,132505379938511),(1229,30225396254380090508771338),(1230,8892393616199191494800),(1233,1135009371148189728),(1235,1139543212648317098),(1239,1139544862318485724),(1240,70730646787462470421659686),(1241,139103053766856),(1242,1139531116342493384),(1243,108203325485551235583762470),(1244,26296202859679909463449614),(1249,945853786403782712),(1251,10551893411576601034759),(1252,123707272880182),(1253,9298244509316563935374),(1254,10551893412126692425745),(1255,13355960682153647882282),(1256,14429896758),(1261,1058466323049865370),(1262,12683968544),(1263,1139510771550961680),(1265,12214255649),(1266,136354542829625),(1268,68723436617760),(1269,123707273224246),(1273,1085485721589465289),(1275,10551929453568162258958),(1276,1843415),(1280,2040033),(1282,1040455773166624934),(1283,123709890977992),(1289,123709823721632),(1290,139104060407869),(1298,12655605966224876830752),(1300,1139544861244612796),(1301,118211594494102),(1302,129204025663563),(1313,1053963273782313166),(1314,74961702814824861019668632),(1315,114852565094406983399596124),(1316,13356005721448725102666),(1324,1040449725517127830),(1330,1139534415481405600),(1340,3514711),(1342,1044962122311000233),(1346,13208413754460270772294),(1350,1040455772629491847),(1356,4612231017208178212896),(1358,11437373169657520209951),(1368,1139531116342124698),(1369,1414162721943052317),(1372,8634116677871190278351),(1373,1053962173532463302),(1374,16644497528),(1380,9298280541963685781712),(1385,109412029908202684592807978),(1390,1058466322848104590),(1391,1013430876330262673),(1392,9298194954321929101383),(1395,1139543212648267957),(1400,139103053611165),(1401,1135039612953878729),(1402,16980476117),(1407,1085494518957662409),(1414,1765440743427858438),(1421,1116991675178483832),(1422,139104396075209),(1425,1085491220020101280),(1428,11806479223655571611689),(1430,123705661571096),(1431,1044962122311327951),(1432,1035945575999725770),(1435,15089945614031377539106),(1437,13208413748962376736809),(1445,16980517099),(1447,86441553801713007995387935),(1450,1040445326933483655),(1453,118211728761031),(1454,936862535436583047),(1457,14430044313),(1460,4612231017208245321760),(1462,11437499272096421175334),(1463,16174973104),(1465,1139531116342476954),(1466,1121528813870399654),(1470,13651113095330338922551),(1471,127007486189734),(1474,124806650757288),(1480,7600896314770914394139),(1483,810742502202261534),(1490,1085496717980590253),(1492,9298244509318174744777),(1496,16711401502),(1497,1139544862318485692),(1499,132505379938449),(1500,1139544860908757149),(1502,1121523315976298665),(1507,247604330274300416515931127814),(1509,11437499272096421175318),(1514,1008926177123721291),(1515,963853886832238615),(1516,123157383315624),(1524,11437373169657520111647),(1527,94911671576630870917136428),(1532,1035914785915191329),(1533,8744693534779314937998),(1534,1711436585126035516),(1547,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6609788290f3d 0xbe2393c9f91001 0x82c033806904c2 0x1a60b78155064a) (w 0x2002395c48515e1 0xe64277823108ea 0x242c0be43998e56 0x2004044c08902fb)) (q (w 0x1b9c180802d0732 0xe660da840b0272 0xfac3bb820915e9 0xc244a48ab9132e) (w 0x82619b8925090a 0x85c32182531301 0x22b45d281e3151a 0x194a129c209094e))) (q (q (w 0x94c104872b1032 0x6d437381390602 0x8c419f43378816 0xb4044865287d7) (w 0x4e437383010412 0x85a044c40b036a 0xfac04482c9025e 0x82419b8abb0662)) (q (w 0x1b9c09c830104a6 0x16e2044c40b036a 0x4d432b857114f2 0x15c02682c10016) (w 0xe7410d81d303d2 0x15ac0d589490646 0x77c2e58217059e 0x194c39582c9025e)))) (q (q (q (w 0xedc1d989970b26 0x13fc1cc81090112 0x4e418082530412 0x13620581b50dce) (w 0xb5c373883302dd 0x13401987fb105a 0x2e448c885c80af 0x10bc1ef86db14b2)) (q (w 0x2261848ab9132e 0xc2404483b71571 0x15c026840b0e4e 0xedc55d40898dce) (w 0x13dc4938498826b 0x4d4191890b0e76 0x1f7c1848801076e 0x13fc02b840b101a))) (q (q (w 0x8641d141358dce 0x142419f41ab8ef2 0xf944a98129042e 0x2e940d583310642) (w 0x129c54681e30c86 0x4a437182168357 0x190c0d5899707ca 0x129c5d281e3151a)) (q (w 0xa4c06989188253 0x6ae42e885b0fd2 0x18dc30b84f70a51 0x119c12741b5910e) (w 0xb5c3f789eb0eb6 0x6ac09c81b50c32 0x4d437384ff009a 0x102c02b80890252))))) (q (q (q (q (w 0x4a41db81aa8253 0x13404484ff026a 0x4e418086e700ae 0x684302404d8dce) (w 0x1d0a02bca05165e 0x21041db890b09ee 0x15c27f8a9d1226 0xcc40e8b4b095a)) (q (w 0x1f9c122884d0526 0x22602687ff0dce 0x1ffc0448a99109d 0x213437387e70526) (w 0x11d44204089809a 0x20a43d484ef0462 0x82427f83570e56 0x207409c803f0602))) (q (q (w 0x1b9c3f387ff0066 0x213a044c089009a 0x1f9c149808913d2 0x1343ff884d0dce) (w 0x17c4485881e809b 0xb432440898272 0xe5401980890253 0x17ba019c04d0272)) (q (w 0x10c112804d828e 0x3b445c82d305a2 0x91438381cd05e6 0x219c3dd87f510fe) (w 0x8940a141358212 0x3b435a806d0357 0x163c0a482d3019e 0x214442d8857048a)))) (q (q (q (w 0x207c3f486850f56 0x1b9c01988010212 0x5e432041499082 0x78e1cd835c836b) (w 0x54453c87190dbe 0x1f7c2a58809040a 0x1fc42ac80ae8413 0x2be01981490dce)) (q (w 0x1c8c35a82d30355 0x85e3ec845f0e26 0x8661cd891b1391 0x1efc43481ab0d69) (w 0x6ae16982d70fee 0x8640d580e51391 0x22e4036806f042e 0x4d4057849301da))) (q (q (w 0x52437382090212 0x1a4c39f40af8066 0x20cc12282970caa 0x424057882b0fc6) (w 0x52401986e70412 0x1be41cd871e815f 0x1f445e58151109e 0x193c37387e70526)) (q (w 0x213442484390cce 0xcc0a480af0ffe 0x4d60bc8ade815f 0x6d43b8414988fa) (w 0x19407641ab8e5a 0x20243db80ab0413 0x1b9c05780330fe2 0x11cc23488008157)))))) (q (q (q (q (q (w 0x86642086e7015e 0x149407b84610269 0x13fc1e980d30906 0xe8c1fe835b0646) (w 0x1c641dc807b0366 0x1f7c2a5864902a2 0x2bc37382190156 0x13fc5a789c88157)) (q (w 0x3b4310806507fa 0x1b9c05780ab0872 0x54442440ab8432 0xc8c3608488826b) (w 0x1ec1fe88d909fe 0xa4c32481350e3e 0x2ac3ff884d0fce 0xcc05786e70432))) (q (q (w 0x278c06982ea8157 0x85440085ed0dce 0x3a2057c0ab016e 0x12843548115065a) (w 0xac431782c5127a 0x203c3108a790d2e 0x1cec1cd8439040a 0x1e743fd880d0e32)) (q (w 0x42417540e987a6 0x34c0b1816501d2 0x842074c0b7042a 0x3a43ff884d0526) (w 0x2bc37389e301a6 0x2ac05b8215096e 0x1c640f8873a81d3 0x866485873a826b)))) (q (q (q (w 0x113c1dc807b0dfd 0xf4c10c81090c92 0x2dc0b182150272 0x122405780e90156) (w 0x2ae0558163015e 0x2be076806500bd 0x19406983fd09fd 0x215a074c0ed1172)) (q (w 0x34c34a42318066 0x1b9c45c87f1049f 0xcc40488490462 0xb4c168843a84a7) (w 0x1fa40b78569028e 0x1b43d588510d0a 0x1b9c40080ed1172 0xa5e420881f04a6))) (q (q (w 0x179a158c1b50e3d 0x101c10580fb019e 0xd8c110822504a2 0x152c40386b503d6) (w 0x199c401880d0fbe 0x10e431084030c9e 0xb260f386bb04b2 0x1fd4050868f110d)) (q (w 0x1fbc33f83708143 0x27ac2ee87f6865b 0x67c1ed84b901a6 0xfd408b86ab0d06) (w 0xd8c3a7848b04a2 0x1bc0508217065a 0x42407688b90926 0x199c20182590592))))) (q (q (q (q (w 0x81434b84390c42 0xac2050c1e70d76 0x544224884f059e 0x1f9c14987d103d6) (w 0x199c09c87ff109a 0xa5c12986e70872 0x5441cd871a842f 0x28441987810d5a)) (q (w 0x1b9c21c8667042e 0x4e412982970612 0x38a050c0ab096e 0x1e5c02f837b0016) (w 0xc22002c07b000a 0x101c54e400b8156 0xd6c1fe825109fe 0x89438c81b300f6))) (q (q (w 0x544324864f0442 0x200421c86b502de 0x20343ef854b1012 0x2ac01988030f3a) (w 0x158202fc6e70142 0x22e403280b901a6 0x1b6a071c7f501da 0x54439040af815e)) (q (w 0x4e40578649000a 0x13fc30c87e8800b 0x1b9c0508231000a 0xff2002c05f0016) (w 0x32c1aa40af8412 0x1fbc3ad88b905aa 0xa743f5879b13d6 0x82608482930536)))) (q (q (q (w 0x85e4f588350eb5 0x2bc27f820901d2 0x2c02f800501c6 0x1e5a002c6e70142) (w 0x2e4385871f00f6 0xa4c2ec81510c92 0x1ffc42688490fce 0xcc05086e7000a)) (q (w 0x17e485890e800b 0x2860b1890b0e95 0xdfa057c4891081 0x1aa434e846b033e) (w 0x1b408a811707ea 0xc4c4e3874f0b3a 0x1eac42a8411058a 0x48c40f88010bda))) (q (q (w 0x8544f180d3115e 0x1a5c53c84390c42 0x4e40f386bb040a 0x58c10c40e3816e) (w 0x1b9c00580e301d3 0x67e25b80ab000a 0x82c1e5823b1385 0x14cc2d587db0e9e)) (q (w 0xc4c10286970272 0x8544f180d30212 0x11f40114209816e 0xf2c4e142319152) (w 0x81434b882d0e9e 0x96610e851084a7 0x94c16b84a30aba 0x19408484390cce))))))) (q (q (q (q (q (q (w 0x2fa411d81a10c92 0x8c40e782930416 0xc4c15f80a10412 0x12dc071819f0212) (w 0x2ac09c88af02b6 0x193c10a89e301a6 0x1b9c00580b70872 0x58c0578033000a)) (q (w 0x12742ba4033800a 0x75c1b483cb04e6 0x81434b841d091a 0x8ec1218be90032) (w 0xc4c21c820b0c9e 0x17b43d5868510aa 0x34c0b288011082 0x28605b821513c6))) (q (q (w 0x7c4198805d0075 0x6cc03d88df0746 0x22bc0ad88e10772 0x1b9c00580a10272) (w 0x2ac00280330716 0xffc5b940058c92 0x15042fd832109ce 0x1b9c34285688017)) (q (w 0xce297899d043a 0xee20786b50fed 0x18ea02ec147023d 0x2a62050c1db022a) (w 0x2ae42d885d0d0a 0xce37388010066 0x2b9c11a853b0f3d 0x14bc0f085171366)))) (q (q (q (w 0x143ef86df015f 0x2c6a019c0330dce 0x2d2c05540e3915a 0x5ba019c6e70066) (w 0x1b542f981b105a2 0x79c11082250bfe 0x21fc12282f30872 0x2ae43387bb0fea)) (q (w 0x219c3fa83bd110d 0xb4411280b2833f 0x7ac17981b185a6 0x1b9c3f48685048a) (w 0x65421c865f0c9e 0x1eac428885b103e 0x12dc019880110ae 0x1bc0a140338612))) (q (q (w 0x554110822500da 0x34c20a41b385e6 0x18f4482876483b7 0xfdc27f80d312ce) (w 0x9143248b55030e 0x1b9c40087e90d0a 0x61e002803306de 0x6241f684bf13b5)) (q (w 0x129c38a8145151a 0xcc1b7807d030e 0x20fc4074033800a 0x1184238846f102e) (w 0x221c3ed83d8830f 0x11c423785db0ee2 0x3d42c74189940e 0x196440787f70ee6))))) (q (q (q (q (w 0x8741878661125e 0x11bc27688170b46 0x1184503846d08e2 0x78457380e28413) (w 0x786485875081c7 0x624071888702ba 0x20343fa82450c92 0xf2c3cc84a481c7)) (q (w 0x1cec0ed81cb0c36 0x10d20aec80f1216 0x34c0ae83c1015e 0x82427f87fb0fbe) (w 0xcc37389f901c6 0x2f5c2ec40af800a 0x2bc48589c90db6 0x2be373803313f2))) (q (q (w 0x203405585b5033d 0x27e401940ab9056 0x5bc03886da81c7 0x1d6c3f882d508be) (w 0x6261cd870e82bb 0x48c0cfc24705f9 0x268c19281550416 0x152c0698187004a)) (q (w 0x11143ce87fb0fbe 0x72e06982dc830f 0x38c27f81871392 0x1b9c05784b70156) (w 0xc24019800509fa 0x1962019c005066a 0x11840cb885d05ae 0xd1418e885c8157)))) (q (q (q (w 0x16f4230843f08ee 0x1a140698210815f 0x85437380e393c6 0xcc0c3c0b71002) (w 0xb0c1ca42098612 0x1cea118c15b0272 0x11c4038423580e2 0x16ac108871880e3)) (q (w 0x58c11a425393c6 0x8544f180d304a6 0x80c23886e7016e 0xcc0b280050412) (w 0x1b6c10842358272 0x34c129823500e2 0x59410a86e713c6 0xcc05b81390406))) (q (q (w 0xce1848209000a 0x12b427688eb0c91 0x65432f868880e3 0x1c601980710dbe) (w 0x216c42e8a4710ad 0x1c40ca86f510aa 0x143388477087e 0x2172038c4610066)) (q (w 0x216c2de84770122 0x4e423080711002 0x9145594071800a 0x24640687f50ee2) (w 0x12b457f897d1485 0xcc03880050413 0x1c4019800506f2 0xb440dd80b280e3)))))) (q (q (q (q (q (w 0x1ad40f58b6d05a6 0x218c3f887b7026e 0x17e40ca865f0f66 0x6c40f541378902) (w 0x1a1435a82450363 0x4dc3d588510fd2 0x197c2fc885b1002 0x1c437381950902)) (q (w 0x38c10a4071896e 0x1c2071c0b71002 0x23c40084071830e 0xac1428a8d0172) (w 0x2cbc50284ef0342 0xaf2015c7f500fa 0x50c169813783aa 0x2a740828019051e))) (q (q (w 0x13fc2d884a513ee 0x17f42fc85ff0056 0x8142408439048a 0x203443c86e70fea) (w 0x12b400288670f76 0xa4c02b402b8066 0x76c0d74057835e 0x1204256805709fe)) (q (w 0xcc01586e71002 0x91454e402b80e2 0x1b9c40087e90d0a 0x25dc27f84810bf2) (w 0x1c401984ad0056 0x14d42a7402b830e 0x65432f80f505aa 0xc044a485c280af)))) (q (q (q (w 0xcec4a4407188ee 0xc044b18b1b0022 0x1f41e284771052 0x62c0c687c2846b) (w 0xf9c23b89630d7a 0x62c19e80708317 0x33c0a6407180f2 0x13fc038885c829b)) (q (w 0x5bc069876505ae 0x1fa434285d900ae 0xcc00281391002 0xd9a0c5c6e70056) (w 0x64403c8115093a 0x32427f86bb05a2 0x5bc1108225019e 0xbcc0d981cb03ce))) (q (q (w 0x207c3f4868510ae 0x215440087ab10a2 0xac01980050316 0x2f620c5c6e710b6) (w 0x20a41808bb707d6 0x16f40cb868d033a 0x15ba0cec9e304ea 0x148c2bb8507093a)) (q (w 0x6ec11481d50d86 0x14f40ce885d0946 0x197c42887ab02ca 0x79c35d81950dea) (w 0x34c105823d0476 0x200424085f917d2 0x278c05b82150272 0xbd427285ae833b))))) (q (q (q (q (w 0xad418989c700da 0x17f40ca86e505a6 0x6a214bc20b040a 0x8942f7862b117e) (w 0x81453c85d70442 0x67442b82970563 0x82c2fc823d17d2 0x1eac42886850902)) (q (w 0x215440f89e301a6 0x62c05b82151002 0xcc00284b70dce 0x2a20c5c85b0056) (w 0xf9c1498a590172 0x72c27f40a993a2 0x62c40087e90152 0x14015885b0dce))) (q (q (w 0x6760ce88548153 0x1274346835b0695 0x68426a83b5074a 0xa0c19d88df00ee) (w 0x8ec2fc86bb0f5a 0x82c24081e712c6 0x1a140ce8857015e 0x278c06987ab10a2)) (q (w 0x20042de827510aa 0x1b9c05480b7042a 0xcc42d818b00fa 0xae09c80050056) (w 0x11bc364868b0a4d 0x2a65d48a0680ef 0xb2c532418b8462 0x1423780a8833b)))) (q (q (q (w 0xde2054c0330056 0x2a401980050412 0x125402b87d88153 0x152c36d861511d2) (w 0x14102816f0bfa 0x1fea104c6e70056 0x554192879d033e 0x67e09182110416)) (q (w 0x9214bc6db1236 0x17fc04882c38a96 0xac23786e70872 0x19fc38742c5800a) (w 0x1d5c3b381b30593 0x229c16a815d075a 0x165c2e8851b058a 0x6543658209059e))) (q (q (w 0x1423786e70152 0x5dc14b415d8056 0x111403b815d1392 0xcc373802b000a) (w 0x7ac30987f682bb 0x67a104c8170122 0x27240e78293049e 0x57422a83710412)) (q (w 0x65421c865f0bfe 0xcc00284450152 0x23a2054c6e70056 0x6620aec75b0bba) (w 0x4845b78321041e 0x1f64474419988de 0x1b6c30a817b00ae 0x2c8c40b816f0a96)))))))) (q (q (q (q (q (q (q (w 0x17f45d48a07010a 0x4e41808199040a 0x2a437380330056 0x1e7400a417b800a) (w 0x17640aa832507d2 0x242c36d891b0886 0x17f40bd812313d6 0x11140ca82050c12)) (q (w 0xc040cc8ba9010a 0x2a401580330dce 0x203200ac139000a 0x1b9c002846f0586) (w 0xb242ec40858056 0x15c30a876d02a2 0x17f40ca865f02ba 0xc0c179415d840a))) (q (q (w 0xe6c43387bb08be 0x20cc36d87b70526 0x5ec12785d882f7 0xac042815d13d6) (w 0x9320aec0150dce 0x18fc07d81a90002 0xb8c11285ef0c56 0x1ad40f583f10f9a)) (q (w 0x20343ef854b101e 0x2a425b88030f3a 0x197c22a84810bf2 0x5743738015032a) (w 0x97c04d83548003 0x2acc38287eb0f36 0x18540e080f500ae 0x17f440b816f058e)))) (q (q (q (w 0x2a621c85ff040a 0xa4c0e586950bb1 0x405489eb039e 0x65432f845506e2) (w 0xac019801502ba 0x9440640018dce 0x180446789b8802b 0x1b6c48d8015048a)) (q (w 0x27e40d7890b09fe 0x142378001076e 0x176200ac6e70056 0x2144e480d313ca) (w 0x12b400a897709fe 0xac01986e70002 0x2354512883a802b 0x8d427f86db1236))) (q (q (w 0x1c448589630b86 0xb41f5817d0d72 0x14237819d0596 0xac00a83010066) (w 0x1c637381390002 0xf22042c07b040d 0x110c1988b7f11ee 0x5f4485896313f2)) (q (w 0xc0403888a9010a 0x4e42378015033a 0x1f4373802b0066 0x171a00ac0050002) (w 0x1bbc30d873b0c16 0x16b40ed80d31216 0x2da42bc84ff05ca 0x20342a5880f0df6))))) (q (q (q (q (w 0x272425684450f3a 0x400280150066 0x1d4a038c6e70056 0x18f4489888709ee) (w 0x242c36d891b0502 0xedc4e48071048a 0x1b9c00a80010056 0x27ac05487ee810b)) (q (w 0xcc00a802b0fbe 0xa4c0e7415d8dce 0x1c42ec817b8f6e 0x25dc27f815d01a6) (w 0x437384ad010a 0x25ca038c033002a 0x110c459818d0102 0x5f44fc817712c6))) (q (q (w 0xc04503802d0936 0xb603e83b71752 0x206020809f0839 0xc94034820b0032) (w 0x1e7440483f102aa 0x1764069838b1006 0x27e427f80d302f6 0x54038802d02ba)) (q (w 0xac01980050272 0x1cea000c0010dce 0x94c1088015892a 0x56c03b89e302f6) (w 0x34c09c816502c6 0x1b9c4f180b7042a 0x40ad80770316 0xb600280330056)))) (q (q (q (w 0x1c62034c8a91241 0xb5c1584015802a 0x14cc444872f0e46 0x8f401180b7042a) (w 0x17e40c18be9002a 0x12dc09084810416 0x5ec0b1816501a6 0x22bc238823100d2)) (q (w 0x8544f1802d0272 0xac000815b016e 0x5601986e7000a 0x13ec2b8819b0b21) (w 0x113447784d30796 0x8ec5f481a116fe 0x12041058a790bf2 0x5b2011c0d3040a))) (q (q (w 0x1c60ad890b15be 0x1a40bd80230029 0x4e445784710462 0x2dc10a89e3005a) (w 0xac373800102b6 0x2102000c033000a 0x1b9c3f440058822 0x8e16a8446802b)) (q (w 0x2072015c1ad0781 0x27342c5402d8d02 0x17b43d5885110b6 0x9dc4008245005a) (w 0x8142fe81950cbe 0x262016c4810bf2 0x68c0d283670192 0x127c2ec82d105a6)))))) (q (q (q (q (q (w 0x1d9c30a81eb11b6 0x2443b4876b0eae 0x17e40ca865f04ee 0x91421c85ff0902) (w 0x127c438406980ae 0xb3c0b781eb131e 0x159c2b285770b9e 0x65432f8a430796)) (q (w 0x1d7a042c4810dae 0x15c042847700d2 0x1aec0168801048a 0x400a8b4b03ce) (w 0x27cc1ee40158a7a 0x14141288054805b 0x22e4076801704e6 0x15628287010712))) (q (q (w 0x137c0d3862b02d5 0xfcc0ee84bd0a02 0xeec4cb83230e42 0xd6c1b083a1074a) (w 0x5c35786bb00aa 0x79c34b866700ca 0x10e407688b90902 0x214442d8853040a)) (q (w 0x14f42cc884110aa 0x2d2c00a85b50002 0x140420e40559002 0x7540eb865f0286) (w 0x17940ca801b0192 0x216c42980ed1172 0x17b442a87ab10a2 0xe2c00080551082)))) (q (q (q (w 0x1564008b4b002a 0x3cc07a826d08b9 0xc8c1b581be80d3 0x3741d286b30cea) (w 0x32c032804504ae 0x1a4192814b01a2 0x14f41ad802d09fe 0x1eec43384450716)) (q (w 0x120435782050bfa 0x11dc50a816e805b 0x146c3fa809104f2 0x9cc2828abd03aa) (w 0x1b5c2ff86bb005a 0x120421c81e70d5e 0x1eec4388879093e 0x14f42da800110ce))) (q (q (w 0x3d43038764805b 0x1b34324408581e6 0x1ad45b681e9043a 0x1b9c3f48685007e) (w 0x1aec042814b00ca 0x79c2fe85f90dae 0x166442a82050902 0x200402a807d005a)) (q (w 0x5600080151696 0x17ba016c6e70fe9 0x15608481411086 0x15f411082250981) (w 0x1fa437b86b50bca 0x216c42b80ed0dce 0x1b9442085ed10a2 0x13f400a8001032a))))) (q (q (q (q (w 0x1b40a540919002 0xb442f781470282 0x88411280cf02de 0x1fd417981b30be6) (w 0x219c415864905f6 0x17f443f880d0f76 0x37621c85ff040a 0x1794090c2fb0fe9)) (q (w 0xdbc28c806903a6 0x12ac40680dd028a 0xf8c2a140dd89fa 0xb3c2e98b370a36) (w 0x11dc2bb857d0af6 0x64c37b86b503d6 0x207c32482fb0fd2 0x214c26c88510f56))) (q (q (w 0x5442b809101ba 0x65437286cb0cbe 0x11dc07741458002 0x150c01183a70eca) (w 0x144c28c851b03a6 0x1364365814506de 0x20044298857032a 0x5400084ab01ba)) (q (w 0x94420e40918122 0x1d641d2803d06b6 0x5aa06ec0650716 0xdfc128825707a2) (w 0x2f541b3874f064e 0x81434b881f000a 0x21443d588551082 0xbec3428150828b)))) (q (q (q (w 0x840a2864901ba 0x2a1407689b70646 0x1eac42d885310ae 0x21042f688551002) (w 0x1aec24086af0b32 0x400a809103ce 0x158c2bb852681bb 0x1ad414981b0828b)) (q (w 0x217c3d787ed048a 0x17e40ca865f10da 0x964285415d8902 0xe341c786490a92) (w 0x1940ca86cb103e 0x1fa425284fe82d7 0x5ac32482fb0836 0xc8c0d080b900ca))) (q (q (w 0x26dc44983250296 0x214c42b8085150a 0x166442a880110b6 0x1abc36b86bb01ba) (w 0x81424081e70bfa 0x5600080150122 0x17042df829d0419 0xb5c358840f0f9a)) (q (w 0x1eac42d885d0af2 0x65432f86f51002 0x21629e84fd002a 0x17ba048c3bd0241) (w 0xbec3f440dd8282 0x136416b864901fe 0x214c42b885d0af2 0x4042880110b6))))))) (q (q (q (q (q (q (w 0x148c2834085802a 0xfd42d040ff83aa 0x11e436181c106fe 0x1aec0b7883f0f9a) (w 0xa8432f86e50dea 0x6540f382d7081e 0x216c429885d0af2 0x215440087ab10a2)) (q (w 0x400a80850b32 0x141c1c08272802b 0x1b1c37080870566 0x1b5c16882d30bee) (w 0x227442640858902 0x9041aa80f30212 0xa842b183cb0492 0x120436b87bb10ce))) (q (q (w 0x7540fb85068243 0x5de0dd84c282d7 0x5bc2b480850386 0x1b9c4f2418b893e) (w 0x21e40f386bb0316 0x219c00a853d1696 0x203400088710f76 0x30c08f418d910e)) (q (w 0x27e43a8872d09fe 0x126c0ff85ef02f2 0x151c2a283a709ba 0x1dc423e85d10a36) (w 0xb5416882d30606 0x20343dd8867059e 0xb1c2f9802c8187 0x1b2c40688670186)))) (q (q (q (w 0x17fc10285fd032a 0x6aa016c4fd0872 0x5bc0a887b9059e 0x65432f880d005a) (w 0x5c0228114805b 0xacc192814b04e6 0x1b840438249056a 0xb4416985f70322)) (q (w 0x120436b82050bfa 0xd6c034884c808b 0xfe41aa82b906a2 0x21c13382490abe) (w 0x2cdc1cd86e10ea2 0x48411382650e5a 0x219c0e28045058e 0x65432f88870f76))) (q (q (w 0x1b5c35782050d2e 0x112034c49f0902 0x1a40b78569044a 0x1aec0168879093e) (w 0x221c0c6887f03ce 0x219c3dd8871101a 0x802016c0150002 0x1d22034c1950cbe)) (q (w 0x2c7436240c39216 0x7d400583768243 0xb1c2ae821d01e6 0xb3c4d381d30a5e) (w 0x12ac0f280690242 0x52a005c0150002 0x2ec03a811500ce 0x17bc114811f017e))))) (q (q (q (q (w 0x138434340698322 0x1d4c14f856900d2 0x14f416882d31216 0x197c3df8869101e) (w 0x1d610285fd032a 0x1d40b7829f0a51 0x2ee48d8bca80eb 0x2c03ac07510e5)) (q (w 0x2e00a802d0002 0x1bb45c8805303d1 0x246c12e8229114a 0xb7c17d87df1676) (w 0x10e429e81390eba 0x120435782050bfa 0x7cc39d879d1006 0x82a029c71d0ad2))) (q (q (w 0x2cec48d82e704c2 0x14c09182fb0fbe 0x200c24086af0de6 0x7cc14488050f3a) (w 0x1924485871d0ad2 0x5bc373854a80a7 0x2c00a802d00a6 0xbec39c40538002)) (q (w 0xa4c14f86491216 0x13840bb40bf802a 0x1d5c3b3873100d2 0x27aa08fc76b0ed2) (w 0x2ec08f812185f6 0x17f40ca865f0a7a 0x15a424085f9040a 0xb4c05f86491216)))) (q (q (q (w 0xb400a82d505a2 0x2e02980010016 0x64205fc2fb0c29 0x92408a82fb0fd6) (w 0x6040f68043002e 0x8c38288e91566 0x17fc10285fd017e 0x7ac16386490872)) (q (w 0xa7414d81950cbe 0x48400a40bf82de 0x2c0f580bf0c92 0xb40ca865f00a6) (w 0x14e1e5889c8017 0x54000800b00e9 0x7e41c3400b805a 0xa7418189030a92))) (q (q (w 0x178403ac4d90536 0x1e7440181950d96 0x2014016800b1012 0x11ea05fc4fd0002) (w 0x5bc163871d044e 0x240c2908bc6823f 0xa4c14d829d0606 0x1e7440181950d96)) (q (w 0x78c0d34121823e 0x188c51486310ffe 0x8942bb857d0e32 0x15a437881510442) (w 0x26dc49f80210242 0xb3c05f88070512 0x1e744028809023e 0x2c01680151006)))))) (q (q (q (q (q (w 0x81453c81950dca 0x2fe00084810d5e 0x1d1c39a80750e91 0x13f4485829f0e9a) (w 0x5de373875a8243 0x5dc0c6c47d0049 0xb5424085f90176 0x165c0a8818882ef)) (q (w 0xb540908177031a 0x23a2090c1950d96 0x8142fe80230982 0x126c28d82a682ef) (w 0x237423e817912b2 0x89c110870d02ee 0x1d343a3874909b2 0xa7c14d81950d96))) (q (q (w 0x89c0c44177853a 0x92405041898eda 0x6040f68043002e 0x8c38288e91566) (w 0x10e42ff82050bfa 0xb1c4858176831b 0xb427e812102de 0x2fc00a80010016)) (q (w 0x17542bb88368243 0x2374481847d0a36 0x2c320bbc74d0e92 0x188c54281918042) (w 0xc0c48581768327 0xb3c0ca86cb053e 0x64425e417785aa 0x8944db849f0c46)))) (q (q (q (w 0x1dac3ab876709b2 0x1820c8c59712aa 0x88c034406182f2 0x218c3a680610e52) (w 0x18439241998f66 0x6440cc81510bc2 0x17f40ca865f0176 0x120435785f9040a)) (q (w 0xb4c16882d5059e 0x2ee48581770ad2 0x127c4db816b0325 0x1d343a387350e92) (w 0x26dc42f41778e96 0x86c05283550342 0x74c03282490c92 0x23a4559818d0302))) (q (q (w 0x4e40c480f50046 0x120435782050bfa 0xa7414d84390bfe 0x8e163821d02de) (w 0x8c052c6e713d5 0xa6c14f829d02ee 0x2ec0b782c703d6 0xb400a80bf0242)) (q (w 0x1abc0ca865f0016 0x40f386bb0902 0x1b2c03a81188047 0x1efc4348873032a) (w 0x1fda03ac4fd1102 0xb403a81eb0dce 0x8c00081950cbe 0xa745e340758016))))) (q (q (q (q (w 0x843df88690526 0x46440782d305a2 0x21ec24f8a85136e 0x220424086af10e6) (w 0xa741108bc68177 0x5bc16381eb0536 0x26dc54280210176 0x220403a887b093e)) (q (w 0x8c43988690f7e 0x654240865f0d5e 0x2e005802d0002 0x42416081ed00d1) (w 0x10e42ff82050bfa 0x1ac420781c105ae 0x860ca865f0fa6 0xe0c396821f00d1))) (q (q (w 0x1f4c010884d08e2 0x6343b8890b0ea2 0x203420786b10382 0x197c29e88670f76) (w 0x8610285fd032a 0x8448586730015 0x8e005801509fa 0x154431284d71115)) (q (w 0x146c0fb83890186 0x16fc10e81c1053e 0xb5c20786b1107e 0x842bc87cd0046) (w 0x120432f86f50d5e 0x14f40058001032a 0x1a2010c4fd002a 0x5ac0f081c10532)))) (q (q (q (w 0x5bc2fe865f0d76 0x8140ca849f03ce 0x203443c82d7081e 0x443387bb10e2) (w 0x8429e800b002a 0x1bf4485871c8047 0x11e405681b8805b 0x27e424f85f709fe)) (q (w 0x1b943a587350e92 0xe240fb890b032a 0xa6c14f85bf0966 0x5bc41f86f50382) (w 0xb5c2bc8195081e 0x540108023005a 0x242010c00b0002 0x2034324886709fa))) (q (q (w 0x136c1a384bc8047 0x17241bf857f0372 0x147424f8263050e 0x1afc0e0802310f2) (w 0x103c0b7896d1176 0x203443f82d7112a 0x8e43387bb10e2 0x15e440288371011)) (q (w 0x634052853e805b 0xb5c0b782930b6a 0x2052034c40f0046 0x127c150847907ea) (w 0x7dc034851d10da 0x70414d85bf0712 0x5bc41f86e50dea 0xb5c2bc8195081e))))))))) (q (q (q (q (q (q (q (q (w 0x8400a8023005a 0xd52005c00b0002 0xc94383809b0482 0x20fc1fa822e802b) (w 0x8608480f5056a 0x2034485871d0049 0x10cc2e7402388fa 0x2002016c2cf0ba2)) (q (w 0x1a649a80f70046 0x236a03ac6e7105d 0x33c02a80918346 0x17640f982d1056a) (w 0x1e9c35a829303d6 0x17e40ca865f0212 0x213442280750902 0x284c52240558212))) (q (q (w 0xe6c4fc8179077e 0x154034407588fa 0xe6c0be40558002 0x11bc36489430e76) (w 0x203409c88010046 0x17442198a288047 0x2004237811f059e 0x1b2c37280231012)) (q (w 0x20344078805032a 0xf0425440238002 0x1d92034c9d100f2 0x1732052c89d1562) (w 0x34c2ec40ad88de 0x2fe30a875b0177 0x3de34280bb0fd1 0x2fc07b88ef13d5)))) (q (q (q (w 0xf9c27f864905f6 0x3cc00580a50796 0x2961028a7901ea 0xfec1e581c909fd) (w 0x242c238875308b6 0x3d4052877310ba 0x3cc011820514f2 0x13fa011c00b00aa)) (q (w 0x1f7c25280c10c72 0x8142fe864905f6 0x248a02ac023064a 0x2d2c254894f16b6) (w 0x1fd4496885a814b 0x50a08cc6e7064a 0xbcc03682250442 0x19c0a382ba823f))) (q (q (w 0x486192843902a2 0x1c9208cc0230231 0x5de42987490736 0xc043ec85930811) (w 0x4e429783c1135e 0x96149802482f3 0x1f9c3f784630fc5 0x12a446a83cb004a)) (q (w 0x197c06f834102f2 0x52c05c8697032a 0x9619282050bfa 0x1294455839b0fd1) (w 0x4e401284ff02c2 0x1b9c19282050bfa 0x14da012c0010016 0x7c43f4406780ce))))) (q (q (q (q (w 0x1fac3cd80670e2e 0x13fc0b084a50196 0x52c00b8025014a 0x814192865f0bfa) (w 0x409c86e7032a 0x19fc39440258016 0x1fa2052c7f110ae 0xb40bb41798d6e)) (q (w 0x1b9436589cd014a 0xc9406082050bfa 0x2960ca865f03d6 0x294413802d1045) (w 0x197c06f817903d6 0x52c0ca86e50d96 0x5e2016c2050bfa 0x197c01684ff094a))) (q (q (w 0x8142fe814b032a 0x9400580010dce 0xb601180550232 0x32401e80670839) (w 0x218c3f880b10d46 0xf600b838b0f66 0x2e401e84bb0c91 0x3040908176807b)) (q (w 0xc9442f87af0fda 0x29610285fd0296 0x1fa410b842b0db5 0x107402181cc8163) (w 0x2c4064812104fa 0xc8c4ad8a85095e 0x19405c838b0836 0xf426c888b002e)))) (q (q (q (w 0x197c10285fd0296 0x12043578325032a 0x65432f803d014a 0x8142fe814b064a) (w 0x58448580f6807b 0x1b9c192803d09fe 0x409c8025005a 0x9608c80550046)) (q (w 0x47c42e82b71101 0x1efc434882d01be 0xc82016c84f01da 0xb41da8093006e) (w 0x1d4c397842502ea 0x87427f877300ce 0x18dc02b80c90182 0x17f437387f70076))) (q (q (w 0xc9403280170cbe 0x213c0768195040a 0x46401288690f7e 0x9602a80230016) (w 0xb630f85b311cd 0x13fc03485e11011 0x20143ef854b01a6 0xde0058001101a)) (q (w 0x1d4421283e70119 0x1fd406980c109fe 0x19c4ef403d8172 0x129406587eb0f36) (w 0x23202ac4ff02c2 0xb3c2a6850d080a 0x7ac25489b3136a 0x1e44ca8a2b014e)))))) (q (q (q (q (q (w 0xf402a83e713a2 0x2c0128139006e 0x5c05c81950cbe 0xc9410285fd0296) (w 0x9601180010dce 0x34c06084b109fd 0x1b9c19280250fee 0x102432440238046)) (q (w 0x1fd429a816e804b 0x213408486e7006f 0xf6011880d05ae 0x200202ac9f90bd9) (w 0x1a42033c7df125a 0x1ac43e8855d053a 0x1b403382d70076 0x65432f87cd09fa))) (q (q (w 0xf402a814b064a 0x16d437382050bfa 0x2d8c39d40678046 0x106c19787df0182) (w 0x10c06b40698172 0x157414f879b0136 0xb5c35887d10e0e 0x5c03386ad00d2)) (q (w 0x154192814b00ca 0x654102865f0bfa 0x8c2da840d0dce 0x69417c4055807a) (w 0x12945f48a9d020e 0x20143ff87df0a96 0x18d2033c00b0002 0xc94383855d0196)))) (q (q (q (w 0x1f4414e882f0fd6 0x19c16b803b0d62 0x17f42fc87cd0dce 0x65410284810cbe) (w 0x2c01e805509fe 0x13e201dc0230b6a 0xa0201ec3b71396 0x17ba02ac295080e)) (q (w 0x33c0a382f90122 0x156083810300aa 0xb8c02a86eb0649 0x1f7c2a587cd03d6) (w 0x1e7440688050ffe 0x197c24085f91006 0x1b9c0118001032a 0x4243ee40558016))) (q (q (w 0xc343f34069905e 0x26c0218017083a 0x15740a585350306 0x1a42ef83250e0e) (w 0xb5c35886db01d6 0x8142fe840d00aa 0x16d40ca865f06e2 0x156373803b0046)) (q (w 0x19e40687cd00cd 0x1a425289eb0fd1 0x15427f80670152 0x197c2fe85f906e2) (w 0x1b9c0ca82050902 0xee01185b50076 0x15625a84b30b7d 0x82c0aa809f05f9))))) (q (q (q (q (w 0x1e742da84870246 0x10043fd80b90fbe 0xfec25484270842 0x8c0008079132a) (w 0x152c005803b088a 0x101a033c0f30dce 0x17e4171809f052a 0x34c240816f0416)) (q (w 0x2c011806709fe 0x2014406879d1006 0x1b9c2a587df0002 0x1f7c375832500cf) (w 0xdcc27f40698dce 0x1b9c3ef806700d2 0x36c06c801080cf 0x18540798375132a))) (q (q (w 0x15c3e885350952 0xb5c0b789d100f2 0x3da008c1950cbe 0x20ac56e817b007a) (w 0x34c4fb853100ca 0x17f42da88710fea 0x1b6c00884ff040a 0x1b9c03382d702de)) (q (w 0x2c01d80010046 0x1f444f580f6807b 0x3cc07a80bf007a 0x4427f81950cbe) (w 0x19c16b816f0db6 0x2c011803b0dce 0x26c31a40118002 0x1c1c2ae83250536)))) (q (q (q (w 0x15400880370a6a 0x6540b781c10dea 0x1b9c03382d7081e 0x2b72005c00b0046) (w 0x12944fb80f300ca 0x14c437380a28023 0xde0c3800a8047 0xdc01dc90b17f1)) (q (w 0xf6000800b0272 0x85401e87090c95 0x2240058037016e 0x59409a403d8016) (w 0x424325406782c6 0xf4005803700ce 0x17e09c805e80cf 0x1c2034c1390075))) (q (q (w 0x85444184610272 0xf4033864b016e 0x43201ec0370016 0x24c42a806506c6) (w 0xcac24086af005a 0x26bc42a402d903e 0xe9c5db84f30b26 0x2f6411b8035005a)) (q (w 0x56c0cb812f1052 0x210445780b7042a 0xb640f82750b0e 0x19e2288a2d17f9) (w 0x854086813f0a61 0x23604b8079816e 0x2dc10a820514f2 0x24403380048123))))))) (q (q (q (q (q (q (w 0x217416b855d03a6 0x1bd409c8841005a 0x207c1028697032a 0x19e41e68588800b) (w 0x19bc36e81950dca 0x8541028a79011a 0xd8c03c402d816e 0x24403f816680f3)) (q (w 0x1e418c802d05ae 0x1442b84d9150a 0x2dc10a881f0656 0x197c42887ab1082) (w 0x120435781950dea 0x2360948274800b 0x4e4429885b000a 0xc6c1c2811c8123))) (q (q (w 0x1a6433485888127 0xfd4049809788d6 0x24e26c845308a2 0x1ee542807b0cb9) (w 0xe9c2a483070bc1 0xe84191807a8137 0x24c1ad809b073e 0x57c05b84fd00e6)) (q (w 0x1a5c0ca86e50d96 0x136424086af040a 0x11ac0b4869a80e7 0x147c1c2854280f7) (w 0x114c22883f5012e 0x1a5c0ca86e50d96 0x15dc2b64093840a 0x1ea04bc3cb1146)))) (q (q (q (w 0x228c20983f90652 0x24c1b080970cf2 0x85403984a910aa 0x1b94428827502be) (w 0x2dc1028a79032a 0x4429885b09b2 0x16a2039c1390016 0x1ee45185e10b6e)) (q (w 0x1ec131806710a9 0x1cc16b855d03a6 0x1a5c002809110ae 0x81436586e50dea) (w 0x214c420803d032a 0x17b442d88010002 0x161418540058016 0x401d40678536))) (q (q (w 0xee002800b0272 0x17e005805f0009 0xcac086844b0831 0x1cc09a874080e7) (w 0x85409d813d0212 0x1409c816302ca 0x2dc1028a790076 0x13244c140738016)) (q (w 0x14c41b2813f01a2 0x81433d847f00f2 0x8541ea84810d5e 0x2cc40444091816e) (w 0x1144336835b0122 0xf0c1c184610cf2 0x1b9409c88af072a 0x2dc1028697032a))))) (q (q (q (q (w 0x1cec1cd880e8113 0x26c24d40938e32 0x25e26c815b08fa 0x2a1403c802d0631) (w 0x136404b882d15c2 0x22bc05b82150a5a 0x1abc0ca86cb0272 0x22415f402d8902)) (q (w 0xf4002803b00e6 0x19e203cc0010016 0x81434b84510122 0x26e48582128123) (w 0x1cc10285fd0122 0x2dc01e80050076 0x1b2c03d80010016 0x22401681950dca))) (q (q (w 0x1e401e800500e6 0x4005803b00be 0x12cc2cf80548123 0x1e4048809f896a) (w 0x1bd437286cb005a 0x17c0398089032a 0x2c01e80050076 0x7c43a9402d8002)) (q (w 0x59429680970e5e 0x1b2c09c88af02c6 0x17c0398089032a 0x2c01e80050076) (w 0x222203cc02d0002 0x2dc10a891103e2 0xca4352824a8123 0x1c4418e82db00ce)))) (q (q (q (w 0xf5410c82d71652 0x1bd4372865f0cf2 0x222c21c85ff032a 0x1ec24086af09b2) (w 0x1b943658163042a 0x24404f80b7032a 0x1cc044802d00f2 0x1409c803d00be)) (q (w 0x1bd437286cb0076 0x2c10285fd032a 0x1ec18e402d8002 0x65437286cb00fe) (w 0x58c01684888077 0x18a002c0050016 0x29e405b82151076 0x4ec0798139040a))) (q (q (w 0x2dc2988214805b 0x158c23c8020807b 0x2ac07785990542 0x65437a86e50af2) (w 0x9d41dd84810dae 0xb442e803d103e 0x4e442988510276 0x276c254856c8043)) (q (w 0x1eb4199832080bf 0x1f413a83ed07c2 0x17042bb805e80e7 0x118416b81950dea) (w 0x3cc010807308b6 0xb442e803d103e 0x4e4429885b0276 0x215c057841e8043)))))) (q (q (q (q (q (w 0x854079813b0042 0x216c05b820514f2 0x8642887ab0272 0x4fc086835b12ad) (w 0x18c0968540805b 0x1941e5808b1486 0x85409c814f0832 0x56c53c85fd016e)) (q (w 0x117409580f0807b 0xe9c1ad82a5012a 0x34c4c1810d13c6 0x8dc01e80b9027e) (w 0xdc4148bd9006a 0x81433d815b025e 0x8413a85bd0b0e 0x140af80ad1002))) (q (q (w 0x4429881f0656 0x2c05b82150272 0x156c1d4801e806b 0x271c20c806d062e) (w 0x1b2c05b8215029e 0x29e42fe81950dca 0x1eac016807f040a 0x13640af80ad10a2)) (q (w 0xcac24086af150a 0x14ac05b821510a6 0xd442b8a85093a 0x1b9410a881f0656) (w 0x1abc1028a79032a 0x216c42980b70902 0x2c00088010042 0x1cc46a401f800a)))) (q (q (q (w 0x1b9c1dd80ef0952 0xb613a85bd12c6 0xb442b84d90b5d 0x7c37380e30d0a) (w 0x1b940af885d015a 0x4e442d8853032a 0x7e000800b000a 0xdb41d7850301cd)) (q (w 0x12408b86770cfa 0x32c4c1810d06fa 0xec45a813f01a2 0x59405b82150656) (w 0x120435782050cf6 0x157442887ab10a6 0x4e4046402d85ae 0x90c2c1814e806b))) (q (q (w 0x4c37387e901a6 0x215c05789630f5a 0x207c03e8037006a 0xb5c383855d005a) (w 0x1eac4288021003e 0x4e4400885b0b7a 0x142228165042a 0x2c05b82050bfa)) (q (w 0x2c034801f8002 0x4ec20f40218002 0x11c405b821501e6 0xd6c32d8456805b) (w 0xcac20b813f021a 0x81453c80b7042a 0x84016809b08e2 0x2dc1028a790bfa))))) (q (q (q (q (w 0x2c00f81390406 0x80c2388071000a 0x140058139003e 0xa3c1128310800b) (w 0x7e037814c8017 0x15ca010c0d30bc5 0x1fa43b788b901a6 0x4e437388011082)) (q (w 0x25740fa402d800a 0x5ac13c40358a5e 0x21ea01bc49f0316 0x52a01dc861077a) (w 0x17f400f811f059a 0xdc2ab403d840a 0x1ec42d287be806f 0x37202fc181030a))) (q (q (w 0x394147828d03da 0xbcc16b86b10ffa 0x197c3d988631102 0x8142fe801f032a) (w 0x25a41564063848a 0x1a627582330bb6 0xa140de817f0bd5 0x1b61228bcb0202)) (q (w 0x1cea025c4770095 0x284c1e3406f8996 0x7bc05040738936 0x179406481810086) (w 0x106a00bc01701ca 0x1fea021c9b10646 0xa8c40287ff02ae 0x24cc0e8869e80f3)))) (q (q (q (w 0x25844c68b7c80f7 0x203203fc77d0f16 0x1bb4324406f80de 0x22e5de86488113) (w 0x1922046c5db0c91 0xc4324409194fa 0x25611586488063 0x192204bc3390c91)) (q (w 0xbfc324409b8c1a 0x28617b8648813f 0x1922051c8ad0c91 0x2dc10a406980d2) (w 0x265c28008814b 0x1e44053c5e10f1d 0x2ae00287868153 0xac05340af8922))) (q (q (w 0x199413b87910f16 0xae13b80050efa 0x1e2c2f08b4b0f1d 0x2c62f0878a814f) (w 0x87422c83c3089d 0x2fe16b815b0bae 0x29c3ca80b10f1e 0x2bc01582770f22)) (q (w 0xae24880050efa 0xae01580050691 0x27dc54e81a50101 0x20144048151094a) (w 0x10e432786210efa 0x2b74480408182fe 0x27dc06980f300ca 0x1e1c13b802f094a)))))))) (w 0xac21c86210da2 0x202404083f0814f 0x40c79d1006 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,16644522015),(3,1080984320984899696),(4,69823362217048873356296358),(5,1441214006856851488),(6,9187564043223227007144),(7,5131994377749018893908951772061841),(8,708172734943746073946409402399),(10,19109822904841900322993826641530314778),(11,284758247746820766621336002575),(13,517972787932028935),(15,10551893424771143294983),(16,8486511193478461317151),(17,4766908536861891958603820527378463),(18,132506990575761),(19,1139532211961094177),(20,8855491060922825105507),(21,1117021915640709175),(22,1008926175780929567),(23,14362787926),(24,53199119357155449502834823),(25,1117021915707818015),(26,76473745654670720167706769),(27,18582440458197078118141972640854060856041682106559899751432224),(28,1080987614889164912),(29,76170960229920369300398112),(30,8295785332568472041008545321451551),(31,139104395567159),(33,38884584363294414833376853084512665638),(34,1382809556954843590091062144868479267229663263),(35,1414163272303001611),(37,9335047917221809381409),(38,2028377149487147582856308617043978),(39,16174686353),(40,896344759624742164817232420938),(41,1139534415480963155),(42,208915598712892),(43,265742616732360733),(44,1058472916629209118),(45,111829881547431942942285874),(46,7890565455356656166736593024065546),(47,138554169499683),(48,76473413581746696365514897),(49,5111761466099827669776568462606367),(51,940948080690412007721328410677),(52,5111783787106089057638650846781554),(53,34758794281953104350126102),(54,51509917566327511716459643920892116998),(55,74960263689512799902842935),(56,1013430876330246177),(57,8855450586256847929488),(58,9335169517713907490961),(59,1139539363686473888),(60,569518312129340214870402351126),(61,76473745587089785239273586),(62,14698537099),(63,61481906586361469475084013708197158942),(64,326709291321899151045406430406954877116448),(65,9187564043226314358990),(66,4036603680928788265304912132200573380002644002),(67,921139219441970303187357696050),(68,130872492118500487259742230),(69,136904701657257),(70,132506654941329),(71,1450151),(72,127558852821161),(73,8301872570873602572304),(74,810745250310135838),(75,1058466323385409671),(76,247603725516224686323537100806),(77,1121528813870243985),(79,4868238852423188762918383685656586),(80,708177872841473378325411135519),(81,1139543212648358057),(82,704545),(83,4766935776983697512776207014748192),(84,74962256073004391137599518),(85,136354475753630),(86,139103053766684),(87,16644833466),(88,8486213909175555522590),(89,51509653890049997393332488773183012898),(90,1139547609687761010),(91,1761313),(93,3209999211993493667871),(94,1121528812595175600),(95,72846082378252041635430433),(97,126458937524248),(98,187),(110,2028387053007461865898507810070534),(112,70730646661362233630933022),(114,517946946456313882),(116,1013412174632329247),(125,93702598165047054264844328),(127,13356005718149585920045),(134,463918595677175822),(135,2039961),(136,8670956121173276205203),(138,1823976541990764550),(141,9150404802557564420126),(146,4746623645332425819207001845456928),(147,891425031574052344718489354278),(148,16174932113),(152,421969577030705656456758333513648002187274),(153,76472675437228434505547921),(155,11585037196439035723821),(160,14351832620417824284678),(161,136122750940485778154724214206602305159174),(162,916152102484763147368038940722),(164,1139534414675681425),(165,1288047087694594062),(169,1139544860841803964),(172,9335174030111171895410),(174,594280738806770214743078035488),(181,13355924648405873598509),(182,86871620321313),(183,4026990624),(189,623996742056138865518175526967),(197,4036603680928788265304912242890043921801691168),(202,413),(212,1324114368224616454),(217,2292159897098957734867316498489366),(218,1139534413400613009),(219,3357573164031870754841),(220,1837523629186318408),(227,123155772538913),(231,76171477274726773384159287),(236,30225285546889652440727562),(238,517972787932479526),(239,1139527816330846322),(243,416),(245,1441218405239021600),(253,98967926169768),(254,47834259308566),(258,428),(259,1040448076047851662),(261,30790016974870),(276,277328793864097631546246447120),(278,37783175023969513712836634),(284,139104597410001),(298,1121528813870055600),(301,1769933346462318598),(311,139102986346675),(312,136904768463029),(313,58830449360938),(314,123155906691105),(316,33801217365467661710479232388333880489371964375074),(319,4612203994514123972650),(323,563013732679901244),(324,8634112156672665083962),(341,1121530463137374361),(343,767579045237236939775961128998),(355,4026925088),(364,20771621603098540048358049804645171234),(372,16926990841650492131721241),(373,4243016879569996300310),(374,792375319070627035314632597536),(377,247611886318976968973818789919),(388,15772475506),(394,7895918115859816964126),(402,17594266632214),(410,15772377295),(417,1049465171377447046),(420,16643981342),(422,2535598340524442599377111708090400),(428,76473745082632192691462169),(435,13355924648407215857675),(447,1630361895557636173),(456,18438295717155610491609113),(457,96722920717973624549802014),(459,136905640968306),(461,139103321661585),(469,96723363565939879458504734),(472,1139547610493280440),(478,37783175091530654948974624),(487,76473745650166570784825544),(503,136905372737745),(519,68723436552224),(534,9335174029561348718773),(540,432),(544,9335174019114646044786),(554,792357796619945124310748626976),(562,68726725247035),(575,1612415116274950179),(576,420),(583,1053921485226065969),(584,159),(587,1135039063198007405),(588,1540278906014588953),(594,10551929453568162258970),(596,15705358563),(597,15436898419),(598,15705333875),(600,138552894521368),(610,1040445326866129038),(616,1121520566727778418),(628,1121528812594897041),(633,3948067152569081397327),(634,136901412724822),(647,7505070978810781986970028349177906),(650,9335174000970690699378),(659,1139544862251368668),(662,131951999451169),(664,56630687948822),(682,170161124192880507379894968313065742172194),(683,4868357695575536308212293714706464),(692,3758489632),(707,123155906756641),(710,139104933027954),(711,36574249064727902658232346),(714,13892722831),(716,1053968771675218019),(728,93695994163116321102151711),(733,562982392705581081),(734,123155906789409),(738,8855419042361449373723),(752,66528037625912),(756,8486466158039661658246),(758,1008926175780921371),(759,14315123789751604543522),(761,777461105199692869254003482673),(762,626470506329994801637519245342),(765,1139543212648112304),(767,3547451),(769,1139534413400612981),(776,3318043),(777,4612231017211802509372),(782,134697892724818),(783,9335137998015014060238),(784,3547423),(785,14499591230488700059682),(787,14794739135668052885538),(788,4868357730336064831845895062315120),(790,34759827362673827502284825),(802,981868287690743863),(803,94906506713487256041439262),(807,3547447),(808,3383611),(817,623994323983093635090590687264),(818,76171477040524195503800350),(821,819742001720664094),(835,8121024568),(843,3514715),(848,3285353),(851,16711868616),(855,3449191),(856,1441220604195176480),(861,3416427),(871,62126165327889),(872,2040023),(873,9335173996571838972018),(875,3449203),(883,183),(884,711652309847171095),(897,9335174029561348980936),(899,32989308665882),(900,517970588104056911),(904,11585118278274758623263),(935,104576031409769848825667615),(944,8121122872),(968,1116992773749678110),(982,123155101335686),(986,1121523315976560841),(988,1441184320109936669),(992,1134987379708313724),(994,1121523315976626377),(997,136904298643542),(1022,68723436568618),(1068,6368939089060312379133258705018920),(1079,96723216208173269390852128),(1102,1139534415481421978),(1108,9335133493865563725938),(1111,10604478497),(1121,10551893412126692392977),(1123,986402131404865678),(1131,14020088508102268911676),(1133,1396182408629731366),(1137,111829881506892948957519927),(1139,1139543212648366288),(1146,7505070978810781734718419558088734),(1149,37783396502000237560561704),(1150,3416379),(1151,963870379506655255),(1157,1843353),(1158,139103322218696),(1161,3383607),(1163,708177872841491411418101317646),(1166,2810167),(1167,13892706439),(1174,123698749366295),(1175,3416445),(1176,8855148803290304872478),(1177,1139547610090455154),(1178,9298140900131283918875),(1181,74962256073004392680521758),(1184,15052962048396000591900),(1208,1932107468168159302),(1212,1819518574713471015),(1213,10604183582),(1215,16174686377),(1218,1139547610493157490),(1219,1139547610761879752),(1222,9298275992726473170974),(1223,1117021357562339383),(1224,1441184869798633497),(1229,30225396254380090508771338),(1235,1139543212648317098),(1255,13355960682153647882282),(1262,12683968544),(1275,10551929453568162258958),(1276,1843415),(1280,2040033),(1314,74961702814824861019668632),(1316,13356005721448725102666),(1356,4612231017208178212896),(1358,11437373169657520209951),(1380,9298280541963685781712),(1385,109412029908202684592807978),(1390,1058466322848104590),(1400,139103053611165),(1401,1135039612953878729),(1428,11806479223655571611689),(1430,123705661571096),(1435,15089945614031377539106),(1437,13208413748962376736809),(1445,16980517099),(1447,86441553801713007995387935),(1454,936862535436583047),(1462,11437499272096421175334),(1463,16174973104),(1466,1121528813870399654),(1483,810742502202261534),(1496,16711401502),(1497,1139544862318485692),(1500,1139544860908757149),(1509,11437499272096421175318),(1516,123157383315624),(1527,94911671576630870917136428),(1533,8744693534779314937998),(1547,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20604080bb0f0d 0x3cc0328add0bd9 0x10e431084a513ee 0x32608787328183) (w 0xbc04082910182 0x9dc1c580a70da2 0x843c340818056 0x9dc04086d1005e)) (q (w 0x43c2c340218056 0x124401580210103 0x12d425785628043 0xa2c1ac8744814f) (w 0x32e0528985021e 0x84067ca010055 0x7f407980528043 0x188406984a500f2))) (q (q (w 0x20143fd832b0872 0x1e6248877c80a7 0x2f2c498839b0dd1 0x34621c864f0176) (w 0x129400c817f01b9 0x1cca06bc9f70b62 0xb1c16980d7087a 0x344148828d0be6)) (q (w 0x10e42ff864f0c42 0x120436b8245014e 0x2172068c0d1051e 0x4243c340d9877a) (w 0x21740528841045a 0x24d400b832481b7 0x29c1de8795122e 0x10e424086210dae)))) (q (q (q (w 0x10f43a44017848a 0x46008802e81bf 0x1f408880970f81 0x1e5402b87730022) (w 0x4621c862104ee 0x213c0db84b1005d 0x18843ca80110142 0x9dc0108b4b0872)) (q (w 0xbc06087328023 0x87405e8423086e 0x8400885bb081e 0x124440082770056) (w 0x25e14882e88023 0x4a4050c49104e9 0x30606d8800817b 0x280401080bd0021))) (q (q (w 0x166c5d940118056 0xaf44bf81fb059e 0x269c4c381d30bf6 0x1b5c05380d90a5e) (w 0x13f421c84810bfe 0xac40082450956 0x4f43c340bd8042 0x74c28c835b021a)) (q (w 0x217416b87fd01ca 0x207c122804f006a 0x294429880104ea 0x44010802b017a) (w 0x5c40040358956 0x12ac01a861f09fa 0x187c06080110042 0x12ac0088021006a))))) (q (q (q (q (w 0x8c01740178922 0x20143fd877d0da2 0x43c39f40238922 0x564008882d0b76) (w 0x264201ac02b0042 0x1e543a982910722 0x14c205ec1950cbe 0x10c442c802f04f6)) (q (w 0x1ac43a2828f051a 0x217417985bb05ae 0x1eac42888530f0e 0x13f40ac8023006a) (w 0x5c24882770022 0x17fc0ca865f0042 0x1e1a008c02b0872 0x462488011005a))) (q (q (w 0x35408580030c1d 0x82c3838047019a 0x42001c4390bfe 0x33c01584910102) (w 0x5e24887868023 0x1d52010c0110066 0xb3c16a8795036a 0x1e2408d8931077a)) (q (w 0x9dc3c9866b0efa 0x1244008803309fa 0x5fc05940218042 0x2db416982d10376) (w 0x10e4327816f0ad2 0x91424086d7014e 0x188c16980468047 0xabc0d4863104b6)))) (q (q (q (w 0x35406684e50afa 0x1a1c3b088fd0c9e 0x9140f384390416 0x8405284b70057) (w 0x1e3c13b87930cd6 0xcc3c487750efa 0xac05240218022 0x1e243ba82770cd6)) (q (w 0x1244010402d8efa 0xd654c87948043 0xfc23e80a30be9 0x2fba01ac793006a) (w 0x18cc31d80fb031e 0x194446d801d022a 0x197c07e80f91226 0xb543dc806b0b1e))) (q (q (w 0x12dc27e80350eaa 0x7612287750f26 0x5b41e1808d1489 0xd648580b702b6) (w 0x19ac3be8787003a 0x4401982770f26 0x16200ec4910042 0x7400880330922)) (q (w 0x8648e8282803b 0x34c0d98335103d 0x7413b86d1005e 0x1e1c42887ab1002) (w 0x43c00e403390ae 0x9142f680970e8a 0xce3c380331002 0x239c006859b0471)))))) (q (q (q (q (q (w 0x13ac01f852f0146 0x1244008801d0066 0x7424880808067 0x9c5dc40338066) (w 0x9e2cd810f038e 0xce00e8a010065 0x36202cc6d1005d 0x914053803309fa)) (q (w 0x20424086d71002 0x74500801d0922 0xf3a008c0110612 0x1b44055401d863e) (w 0x22414681d88067 0x9cc28281d30a42 0x3cc02088c706b6 0x34c4fb84a500ca))) (q (q (w 0x201c404877d0016 0x65432f88030512 0x79c35d84390c42 0x9dc019802f0022) (w 0x20648f8b5c80d7 0xa2c1d183430761 0xbc4fb8a9d00ca 0xd4c040878704ee)) (q (w 0x193c310801d0642 0xcc05580110872 0x273a00ec06b048a 0x50c036835b03aa) (w 0x19408280190bd2 0x34c4fb84a50b62 0x1aec21c864f0c42 0x29c13b802f03ce)))) (q (q (q (w 0x1e1c24086d7048a 0x1c02f803b0016 0x1f40ca865f0f5a 0x127c07f8086800f) (w 0x1b414686d90286 0x129454e8141020a 0x193c31080d313ee 0x29c0f386bb0872)) (q (w 0x20624086d7048a 0x197c02f800b0f0e 0x20202fc03b032a 0x1e3c2ab87fd05da) (w 0x17c3d9886d1102 0x193c0ca865f0076 0x1a02fc2450872 0x1ac00e805f0026))) (q (q (w 0x4413b8033005e 0x512003c0ab0b4e 0x1e1c02b80ad0b32 0x200412284810dae) (w 0xfd44a0401d8022 0x119401e856706be 0x215c40f859900a2 0x15c3d5849710ba)) (q (w 0x29c22281e70d76 0x4424086d7048a 0xec400801d0f0e 0x440038801003a) (w 0x4242188644800f 0x127c022801502de 0x1b5c12280a70b4e 0x197c00585b50902))))) (q (q (q (q (w 0xc0c0724015832a 0x21d42ab85c50316 0x79c35d87b310da 0x120436b8245014e) (w 0x5442a401d8022 0x4400e87ab10a6 0x211a019c5a70b6a 0x2d3c00c817f0102)) (q (w 0xcc01789f70b62 0x197c13b801d0016 0x10e43278621032a 0x1e1c2da85a70022) (w 0x7640080070156 0x17fc42e87111081 0x200412280070872 0xbaa003c787003a))) (q (q (w 0x16c40bf8131020a 0x29421c864f01a6 0xc1c001401d848a 0x1e3c3ba82d705b2) (w 0x15e407f8581003a 0x158c47181e70d76 0x127c2b383d7014e 0x29412284810dae)) (q (w 0x217402581448067 0x48c47188410066 0x20042de849f048a 0x1c052885510a6) (w 0x1e00884810dae 0x262019c15d10e1 0x69404e822105a2 0x2f2c2b4816f02fe)))) (q (q (q (w 0x29c21c864f16da 0x2c24086d7048a 0x21b201ec1950cbe 0x1aec35787b3006e) (w 0x1b5c12280a703ce 0x124400340378902 0xf2c30e8526800f 0x10a028c46f113a)) (q (w 0xbc05c827d00ca 0x9dc25283250296 0x1e400884390c42 0xa240a2805101e6) (w 0x11bc00884810dae 0x14c3e54043800e 0x14613b877d000a 0x1cec38c82910d9d))) (q (q (w 0x10c028817102e6 0x2024003801100ee 0x146170899a8087 0xb1c146822103b1) (w 0x2924024805102de 0x2c021880f04fe 0x201414488071012 0x1aec0ca865f1006)) (q (w 0x1f2a021c01103ce 0x9dc3c6800501a2 0x12624880070022 0x14601182910185) (w 0x14e0038049093e 0x1e34412892d0365 0xa6014886c80bf 0x1b5c23780530289))))))) (q (q (q (q (q (q (w 0x91400380110902 0x35c01740538086 0x160439989f900d7 0x9dc05e85bb01fe) (w 0x1aec21c864f0c42 0x1b5c2b180a703ce 0x2632044c2450902 0x242c044408d800a)) (q (w 0x127c0ca865f0016 0x4c06e80e4812f 0x1ac407f85810382 0x1e3c2ab803905ae) (w 0x158c04b87b31102 0x65432f8051093e 0x29c00381e70d76 0x1f424086d7048a))) (q (q (w 0x10c00880530076 0x10a447f40138922 0x1e2c41180330366 0x9dc0c28029093e) (w 0x120436b8245014e 0x27dc00d80808073 0xe4a00dc4390c42 0x22203ec79505ae)) (q (w 0x65432f800b087a 0x209a040c03b0072 0x234040878f00c6 0x1b5c01d80390ac6) (w 0x91400380110902 0x124400980530086 0x10e02d87ca8027 0x1e4029ca010009)))) (q (q (q (w 0x124040c00700c7 0x1e140a486468093 0x22613b80051276 0x2c00d8015005d) (w 0x169c0ca865f04ee 0x10c3d38785006e 0x14402480890b4e 0x17fc13b85b50922)) (q (w 0x4424086d70872 0x2041228013000e 0x158c500808c802b 0x120436b8051093e) (w 0x5400382450076 0x5624880810022 0x6e3d8805f10e9 0x9dc00280a90f25))) (q (q (w 0x34c23f81b28087 0x9dc017850f11ea 0x1b5c12280a70d5e 0x10c01940498902) (w 0x12401b404384ee 0x6c02185a70852 0x120436b8245014e 0x4c04080150b6a)) (q (w 0x18200dc011000e 0x5bc092848f059e 0x197c13b898f10de 0xba021c011032a) (w 0x211c02184290e12 0x4413b882510d6 0x21c14985e08087 0x2c05386270dba))))) (q (q (q (q (w 0x1b5c24f81950cbe 0xb4c16882450902 0x1e9c56987a080a3 0x7ac1a4405f8302) (w 0x144030c1950cbe 0x1aec13b803300be 0x10f4322403383ce 0x143c02d8367007a)) (q (w 0x127c2b38429005e 0x1aec24086d704ee 0x37a01ec24503ce 0xcc01e80230522) (w 0x20400a85b50086 0x4e400880070026 0x27c5e5401b8036 0x2cec14981eb06ce))) (q (q (w 0x209c01b802902d6 0x6c43688750aae 0x193c0ca865f0b6a 0x1aec24086af0872) (w 0x54040801103ce 0x158c214808c8037 0x120436b80390092 0x5401d8245000e)) (q (w 0x204008801b0026 0x10a422a40158922 0x4c00d80150c52 0x440ca865f04ee) (w 0x242c0374013800e 0x23d200ac0a51402 0x54122849100a6 0x1b5c0ad8077014a)))) (q (q (q (w 0x4c00380110902 0x2804002807e8027 0x1fa00dc4910022 0x120436b80050922) (w 0x280400880130053 0x640364007800e 0x34c4fb84a5020a 0x403c40138b62)) (q (w 0x1f143534019800e 0xde00884ad0067 0x1c0a01cc019000e 0xf625687b5121a) (w 0x91c11f82210131 0x24c1488a9d0ad2 0xf43fd801f1186 0x34c4fb84a50082))) (q (q (w 0x193c31085b5000e 0x2c401879d0872 0x440ca865f1012 0xe403c8277005e) (w 0x1e42005c0191002 0x8c13b80010922 0x2c01b8019896e 0x4c064401f800e)) (q (w 0x188413b801f005e 0x8c14884390c9e 0x1c0058019096e 0x54400400b8922) (w 0x1dd4015878e802b 0x9dc000885b0f22 0x29c0528007096e 0x1b5c0058015048a)))))) (q (q (q (q (q (w 0x2bc4381401f8902 0x12b42de801f0f6a 0xae008800b000e 0x14b4000802d0f25) (w 0xac016ca010003 0xae0058007096e 0x2f6417580f30265 0xde052815b01a6)) (q (w 0x4cc01881130f59 0x3c01b8b97012a 0x56c420804b004e 0x3e2c385bd04ea) (w 0x3c1e9874f0f0d 0x215400f881f0116 0x1a5c0528007095a 0x440058015040a))) (q (q (w 0x1c25b802d0056 0x2002005c4910016 0x3e3be80051402 0x6cc11080470099) (w 0x217440f82d905ae 0x10e42ff87ab10ae 0x120436b8245014e 0xa3c14682930f0e)) (q (w 0x165421b8206802b 0xbc009807d0e66 0x12b413b80150066 0x193c31081950cbe) (w 0x2c008803b0872 0x6425b80230522 0x2cb200ac007001e 0x544fc802f0026)))) (q (q (q (w 0x9dc00780230522 0x193c3108007096e 0x1df2007c4910872 0x7e400801581d2) (w 0x21542968613039d 0x217400f82d70022 0x1e1a013c00b001e 0x160416c8307153a)) (q (w 0x10e432780a5050e 0xb5c24086d7014e 0x91442e87fd0302 0x215401385a710ae) (w 0x3c00f800b0022 0x1c25b80008017 0x12440058a01001e 0x1e00280788003))) (q (q (w 0x24cc03d826b0859 0x2e000801104ee 0x32a007c0631001 0x149a00fcaf109e2) (w 0x9e2ca84c515e2 0x9dc015c0bb00b1 0x89c4ee402d801e 0x9c14587210a2a)) (q (w 0x2c254858d005a 0x4402b87650002 0x6ca016c0af001e 0xb440f86d111fe) (w 0x3c13b87ab10a2 0x215c2488787015e 0xbc41778008805b 0x264c28515098e))))) (q (q (q (q (w 0xaa4369801f0169 0x161c01382ab0012 0xb405b85bd04ea 0x12a4000858d0922) (w 0x2600880af0016 0x5ec35884910f29 0x2e13b81950cbe 0x2400780010cc5)) (q (w 0x7e05785a70022 0xa3411e8a9d002d 0x215c24b885d0aaa 0x10e432787ab10a2) (w 0x169c00f80a510aa 0x40088009015e 0xb543aa4009801e 0x124449d811b00ea))) (q (q (w 0x2400088a9000a 0x280413b8011001e 0x1400540178012 0x2e008800f002e) (w 0x7e005843d0011 0x1d2c3a687350699 0x2f416b85bb00aa 0x169c0ca86f5003e)) (q (w 0x400780170016 0x22005c4910022 0x1c403940179402 0x56c457847d00ea) (w 0x4400088a90016 0x624880170012 0xdfc0dc84e30d0d 0xa1c59b83f911f6)))) (q (q (q (w 0x19c46b84b70442 0x2c41d58b2905ae 0x1e343ba87890f2a 0x143c887930f1e) (w 0x24bc35d800f04ee 0x654372865f03ce 0x40048a010022 0x180c3aa40018922)) (q (w 0x6416782d501c2 0x914002801100c2 0xc52003c0af000e 0x1c05b80099216) (w 0x124405780050f26 0x1d540ef8b6e800f 0x15a416782d5043a 0x143be87910236))) (q (q (w 0x12440008277000e 0x2dc0048792800f 0x2bc00380050922 0x9bc3688440800f) (w 0x26499807b04d2 0x2152005c4911761 0x2db4011817f0316 0x79c35d84390c9e)) (q (w 0x120436b8245014e 0xb4c218806a802f 0x9dc2f9874b058e 0x10e42ff864f0c42) (w 0x120436b8245014e 0x5c1478291051a 0x1c2d3880112f6 0x44000853d0b6a)))))))) (q (q (q (q (q (w 0x7e09b82788033 0x10e42ff849f008a 0x1b5c12280a70d5e 0x13d2013c28f0902) (w 0x188413b87490026 0x5c14884390c9e 0x1c2d3880112f6 0x44000853d0b6a)) (q (w 0x1b7435081268027 0x127c013808702fe 0xa3414780190026 0x14f4008897b002e) (w 0x1b5c35785a70b6a 0x91400380010902 0x21400f40139002 0x1abc21c85ff093e))) (q (q (w 0x91405381e70d76 0x6614784810dae 0x12a400484910025 0x26003801104ee) (w 0x166c5b6828b182d 0x22c267800d0342 0x4e275803f095a 0x1244145802b12f5)) (q (w 0x242758013130a 0x193c2d3801104ee 0x1c00088010872 0x31c01084988013) (w 0x25c43a1401f8e76 0x7c009862d0c9a 0xaa40a986d1005e 0x9c460b834f0516)))) (q (q (q (w 0x684191800d0b36 0x12b426784cd0122 0x13ac01f801104ee 0x22006c001000e) (w 0x2a004c0071402 0x1c21c864f153a 0x20041228009014a 0x60400c88528017)) (q (w 0x9140058305057a 0x14f421c85ff1002 0x1c2d385b50002 0x2e004801110aa) (w 0x2e0058a01000d 0x1ec134844104dd 0x9dc254800b1266 0x2405b80070022))) (q (q (w 0x32a006c00d0017 0x2c275800d1402 0x1e00080070012 0x5a004c0110052) (w 0x2e0ca865f0d62 0x363df801910e5 0x17bc114805d0f0d 0x1ff4023818103da)) (q (w 0xa3c00682d7081e 0x14f401d800b051a 0x169c21c85ff0c42 0x120436b8245014e) (w 0x1c00088010922 0x42a004c0090022 0x77407289790c22 0xcac16b801d0006))))) (q (q (q (q (w 0x207c1eb847f06ce 0x4a407f85630ace 0x9d424f805b0246 0x124442e88530b7a) (w 0x2442a80a50002 0x1aec24086d70d5e 0x914008800703ce 0x1b5c00d40039002)) (q (w 0xe00180070902 0x1c13b80050cc9 0x1c08780bc8013 0x1d12005c00f0012) (w 0x2c00785bb021e 0x22005c00f0012 0x1244005800f1402 0x9427485388017))) (q (q (w 0x14e2006c27509a2 0x4342a9806517f6 0x21042798363074e 0x4a4027881f001a) (w 0x56c254827510a6 0x42488855014a 0x2c00880070006 0x2fc3ca4003815e)) (q (w 0x1c13b80050f22 0xc00580150002 0xe24880031402 0x124400280090ef9) (w 0xc01a87868013 0x12440048001000a 0x28404d8068800b 0xa2c04782548013)))) (q (q (q (w 0x2dd425b88010046 0xc0008011095a 0x26c13a400b800a 0x2c05b84910106) (w 0x140018011095a 0x2bcc1cb400b8002 0x1e52006c28b182e 0x1b4401784910176)) (q (w 0x197c00282770d62 0x344008007032a 0x400280070022 0x22006c00b0006) (w 0x9dc005800d016e 0x140008003000e 0x241f78ac88013 0xc0038011000a))) (w 0x1b9c3f480018002 0xc029877a8007 0x31437384910002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4056 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3341⟩,⟨⟨Z345,Z4164,Z345,Z345⟩,(R (R Z1364 u31 31) u59 59),(R Z2376 u102 102),Z3703⟩,⟨Z630,(R (R u95 Z1600 95) u96 96),Z2710,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2972,Z3969⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),(R u108 Z2250 108),Z3467⟩,⟨(R u1 Z424 1),Z1414,Z2511,Z3763⟩,⟨Z665,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2757,(R Z3909 u48 48)⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),(R Z3013 u114 114),Z3993⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4124 u48 48),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,(R u108 Z2271 108),Z3559⟩,⟨Z518,(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z731,(R Z1795 u97 97),Z2878,Z3929⟩,⟨(R u18 Z981 18),Z2056,(R Z3200 u61 61),Z4016⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4143,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u18 Z1293 18),Z2329,Z3615⟩,⟨Z558,(R u32 Z1513 32),Z2656,Z3849⟩,⟨Z782,Z1860,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨Z1064,Z2096,(R u63 Z3269 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3432⟩,⟨Z387,(R u95 Z1384 95),(R u63 Z2394 63),Z3719⟩,⟨Z634,(R u32 (R Z1627 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2990,Z3973⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u23 23),(R u108 Z2255 108),Z3493⟩,⟨(R u65 Z446 65),Z1436,(R (R Z2537 u97 97) u114 114),Z3773⟩,⟨Z700,Z1754,Z2776,Z3914⟩,⟨(R Z940 u23 23),Z2014,(R (R Z3092 u44 44) u59 59),Z3998⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4129,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1254,Z2283,Z3575⟩,⟨Z524,(R u95 Z1484 95),Z2630,Z3823⟩,⟨(R Z747 u31 31),(R u34 Z1802 34),(R Z2884 u55 55),Z3934⟩,⟨(R u82 Z998 82),(R Z2063 u102 102),Z3223,(R Z4022 u23 23)⟩⟩,⟨⟨⟨Z305,Z4151,Z305,Z305⟩,(R u82 Z1316 82),(R Z2351 u48 48),Z3620⟩,⟨Z563,Z1533,Z2673,Z3860⟩,⟨(R u32 Z789 32),Z1872,Z2947,Z3955⟩,⟨Z1074,Z2103,Z3318,(R Z4041 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4081,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1161,Z2183,Z3447⟩,⟨Z403,(R u32 Z1400 32),(R u63 Z2401 63),Z3733⟩,⟨Z651,(R u32 (R Z1631 u31 31) 32),Z2745,Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1979 u55 55),Z2995,Z3978⟩⟩,⟨⟨⟨Z172,(R Z4115 u48 48),Z172,Z172⟩,Z1215,(R u108 Z2259 108),Z3500⟩,⟨Z455,Z1447,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z720,Z1778,Z2783,Z3918⟩,⟨Z962,Z2042,(R u108 Z3111 108),Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4133 u48 48),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1268,(R Z2300 u61 61),Z3589⟩,⟨Z530,(R u32 Z1501 32),(R Z2643 u119 119),Z3830⟩,⟨Z752,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3938⟩,⟨(R u82 Z1009 82),Z2070,(R (R Z3227 u125 125) u128 128),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4156,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1325 82),Z2359,Z3639⟩,⟨Z612,Z1546,Z2681,Z3866⟩,⟨Z810,Z1893,(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),Z3324,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1172 95),(R Z2196 u59 59),Z3462⟩,⟨(R u1 Z411 1),(R u32 Z1406 32),(R u108 Z2479 108),Z3745⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨(R u82 Z906 82),Z1985,Z3003,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4120,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1229 u96 96),(R u108 Z2266 108),Z3521⟩,⟨Z512,Z1464,Z2598,Z3801⟩,⟨Z724,Z1790,(R (R Z2804 u102 102) u114 114),Z3923⟩,⟨Z970,Z2046,Z3195,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4138 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1282,(R Z2324 u111 111),Z3596⟩,⟨Z542,Z1507,Z2652,Z3842⟩,⟨(R Z772 u111 111),(R u108 (R u98 Z1840 98) 108),Z2912,(R Z3943 u23 23)⟩,⟨(R Z1044 u23 23),Z2086,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z335,Z4160,Z335,Z335⟩,Z1343,Z2367,Z3684⟩,⟨Z624,(R u127 (R u95 Z1595 95) 127),(R Z2697 u114 114),Z3875⟩,⟨Z818,(R (R Z1901 u97 97) u102 102),Z2966,(R Z3963 u23 23)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3333,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1114 82),(R u108 (R u98 Z2154 98) 108),Z3384⟩,⟨⟨Z346,Z4165,Z346,Z346⟩,(R (R Z1366 u31 31) u59 59),(R Z2377 u102 102),Z3706⟩,⟨Z631,(R u32 Z1617 32),Z2719,Z3882⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1912 34),Z2977,Z3970⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1199 32),(R u108 Z2252 108),Z3488⟩,⟨(R u1 Z426 1),Z1424,Z2512,Z3765⟩,⟨Z671,Z1746,Z2762,Z3910⟩,⟨Z926,(R (R Z2009 u111 111) u119 119),(R Z3015 u114 114),Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,(R u108 Z2273 108),Z3560⟩,⟨Z519,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z735,(R Z1796 u97 97),(R Z2880 u55 55),Z3930⟩,⟨(R u18 Z983 18),Z2057,(R Z3201 u61 61),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4145,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u18 Z1297 18),Z2335,Z3616⟩,⟨Z559,(R u32 Z1515 32),Z2664,Z3854⟩,⟨(R u32 Z783 32),Z1866,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨Z1065,Z2097,(R u63 (R u32 Z3271 32) 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R u98 Z2161 98),Z3439⟩,⟨Z400,Z1394,(R u63 Z2396 63),Z3721⟩,⟨Z640,(R u32 (R Z1628 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z2991,Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1211,(R u108 Z2256 108),Z3495⟩,⟨(R u65 Z449 65),Z1440,(R (R Z2538 u97 97) u114 114),Z3774⟩,⟨Z702,Z1763,Z2778,Z3915⟩,⟨Z950,Z2017,(R Z3093 u59 59),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1259,Z2294,Z3577⟩,⟨Z525,(R u95 Z1485 95),Z2636,Z3826⟩,⟨(R Z748 u31 31),(R u34 Z1811 34),Z2897,Z3935⟩,⟨(R u82 Z1000 82),Z2064,(R (R Z3224 u125 125) u128 128),(R Z4023 u23 23)⟩⟩,⟨⟨⟨Z309,Z4153,Z309,Z309⟩,(R u82 Z1319 82),(R Z2355 u48 48),Z3632⟩,⟨Z565,Z1535,Z2678,Z3861⟩,⟨(R u32 Z791 32),Z1874,Z2948,Z3956⟩,⟨Z1076,Z2106,Z3319,Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4085 u48 48),Z88,Z88⟩,(R u95 Z1163 95),(R (R Z2191 u44 44) u59 59),Z3452⟩,⟨Z404,(R u32 Z1401 32),(R u63 Z2402 63),Z3735⟩,⟨Z653,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3898⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),Z2997,Z3979⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,Z1218,(R u108 Z2261 108),Z3505⟩,⟨Z460,Z1452,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨Z721,Z1779,Z2788,Z3919⟩,⟨Z963,Z2043,(R (R Z3119 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4135 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1271,(R Z2302 u61 61),Z3591⟩,⟨Z531,(R u32 Z1502 32),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u95 Z753 95),(R u108 (R u98 Z1836 98) 108),(R (R Z2909 u119 119) u128 128),Z3939⟩,⟨Z1023,Z2076,(R Z3228 u125 125),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z330,Z4157,Z330,Z330⟩,(R u82 Z1332 82),Z2361,Z3641⟩,⟨Z618,(R Z1547 u96 96),Z2682,Z3868⟩,⟨Z812,Z1894,(R Z2963 u125 125),Z3960⟩,⟨(R u18 Z1087 18),Z2117,Z3325,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1178 u119 119),(R u108 Z2198 108),Z3463⟩,⟨(R u1 Z420 1),(R u32 Z1407 32),(R (R Z2485 u111 111) u128 128),Z3746⟩,⟨Z660,(R u34 Z1719 34),Z2753,Z3906⟩,⟨(R u82 Z907 82),Z1988,Z3004,Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4121,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1235,(R u108 Z2267 108),Z3524⟩,⟨Z513,(R Z1468 u31 31),Z2604,Z3803⟩,⟨Z725,Z1791,(R (R Z2805 u102 102) u114 114),Z3924⟩,⟨(R u18 Z971 18),Z2047,Z3196,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4139 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1283,(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z547,Z1509,Z2653,Z3845⟩,⟨Z777,Z1852,Z2920,Z3944⟩,⟨(R Z1046 u23 23),Z2088,(R u63 Z3265 63),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z336,Z4161,Z336,Z336⟩,Z1344,Z2368,Z3686⟩,⟨Z625,(R u127 (R u95 Z1597 95) 127),(R Z2699 u114 114),Z3876⟩,⟨Z821,(R (R Z1903 u97 97) u102 102),Z2968,Z3964⟩,⟨(R u82 Z1103 82),(R u108 (R u98 Z2145 98) 108),Z3335,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u108 (R u98 Z2157 98) 108),Z3385⟩,⟨⟨Z347,Z4166,Z347,Z347⟩,(R (R Z1367 u31 31) u59 59),(R Z2380 u102 102),Z3716⟩,⟨Z632,(R u32 Z1618 32),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z2978,Z3971⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1200 32),(R u108 Z2253 108),Z3489⟩,⟨(R u65 Z440 65),Z1428,Z2513,Z3769⟩,⟨Z694,Z1751,Z2767,Z3912⟩,⟨Z937,(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114),Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,Z2276,Z3572⟩,⟨Z521,(R u95 Z1474 95),Z2623,Z3813⟩,⟨Z737,Z1799,(R Z2881 u55 55),(R Z3931 u48 48)⟩,⟨(R u18 Z985 18),(R Z2059 u102 102),Z3220,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R u18 Z1303 18),Z2337,Z3617⟩,⟨Z561,(R u32 Z1516 32),Z2665,Z3858⟩,⟨(R u32 Z785 32),Z1867,(R (R Z2935 u59 59) u61 61),(R Z3952 u48 48)⟩,⟨Z1070,Z2100,(R u63 (R u32 Z3273 32) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1157 95),Z2170,Z3445⟩,⟨Z401,(R u32 Z1395 32),(R u63 Z2398 63),Z3722⟩,⟨Z643,(R u32 (R Z1629 u31 31) 32),Z2732,Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),Z1965,Z2992,Z3976⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R u108 Z2257 108),Z3496⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R (R Z2539 u97 97) u114 114),Z3784⟩,⟨Z705,Z1764,Z2779,Z3916⟩,⟨Z952,Z2021,(R (R Z3094 u44 44) u59 59),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1260,(R Z2297 u61 61),Z3578⟩,⟨Z528,(R Z1498 u125 125),(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨(R Z749 u31 31),(R u98 Z1826 98),Z2901,Z3936⟩,⟨(R u82 Z1007 82),Z2065,(R (R Z3225 u125 125) u128 128),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,(R u82 Z1322 82),Z2356,Z3635⟩,⟨(R Z588 u44 44),Z1536,Z2679,Z3862⟩,⟨(R u32 Z794 32),Z1877,(R (R Z2959 u123 123) u125 125),Z3957⟩,⟨(R u18 Z1077 18),Z2109,Z3321,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1166 95),(R (R Z2193 u44 44) u59 59),Z3456⟩,⟨Z405,Z1403,(R u108 Z2472 108),Z3737⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),(R Z3900 u23 23)⟩,⟨(R u82 Z902 82),(R Z1983 u55 55),Z2998,Z3980⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,Z1224,(R u108 Z2262 108),Z3506⟩,⟨Z472,Z1453,(R u34 (R u18 Z2561 18) 34),Z3797⟩,⟨Z722,Z1780,Z2794,Z3920⟩,⟨Z964,Z2044,Z3177,Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1274,Z2307,Z3593⟩,⟨Z532,(R u32 Z1503 32),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u95 Z758 95),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3940⟩,⟨Z1032,Z2077,(R Z3229 u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z332,Z4158,Z332,Z332⟩,(R u82 Z1334 82),Z2362,Z3665⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),Z2690,Z3873⟩,⟨Z814,Z1898,(R (R Z2964 u123 123) u125 125),Z3961⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3327,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u108 Z2205 108),Z3464⟩,⟨(R u1 Z421 1),(R u32 Z1412 32),Z2488,Z3749⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z2755,Z3907⟩,⟨(R u82 Z910 82),Z1991,Z3010,Z3985⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,Z1236,(R u108 Z2268 108),Z3546⟩,⟨Z516,(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z726,Z1792,Z2859,Z3926⟩,⟨(R u18 Z972 18),Z2054,(R Z3198 u61 61),Z4014⟩⟩,⟨⟨⟨Z275,(R Z4140 u48 48),Z275,Z275⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z554,Z1510,Z2654,Z3847⟩,⟨Z778,Z1854,Z2921,Z3945⟩,⟨Z1053,Z2091,(R u63 Z3266 63),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z342,Z4162,Z342,Z342⟩,Z1355,Z2371,Z3696⟩,⟨Z626,(R u127 (R u95 Z1598 95) 127),Z2700,Z3879⟩,⟨(R Z824 u96 96),(R u34 Z1906 34),Z2969,Z3965⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3337,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R u108 (R u98 Z2158 98) 108),Z3424⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,(R u95 Z1368 95),(R Z2381 u102 102),Z3718⟩,⟨Z633,(R u32 Z1623 32),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2989,(R Z3972 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1202 32),(R u108 Z2254 108),Z3491⟩,⟨(R u65 Z443 65),Z1429,Z2525,Z3771⟩,⟨Z695,Z1752,Z2768,Z3913⟩,⟨(R Z938 u23 23),Z2011,Z3071,Z3997⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,Z2281,Z3574⟩,⟨Z522,(R u95 Z1476 95),Z2624,Z3817⟩,⟨(R Z745 u31 31),(R u34 Z1800 34),(R Z2883 u55 55),Z3932⟩,⟨(R u82 Z997 82),(R Z2060 u102 102),Z3222,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z302,Z4149,Z302,Z302⟩,(R u18 Z1306 18),Z2339,Z3619⟩,⟨Z562,Z1525,Z2671,Z3859⟩,⟨Z788,Z1868,(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨Z1071,Z2102,Z3317,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 Z1160 95),Z2181,Z3446⟩,⟨Z402,(R u32 Z1399 32),(R u63 Z2399 63),Z3724⟩,⟨Z648,(R u32 (R Z1630 u31 31) 32),Z2736,Z3896⟩,⟨(R u18 Z890 18),Z1971,Z2994,Z3977⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,Z1214,(R u108 Z2258 108),Z3498⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨Z719,Z1777,Z2781,Z3917⟩,⟨Z961,(R Z2037 u48 48),(R (R Z3096 u44 44) u59 59),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,(R Z2299 u61 61),Z3579⟩,⟨Z529,Z1500,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R Z750 u31 31),(R u108 (R u98 Z1827 98) 108),(R (R Z2906 u119 119) u128 128),Z3937⟩,⟨(R u82 Z1008 82),Z2067,(R (R Z3226 u125 125) u128 128),(R (R Z4025 u23 23) u48 48)⟩⟩,⟨⟨⟨Z318,Z4155,Z318,Z318⟩,(R u82 Z1323 82),Z2358,Z3637⟩,⟨(R Z590 u44 44),Z1545,Z2680,Z3864⟩,⟨Z807,Z1892,(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),Z3323,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 Z1169 95),(R (R Z2195 u44 44) u59 59),Z3460⟩,⟨Z406,Z1404,(R u108 Z2474 108),Z3739⟩,⟨Z657,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨(R u82 Z903 82),(R Z1984 u55 55),Z3001,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,Z1227,(R u108 Z2265 108),Z3517⟩,⟨Z486,Z1455,Z2594,Z3800⟩,⟨Z723,Z1789,(R (R Z2802 u102 102) u114 114),(R Z3922 u23 23)⟩,⟨Z967,Z2045,Z3194,Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4137 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1277,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z536,(R u32 Z1504 32),Z2647,Z3837⟩,⟨(R u95 Z764 95),(R u108 (R u98 Z1839 98) 108),(R Z2911 u128 128),Z3941⟩,⟨Z1043,Z2080,(R u63 Z3235 63),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z333,Z4159,Z333,Z333⟩,Z1341,Z2365,Z3670⟩,⟨Z622,(R u127 (R u95 Z1594 95) 127),Z2691,Z3874⟩,⟨Z816,(R (R Z1900 u97 97) u102 102),Z2965,Z3962⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3328,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4105 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨(R u1 Z423 1),(R u32 Z1413 32),Z2499,Z3756⟩,⟨Z664,(R u98 Z1736 98),Z2756,Z3908⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2005 u111 111) u119 119),(R Z3012 u114 114),Z3986⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1239,(R u108 Z2269 108),Z3553⟩,⟨Z517,(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z729,(R Z1794 u97 97),Z2872,Z3928⟩,⟨(R u18 Z974 18),Z2055,(R Z3199 u61 61),Z4015⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z557,(R u32 Z1512 32),Z2655,Z3848⟩,⟨(R u32 Z780 32),Z1855,Z2922,Z3949⟩,⟨Z1059,Z2093,(R u63 (R u32 Z3268 32) 63),Z4034⟩⟩,⟨⟨⟨Z344,Z4163,Z344,Z344⟩,(R (R Z1363 u31 31) u59 59),Z2374,Z3697⟩,⟨Z628,(R u127 (R u95 Z1599 95) 127),Z2707,Z3880⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z2971,Z3967⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3339,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
