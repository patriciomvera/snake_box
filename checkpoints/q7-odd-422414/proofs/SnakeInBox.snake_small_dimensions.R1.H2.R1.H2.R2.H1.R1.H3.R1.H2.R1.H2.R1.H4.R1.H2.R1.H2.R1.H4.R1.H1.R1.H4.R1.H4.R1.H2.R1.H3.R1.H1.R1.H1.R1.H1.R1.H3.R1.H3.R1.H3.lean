import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 90119) (lf 106113677861009) (lf 50033081278475) (lf 3350935)) (node (lf 43431850270727) (lf 11879686315) (lf 116562394103954) (lf 3187075)) (node (lf 29138736029715) (lf 7852204085) (lf 15638225063) (lf 13087522846)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 136905574121656) (lf 827450))) (node (node (lf 1543626759) (lf 368681) (lf 15906513101) (lf 3260743)) (node (lf 113811198713999) (lf 97318524477583) (lf 14094483606) (lf 9664225296)) (node (lf 100615985504407) (lf 3825655847) (lf 9150666052578913616040) (lf 548899)) (node (lf 1288047087694594070) (lf 106115557171361) (lf 3326211) (lf 13825065027))) (node (node (lf 22541666230281) (lf 12282355879) (lf 62127843434573) (lf 3490139)) (node (lf 97317584773263) (lf 62126769446953) (lf 1810525) (lf 105563317338136)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 18144022437905) (lf 598083) (lf 3277079) (lf 123159127523406))) (node (node (lf 10403029131) (lf 15637815465) (lf 132506252353741) (lf 3375473)) (node (lf 3422724115) (lf 132503030800529) (lf 53332555800657) (lf 105563585773596)) (node (lf 32437673631771) (lf 106115288604825) (lf 112434528969722038816768052) (lf 13087719478)) (node (lf 88521357631641) (lf 13893165191) (lf 3326245) (lf 136354475212896)))) (node (node (node (lf 1204359) (lf 7084274890716363292816) (lf 13893197963) (lf 3473729)) (node (lf 43432789794827) (lf 12685025453) (lf 6241853525) (lf 3416479)) (node (lf 117108525703317) (lf 12685058227) (lf 15570878630) (lf 15369224222)) (node (lf 103914386137229) (lf 95509714816837451367415836) (lf 136905574121656) (lf 16643981370))) (node (node (lf 4764917767) (lf 1482915) (lf 1695823) (lf 3342667)) (node (lf 96217938911367) (lf 96768768655502) (lf 14094483606) (lf 123154966773776)) (node (lf 100615985488019) (lf 101717107957911) (lf 1859787) (lf 13825761358)) (node (lf 88521357582479) (lf 106115490054320) (lf 3547567) (lf 15033172035))) (node (node (lf 92919001391241) (lf 1384489) (lf 62127843434513) (lf 3408225)) (node (lf 114910844559501) (lf 132503030849709) (lf 53332555816989) (lf 10201284632)) (node (lf 101715631349911) (lf 106115288719541) (lf 132506990739664) (lf 13087653934)) (node (lf 53328528793617) (lf 1679561) (lf 3490077) (lf 13825359950))) (node (node (lf 11476885643) (lf 8560118009301034123400) (lf 123709085524113) (lf 3506545)) (node (lf 10134659219) (lf 8855301943827363070096) (lf 15101296848) (lf 123155772080156)) (node (lf 32437673615379) (lf 7084382990303170461848) (lf 991287) (lf 12214640694)) (node (lf 88521357598865) (lf 7047028807) (lf 3359023) (lf 1876082)))) (node (node (node (lf 1335435) (lf 352291) (lf 6241755211) (lf 3178821)) (node (lf 43433863667727) (lf 15906349229) (lf 14832804051) (lf 83572547584016)) (node (lf 1237015) (lf 12416622741) (lf 13282196222757233557544) (lf 10604216350)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 1711436585126035516) (lf 113262583201856))) (node (node (lf 13355786375) (lf 1876141) (lf 1504245711217672206) (lf 3539279)) (node (lf 7600770206283894702214) (lf 26941189365777) (lf 53332287234073) (lf 9664692240)) (node (lf 10671546503) (lf 101167352135830) (lf 1941613) (lf 16107044899)) (node (lf 87971601793166) (lf 1597507) (lf 3244301) (lf 16107724912))) (node (node (lf 1006739467) (lf 3825541129) (lf 62128917192721) (lf 3514795)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 68725987057741) (lf 131951596797976)) (node (lf 720660063086346376) (lf 106115288719513) (lf 7852679251) (lf 15369355310)) (node (lf 53328528777241) (lf 1026937276964864194) (lf 3440927) (lf 827482))) (node (node (lf 95117487743115) (lf 96218878664843) (lf 8265082710607389065360) (lf 3342709)) (node (lf 10403111059) (lf 63225878437907) (lf 860261) (lf 136349911810076)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 8121131113) (lf 136351656640566)) (node (lf 123705863954577) (lf 14027399367) (lf 3309875) (lf 1876092)))) (node (node (node (lf 873787397950750854) (lf 1466531) (lf 7315496973) (lf 3293509)) (node (lf 87420906365063) (lf 1360113478899417126) (lf 14832803989) (lf 95667175669776)) (node (lf 10256632912558071889926) (lf 16443154581) (lf 16712016073) (lf 475171)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 3219847) (lf 131954281152576))) (node (node (lf 11208417415) (lf 100617059377319) (lf 114363102445710) (lf 3178841)) (node (lf 82209907356971112272592904) (lf 62126769446959) (lf 1558296054712647754) (lf 10939990040)) (node (lf 1253401) (lf 1515577) (lf 16175177901) (lf 16643981347)) (node (lf 18144022470681) (lf 1630403) (lf 3522833) (lf 16644595832))) (node (node (lf 2885902347) (lf 11342766217) (lf 114912858284177) (lf 3309929)) (node (lf 7674638256168252833928) (lf 132504104607917) (lf 123709890863261) (lf 86871887822876)) (node (lf 828750302635262088) (lf 136901614297241) (lf 2007157) (lf 11677958190)) (node (lf 35736342700049) (lf 13893181639) (lf 3178789) (lf 16643981402))) (node (node (lf 918820095555379338) (lf 4094009387) (lf 63228026200147) (lf 3309943)) (node (lf 14161240211) (lf 98968060313746) (lf 1908965) (lf 100066161770526)) (node (lf 86871888846986) (lf 35738222026797) (lf 8121032761) (lf 1597498)) (node (lf 123705863938201) (lf 14027399305) (lf 3391803) (lf 16643981426))))) (node (node (node (node (lf 286727) (lf 123705863905425) (lf 12175202411205714526218) (lf 3375425)) (node (lf 25840603766799) (lf 12684992683) (lf 1744981) (lf 3219847)) (node (lf 46731190542357) (lf 4094074901) (lf 15637995687) (lf 113260301500446)) (node (lf 85837127663781805736280076) (lf 35738221912093) (lf 16712106168) (lf 1876026))) (node (node (lf 2617368583) (lf 10773348927599370633250) (lf 14027432077) (lf 3342663)) (node (lf 96217938911371) (lf 96768768688294) (lf 1720470) (lf 13087408144)) (node (lf 10671562903) (lf 3825655831) (lf 1941731) (lf 1335363)) (node (lf 1288047087694594062) (lf 106115557105825) (lf 3350935) (lf 13826023502))) (node (node (lf 40133852274697) (lf 11745419399) (lf 53331750412361) (lf 3539291)) (node (lf 114909770817679) (lf 62126769446929) (lf 53332555817045) (lf 10201096216)) (node (lf 84628054252200188107194376) (lf 35737953443865) (lf 1657386792527921200) (lf 11677417518)) (node (lf 35736342749209) (lf 630857) (lf 3424537) (lf 13825253454))) (node (node (lf 10403045515) (lf 12416524425) (lf 123709085556881) (lf 3408241)) (node (lf 1812127763) (lf 132504104607889) (lf 1585320401323098144) (lf 10469531676)) (node (lf 50029859676187) (lf 136902151184553) (lf 136905641074869) (lf 113261912113206)) (node (lf 88521357631633) (lf 13893165191) (lf 3162407) (lf 15033401440)))) (node (node (node (lf 1335431) (lf 8264866511433774596240) (lf 927853687049044106) (lf 3506497)) (node (lf 25840603750407) (lf 11879686285) (lf 7852466261) (lf 3506557)) (node (lf 117110136316053) (lf 12148170901) (lf 15168225446) (lf 131951999451166)) (node (lf 121506572181645) (lf 106115557138589) (lf 1711436585663037532) (lf 1015866))) (node (node (lf 9597689991) (lf 1417385) (lf 1504246261309063238) (lf 3359055)) (node (lf 113811198697607) (lf 96218677297294) (lf 66526963769429) (lf 131951059927056)) (node (lf 10671546515) (lf 101717107859607) (lf 1859755) (lf 737315)) (node (lf 720663361889681550) (lf 106115490054304) (lf 3383707) (lf 15033983072))) (node (node (lf 900812294115631238) (lf 3825541159) (lf 62128917192781) (lf 3440993)) (node (lf 114910844559497) (lf 106114751783081) (lf 51133398229021) (lf 123155503644696)) (node (lf 101715094462601) (lf 101717107974297) (lf 132506990739632) (lf 113261375242286)) (node (lf 53330676293663) (lf 1745097) (lf 3522845) (lf 136353267253326))) (node (node (lf 9887797121270329483274) (lf 1400875) (lf 132505178546321) (lf 3539313)) (node (lf 10403094675) (lf 1466419) (lf 15101296800) (lf 15369207836)) (node (lf 50029859659795) (lf 9150449853405299277976) (lf 942135) (lf 15369420854)) (node (lf 106113677910169) (lf 4899528713) (lf 3457327) (lf 16643981413)))) (node (node (node (lf 1597579) (lf 417827) (lf 7315497035) (lf 3195205)) (node (lf 87420906365067) (lf 15906218125) (lf 16443416787) (lf 85771570872336)) (node (lf 17044108140563) (lf 16443187381) (lf 16712081641) (lf 11678277678)) (node (lf 8117414157133615939732) (lf 1581121) (lf 3162371) (lf 12885639232))) (node (node (lf 10134610055) (lf 1026919682631073954) (lf 114363102478534) (lf 3162451)) (node (lf 7600842263877932630150) (lf 35737416622121) (lf 66526963769369) (lf 85772107743256)) (node (lf 12282224791) (lf 828762948696850582) (lf 68727060930637) (lf 16107462768)) (node (lf 87971601760398) (lf 581699) (lf 3326221) (lf 933955))) (node (node (lf 2885787659) (lf 7046897705) (lf 123709085573325) (lf 3539297)) (node (lf 7674638247921714299016) (lf 132504104607919) (lf 53332555702301) (lf 10201481240)) (node (lf 828750302635278484) (lf 136902151184567) (lf 7852679219) (lf 131953073193006)) (node (lf 35736342732817) (lf 1630279) (lf 3473695) (lf 1876058))) (node (node (lf 95118293049483) (lf 11745468587) (lf 8855378520966094717072) (lf 3162487)) (node (lf 12013723795) (lf 92487031301390908245950482) (lf 893029) (lf 10469998620)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 8121131097) (lf 12214829110)) (node (lf 123708011454623) (lf 15638012103) (lf 3326259) (lf 16107061360)))) (node (node (node (lf 1105927) (lf 1859747) (lf 14027432139) (lf 3342661)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 16443416725) (lf 100065222246416)) (node (lf 87421443301523) (lf 9002857885867424759956) (lf 16712016041) (lf 1335354)) (node (lf 1302559) (lf 1441187618913386528) (lf 3227907) (lf 12885835840))) (node (node (lf 13355901063) (lf 11745435815) (lf 113813011087502) (lf 3211609)) (node (lf 82209907429036952849072136) (lf 62125695688721) (lf 1558296054712647706) (lf 95667712540696)) (node (lf 48932092846103) (lf 35737953558553) (lf 15906480301) (lf 16644333688)) (node (lf 18144022470673) (lf 1663171) (lf 3424531) (lf 1015875))) (node (node (lf 5033385995) (lf 15637749927) (lf 132506252353743) (lf 3342697)) (node (lf 1204243) (lf 132503030833297) (lf 123160135106764) (lf 95667980976156)) (node (lf 1269787) (lf 106115288703129) (lf 68727597867123) (lf 12214288438)) (node (lf 53328528744465) (lf 1646791) (lf 3195173) (lf 1015898))) (node (node (lf 918828891648401546) (lf 7315267629) (lf 63228026183699) (lf 3342711)) (node (lf 14161436819) (lf 1482805) (lf 1941733) (lf 10603675678)) (node (lf 85772310036618) (lf 35738222026781) (lf 8120901689) (lf 13825065018)) (node (lf 106113677893777) (lf 15638012041) (lf 3506491) (lf 1015922))))) (node (node (node (node (lf 9518817198302440800262) (lf 123708011454617) (lf 12175256454401242972170) (lf 3408193)) (node (lf 43432789811215) (lf 11611234445) (lf 7852433491) (lf 3375485)) (node (lf 86321931657363) (lf 7852236853) (lf 15571108038) (lf 10603937822)) (node (lf 86322065875085) (lf 68723839311917) (lf 136905574121656) (lf 16107044922))) (node (node (lf 4764852231) (lf 1384611) (lf 15906611405) (lf 3162443)) (node (lf 113810124955787) (lf 792729753094504590) (lf 14094483606) (lf 113259361976336)) (node (lf 10268893319) (lf 3691405335) (lf 15906660523) (lf 1597603)) (node (lf 1288047087694561294) (lf 106115288670369) (lf 3482023) (lf 737347))) (node (node (lf 9740205152083120300038) (lf 12282290311) (lf 62128917192783) (lf 3318163)) (node (lf 114910844559503) (lf 106114751783085) (lf 53332555817037) (lf 13087473688)) (node (lf 84122774184073) (lf 66524816023577) (lf 1657386792527724592) (lf 105564793733166)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 3522841) (lf 15369617486))) (node (node (lf 11476787339) (lf 15637881001) (lf 132505178579089) (lf 3457393)) (node (lf 5570453523) (lf 7084346957107568115856) (lf 1585320401323032608) (lf 113260167282716)) (node (lf 50029725442067) (lf 136902151184537) (lf 134705476960436) (lf 12214550582)) (node (lf 106113677910173) (lf 1630343) (lf 3326247) (lf 16107044965)))) (node (node (node (lf 1597575) (lf 8265006124671624741008) (lf 1679437) (lf 3522881)) (node (lf 43432789794823) (lf 15906250925) (lf 6241820693) (lf 3539325)) (node (lf 954862087250813074) (lf 16443154611) (lf 1908841) (lf 10604134430)) (node (lf 121508719730837) (lf 106115557073053) (lf 1711436585663037500) (lf 12885450816))) (node (node (lf 10134560903) (lf 1482921) (lf 1504246261309063182) (lf 3408207)) (node (lf 113811198828687) (lf 1450033) (lf 53332287332377) (lf 9664610320)) (node (lf 12282159251) (lf 100617327796375) (lf 1663147) (lf 1335386)) (node (lf 720663361889681550) (lf 106115489988768) (lf 3178761) (lf 1876163))) (node (node (lf 900812294652502150) (lf 7046766631) (lf 62128917192777) (lf 3473761)) (node (lf 114910844690577) (lf 97318524493969) (lf 68725718605853) (lf 10201374744)) (node (lf 101715094446217) (lf 136901614297269) (lf 132506990543024) (lf 11677679662)) (node (lf 18143888220177) (lf 1876169) (lf 3359007) (lf 13825441870))) (node (node (lf 9887797121271134789642) (lf 32438747488267) (lf 132506252353681) (lf 3178869)) (node (lf 12013707411) (lf 32439284441139) (lf 15101198496) (lf 131951865233436)) (node (lf 32437673615371) (lf 33539064422427) (lf 205616728391734) (lf 131953610063926)) (node (lf 123705863954585) (lf 5973352521) (lf 3506479) (lf 16644874360)))) (node (node (node (lf 1335443) (lf 1368227) (lf 5436448781) (lf 3227973)) (node (lf 96216999387275) (lf 8707709976289488486540) (lf 14295916693) (lf 86871082516496)) (node (lf 17044108140551) (lf 12685058197) (lf 16175145161) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 3187075) (lf 123158187999296))) (node (node (lf 11208351879) (lf 1368103) (lf 936862535504150670) (lf 3293523)) (node (lf 7600842271574514024582) (lf 26941189333009) (lf 12691900403601361141784) (lf 86871619387416)) (node (lf 12282159239) (lf 101167352037526) (lf 13429734148748914294828) (lf 933923)) (node (lf 87421510402190) (lf 614467) (lf 3375377) (lf 1597554))) (node (node (lf 2885804043) (lf 11879653543) (lf 114912858316945) (lf 3178857)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 68725987057693) (lf 136349643374616)) (node (lf 828746454143238280) (lf 101717107875993) (lf 64329148424243) (lf 11677876270)) (node (lf 53328528777233) (lf 43435608825863) (lf 3490079) (lf 16107044954))) (node (node (lf 95118293082253) (lf 11611234443) (lf 8855446076609772716176) (lf 3252619)) (node (lf 14161207443) (lf 100617462112403) (lf 958565) (lf 10940039198)) (node (lf 87421711769739) (lf 1548349) (lf 8121131065) (lf 12885426234)) (node (lf 88521223381137) (lf 13490512009) (lf 3211577) (lf 136355548954736)))) (node (node (node (lf 1543577607) (lf 368675) (lf 14832738507) (lf 3162439)) (node (lf 113809185431687) (lf 1360113478899384334) (lf 14161600663) (lf 9664151568)) (node (lf 10268893331) (lf 1499191) (lf 136905372803273) (lf 12885426211)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 3260675) (lf 136352327729216))) (node (node (lf 13356032135) (lf 12282306727) (lf 1712209) (lf 3359067)) (node (lf 97316511015049) (lf 62126769446957) (lf 1558296054712582170) (lf 100065759117336)) (node (lf 84626873552489231146975240) (lf 66524816023607) (lf 1080994217999302828) (lf 1015843)) (node (lf 35736342749213) (lf 1728707) (lf 3162391) (lf 1597564))) (node (node (lf 5033517067) (lf 12416589993) (lf 123709085573265) (lf 3244397)) (node (lf 1543675923) (lf 106114751733905) (lf 121510263619740) (lf 100066027552796)) (node (lf 17044376608787) (lf 136902151184565) (lf 68727597867093) (lf 105565330604086)) (node (lf 53330676293657) (lf 13490512007) (lf 3227941) (lf 131956428636256))) (node (node (lf 1171471) (lf 7315365933) (lf 12470512450370236071954) (lf 3424633)) (node (lf 1220629) (lf 7852171315) (lf 2007269) (lf 105563719991326)) (node (lf 86871821664394) (lf 68723839311931) (lf 13872496542763149099064) (lf 737338)) (node (lf 123705863938193) (lf 1663051) (lf 3522875) (lf 16644014200))))) (node (node (node (node (lf 1138823) (lf 123708011454609) (lf 13893214411) (lf 3440961)) (node (lf 43433863553039) (lf 15906218155) (lf 5704933397) (lf 3391869)) (node (lf 99516339658901) (lf 12416622771) (lf 15571108006) (lf 123155906297886)) (node (lf 121506572230805) (lf 68723839311901) (lf 16712007864) (lf 933946))) (node (node (lf 2617434119) (lf 1417379) (lf 14832738445) (lf 3244363)) (node (lf 113811198697611) (lf 96768768688270) (lf 1622166) (lf 9664413712)) (node (lf 12282175639) (lf 3691307031) (lf 1941675) (lf 13825064995)) (node (lf 1288046537603203086) (lf 869298094524989600) (lf 3514795) (lf 1597530))) (node (node (lf 84122371432583) (lf 6715398561535624495238) (lf 53331750412305) (lf 3375457)) (node (lf 97316510998665) (lf 97318524526737) (lf 68725987057755) (lf 113259898847256)) (node (lf 101715094462613) (lf 94300641405253634983526424) (lf 1657386792259289136) (lf 11677491246)) (node (lf 35736342749201) (lf 1646787) (lf 3391773) (lf 131955220676686))) (node (node (lf 13624270987) (lf 15637749897) (lf 132506252353737) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 8855234388183685070992) (lf 1585320401054597152) (lf 10469720092)) (node (lf 50031738724379) (lf 136901614182553) (lf 991347) (lf 123157516910646)) (node (lf 123705863954589) (lf 5973286983) (lf 3162411) (lf 933989)))) (node (node (node (lf 1204363) (lf 319523) (lf 5436448843) (lf 3547567)) (node (lf 43433863536647) (lf 12684992653) (lf 7852433429) (lf 3383707)) (node (lf 954862087519248530) (lf 12685090997) (lf 13282160193960214593576) (lf 136350046027806)) (node (lf 6936696433977169445004) (lf 105565801316524) (lf 1711436585662906428) (lf 13087801408))) (node (node (lf 11208302727) (lf 1482925) (lf 1504246261309030414) (lf 3457359)) (node (lf 6420178585566483398790) (lf 35737416622125) (lf 66526963769417) (lf 136349106503696)) (node (lf 100615985488007) (lf 101167352135846) (lf 129757540335786) (lf 15033720928)) (node (lf 87971601793174) (lf 106115221553312) (lf 3326217) (lf 16107044931))) (node (node (lf 1138699) (lf 3825606697) (lf 53331750363153) (lf 3490145)) (node (lf 6493974569610265067656) (lf 132503030849705) (lf 68725987057749) (lf 15369175064)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 132506722107568) (lf 123156980039726)) (node (lf 35736342732825) (lf 1745101) (lf 3408159) (lf 15033172058))) (node (node (lf 86321394720907) (lf 10994520700901422022666) (lf 8855446076609906966728) (lf 3309941)) (node (lf 14161191059) (lf 63225878470707) (lf 123709823778976) (lf 10469916700)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 2039929) (lf 12214747190)) (node (lf 106113677910161) (lf 7047159881) (lf 3522863) (lf 1015909)))) (node (node (node (lf 1597587) (lf 1400995) (lf 7315628109) (lf 3260741)) (node (lf 113809185431691) (lf 1433647) (lf 16443482325) (lf 10939924496)) (node (lf 30238650343447) (lf 16443220149) (lf 16175145129) (lf 12215148598)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 3195139) (lf 15369502784))) (node (node (lf 13355835527) (lf 10846928731713944436742) (lf 114363102478478) (lf 3342675)) (node (lf 1187857) (lf 35737416622097) (lf 51133398212635) (lf 10200834072)) (node (lf 6715326495144419672198) (lf 100617260679318) (lf 13429788191944442740780) (lf 1335410)) (node (lf 1318945) (lf 680003) (lf 3457297) (lf 16643981379))) (node (node (lf 5033287691) (lf 12416524455) (lf 123709085573321) (lf 3211625)) (node (lf 7674638256168252850312) (lf 106114751766673) (lf 123709890928797) (lf 10201563160)) (node (lf 828750302635278472) (lf 136901614297257) (lf 7718199347) (lf 136351119769646)) (node (lf 53330676293661) (lf 1468213065706651654) (lf 3522847) (lf 933978))) (node (node (lf 112711552966797) (lf 11745452171) (lf 1728595) (lf 3277175)) (node (lf 12013756563) (lf 819754100241744018) (lf 1876195) (lf 95668115193886)) (node (lf 86871888846994) (lf 35738222026805) (lf 8121032793) (lf 548922)) (node (lf 106113677893785) (lf 15638077641) (lf 3359035) (lf 16107143280)))) (node (node (node (lf 4764803079) (lf 434211) (lf 14832771277) (lf 3211591)) (node (lf 96217938927759) (lf 1360112928808026126) (lf 1720518) (lf 105562780467216)) (node (lf 87421443301511) (lf 3825655859) (lf 136905372803241) (lf 12886237248)) (node (lf 10551681742394114621454) (lf 106115557171377) (lf 3293443) (lf 12885917760))) (node (node (lf 13745036271623) (lf 100617059360903) (lf 53331750412365) (lf 3391835)) (node (lf 114908697059465) (lf 62125695672337) (lf 1558295504352788506) (lf 10201022488)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 1974385) (lf 1335420)) (node (lf 53328528793629) (lf 1859779) (lf 3211543) (lf 13825163342))) (node (node (lf 9597722763) (lf 11879653513) (lf 132505178595473) (lf 3285391)) (node (lf 1812111379) (lf 132504104607913) (lf 1843297) (lf 10469457948)) (node (lf 17044376608779) (lf 136901614280857) (lf 68727597867061) (lf 12214362166)) (node (lf 53330676293649) (lf 1695943) (lf 3309861) (lf 15033319520))) (node (node (lf 43431850270731) (lf 7315234829) (lf 14295916691) (lf 3449251)) (node (lf 15944596496403) (lf 4094107701) (lf 15638225095) (lf 10603749406)) (node (lf 1286173) (lf 68723570860061) (lf 16712106216) (lf 15033172026)) (node (lf 123708011454621) (lf 50033081294923) (lf 3326269) (lf 123708011454621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffe35482bb0e9d 0x1d12400c4f30a6d 0x1a7a401c2bb0586 0x200e40186990572) (w 0x127a402c4450855 0x1a3c2e6480787a6 0xe6c405c6031013 0x1f7425986d0901b)) (q (w 0x5c40d0480f8fea 0x18362d4860c9023 0x17541ce85a70c15 0x19f633f867c9027) (w 0x139a2f4c68f0bd1 0x202432348158396 0x17da40cc1a5102f 0xce419845f78d1e))) (q (q (w 0x207612d85209037 0x198240fc0330871 0x11641e848218d1e 0x16a42eb445588aa) (w 0x185433a865c88b3 0xe7229bc3c50a6e 0x132437645d78572 0x199c2e948238faa)) (q (w 0xdec37648258bd6 0x20a609284a6904f 0x1aa2415c1710345 0x10e2416c1cb038e) (w 0x7c40d9482f88ba 0x20ce2b387d69063 0x152a41ac1330369 0x13241bc54f0842)))) (q (q (q (w 0xfc4253402f805e 0x20ee41281a29073 0x20f60e281170349 0x180a17bc30705ed) (w 0x7cc0d9483f8bee 0x210e12085069083 0x21161cd880b0349 0x139434386890c91)) (q (w 0x212622d84ec908f 0x16662cc863b0969 0x6ca31dc123035d 0x18ec37b484b8246) (w 0x213e0f6863a909b 0x5422d5c5ab0d09 0x194432748518246 0x139442ac60b10a7))) (q (q (w 0x18be333862e90af 0x13f43f683650b11 0x119c276458989f2 0x16ae2d585cc90b3) (w 0x67c42dc81709c9 0x1a1c3448604833f 0x217e347863c90bb 0x169c2fd48618c8e)) (q (w 0x17e634485f890c7 0x218c32048658b9e 0x1e9c396801890c7 0x219e42f86848e5b) (w 0x1ef639f87bd0031 0x1c7e3c7871f0031 0x1cbe39787ab0031 0x1c6e3bc871b0031))))) (q (q (q (q (w 0xeac1d782890721 0x21ae1ef843290d3 0xe6a436c28d0759 0x16942f5486f90aa) (w 0x21c6304829d0bd7 0x5de0bc800f02ed 0x17320bcc45307a1 0x16a433545cd9042)) (q (w 0x1c5c00c48738a8e 0x4840a747178ec2 0x16a42f7487586a2 0x21e616283ac90ef) (w 0x1a1a43dc241066d 0x169c2ea46878d12 0x1e5419e87e090fb 0x1a0c2ed487f8ece))) (q (q (w 0x1392440c2230bea 0x8ca441c5a70c9e 0x169c2f64885858a 0xf122d3c5d5053a) (w 0x1cfc11945d58c22 0x168c2f0473f8fe2 0x46c0d745a38446 0x221616588848bc3)) (q (w 0x191a43ac1eb10e9 0xcda443c29d0bd2 0x12a2444c2150432 0x6d2445c3b9077a) (w 0x159c3cd488d815a 0x21c41cd488f8f3a 0x224e347862a9123 0x18fa44ac42f0c8e)))) (q (q (q (w 0xf7c21c48978d12 0x226e31785d29133 0xce42c1489d885e 0xc5c1308232913f) (w 0x228614485830b0e 0x184a451c2d90759 0xcba2ccc3c50b32 0x2284452c2150432)) (q (w 0xeac1d7856f0b12 0x43a2c4c351040a 0xc5618a8499031a 0x10e42198067015d) (w 0x229e184832e9143 0x13ac074c0e90629 0x221218ac15902ae 0x22164528241114e))) (q (q (w 0xd4410283150755 0x22961208508862b 0x1bca453c2410555 0x1e1a454c37d06f6) (w 0x1d62455c6ef06f6 0x142a456c6db070e 0x692457c3b9077e 0x22041a348b19026)) (q (w 0x1c4c3a480189103 0x222c44480189167 0x12640c3810e9113 0x1ca400c418781d6) (w 0xc2c08747298f46 0xa7441281a4916b 0x22e623f84a2916f 0x160245dc30d05f1)))))) (q (q (q (q (q (w 0x199245ec4f909fa 0x23062a388bf8b4a 0x1ba43f184cd0f9d 0x13ec210853c9187) (w 0xf2c1e78474918b 0xf8e1f18438918f 0xe72464c2b70739 0x974172487190e2)) (q (w 0x163c42e839885cb 0x233618783909197 0x233e098812b0031 0x23461cc883f06e1) (w 0x1764469c6810b25 0x1246ac223000a 0x198a2c9c5950b26 0xec21c45958d0e))) (q (q (w 0x20fe41f837291af 0x1a122d4c5a90bf9 0xfdc23845fd8bee 0xe7246cc54b0a9a) (w 0x2084315433d867a 0x19942d286088c57 0xbbe17783708b4b 0x1844319c6810c65)) (q (w 0x189634086248ccb 0x1aaa410c45b09d1 0xae446dc753056e 0x200c46d48dd852e) (w 0x237e286857e91b7 0x10ea470c3d9094d 0xdfc37048e387be 0x239e01e84a691cb)))) (q (q (q (w 0xdaa474c0f902f5 0xc4c2b248eb8456 0x15fa476c57f0b0e 0x161a477c50d0ab2) (w 0x9842c348f18a1a 0x23ce13b82aa84c3 0x21b20bcc45702f1 0x10ea22bc8c50522)) (q (w 0x116c219486d815a 0x17be43985ee91eb 0x1ae636286b90031 0x21ce1d7830f0759) (w 0xf1400288d30c21 0x3fc021803f0c23 0x73409f81410206 0x128c24884ea8283))) (q (q (w 0x896112801891a7 0x23b2233c46707a1 0x6c247bc57f09fa 0x107c27548f98126) (w 0x3c442048fb89da 0x7c40d848fd8362 0x21bc27148ff8126 0x240622884e690df)) (q (w 0x34a334c6510cd1 0x138a213c41f084e 0x1a242e74903902e 0xffc2008610920b) (w 0x24261c38398920f 0x13a427581fd08e5 0x132485c3cf0796 0x98c486c03107ea))))) (q (q (q (q (w 0x2446289854e921f 0x18fa489c1f70755 0x12f44088905920a 0x1184233491582e2) (w 0x119e40b84e688c3 0x5840d048178346 0x1a440dd86b2922f 0x354015804c9233)) (q (w 0xf7c254491b81b2 0x16843008628923b 0x6ca314c0050806 0x19a4327491f83d2) (w 0x24c0f481aa8c9f 0x19a623381a08357 0x1aea490c4450a81 0x42c0aa4923838a))) (q (q (w 0x186e30d83c48217 0x242242ec85d0b21 0x128a492c6530c1a 0x10ca493c49f0076) (w 0xdfc1b84929887a 0x18ae31585409257 0x161a496c1710cd1 0x11142a2492f86ae)) (q (w 0x109421084e89263 0x24d607a83309267 0x146c28382570b0d 0x185630a83c4926f) (w 0x16562a085950b15 0x2076282881d0a15 0x15fa49cc5130afd 0x248c37b493b8926)))) (q (q (q (w 0x64467811d1247 0xf12389c7490e26 0x7cc47d46198c32 0x199633283c4919f) (w 0x190244ac89509cd 0x249427146418ca2 0x24f61ef849e924b 0x15222fec5fd0b1d)) (q (w 0x18c0d9493f8a26 0x81c34c4941835e 0x68c45680850e8a 0x1a2434285cf0b1e) (w 0x12ec31e863f0d1e 0x6dc3ac86db02c6 0x18fe04281a28c7b 0xe72347c3d3085d))) (q (q (w 0x22740d148ad8676 0xd4c2c14943810a 0xbe12c802e928b 0xbe2076c0ed1169) (w 0x85412342598432 0xbe627e8564848f 0x102a240c3bd0901 0x13e4290440b8776)) (q (w 0x14f627d853c8a43 0x22ea17bc21905ed 0xe4c46d45658432 0x143e278850e916b) (w 0x10121ebc3b307ad 0xed42014405876a 0x9be108826e8807 0x1582288c4f10a21))))))) (q (q (q (q (q (q (w 0x84c179456189ea 0xbce27985348427 0x8da23ec3b708f9 0x28c479420f841e) (w 0x14d61cf8884846f 0x18a2442c4d71215 0xed44834629876a 0x167e2cf80049177)) (q (w 0x122d0c5a10009 0x166c00245978b2e 0x162ce80048b37 0x88a073c5bb01cd) (w 0x176c111459d8bb2 0x17662ee82228b77 0xf12111c5df0445 0x185c1e245db8c26))) (q (q (w 0x177633b856c878b 0x15b22efc6790ad9 0x19cc2b646138cf6 0x171e34485c68adb) (w 0x39a2e1c67f0b85 0x199c2db40e78cfe 0x172632885c88b6f 0x17122dcc60f0b71)) (q (w 0x183c2e545c58c1e 0x183e340861c8b97 0x178a2dec6810b79 0x1a042f345e38d02) (w 0x15b6340856c8bcf 0x16ea2cbc6830b2d 0x1a0c2ed45bb8d06 0x166e33a859a8bb7)))) (q (q (q (w 0x18522ecc6750bb1 0x197c31046158cea 0x1632f80048c2f 0x18d21e2c65f0789) (w 0x19142cf461d8c8a 0x186632286188b3f 0x16ca2d7c6010b5d 0x18042f245b38c02)) (q (w 0x17ce30085f28bcb 0x16822ffc6010bfd 0x85400c45a18c02 0x8a61148018842b) (w 0x6210dc21b0031 0x86400c4217842e 0x89e11380188433 0x62300c7230031))) (q (q (w 0x1cdc00c46218dea 0x191639980188c6b 0x62328c73b0031 0x2c11940198d2e) (w 0x4600882328017 0x8ca00ac0150465 0xefc10d42338e4a 0x18061d886008437)) (q (w 0x1882119c7ad0465 0x1ed431a46218e02 0x19163d886448c6b 0x62328c7b90ca1) (w 0x107427440198d46 0x199e2fc83708cbf 0xbda339c1671255 0x2c10c42f78652))))) (q (q (q (q (w 0xdec1cc46758022 0x11f430e85f08cef 0x8d419a45f18426 0x199e33385ce8c3b) (w 0x19e6218889b0345 0x168a33dc905097d 0x17c0c8467f870a 0xeb2340c1750362)) (q (w 0x16ac2c84683871a 0xdf42d2839a8b57 0x107620e886a8d13 0x18da34bc85d0735) (w 0x2c45946f58b42 0x5ea391c011002a 0x1f40d947258012 0x1cde175881a8e67))) (q (q (w 0x153c29882ad0d2d 0x22ca34bc5130a92 0x22ea39dc12d026a 0x18341cc47ad88f6) (w 0x206e43384ba8f63 0x1d441ae83630e45 0x219e298854c90bb 0xdfc0b3881b0b1d)) (q (w 0x1d542b387569037 0x19cc2aa84ba9177 0x202c1cc48db8b1e 0x1d140e788f38342) (w 0xd641a986f70d76 0x59c2b587410266 0x44419c874306fe 0x128c2c186db0eaa)))) (q (q (q (w 0x1d3426b87590922 0x1d441e884971176 0x44425349078e92 0x24ae04c81b29217) (w 0x206a4a3c1ed1095 0xa24173481b899a 0x19ca4a4c3af0756 0x13342ab85510bfa)) (q (w 0x190c2d486728aa3 0x154431e84bb0aa6 0x18f623b84a28bfb 0x58c1c385fd0e85) (w 0x1b6c37b8745099a 0x11cc44281f1040e 0x13ac274874b0eaa 0x241c3a4875107a2))) (q (q (w 0xe9429c854a8bfb 0x5c431f485d90ba 0x133436d81e70dee 0x181440486870b1e) (w 0x1d141be83990c06 0x15642c3833910ba 0x1d0c0db89390a26 0x11b434c84eb0e96)) (q (w 0x22ec48384e90bfa 0x21762ac85828bfb 0x21722fec5fd0eb1 0x15443a0881b06a6) (w 0x7fc36d837f0ad6 0x143449d893c90bb 0xe6c30488bf0a8e 0x21743a2880306fa)))))) (q (q (q (q (q (w 0x124c49e493b836e 0x13340b388da9297 0x1d0c49d875291b7 0x151a49dc45d087a) (w 0x253e1ce894d8b4a 0x17f4410893b0eb1 0x241c27484eb0eaa 0x22ec3a4875107a2)) (q (w 0xd4c2c345fd8e9a 0x58c26684ba920f 0x1c8e3a887229277 0x11f24a8c1d710dd) (w 0x941eb46658cca 0x254e09184a2804b 0x10aa4aac60d0c61 0x1c8a012c42d004a))) (q (q (w 0x7741cc495785b6 0x256e07a848092b3 0xbca4aec4a7093e 0x11dc25d42f38cba) (w 0xeb24b0c15b12bf 0x49c253496385c6 0x259e1ed84a692cb 0x25a62a683f70a95)) (q (w 0x153a414c3e51051 0x48c0d6496b85c6 0x15c01085a092db 0x424b7c42f0856) (w 0xb8c1d749718716 0x10124bac1fb12e7 0x25de217842b00ae 0x1c4c09881251245)))) (q (q (q (w 0x248e00083d68e27 0x138a4bcc5a30cb5 0x9a24bdc39910aa 0xfcc28342698092) (w 0xdec4a8497d8a16 0x25fe1f284a692a3 0xcc24c0c85b0341 0x3a40ac498381ee)) (q (w 0x1502074c3ab02ae 0x2572220c4410a66 0x25724c2c3cb07e2 0x18f24c3c3cb07b6) (w 0x225c49d49898222 0x26264c484ba9317 0xe624c6c3cb11d9 0x15642c0498f8672))) (q (q (w 0x1a1c1cc858f0672 0x139432986490c1a 0x25fa34bc697087a 0x144c34b49918262) (w 0x24c0ed86988d2f 0x21340d887130d76 0x1c4e0db86f7035e 0x21364bb86250ba9)) (q (w 0x91a4bbc3530751 0x264e2838505007a 0xcdc19a830704b1 0x265e0978245132b) (w 0x6d4253807d0d1d 0x9744ab84709333 0x25fa2a4c54b0a92 0xd941d74957826a))))) (q (q (q (q (w 0x267624b88ec9337 0x161a4cfc5131272 0xdf41cc49a186ca 0x269632c85109347) (w 0x269e25385030669 0xd644d4c1270b0e 0x26b60e286bb1357 0x23b24d7c37d0735)) (q (w 0x26624d8c3cb07ee 0x258609984a312c2 0x12924c4c9890341 0x23bc2a044a58a06) (w 0x1a1c32688bf0b16 0xc5c17c45418c92 0x14e449b872291df 0x158c1e785490a46))) (q (q (w 0x144c49c88ed0b0e 0x217c4b045498ea2 0x18c45947239126 0x6dc38981b301f2) (w 0x128c391864709ca 0x15ac3a089570266 0x1d3426387550dee 0x116442f89888e27)) (q (w 0x26b427286530c8e 0x1c4c0b8856b0e82 0x261c2a48753088a 0x131c3aa88bb0852) (w 0x1d0c3a7874d0eb2 0x1c4e28d892e8a93 0x1c8e1e583cf0bf9 0x1bdc3a181711285)))) (q (q (q (w 0x10f423181e70d32 0x130426684e90db6 0x197a3a7c8fb036e 0x218c25d465f8836) (w 0x58c2a8837310c7 0x13640f886db0dee 0x10f422484e90d32 0x151a34cc7550e9a)) (q (w 0x19405a46898d12 0x80c274890d084e 0xab4401846303e2 0x1d141be86990d12) (w 0x14bc3a1826b10ba 0x146c1f284ff0e9e 0xf4c28687590eaa 0x144c3a988fb036e))) (q (q (w 0x17f4499865f0852 0x23b43a6895d07e6 0x152445d87230ea2 0xf9621e8882816b) (w 0x1eb21f9c54109c9 0xdf434b442788f2 0x152642a84e688f3 0x68232fc3750f61)) (q (w 0x18c42174699822e 0x6760ce84ba8db7 0x141237bc37f11b5 0x23bc1d5474387be) (w 0x10ec04b88c68e9b 0x1cec49c84090866 0xf7c4ae84a70926 0x1d542b58741127a)))))))) (q (q (q (q (q (q (q (w 0x1d0609588b88e77 0x129a3a7c5630b05 0x10ea3a9c3e1103e 0x124c1e84759812e) (w 0x2d439d874a8f5b 0x175431284028e77 0x189632785448807 0x257239dc73b1175)) (q (w 0x168a3d8c3cb07b2 0xeaa40fc2bd0582 0x19bc2b0485d86a6 0x1f421b466f8c32) (w 0xc14245866e9107 0x2592182c5910b16 0x9742a7448b87be 0x22ce18b83aa8cdf))) (q (q (w 0x1d0a45dc1e50759 0xcc4bf48db8a26 0x129c07a893c921b 0x3c448e496187be) (w 0xd9c2c3498981f2 0x95412349ad8a36 0x26d632785469367 0x13b24dbc4511202)) (q (w 0x2d43a5872302f2 0x7f44dcc7490ea2 0x4740a849bb8e76 0x26fe0bc84e8937b) (w 0x2d43a5873b0e46 0x6ba4e0c7490ea2 0x26e439d49c38252 0xf643a988a09373)))) (q (q (q (w 0x13642fe89b903ce 0x1cec39181791382 0x1d243a880b50e96 0x107426e43d99376) (w 0x1c8c0bc84e907b2 0x2d43a587490ea2 0xd8c2c340b58e76 0x107615683a887b3)) (q (w 0x17f622886251201 0x139a312c3170b01 0x4840d94723936a 0x1d2647885468e77) (w 0x151a3a5c1670975 0x3d410a47518a1a 0xf8425349b98072 0x26ee0b9871687c3))) (q (q (w 0x10ba492c4d51249 0x215c4d749c19126 0xdfc2c84857898e 0x26ee0ba89ba938b) (w 0x1682287c50f0af9 0xe624e3c16902da 0x163a4e4c3410702 0xc061c083990602)) (q (w 0x272e15782b30b39 0x27360b5816f0b3d 0x273e26c84d707a1 0x13244a849d189d2) (w 0xabc159822292a3 0x54008871693a7 0xa844d949d58ed6 0x2c4ea49b3806a))))) (q (q (q (q (w 0x275e04d82a893ab 0x10ea4ecc2d5054d 0x79c0d849db814e 0x277e43084b893bb) (w 0xeba4eac76b13a9 0xb5c34149e186c2 0x278e1c583aa8d07 0x27961c6838b13a9)) (q (w 0x36413383fb1235 0x279e01b84a687f7 0x7bc1d749e98366 0x64c147807a93d7) (w 0xd844ea407b8322 0x58c0d149ed86b6 0x27c60ea86d893df 0x15fa4f9c2350539))) (q (q (w 0x26e4253499d933a 0x17bc14e49f5893e 0x20fe41f839a8bdf 0x23524fbc0f30431) (w 0x90419a49f984f2 0x142c12d824693f7 0x74c1cd425b8a0a 0x117c35449fd86f6)) (q (w 0x27fe15c82b70fba 0x1ae2500c12b035d 0xf7c2854a038256 0x281e1ed83d0940b) (w 0x1d0a504c8bd0fd9 0x129a3a1c4f709f2 0xf7c2844a0b87be 0x166c2d8806a941b)))) (q (q (q (w 0xd401b850a80d7 0x166e07d84a2806f 0xcd4197812f13ed 0x283e28985068b63) (w 0x42508c4d702f1 0x3fc0c04a13852a 0x24434a40ff82ca 0x20c3524165810e)) (q (w 0x151a0b2c1650e06 0x72434f4a158892 0x1b9250bc7950dfa 0x28663bd870302c2) (w 0x286e3c880910df9 0x287635682d10f35 0x1fa4008800b0c69 0x288616582c5143f))) (q (q (w 0x288e16582c50ce9 0x1e0c008800b0e35 0x289e05481b2944b 0x2c10b82150545) (w 0x2892514c2330022 0x545144a25802a 0x28ae24884809453 0x1c2400580110c41)) (q (w 0x1c7a516c709002a 0x1e5c0058011002a 0x28c054871e945f 0x97412b82a29463) (w 0x28d60f4892a9467 0x1f1a07bc0f7066d 0x1bca51bc44708a2 0x6ca51cc4c70992)))))) (q (q (q (q (q (w 0x12cc3594a3b83da 0x12cc3644a3d8de2 0x11842a74a3f8fb2 0x290e449842c9483) (w 0x2222500c1731401 0x8fc19b4a458266 0x292623f83d0948f 0x2222525c5030afd)) (q (w 0x293609980930132 0x27dc527c0b30369 0xf3c24084a294a3 0x1b9c26a87da94a7) (w 0x23ec26e4a559472 0xf2c26e4a5789d6 0x295446144dd8792 0x137626e84ea9187))) (q (q (w 0x4da52ac363075d 0xf4252cc4a3124e 0xaa252dc46308d2 0x11c252ec0330072) (w 0x11142724a5f879e 0x298e289854a94c3 0x1be2431c16710c5 0x299e3868a658ad6)) (q (w 0xf42534c46109d1 0x124c0bc4a6b88d6 0x29be263870494db 0x29c622e80a1086d) (w 0x1482539c353065d 0xd3c1d743f787ee 0x29de099833494eb 0x3de09480f71385)))) (q (q (q (w 0x29e618680fb04b1 0x11ca53dc8bf1429 0x13a453ec3cb079e 0x128a53fc99d11da) (w 0x29e64a2833114f2 0xc341974a8186a6 0x2a1607c84a29507 0x962543c0650545)) (q (w 0x2a2619a832f01e6 0x28b2545c3f90095 0xaa2546c38d0716 0x11b40b24a87950e) (w 0x159c3864a8f88b6 0x1a660dc86989523 0x55c01e83f50095 0x77c383403d894e))) (q (q (w 0x27521fac82d0d2a 0x1d8a416c2df05b2 0x2752549c76d088a 0x1d8a54ac2d705ba) (w 0x156418d4a978122 0xdc42c780fd05d6 0x171c2fc86870302 0x111427340fd86fe)) (q (w 0x46c08f87168637 0x26e61de89b89533 0x27b2515c0f91455 0xfd450b49ed86a2) (w 0x285e0908a9887eb 0x28d233ac0150ce9 0x4d45234a35823e 0x19961db8664948f))))) (q (q (q (q (w 0x100a4cbc009132d 0x8cc33a4403876a 0x15461bf85508ceb 0x232a3c1c7831449) (w 0x18941d54a25870e 0x1c392462586ba 0x2a6642984e28e4b 0x2a6e3e684470d61)) (q (w 0xa9a54ec3490751 0x106c205452d8a5a 0x2a7e18483308817 0x13ee27c84fb0a95) (w 0x270a550c0330669 0x8cc10a4aa382e6 0x7443704aa58022 0x141c4be8520954f))) (q (q (w 0x14341e988a492fb 0x2aae09682169553 0x2ab638382070d29 0x2abe09489831385) (w 0x28c558c1750361 0x124423984e89567 0x6ba55ac3cb079e 0x20405d4ab78242)) (q (w 0x25e64bc85109573 0x160255dc1e513c5 0x11243e04abd8a26 0x27c4184abf8d52) (w 0x2ac05386209063 0x160418683309583 0x2b1609386b49587 0x2c00880150ca1)))) (q (q (q (w 0x4a44c14ac78fda 0x2b2609989fa9307 0x2c2565c1331115 0x2b361548a870066) (w 0xcc2567c2730545 0x156c3f84ad1824e 0x287a3f8c7ed0fd2 0x5432887bd0ab6)) (q (w 0x1fc63f8800b0022 0x2c00880150435 0x5410a4ad389ee 0x2b5e119801115ab) (w 0x1f2217cc49305f1 0x168256cc6ad0892 0x16820aec15f02ba 0x4b4198415f822a))) (q (q (w 0x15062a08a6095b7 0xaaa01ac0351541 0xaec34a423f847e 0x2b76120832e9543) (w 0x161a56fc55f0445 0x3a2570c3630a36 0x8141d784eb04be 0x2b9610283ae95c7)) (q (w 0x2b9e1a6835715a5 0x1ae2574c1311405 0x2c3678011002a 0x2c10b4aeb8d9e) (w 0x2c3944aed802a 0x1f163e280150022 0x20ac577c1610dcd 0x5c45774af18346))))))) (q (q (q (q (q (q (w 0xef41dc849e95df 0x264e289899295e7 0x341e88491124d 0x2bd64c28470924f) (w 0x1d9257bc0870f91 0x15ac3b34af98ad6 0x7540e8869095f7 0x1fe42b5877095fb)) (q (w 0x159c2b4876e95ff 0x159c3694aff95fe 0x2c0e2b387e09603 0x5c436c4b058fbe) (w 0x159c3ec4b0782ce 0x1b7a585c7d71613 0x7143544b0d82c6 0x4cc0d94b0f8382))) (q (q (w 0x2c4e2b387de9623 0x1e2250fc015143d 0x4cc1984b158ace 0x29840488818962f) (w 0x2c6e0f783ac9633 0xe6258ec2b90735 0x144258fc33b0386 0x24445b424d849a)) (q (w 0xadc04188b09643 0x15842f986709647 0x12a109c2fd0426 0x15fa05fc3f9017e) (w 0x284a17ec4fd09f2 0x1e6227cc06500be 0x276227ec8dd1006 0x7b427645f3813e)))) (q (q (q (w 0x200e11788ea8ce3 0x23ae0b880830345 0x18624ecc1f30361 0xd144ac4a13899e) (w 0xe061c0867e92b3 0x19fe26884cf0c35 0x83a509c4d11425 0x8e14c829b0046)) (q (w 0x68214cc06f031d 0x2741f14b258222 0xf8e04f81b0813b 0x139229bc4170a6d) (w 0x168433f4b27898e 0x2aa6554842e9653 0x2a6247cc17511f1 0x163c465868b0af6))) (q (q (w 0x15d42b9897a8d17 0x5b42c945758d16 0xbce2ec82f28d17 0x13b2465c46d0a9d) (w 0x135c52d497b88ba 0x285254cc4ed09d6 0xd6c4894b2b8586 0x191c5304b2d8716)) (q (w 0x2cc622d8910965f 0x2c9a599c865034d 0x296c2764b2788a2 0x841f68610966b) (w 0x1054028848f01ba 0x68427184e50b1e 0x1a140c181810346 0x17dc2e4887d10a6))))) (q (q (q (q (w 0x58426a83710bf6 0x131c4c0405186fe 0x13243a540dd82e2 0x105652d84ee87db) (w 0x17261cc831f06e1 0x1012308c1eb13c1 0x5a434544059246 0x1a161ae83aa82d3)) (q (w 0x2852345c4c70b1d 0x209414d49238cc2 0x278650989d2904b 0x29aa1e2c3c50bb9) (w 0x29744fb4a6b88ca 0x9044fd832f150e 0x2cde222854694bb 0x11ae28a846b0a9d))) (q (q (w 0x14561ac85190b0d 0x2ce6184830f065d 0x11f259dc0911055 0x8e454446378c6e) (w 0x2cfe10184ea967b 0x1064029827f00d5 0xdcc2c88113022a 0x16a434389170306)) (q (w 0x194c32484590b96 0x1bca029c16106fe 0x1f62035c6ef0ab6 0xcf213fc7fd098e) (w 0x20c422433d856e 0xa441448a628ab7 0x156e15b855a8b23 0x1aaa379c5130ed9)))) (q (q (q (w 0x28de51b86a5088a 0x1efa5a0c51b0a11 0x138c27384c7088e 0x2d1612e82a89687) (w 0x161a54bca970df1 0x2440d24b478a26 0xb3411c82a89693 0x8cc0088aec8473)) (q (w 0x4642cb85be95db 0x16fe3f48a1e8b2f 0xcba498c2b91261 0x21c34f4a1f842a) (w 0x193c5304b4b8f22 0x126c087464f9262 0x26d453040eb81d6 0xe1c4224931888a))) (q (q (w 0x1ac426386a6936b 0x2d3e20f8470969b 0xa72537ca6f0e21 0x2d4630185e9064e) (w 0x2d4e37683870fed 0x2d5637681630fa9 0x2a225abc5670ff5 0xce419a4b59847a)) (q (w 0xa741ce823516b7 0x164c128859c96bb 0xefc1dc850484a3 0x14161c0867e877f) (w 0x1d6a5afc4d50ddd 0x86450f4b6182e2 0xc841918b20943f 0x2d465a888b08643)))))) (q (q (q (q (q (w 0x1f224c7c603131d 0x180c2e44b638ace 0x17262e788090bf2 0x2d960eb81df0d25) (w 0x109e25e84270975 0x1d4242ac85514c1 0x4240ac4b678cc2 0x6ae0ba81aa96d3)) (q (w 0x1b82346c68d0b1d 0x16f42ea4b6b837e 0xa46148854a8b7b 0x18d2140c28115d9) (w 0x2c00880150ad6 0x5840d14b6d93aa 0x1c0c47586a496df 0x2440df8af091d7))) (q (q (w 0x1df43df87050dce 0x132442d89ee96e3 0x6fc0e4869296e7 0x2a86550870a96eb) (w 0x21dc22c829d0346 0x2de64f78b7096ef 0x2dee3c5882b0e21 0x2df6116822f05cd)) (q (w 0x1a524b9c20112e5 0x1bea4f8cb7513e2 0x1a925bfc77b0122 0x1b7a5c0c7c70576) (w 0x2e0e5788b7996f2 0x84a5c2c1bb0dd1 0x1bdc2c780e1090e 0x1a1c0c086731276)))) (q (q (q (w 0x173c2e385f9112e 0xdfc04181bb13de 0x72c0e286c081c3 0x72c0ee86b48427) (w 0x1afc59d86b4890f 0x2b1a5c3c6c70d92 0xeac16b82dd0692 0x2c3964b89875a)) (q (w 0x1aca5c5c0150022 0x1b625c6c1c5037e 0x2e3e5c686b503a2 0x2e4636384b30f95) (w 0x2e4e34e8b3b0d4d 0x2e563c28b3b0fa9 0x1e223e9c7d31715 0x12cc3484b8b8966))) (q (q (w 0x13945c884470d5e 0xb5c58d4b9789c6 0x2e661e985089637 0x2bf435981db0d25) (w 0x1b5c25987fc95fb 0x1bec5bf8b789737 0x2e2e5c586be96f3 0x139c27184c71535)) (q (w 0x1f3439380529537 0x194c22c8b3b0dca 0x1b6407e8a2c80a7 0x12ec1db80530e22) (w 0x28e45c38b79160e 0x217c32984590c92 0x131c5cd47278c8e 0x1f2a51cca9b172e))))) (q (q (q (q (w 0x159c2df4a9b96c6 0xb740fd8a5496c7 0x2e760fd83ae970f 0x1ddc3c489cd15bd) (w 0x68c41581150e32 0x203a27ac4f5034a 0x138c2728b91088a 0x76c35a49cd89be)) (q (w 0x7143484adf8392 0x1a9a5cfcadf0d2a 0x2a225d0c7bf010e 0x12640864ba39672) (w 0x20425d2c18f032a 0x19d2481c4c71206 0xb5c1d34ba79412 0xe2c3e94ba983f6))) (q (q (w 0x240c3df4bab871a 0xb7410549038ef6 0x8b41c883ab0752 0x20445b84bad8456) (w 0x2ebe329845916f2 0x65a5d8c4c71631 0x2ece1c683a90516 0x137c4618baf1399)) (q (w 0x2e4c15d8b94975f 0x2e0c0ce8b70972b 0x194c323845910be 0x137c4618baf139a) (w 0x2e6c06e8a3e833b 0x14c5b84bb59716 0xedc329845916f2 0x14e461819d139a)))) (q (q (q (w 0x2d343ed8a3f1685 0x1f6a0cecb971472 0x20640ce4a3996f6 0x2e44481481982ca) (w 0xe345d44b438f9a 0x22dc1c6841c96f3 0xa5c4a481650416 0xb6414883a8883b)) (q (w 0xb745ce8bac96f7 0xa745ca8b809723 0x674329887708b2 0x5c43ed4b9582ca) (w 0x3743c14ba98f16 0xeac1c58aa48f07 0x2282552cb7903f6 0x2eb61ef850907ee))) (q (q (w 0x1f4a5dbc15b032d 0x1a0a3c1c73f0f06 0x243c253468383f6 0x1a9c0b8869c921f) (w 0x2ee60d281a10106 0x2eee09681350435 0x19125dec513120d 0x1ef439687291762)) (q (w 0x82c1c58a9c8e53 0xb9e117894905ce 0x112c22684ad0805 0x1f1c48a890301ba) (w 0x1dec3df87c30f9a 0x154c3454403838a 0x173c1bf80510d0e 0x1ebc39887e50dda))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc3ea87f30f0a 0x100c0488b191706 0x100e0e284df1186 0x28dc20e82e70f05) (w 0x1ca40278403154a 0x4e426f8297177a 0x8d41a988bd038a 0x37421e886a8807)) (q (w 0x8543de872d0776 0x107c5d9441d8e36 0x231c1058011021a 0x18c4a482e708ea) (w 0x102443588e3012e 0x100c3d88bbd083a 0x71409c84df15b6 0xd4c14b8a73117a))) (q (q (w 0x113618b89448807 0x100a394c09711c5 0x100e0888a730072 0x194c393845916e1) (w 0x96418689448e4f 0x100e201872d81e6 0x28fc51e86f70ff1 0x138c5c58b9b0966)) (q (w 0x225c34386470f07 0x6942e788090bf2 0x2d0c4ba80911186 0x71409c84df1032) (w 0x6945da84668f87 0x238c435807d087a 0x107620e840908cf 0x2c845d782ad1739)))) (q (q (q (w 0x107440c8b430f86 0x4d4096832f046a 0x4e40e281110806 0x1fc41ba868a883b) (w 0x1a0c4b1873f0fa6 0x230c3c1473f83f6 0x225c34386470e7e 0x6942e788090bf2)) (q (w 0x137c40c8b430122 0x119a39fc1c50272 0x1cfc233ca050a52 0x1cfe08881c50272) (w 0x1a0c3c1cb63158d 0x1cfc2338baf1032 0x4e420e83490656 0x10762018111038a))) (q (q (w 0x1aba39fc38d12e1 0x1fc635687d38ace 0x71409c84670f85 0x4e45d744678222) (w 0x102410c47c3838a 0x7ec3e184370776 0x119c17380cd0182 0x4e426f8297026a)) (q (w 0xeac54e84030222 0x3cc12c832d1672 0x12a2194c41d0652 0x964201c50301f6) (w 0xcd419882e7120e 0x111c35642e786a6 0x23ac3df441d8f92 0x13d434544378ef6))))) (q (q (q (q (w 0xac41d483751756 0x2e4c14e82ad056a 0x1a1c5c18a39086e 0x194c324887708b2) (w 0x71409c8165033a 0xcd411a8a811416 0x100c5bd42b18652 0x13ec184867504b2)) (q (w 0xcd415882e30752 0xcda158c3290662 0xca415ac9950b36 0xa5421184708807) (w 0xe3413589690a9a 0x1e0c14f82d90a72 0x194c43b84591706 0x282c26f819d02ca))) (q (q (w 0x19c2974467846a 0x152c1d08501019e 0x1c413a8539052a 0x9d617184fb0022) (w 0x140c1e8847f0951 0x14e42a6854b08ca 0x243c13a8215002a 0x222c1a4824508d6)) (q (w 0x119c13ac2e309f6 0x7141948a810806 0xac615883490272 0x14a21bc42f086d) (w 0x14437840538d06 0x1edc39c87eb0ffa 0x1c9c4e644678f12 0x2a7c1d581fb1186)))) (q (q (q (w 0x2dc26f822f0692 0x12a62cd825888ff 0x2dc23f80530f05 0xac411a84df172a) (w 0x4e40e283291502 0x14e20183291416 0x1d62158c5670fe5 0x261c40e43298812)) (q (w 0x2222201c3df0e86 0x2d6223fc995048a 0x14061a784f5845a 0xac43fa405380a6) (w 0x1c9e2b387f48563 0x290a3acc4591691 0x25723e1c647088e 0x1fae1ef893d0926))) (q (q (w 0x44119800b15a9 0x2076548870e9033 0x241a475c053177a 0xab42a389038a1a) (w 0x1bdc36c8a8d12ee 0xd4c38684f50e0a 0x1c2c22287110df6 0x2074487c0530e06)) (q (w 0x16a442f88bf0d0e 0x194c323864d0c92 0x23ac385844509ce 0x2a32475c0530e06) (w 0x2a324b4c85d170e 0x4e426f83ab1722 0x1a0c516497180a6 0x14c4b88349069e)))))) (q (q (q (q (q (w 0x6dc5c78adf0d2a 0x23ae029813911d6 0x1c2c5508a6f1261 0x1a1c48749718e06) (w 0x19242d4885f117e 0x298432986470c9a 0x1c3c48385130e16 0x14c38188eb0966)) (q (w 0x25a60fd8968921f 0x243c26a86d912e2 0x241c289850d0e22 0x14c47584b30e1e) (w 0x2b7c4b48694921f 0x12cc387890f171e 0x23ae029813911d6 0x23ac1a987eb0b05))) (q (q (w 0x1c3a029c053103a 0x85453948eb8ace 0x8cc33a800b002a 0x2e596838d0022) (w 0x21740e48b750d22 0xbac0284233836e 0x1b7c0b1877c921f 0x25c658086d492d3)) (q (w 0x1b524bacb2d0f05 0x243c37749cd8ace 0x1ecc39a87e70f0e 0x243e5ab856715a2) (w 0x2e45e800b1225 0x243c56882eb08cd 0x2a24093803c88cf 0x38201ec1f7165a)))) (q (q (q (w 0x1abc37887d902c2 0x119a070c7fd0f12 0x25c44b9803d13e2 0x119e27a8bbd00a6) (w 0x4440418451033d 0xa5c17386910466 0x67e36886cf09be 0x2de40fd88b315d5)) (q (w 0x1b242638171033e 0x13d436b86bf0b06 0x21ac20486b8833f 0x67c4e6423392c2) (w 0x67e02984670da6 0x2604363843d0465 0xcc412281111632 0x58402882eb065e))) (q (q (w 0x67c5c686b309aa 0x1b0c35f86d70da2 0x119c02986cd0d6e 0xf45bc897480a3) (w 0x25da005c4f50016 0x96201ecb7d062e 0x3ec240804b0216 0x2b444ab84a3130e)) (q (w 0x42e02884f5024e 0x128c0a9849501d9 0x8040cfc12715a2 0x2e028800b0216) (w 0x1ad438689a911d5 0x25c2005c00b00a6 0x14c005835106a6 0x17a45b389068017))))) (q (q (q (q (w 0xaec4db4051853a 0x245c40886e680a7 0x8ce41d829a8217 0x2a8c55d8259162d) (w 0x102450f42e783ca 0x19cc34944678776 0x21c5d0869d0d62 0x3c4c18a508d9b)) (q (w 0xab41d48a9f04b2 0x21dc2d486cd053a 0xa5c5cb8a9b0ca6 0x230c57e800b132e) (w 0x8d419882eb09be 0x4cc4458a0b066a 0x2c5de82e70d9b 0x252411e8a7685cf))) (q (q (w 0x2c0f2829705ce 0x2c0998a7885cf 0xb9c366800a8dcf 0x9142d842e78dce) (w 0x4bc49546cd943e 0x20ee5268b108dcf 0xb9c00581ef155e 0x22ce01a888885cf)) (q (w 0xf1c27a804b10e9 0xd450f82590616 0x6cc0318aaf0662 0xf1e0f58121035e) (w 0x6cc0318aaf1111 0x4841e38a35035e 0xb9e00582e703d6 0xa4616c82910759)))) (q (q (q (w 0x18c05989891111 0x3541fc804c878f 0x1bdc3ec40d5819e 0x1ff437887f910eb) (w 0x17c433948898f12 0x1e1c2ae855f07da 0x159c0358b0b16ae 0x2224325867d0afa)) (q (w 0x191c42f86490d0e 0x230c27286530b52 0x1bdc369406b89be 0x28f45c58a3f0966) (w 0x1a1c444806b1736 0x191c32485a910be 0x10f428684e50ca6 0x5429c854d0a96))) (q (q (w 0x137c46184fb01b6 0x282c29c88d8802b 0x265410a8a530022 0x13ec099888b002a) (w 0xd2419c84df063a 0x6dc1a7835306a2 0x265c0f282e7074a 0x8d415a40118016)) (q (w 0xdfc3774015853a 0x2d5c2b3858f0f0e 0x217c34388890ae2 0x191c32480530b52) (w 0x138c15887f10ca6 0x672035c4df1186 0x1d2c1ef885f0c8e 0x28fc25184a708ee))))))) (q (q (q (q (q (q (w 0x230c0358a3d1716 0x79426f80110266 0xd441a981b70016 0xe34451401185ce) (w 0x11fc0ba81ae80d7 0x6ca173caa30266 0xf1e09981af078e 0x2c14b857d932e)) (q (w 0x2a8c41d40118022 0x20ec54281ae8c97 0x2c00881ef0266 0x1abc04387ca8017) (w 0x228e57b86ac8023 0x3aa015c02b017d 0x2b456040bf8632 0x13f614b84fc81d7))) (q (q (w 0x23e246cc12315d1 0xd3456148eb83c6 0x243e1b08ae291f3 0x2a7a1e6c3cd1361) (w 0x13c44bc430f861e 0xbce27982f289e3 0x2a62279c4f30a6d 0x71c2ad453783ea)) (q (w 0x25ce0e38b228ab7 0x23f2425c1eb1095 0x75c49248fd83e6 0x25d60df8b72924b) (w 0x1a4a4bcc3cb14bd 0x2bb24c1c6a70992 0xb7453a4287850e 0x26262d4837085bb)))) (q (q (q (w 0x6cc0318aaf1165 0x22da459c133035e 0x2abc36649a98576 0x26c627a89488d9b) (w 0xc5451d80bd075d 0x13aa18ac12106a2 0x70434949b789ae 0x20c0dd89ee9473)) (q (w 0x1c3435687d70dde 0x246648c86b49477 0x2b1a51ec1b9122d 0x28e251fc6830716) (w 0x25f248cc9190372 0x22bc52e4a398482 0xd241d54a438482 0x28e427b8ad30a6a))) (q (q (w 0x1c1a528c2c50596 0x27c64f886a9170a 0x242a43cc38d10f1 0x4cc420490b87a6) (w 0x210603e80830e1e 0x1f62116c22d1679 0x7ec3f086af164e 0x2c4a529c1b703fe)) (q (w 0x26a45484a5f8016 0x129c11a81110fe2 0x238c03e8035175a 0x6dc1ef84030a52) (w 0x163c2b88a149353 0x174c2668687117e 0x1f5c15d837f0b9e 0x2a6c3c386ef1476))))) (q (q (q (q (w 0x2d42b8c5670fe2 0x7cc10389a916ae 0x2d400584f5160a 0x13e4211807889eb) (w 0x2b4c14a88e30866 0x100c29585290a46 0x2d5a03cc3df0e86 0x81c03c84f98ae2)) (q (w 0xe941d08b1303e6 0x2c27a8349069e 0x3f42e74079816a 0x1bbc48b84cd02ce) (w 0x159c54888330f0e 0x27ec544811116ae 0xa8c29a83a51592 0x90451c84f70a56))) (q (q (w 0xac428081b700f2 0xdfc0b0837080f3 0xe865908a9a81fb 0x13d636981b90ddd) (w 0xe8654883a10ace 0x100c23387291775 0x2b4456d81110742 0x8d41228309061e)) (q (w 0x26c405a8ba30722 0xeac1d782ad0512 0x296a184c0791166 0x246a1c8c88b11a6) (w 0x2c6c1c883a1851e 0x13743c1823105ae 0x265c09983c71626 0xd3c1a8834900f2)))) (q (q (q (w 0x119e05a800b0612 0xf7c284832b094d 0x14d427c82b08a6b 0x13e658984dd0a42) (w 0x1f243c3889d1479 0x1f42b386d30dde 0x4d428480d507a6 0x10f41c881110656)) (q (w 0xb5c1d6828f09da 0xd441a48b630462 0x13742908535069e 0x119c5898a9109f2) (w 0xc241a780b50016 0xa0c466423180f2 0x29441d783ad0546 0x1e603c82310482))) (q (q (w 0x2c4a118ca5f0169 0x2c03c830983fe 0xaec356432b816a 0xfdc29a44678ace) (w 0xf7c20185290866 0x23ec4c383d087ef 0x1f5c0e08b3a8807 0x1fc454d86d30f0e)) (q (w 0x13e62f6887d0ace 0x13dc201c9b70805 0xa7227bc97d115e 0x2c4c27b823508ce) (w 0xac405a800b0a02 0x5941a88a9109f2 0x2d428089b107ee 0xfde03c832b05ce)))))) (q (q (q (q (q (w 0x119e1d5838b16c5 0x140423383490f05 0x1e41fb86830656 0x129c47d8a068657) (w 0xb2c52e43f79116 0x224c55442cb869e 0x28dc5a186471262 0x24b20cecb13033a)) (q (w 0x1f7440787d5146e 0x1304548819d0f0a 0x29c031805f032e 0x2a240888bbb0616) (w 0x7940fb89fb065e 0xe8c16881b703fe 0x1f41568a51074a 0x1e429588a70546))) (q (q (w 0x90445782cb1472 0x1a1c44440798656 0x68c2e785f9112e 0x1abc0b08841033b) (w 0x7cc10386f10e1e 0x1f843c481b703fe 0xb4603c87570016 0x222414e823509ed)) (q (w 0x17e444b86870bd6 0x7040d185cf0ba6 0x1b542be870f02e2 0x1abc1a882bb1082) (w 0x1e2428087f51362 0x2c3f082d10fb2 0x2332185c0790eae 0xe441cf84dd0742)))) (q (q (q (w 0x4cc45982e7062a 0x15444c542e78a02 0x5c418ac1a30b9e 0x67e1a8819e8657) (w 0x24419581b90daa 0x1ff4378897b0f96 0x1c3c3ec87890ff2 0x2c3f08b8905ce)) (q (w 0x2e2451f80790fda 0x1d5c28082d10616 0x294c44442d180f2 0x17e444b86870c8e) (w 0x1c3c41585cf1012 0x29441d281b71592 0xa8c3c487d900fa 0x1fd43fe852b114e))) (q (q (w 0x1ee4165824112fa 0x278a03cc2d100f2 0x7cc58942d18692 0x22640b242e78016) (w 0x2d2185c07d151e 0x157c2f842e785ce 0x3fc49d858f0aba 0x1a1c07e87d7099a)) (q (w 0x173c2e385f9112e 0x1c341bf81610346 0x1fec36986ef0f0e 0x81c185832b8ace) (w 0xc741738231040a 0xc2405a81b700f2 0x672173c0b50016 0x1c3c185878902c2))))) (q (q (q (q (w 0x7fc0f982070de2 0xb9c3ab800b0fc2 0x3da0cec079036e 0x18c2be847f04ea) (w 0x22cc0d781b306a2 0xcaa13ac5010266 0x67c18e830b1232 0xa4c46642e79522)) (q (w 0x11b41d7891b0a9a 0xa4e4b182e308d6 0x1404118819f05ce 0x8c603c819d04ea) (w 0x8c403582d116c5 0x8c603c819d0a02 0xc740cf829301c1 0x2c3f084eb0982))) (q (q (w 0xb4456340e180f2 0x8c438780e100d6 0x14040ce8275016a 0x4cc15a40e180f2) (w 0x14ac50280370162 0xa0c2a683ad0186 0x29741a48a29050e 0x22bc1548a870596)) (q (w 0xb4c27d82410546 0x1c1201bc07901c2 0x35203ccb0715de 0x1bf2061c2a7050a) (w 0x1a7a070c213090e 0x78c4e1419d83b6 0x8c604f891e833f 0x265213ac37d0f0d)))) (q (q (q (w 0xa62142c33701f6 0x18342eb429383ea 0x139c39186530af2 0x16942eb42998572) (w 0xae42bb857b0a8e 0x6760ce86c08597 0x1b62173cb6b0df9 0xb9e17381d70396)) (q (w 0xc2638f81cb0c41 0x2ada185c1291119 0xff4494432b83c2 0xd464e489e0869f) (w 0x1a4207dc0fb1269 0x1a7a1cfc1df03ba 0xe865b286e103aa 0x17ec1cc873706e1))) (q (q (w 0xab454343a38c16 0x4360868196874b 0x238400b8a490945 0x137624a815088cf) (w 0x13de1dc83bb0865 0x287c19b812106d5 0x8a411282150432 0x13e61e684728433)) (q (w 0x2812076c0ed0665 0xf7c4b089f50436 0x1a42280c4090667 0x4c4495452183a6) (w 0x15760db84ec8a6b 0x1a4a2b8ca2b035d 0x1aca2bcc1cf03b2 0xf7425045218a42)))))))) (q (q (q (q (q (q (q (w 0x1a6c595876c87bb 0x7b427544a18ec6 0x158c1b485868afb 0x169649c89370a26) (w 0x24f22f6c9cf09d5 0xcec4a745f18922 0x1a243ad45fb8586 0x43a394c7730eda)) (q (w 0x43e0a881570622 0x1a4a290c5790a41 0x12ea2bcc1c7037a 0x2044482873782e2) (w 0x1d5e4a280368e87 0x2e7c3658b0f0e0d 0x1a161c586848f07 0x1b8436081b90df9))) (q (q (w 0x20ce0e186b2901f 0x2aea420c2c31159 0x70c3c7488986ba 0xf241e584da9133) (w 0x1f0e3e184e48793 0xe7c36581d90d51 0xb7e16f8a54873f 0x2d430188091675)) (q (w 0x22b628f892e913b 0xbda459c46909d9 0x98452a42f781e6 0x6f4419426186c6) (w 0x1efc22287d486c7 0x11a410184ec9067 0x234e1658298919b 0x23863df83ed0dc9)))) (q (q (q (w 0x1e5437481bd0e0d 0xb5415442e785ce 0x246616a846a920b 0x1e5248fc1051379) (w 0x2cba0cec39f033a 0x81c459492990be 0x209e41387989167 0x1b62495ca5d0169)) (q (w 0x203c1b186b5039e 0x203e12189d686c7 0x2eea11dc23b1681 0x7c4276492d84ee) (w 0x22c2234c469125f 0x1a5249ac0850586 0x1c3a49bc6d903a6 0x1be24b1c7e10396))) (q (q (w 0x1c0a4bdc7670396 0x2c724c5c7911162 0x15e449b49a99016 0x15c62b884a28af3) (w 0x24de2b4856b0ff1 0x273a4d8c5670ee1 0x291c55549b7930e 0xbac46849bd866e)) (q (w 0x9044fd83370672 0x8fe019823e9393 0x275e3f4899f09d1 0x1d3a1ecc51f07b1) (w 0x70434f474f86ba 0x2c40078a5893c3 0xa8c15381f30486 0x28a414384930522))))) (q (q (q (q (w 0x11b43a789391342 0x2cc41df854f1482 0x13ec2898ae114c6 0x6844088b0c8487) (w 0xa9e04281a4850f 0x151c2a2827d09e1 0x26040b187d689f7 0x4dc04e843d13c7)) (q (w 0x299c08b8961094e 0x27618e83df0da6 0x2743e4844513c5 0x299c37786d3022e) (w 0x7bc0fd82010fbe 0x2760db831d040e 0x258628682350a11 0x90c2a7883715e9))) (q (q (w 0x236c2f9851305a6 0x264c1698a630a4e 0xd742c3424387b2 0x148c53182d916da) (w 0x1fa41ec85130486 0x1f7a121c937063a 0xb660db81f3164e 0x149e47180970665)) (q (w 0x11640d381710f0d 0x151c2f7866b064e 0x143428987f30576 0x1f5c3aa82470a12) (w 0x21ac21e8a6707be 0x149c35688e300fa 0x91e3da8937063a 0x1ed412389db0665)))) (q (q (q (w 0x24341ef893715c2 0x14a4285424791c6 0x17ce1ef83e10072 0x17ce2f987b50a01) (w 0x17cc47180a5048d 0x44444f8972848f 0x91c3cd87eb094e 0x25c3aa8a670d5a)) (q (w 0x238c1ef89db014a 0x91e49b831d0be6 0x91c41bc90d0665 0x91e3da85f311c6) (w 0x17ce15c8b510bad 0xab415c899b0f35 0x236e18b8b6c913f 0x1f7c35685370ddd))) (q (q (w 0x264e0e581c7037a 0x6bc07c89910c69 0x250609189531282 0x24415c83210be5) (w 0xc9c3ac866a8643 0xaec193c5ef0a8e 0x1f2404886ad15b2 0x13b43ef45f3848e)) (q (w 0xc9a3acc43d088a 0x8043ac889f0122 0x143412387c90be6 0xd945a387f31342) (w 0x2f44cd4327926e 0x7ac42581571292 0x236a44fc3650246 0x2b844cd83ab05ae)))))) (q (q (q (q (q (w 0x24dc1b28583063a 0x299c19381b70fd2 0x2d1c5708297113e 0x252449b831d06ca) (w 0x227c5338327036e 0xd945a38ae1052e 0x236a193c31d126e 0x2b844cd83ab058a)) (q (w 0x24dc1b28583063a 0x2144ba87d6858b 0x2b643ef8a670dde 0x8140f581f70d5a) (w 0xc9c05a82c50402 0x1fa41b28b470fe6 0x24dc12387c9063a 0x12c05f81548403))) (q (q (w 0x264409181e11332 0x116444982a70e1a 0x253c33586610646 0x1ab456c82c31656) (w 0x8043cd82470f92 0x24dc5a387f3036e 0xb1626487d6817f 0x1a1c3fd83870b1d)) (q (w 0x1f7c1628a610c92 0x2fc0fa82030dde 0x8043cd82470f92 0x2d1c3f989ad036e) (w 0x146428685830ab2 0x234205fc9370b0e 0x172448b83250646 0x1e1c37788ab02c2)))) (q (q (q (w 0x1e1c41587d68647 0xc9e12387c9010a 0xf9c20884890b31 0x10bc216881509ca) (w 0x174c404862f0c8e 0x10745338085064e 0x7d40f087df0d5a 0xc743d987e703f2)) (q (w 0x4e412387c90ad2 0xc9e0db82010f36 0xf9e10083230f35 0x1834244c8ab0731) (w 0x111c16284e50ca6 0x7a40f686ad0fbe 0xc9c37783e70e1a 0x91c3e480bf0672))) (q (q (w 0x2fe0db82010f36 0x1e1a193c90b085d 0xfbc4264599935e 0x2c9c29984cf0b93) (w 0x2cac2a284e509ce 0x182c44988bf10a6 0xb0c2cc86030c12 0x8043cd87b30fce)) (q (w 0x111409184a707a6 0x1722426c2470f92 0x139c29984cf098e 0x214c2a3854509ca) (w 0x18243058893117e 0x1ecc3f385990c06 0x129c1e982010f36 0x91c3e484450246))))) (q (q (q (q (w 0xae411880b48b33 0x1e6c42686ad0b32 0xfda118c1230402 0x166627583f78922) (w 0x24e45a3831305f1 0x1f7c11887f30b93 0x1fa409189530b32 0xa92118c0bf126e)) (q (w 0x3e4141863500c6 0x33a141c1910332 0x3bc0a68635012a 0x63c32f8652854b) (w 0xa0c2608a2b09ca 0xb0c3568075054a 0x1434281894f055a 0x111405f83e70afe))) (q (q (w 0x8043cd8321016a 0x2db419c82470f92 0x1fa418e893706ce 0x299c49b85c90fe6) (w 0xa0e17c831d0462 0x12c31a82c7150d 0x99c077850316da 0xa0c0ab81530b0a)) (q (w 0x25fc05f87e905f2 0xc8405a84a707b6 0x24dc25185c90fe6 0x8c453382010f36) (w 0x3be12387c9063a 0xd7c0a983190b05 0x3be05f893701de 0x1a5c1cc88550fe5)))) (q (q (q (w 0x99e12387c9126e 0x99a141c4c70fad 0x1e6c19c828304ea 0x1bc0c842678402) (w 0x1e1c06e87d6854b 0x1fcc22280ef0222 0xc741188a67168e 0x24dc13382470f92)) (q (w 0xf344e7832281df 0x3bc3ef84eb09da 0x1ed43f4823114ce 0x8043cd8937063a) (w 0x18d2077c7fb017e 0x6cc0d780f900c6 0x14344a683968463 0xae42c1857f0672))) (q (q (w 0x2fe05f894084cf 0x3bc05f899314cd 0x1ed43f482010f36 0x1fa44db40bf863a) (w 0x201c21740ef8f6a 0x29a431784930403 0xa9c3f985d31272 0x10f43568085126a)) (q (w 0x3bc27584e903fa 0x91c3e487b50fd2 0x1b4c0e1833b022e 0x70c1918937017e) (w 0x1fea18cc0bf0da6 0x139440a84b10a0a 0x191c2a78b1f087a 0x144c15682b30c06))))))) (q (q (q (q (q (q (w 0x2d243f988b11012 0x1ecc3f383210122 0x91c3e489370e6a 0x1b4c0e1833b022e) (w 0xc8618c87df017e 0x158c1b485251465 0xf4449c8b470b4a 0xb54531854f0842)) (q (w 0x1ed43f485131232 0x2d405f8393126e 0xc8e18e8a670642 0x168402281010279) (w 0x12c430d85af103e 0x2054044808d095a 0x20242e18853107a 0x45c30186070c16))) (q (q (w 0xb0422281c30676 0x12b4258861a86bf 0xc0c06f88d486cf 0x20f409f8089011a) (w 0x139c32984590b8a 0x1fea1cbc1170cd2 0x9244d243db8702 0x12b425883690c32)) (q (w 0x298440a8313082e 0x214c2c3857f0a8a 0x1824305850d117e 0x70c1c9839d129e) (w 0xf6c58f4249888a 0xb0439a835f06ce 0xcec18c87df0492 0x91c3e480bf0da6)))) (q (q (q (w 0x1ecc18e89370ad2 0x268c3c3435f8fce 0x1b4c19d87fb07b7 0x14cc1f943e7817e) (w 0x24821c0c3810cfe 0x224c45f80250826 0xfce22286470c9a 0x104420b862b0049)) (q (w 0x196c28883f314c2 0x1fea1f9c4450c46 0xb042228b1f0702 0x1fcc12487350386) (w 0x1b4c19d83190fbe 0x15a412387c9017e 0x1f9c3d9831d126e 0x11406f813c8703))) (q (q (w 0x684044808d0b42 0x181c40485c3107a 0xfcc2d783810c06 0x45c39a84b106be) (w 0x1f7c12482c10386 0x2fc369833b0632 0x24dc2b482470f92 0x1fcc3f387b3063a)) (q (w 0x194c3068b1e81bf 0xb0406f84e7072e 0x1fcc2228249057a 0x1ecc3f380b70646) (w 0x1f242b489370e6a 0x1b4c0e1833b048e 0x299c18c87df017e 0xc4c1b440df863a))))) (q (q (q (q (w 0x24e45a3823b027b 0x174c317842f07a6 0x21449a82a70fe6 0x2d406f86ad083a) (w 0x70c18c87df0642 0x1f2449b83930676 0xc745338117048e 0x139206fc0bf0da6)) (q (w 0x1f2422382498506 0x80218cc7fb048e 0x1f7c4eb85c9087a 0x202431786470632) (w 0x2140e081a50ba6 0x45c12387c9126e 0x2db2100c0bf0da6 0x11941e8874f0a72))) (q (q (w 0xb8c4b5846b14c6 0x144c1ec82010d5a 0xc7449b87b50fd2 0x15c04686f48403) (w 0x12ec25e842f08fa 0x173c2e988970c5e 0x58c06d83d30d32 0x12443eb8137093e)) (q (w 0x13ac37784c1124e 0x81c44284830722 0x1ed43f4846f07a2 0x91c3e487350f66) (w 0x1e6c10080bf0da6 0x10f418e8a6701be 0x287440780d480af 0x1ab403e8091016a)))) (q (q (q (w 0x189c30f840485c7 0x131c25886150bb6 0x10b453084e7099e 0x20243178647085e) (w 0xc660e281a50ba6 0xc860fd8b5f0139 0x108c3ef831905c6 0xf3402b840d08c6)) (q (w 0x1f243d987e7087a 0x2fc3698117048e 0x1ab453382010fe6 0x1e6c18e893715c2) (w 0x263202bc7fb01be 0xeb2171c91b07f6 0x23bc1d3428f851e 0x2db41ae874f0b06))) (q (q (w 0x2fc3f482e3051e 0xa3e18e893715c2 0xd743a7874d0b05 0x1fa414782d716da) (w 0x1ab418e893715c2 0xc843ef428f8f36 0x1fec02b828f040e 0x37c3cd82010fe6)) (q (w 0x15e356831d14ce 0x2ec05c82bf00d9 0x187c1eb8001003e 0x104430d85db0b66) (w 0x29840bf84ad0962 0x1f9c3ef820b09ce 0x112405b86d30f66 0x129c55a895a803f)))))) (q (q (q (q (q (w 0x1a145b6406d893e 0x298416286ef10f2 0x8ec03687df003e 0x16dc05b89370fd2) (w 0xf4c21688090c8e 0x6942e9862f085e 0x2fc36981170382 0x1fcc02b8449010a)) (q (w 0x299c06f879b0402 0x7e12387c9063a 0xaec2f989611641 0x10bc1e9801f0eaa) (w 0x7040d285d30c5e 0x15c05b80850892 0x37c3cd82010fe6 0x299c08b82470f92))) (q (q (w 0x7e05f86d3063a 0x1f24329828314c1 0xcec1ed4057848e 0x18d2036c0bf0da6) (w 0x2ac40d981310256 0x123c31b40b983ca 0x3942c781810b42 0x1e1c25d837f0ce6)) (q (w 0x56c31a804f0fae 0x6cc0d881310256 0x37e00f87350f66 0xc7c2d083670281) (w 0x271433980ff0a66 0x19cc19284d506fe 0x1fc3eb878701cb 0x1a1c06f809d0d5a)))) (q (q (q (w 0x1394323864910be 0x1e6c05c86ef09aa 0x17142e585a900da 0x1ecc3f380570c1a) (w 0x7c05f86d30e6a 0x91c3e4844500fa 0x21cc0618b6c80af 0x1e6c50e8ae103de)) (q (w 0x1394329860d00da 0x23c35680b50506 0x1fa402b801b0102 0x7c05f831d126e) (w 0x91c3e4844500fa 0x1fe2fd879a80af 0x13b202bc0570ff5 0x1fc0f988cf09f2))) (q (q (w 0x2dc2248a7f0a1a 0x1b4c12387c90fd2 0x1f7c29f801f017e 0x14ba03fc93700ae) (w 0x99c034879b08ae 0x1d543c3837f0362 0x13fc21583fd046e 0x127c31a83d30a06)) (q (w 0x273c248812b0dde 0x296c1c8899d092e 0x1d6427684eb0ff6 0x1fc35681f108d2) (w 0x1fa402b87df1322 0x91c3e489370f6a 0x15e03e853f003e 0x287406f808f0ea9))))) (q (q (q (w 0x1843eb80d5099a 0x6c4098812b0c6a 0x2e40f786ef0366 0x1fec036879b15c2) (w 0x2fc12387c9126e 0x172c306807d003e 0x1a1c44b86310b52 0x1b635680570c5a)) (q (w 0x172c16c84cd01bd 0x224c32386870b52 0x2e437787fb0102 0x1b4420879b00fa) (w 0x2fc36986310c1a 0x7c02b862d112e 0x15e3eb82470f92 0x1f5c26484eb0fbd))) (q (q (w 0x24c067406d8982 0x2db431a807105ae 0xe44026874f0256 0x9844c383d108e6) (w 0x1fa446784ed1322 0x2fc123831d0f6a 0x19b2026c937003e 0x40c2b0847d0c66)) (q (w 0x6042c780ff05da 0xdfc0b3867307da 0x217c34387fb0f0e 0x191c32485cb0b52) (w 0x1343ef8a610ca6 0x91c3e485690fae 0x1b429f80bf0da6 0xdb)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,106115153797167),(8,9150512881256066572303),(10,11142657661718971670542),(12,657604719695413264),(15,10604134455),(17,91284746309640615218200616),(18,12323893258702270578760),(21,114910240563337),(23,109962371203209),(26,101167351849095),(27,16644579511),(30,616568195125877223662843969680),(38,8855450571410353569847),(40,5050797891476955664193281356775438),(41,34155991763778151293124625),(43,513472483618455567),(53,1085473624679514269),(54,58336574267981928354545693),(60,86871888060443),(61,544755278406032920444406988938),(90,1425454),(92,869282149794168946),(95,10268590135),(106,435805674616520401644369838214),(110,309514329630138465305336471574),(112,864778000075071521),(114,10491712741873227663538000956057837570539463867571353350193102716860973062),(115,127242468005662085500534803),(116,8154330176473512747144),(117,932341339932188702),(118,64079857665644473118539925),(119,123709890470002),(123,824250002012627091),(125,116010826260627),(126,11585118260681968443421),(127,703177750965524787600633831443),(133,10552240204141474078742),(134,4462655056206179551408873255616652),(135,64078972100324597892792456),(158,9039769388963176186008),(174,123615100178952994481725446),(175,1012654900665982928595003260938),(178,927828394320977935),(180,117570471193471488694116358),(187,10604478619),(188,8412728724089973891266),(195,121508115734677),(206,1008911879848984609),(207,6752224489640446550161),(213,5866771764703841624203),(263,1324087979945549830),(265,864774697848676383),(266,873790146729820294),(267,873792345753075846),(268,614076899472173896322188918918),(269,124804368777350),(273,14905419600110310195234),(274,873791246241448070),(275,873793445264703622),(276,873797843311214726),(278,101167352111273),(280,7785246662467051896946),(281,14508844018487257410519054),(283,96218408804491),(284,824254950418817166),(287,824254950485975175),(289,1085473623739613239),(291,13892468791),(292,12987070840523618648096),(294,1621361843598065703),(296,16616688727486171559200521059907477510),(300,12081062034),(301,1017922379652120710),(304,136902151053472),(308,70124486732194071539032209),(311,1342104577746755594),(314,68727127679037),(319,136347495702621),(320,1026919682966642856),(321,68727127941213),(322,116010759012502),(323,10552240221733660123158),(328,1085495066498539680),(329,56825306493165181198278795),(332,299615645240530850851462701088),(338,66496823744058005491163275),(339,10551893412126692392977),(344,16644964464),(346,12282282134),(357,36574175408367542557073440),(360,869295345544462493),(366,869295344739156113),(367,1121528811319795872),(370,7084382987553988771984),(371,1008911880251736097),(375,11585073225236054728730),(377,33853944681719847509622818),(379,12416606359),(380,16443400372),(382,2040037),(384,114859759342597481028821024),(386,517249969341432039186687935647780430217282),(388,58034269170230913495998497),(389,7637776301465502171283),(391,103916131229846),(394,2535585954170733696622377113436174),(397,12987016787981637378080),(403,1504246261308645390),(404,113812742217867),(405,824246153520562329),(409,113812473725062),(414,96718529974000387191210001),(423,113812741693515),(424,29231426707906249435325580566021436396928479019040),(433,864778000343957537),(435,123314123386405014953541657),(456,8412728722437417648273),(463,1008889889078911009),(464,864776900026572833),(465,1059731987518848873676346228762),(466,96218408640561),(479,1900739),(482,297140067504077441804152619062),(483,6752292045284460068998),(484,15034196169),(486,16711819465),(491,179225227747334),(493,11806479219804059664416),(494,115462211027079),(496,13892763783),(497,788217906391629969),(498,1932159145617358880),(499,1441214557283868704),(502,12765583798204147130397),(506,1008911880251637793),(507,8412728729037910048918),(513,1026944423119028381),(517,114912791191690),(522,68917073743775511530963089),(526,927820695726727249),(531,57491443542417847953778846112267059206),(539,55501070103245936139949264476014116878),(544,13577366650333038239821),(550,1121502422772408501),(554,8412670175645416308881),(556,3547423),(560,8892357587952331268290),(563,1026934528185385107),(572,616566981956874076480680189984),(575,100615381467274),(576,14228807826),(579,711652310518341665),(580,11806618831392508149792),(581,13893034137),(592,911196412064095052748571549750),(594,128107198865558),(596,12081062038),(622,7859263322892843270280),(632,36271648728982117673140258),(633,37480722217142522764345388),(634,702645112404189215),(635,13960339651),(636,9187559527530716823696),(637,61146921975057198405520127935715278882),(638,1080969473349263407),(640,113813078163590),(647,7627077364375599745621268613234728),(648,1621361843598065704),(650,136902688039065),(656,702645114417717281),(659,932356186560405638),(662,111612242813070),(666,87971601719431),(667,8412728714190879137937),(670,131957301805228),(672,5050629510475226618364532559044640),(676,1445708812606111776),(680,4612203982417885093917),(685,2398346971400487747601),(686,15101198369),(690,16443138194),(694,213863065600054),(696,121506773590166),(698,37783396411922745173442592),(700,711654512695713825),(702,123709823377561),(708,1121520015226888345),(712,136905372442797),(713,14351864145614343323654),(714,37783212016548400826384464),(715,163424406938721689829441093638),(716,1026944424259879062),(717,12013715603),(718,14315123789751604543522),(719,14942159955973048975366),(720,15089733908562725388294),(721,15089887040847405711394),(722,75264524619584820789821592),(723,1292559484488826894),(724,3547451),(725,1292601819780579388),(728,7158165463547197513866),(732,3547409),(733,14499591230488700059682),(734,10293733599277256081474),(735,98967590600818),(737,3449113),(738,3547417),(739,3416349),(740,16712081619),(741,3547421),(742,3023135),(746,14315123807345938333762),(747,11806425149669892284448),(748,14647165183078376472610),(749,14499591248083033849922),(750,219910379552822),(751,222109402808374),(752,720663361889706131),(753,3186983),(754,3350823),(755,3186987),(756,3383599),(757,3481903),(758,8412728717491897106589),(759,34155991687194967395319822),(760,14832804047),(763,3383611),(764,3416379),(766,34156139337730741036646417),(767,3350845),(768,80273610948675),(774,3547457),(775,3187015),(776,869291496448450713),(777,224308426063926),(779,3285319),(780,14942313105852063088706),(781,15052993570294320398402),(782,101167351906343),(784,711649014735487006),(786,1121523863517569184),(788,23576857725373137717116934),(791,3481935),(794,80273610948722),(797,87971601793177),(798,1228883),(799,10551893412126692425745),(800,3514715),(802,1080944184179867760),(805,824246703410618513),(807,279807093454708262015361998880),(808,1116972981198831736),(818,34458075586179676921987090),(819,1292566082363998234),(820,29319698112917294823981078),(823,1085495067505270953),(824,123709018071193),(825,11585118278274758623261),(826,1026919683100868776),(827,11806208973589243494429),(828,23879015370781403396653070),(829,1292583126337929242),(830,3449209),(831,123315045737123898500644930),(832,8117288055794293702795),(833,106114483200145),(835,3416445),(836,309519165813032273038830600224),(837,14020088509750865256508),(838,1945623766286172220),(839,1504311682318065678),(860,684627416971264024),(870,7158165463546794860682),(877,1945599024791339022),(883,824246703410520199),(889,1121524412534620214),(891,940939013525403965817992208413),(905,16711606441),(907,819735405792378934),(909,80273610948666),(911,864771402066083904),(913,34155991763778153507848224),(914,10470252679),(915,136355548913776),(916,594266228819058088618557308960),(918,1121502422369722519),(919,1008886590141939808),(921,87971601760271),(923,12765561280206010277919),(925,824246703410585742),(927,8412584596254762442891),(928,14295490707),(929,27808651527885493341773846),(932,13577925135720098955312),(933,12765561280206010277917),(935,136903493427381),(936,1657452763560935472),(937,13960339591),(939,16376144055),(961,1008893188151312417),(982,9039931532844889342146),(984,1695945),(990,80273610948732),(993,240188175867049786649616719886),(994,927840490828922958),(1001,136349106462736),(1013,2007247),(1016,16644177936),(1023,8264925050529462878257),(1024,1639378441399271468),(1025,1116998273120706712),(1026,12322934001327489499206),(1028,3383583),(1029,2629919),(1030,1292568831210160160),(1032,10551947470165694996502),(1033,1292568830941724704),(1034,12986944725439260139551),(1035,29319698112917294823981070),(1036,1026919682631073959),(1037,4612208486017445355549),(1038,16644292638),(1039,123616834470152191827386402),(1040,132506252443855),(1041,1080949679992873053),(1042,1292559484488859662),(1043,8855301932278463569979),(1044,1253511),(1045,10551947470165694996494),(1046,8892199938323725557814),(1047,1013423728900579470),(1048,1013406134097330321),(1049,1080977166776877137),(1050,100615985512590),(1051,113812473766026),(1052,14027399318),(1053,824246703410528401),(1055,19647258443765338347929626),(1057,127558516924591),(1058,19647258394216945615552526),(1059,1715924790516776992),(1060,132506252337312),(1061,106113543643278),(1063,123705729695897),(1064,720663361822556296),(1065,3514721),(1067,309514329630138468605683433504),(1068,132506252288160),(1069,1292586425543950368),(1070,1121502422705299616),(1071,3383643),(1072,2892123),(1073,11621863147636018077725),(1074,2580767),(1075,132505111232621),(1076,869295895233167516),(1077,13960339658),(1078,932356186829086879),(1079,29319845722916825407553568),(1080,19647110820272602746191886),(1081,106115020226720),(1082,7708172398804647232075067671666717),(1083,3547439),(1084,869290946961080477),(1085,100617260753046),(1086,3514655),(1087,9150593972441799458873),(1088,2434136757675242939008448914014232),(1089,114363102478351),(1090,1080987619922919581),(1091,1589797059895279630),(1092,1121502422235340957),(1093,1597590),(1094,932341340804694166),(1095,16644571200),(1096,19647258394225192422604814),(1097,3383631),(1098,29319698112943135964528654),(1099,3416411),(1100,878307482668359705),(1101,2744607),(1102,97022716900882642953830431),(1104,62871780463815627174445190),(1105,927820695726317583),(1106,127556637876399),(1107,100617059385486),(1108,85766269542459),(1109,85769557909565),(1110,136905372393641),(1111,1597606),(1112,19647110820264355939139598),(1113,123708548587665),(1114,1080959577744744497),(1115,14508844000472858901004302),(1116,14295416979),(1117,869298093987979421),(1118,16711983288),(1119,3481969),(1120,1914091971019407408),(1121,15033663581),(1122,131957301846188),(1123,1080987070167130256),(1124,11806208971939372072977),(1125,1085495068646047889),(1126,123708548259985),(1127,123708817023135),(1129,36574175444396339576037408),(1131,936862532081139847),(1132,87421308977176),(1134,1080943079768596527),(1135,16712106089),(1136,104579684157838665634660411),(1137,13893189774),(1138,7084252354570109820987),(1139,11208409223),(1140,116008946983050),(1141,87421711687819),(1142,136904768782548),(1144,16711614569),(1145,19647258430245742634549270),(1146,1085491219147604166),(1147,16712007892),(1148,1121523862846480534),(1149,15101173920),(1150,1013416029701955726),(1151,1013397337668722827),(1152,12987016787981636993041),(1153,136902151168105),(1154,1085463728604979342),(1155,136904768495799),(1156,11806479192865420607517),(1158,1171591),(1159,123708011520153),(1160,136905372598448),(1161,869298094524833945),(1162,27808651491856696322809878),(1163,10551803340134145040406),(1166,14094557334),(1167,720662262310920328),(1168,13577312604388730871887),(1169,15200626080674470035473),(1170,4612122915974116999197),(1172,12802549347244810297376),(1173,873799495061995566),(1174,1022417732472496279),(1175,123709018071185),(1176,34155991763780352463994912),(1177,15906644173),(1179,2031671),(1180,16712106225),(1181,12765709898993713274909),(1182,1720527),(1183,136905372827856),(1185,24181431293125797785845777),(1186,136905573802167),(1187,123705729687694),(1188,72542670448848202592682128),(1189,16443416783),(1191,34155991687204313848217632),(1192,29319808829428677921341469),(1193,14094164121),(1194,2744641),(1195,1499271),(1196,11806461196059701379097),(1198,1736902),(1199,1558361475721682970),(1201,9150593953745940783137),(1202,13289054361),(1203,1646742),(1204,85765799534619),(1205,1085495067505336465),(1206,720663361889706126),(1207,8296332496021207130562548075782162),(1208,16644243480),(1209,2398328957001978265617),(1210,3579078221848289452046),(1211,1121502422705299632),(1212,1008923428546789520),(1213,8264961087019841667105),(1214,1117024664151195814),(1215,1228935),(1216,29319845686869884500394006),(1217,702640713217318928),(1218,1712329),(1219,201),(1220,1950091627960090650),(1221,4178651795082777512440015679045646),(1223,1855584755664781344),(1224,1302663),(1226,100616455241874),(1227,12282224775),(1228,12323141198251194712143),(1229,1121502421899804825),(1230,136904768782557),(1231,136905372762333),(1233,11806479192865622130720),(1235,128105454166166),(1236,10588940040805330313248),(1237,16711606425),(1238,16711491737),(1239,11806479192865622065184),(1240,136351656599606),(1241,100067437764751),(1242,309504656636945369757439410190),(1243,1026944424931246237),(1244,116009685147786),(1245,6715331001493094449206),(1246,58639654561377445085495434),(1247,8412728728488221728962),(1248,1860030631871299598),(1249,824246703410593939),(1251,123615100291544634567647238),(1252,453138950417373309717425946650),(1253,117269494144196338226946082),(1254,136349643333656),(1255,8412728729037172129949),(1256,8412728721890346549405),(1257,122105197422654854925770786),(1258,819754099772031030),(1260,1013416029702013070),(1261,932356186829086859),(1262,1013397337870123150),(1263,1589821252104241226),(1264,7084198277837396107289),(1266,7121294492848293650486),(1267,10067501191),(1268,87971601760391),(1269,869295894964723857),(1270,869296444452053046),(1271,10551947455322220896270),(1272,1008893188419747873),(1273,1360178899908419598),(1275,873796744135131270),(1276,16616688737389691836617105506075492358),(1277,101167352111254),(1278,11806208973588706598929),(1279,67707557569739948162424879),(1280,87971601817747),(1281,5866749245605387747352),(1282,15168299174),(1284,15369437304),(1285,1695894),(1286,15570952358),(1287,136905372745894),(1288,68917073748277462763585693),(1289,122408351372412926619615298),(1290,13577312602188029493265),(1291,716156463526002742),(1292,927828395126538267),(1293,7600923336362504347663),(1294,797233348962942992),(1295,7158165463545855164550),(1296,7121253957703337918578),(1297,564559297937638673671957897362),(1298,37783211921949165929889821),(1299,788217906391597191),(1300,8412526042313250930856),(1301,14832787611),(1302,810742502202261534),(1303,864790096045736000),(1304,7084337941660231131200),(1305,101716571013289),(1306,87421443252359),(1307,1080977169931051089),(1309,10552249264674559639599),(1313,101167352119471),(1314,824246152782233734),(1315,100617260753031),(1317,136905573851303),(1318,824246152782291087),(1319,510083890325488161882828259462),(1322,1121502421899878560),(1323,123709286514844),(1325,8412728724089973784721),(1326,873799495061995695),(1328,12987016787981905813536),(1329,136905372827824),(1330,100066162270238),(1331,12215107614),(1332,8892357587952868163778),(1333,8892357580805304238225),(1334,74055119180119577168830658),(1335,86867928915998),(1336,1013423729169260689),(1337,1121502422369714342),(1341,15680241426590918377489),(1342,1080981022584717456),(1343,75264487753126519686938768),(1344,136902151168150),(1345,1103483076057931942),(1346,10403102867),(1347,96768768655499),(1348,101167352152230),(1349,941344690761965702),(1351,8892344068353730928655),(1353,8855364996965891448886),(1354,7121262966551994310710),(1355,7600878300365559554063),(1356,8412728714191080497297),(1357,16644685902),(1361,824246703410618515),(1362,4624867290104531573915252033724550),(1363,7084252339176946802713),(1366,7121168378859754864656),(1367,828762947488833683),(1369,788217906391654539),(1370,8855450582408893153424),(1372,673463562802440916150167601159),(1374,136905574195384),(1375,8265069165717538734161),(1378,824245603361079320),(1380,101167352111263),(1381,13087727775),(1382,62266173752288553118916752),(1383,96768768712870),(1385,124806650757288),(1387,8412526040113757872262),(1388,927820695726858321),(1389,101167352135827),(1390,101167352135855),(1392,16711688361),(1394,1013416031379914905),(1395,1121521114201645228),(1398,1026919682631098536),(1399,85765866643483),(1400,10552240204141474078734),(1401,195),(1404,12214755418),(1405,123157517066336),(1407,2031798),(1409,136354475171936),(1411,711654509138894875),(1412,16643940442),(1413,2031706),(1416,100616052662414),(1418,16643940410),(1422,11806425149670160719904),(1424,23878056036510077672480790),(1426,1288112508703596570),(1427,106390084321065885076029457),(1428,20771215915288153484462596383238602758),(1429,13577312602188029632529),(1430,106115020071065),(1433,1418650926796947470),(1434,8412728724088966873233),(1435,13577312602189237706800),(1436,103916131229862),(1437,86441553765684210439553055),(1439,123709823328401),(1442,833262149673730190),(1443,16712081592),(1444,10551893420373096783894),(1445,7600923328665922953231),(1446,79171347521552),(1447,8265136755452319170704),(1449,1080949679992610877),(1450,1080949679992332315),(1453,100616455241785),(1454,6491118844266153468700924303376398),(1456,819705163584626715),(1460,7859141725703172726920),(1462,1026920782679605416),(1463,10551803340134145040398),(1467,8782877617357913024862267493269518),(1470,1080963428250927248),(1471,927828388549615631),(1472,8855364976073895190575),(1475,1121502421430018193),(1484,15570616391),(1489,103916198355110),(1490,465519862336850895076083253388),(1491,6789212565475876470904),(1492,8321753115),(1499,8117414155483744403483),(1500,10552186154348875866134),(1501,124806851911818),(1502,136905372475575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400953,get4 s2400953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c03fc68f0a11 0x2c9c49886470a1a 0x1f5c02687df098e 0x2b6445d82bb1366) (w 0x1a0c1c687550d5a 0x1fec5708b6d10f2 0x91c3e4831d0fd2 0x222405c80570a7e)) (q (w 0x24dc00f806d0dde 0x12141ea866480db 0xfb4072858f01fe 0xffc3fd878706fe) (w 0x1a1c217842d0802 0x172c2d4889310be 0x194c32386490b8a 0x1ecc3f384c914c2))) (q (q (w 0x2fc36987c90e6a 0x1ab40f286ef00ae 0x1f7c12381ef15b2 0x1f5c00f806d03e6) (w 0x111449787de80af 0x1b63e4843d15b2 0x23fc156806101a9 0x146c31a894f0126)) (q (w 0xe444ce812b0a1a 0x1fa40f884ed09d6 0x1e6c19d824700da 0x264405f86d300ae) (w 0x29fa040c01f126e 0x1ab4161894f0a1a 0xcec29f87e90102 0x2fc36980570f36)))) (q (q (q (w 0x24dc123801f00da 0x298426387fa8103 0x1f5c3e4860b10a6 0x20604087df048e) (w 0x20402b83e70f35 0x20607784ea80af 0x73c3ef809d8dde 0x13205cc1b703ba)) (q (w 0x2e43cd81b70a7e 0x13605f86d300ae 0x22245c3868316d9 0x76c0e886ad0dde) (w 0x2e43cd804d0fbe 0xc7449b87e900ae 0x13600f80bf0da6 0x1343f98243003d))) (q (q (w 0x131c23c878680af 0x77449b804d0fe6 0x2fc36980570f36 0x298a02bc7d70ff6) (w 0xda42d2825d0a46 0x267c47684eb03e6 0x1f7c49c8b470626 0x1343f9851300ae)) (q (w 0xc7449b80bf003e 0x8d45cc401f8fd2 0x224c026c29d085e 0x7641ce86030bd2) (w 0x10f43aa86ad1146 0x24fc15682c905b6 0x1b4c3e4853914c6 0xc4c1ac85bf1042))))) (q (q (q (q (w 0x22b44cf879b0672 0x1fa45de85871272 0x15e289801f0ede 0x2e6415880b1345) (w 0x8240bc84931289 0x19c04b812710d6 0xf7c49e8837094e 0x7c3b787b50fd2)) (q (w 0x1fac4a28208817f 0x282c21c812708ba 0x2fc00f876f07be 0x1fa43d889d0817f) (w 0x14344a740c38f6a 0x160c2bf80df8672 0x10f40bc893d0926 0x1e6c35682c30186))) (q (q (w 0x6dc05f81ff03fa 0x15c3f987b50fd2 0x13b42f88178817f 0x1ed43f480bf09d6) (w 0xce4156892a817f 0xab415d892a8187 0x2e8c4f9875481cb 0xd4c3da897714ba)) (q (w 0xe6207fc01f0ede 0x30e1cd8b1d0186 0x9f412582ff1101 0x150c14e839b073a) (w 0x202445f85eb0c06 0x272081c2b90ba6 0x1bba04ec1b7037a 0xe440778111136a)))) (q (q (q (w 0x13ac47d87fb09f2 0x1f2404887e909da 0x15c3f982b9017e 0x168a08bc70d013a) (w 0x22c417f83830686 0x1741194141908a 0x5742d083d30cf2 0x44408a8113094e)) (q (w 0x28ea02ec0910282 0x80c2c3850d0206 0x1bbc02e86d306b2 0x1cd43d987e701de) (w 0x2fc3e480910ede 0x184c02b87f30572 0x1c3404e801f0ade 0x3b40aa40ef822e))) (q (q (w 0x129c0258a7d0a06 0x49c1ac82030b0e 0x1bbc02e86d30a2a 0x1f2439a87b30fce) (w 0x15c3f982b9017e 0x1c4c4ab856f0c26 0x1c3404e801f0ede 0x12e07784e9022e)) (q (w 0x168c01182790735 0xcfc1a1860d10ee 0xae4595894f0cd6 0xf4c4b740238bca) (w 0x4440898893094e 0xce41ce89730c06 0x1ab4011850d0b0e 0x12c0fc81fd0da6)))))) (q (q (q (q (q (w 0x45c07784e9087a 0x1f9c15c8613013a 0x15bc00f87350f66 0x1f2438680570fe6) (w 0x4441534023817e 0xce422c89fb0097 0x1434595894f0cd6 0x1fa43568ad914fe)) (q (w 0x15c3f9801f0ede 0x2d405f87c90e1a 0x4b42b2405d8046 0x9044fd8583065e) (w 0x26f4096859a813b 0x1ed454382a30c6a 0x16fa076c01f0ede 0x17404e82c7069a))) (q (q (w 0x255c38980ed055a 0x1dbc01180b50482 0x2a0c2c1405d803e 0xb1c2df40ed869a) (w 0xd644d68a5d01da 0x70c0e386d30d5a 0x8c05a824100ba 0x1c3400f876f0f6a)) (q (w 0x143453d85d28047 0x2140e08581034a 0x4441568a1d061a 0x27ec52e8a8914e6) (w 0x1e6c1a987b50482 0x248a02ec01f0ede 0x3fc2c085e90a1a 0x2dc0728b7d007a)))) (q (q (q (w 0x1dbc1a987f30f6a 0x13d4590403d803e 0xab411a830f0222 0x21741d782d11672) (w 0xd4c01e86ad040e 0x1b4c02e87550122 0x7c3b7879b0b12 0x1f2402b87f30046)) (q (w 0x16fa01ec70d017e 0xb7442e83af0512 0xcd2077c353040e 0x19ac11a84590096) (w 0x240c0488a150bde 0x2b6407281c10097 0x1d5401e80ef0d5a 0x16241a986d300ba))) (q (q (w 0x1dbc3da80230f36 0x1c3402b87f3003e 0x253a011c0bf0f92 0xf6286850316b6) (w 0x29fa02ec9c10c05 0x1e6c35682c3007a 0x6dc0f981f100da 0x129c251859907be)) (q (w 0x15c3f987e90266 0x8e011801f0ede 0xd644a781d90da5 0xb0c00f876f0672) (w 0x1d5445185ee807b 0xf419a89fb046a 0x1ab400f876f0586 0x228c14e403d95b2))))) (q (q (q (q (w 0x1dbc11a82410eaa 0x228c03f4057803e 0x2cac28680570f92 0x18242f48893117e) (w 0xb0c56c87c90c06 0x4cc505406d8d5a 0x3be00f876f017f 0x3fe28385230a95)) (q (w 0x2d4519852b1085 0x97407f87f300da 0x3bc01b879b04ca 0x1dbc0118133066a) (w 0x15c42754103803e 0x1ccc448411783da 0x90402b875503e2 0x4cc01b879b046a))) (q (q (w 0x3bc011801f0ede 0x7c407b883a81df 0xc1c081836a8283 0x3bc19b8141066a) (w 0xd141ce86030bd2 0x1e6c09981170da6 0x1fe400f876f006e 0x5cc52640ef8046)) (q (w 0x6cc0d786ad0dde 0x3bc0db81d9039e 0xdc3cd81170da6 0x8c00f876f0266) (w 0xc1c28b8a2881df 0x45c19b80ff1006 0x1fcc05a82411592 0x1e6c3f482c3056e)))) (q (q (q (w 0x7c3b78133006e 0x128a07fc2ad0046 0x1ab40f886e70462 0x7c3b7813301fe) (w 0x20ec55188aa81ff 0x9041e3410383e2 0x18d207bc00901ee 0x6bc03180f713ce)) (q (w 0x3bc08181330366 0x8c01b879b01fe 0x22aa07bc01f0ede 0x3fc07780f703ce) (w 0x1dbc01180370f36 0x21f41d140ef803e 0xf7c0b087c90c7e 0x49c25386ef1156))) (q (q (w 0xdc3cd81c703f2 0x1c3400f876f0046 0x1fea07bc78701de 0x71c40486031346) (w 0xd143c380ef0e1a 0x1dbc01b879b0da6 0x3fe01187f9003e 0x24741b580b11689)) (q (w 0xa141838009001e 0x9044fd8337132a 0x180c2f480148207 0x1d5404182b71192) (w 0x3bc38681c70206 0xdc3cd86d3068a 0x1fc43fc801f0ede 0x20443eb40158046))))))) (q (q (q (q (q (q (w 0x3fc00a81038222 0x1fc40e3878701ee 0x1dbc01180370f36 0x3de077870d003e) (w 0x49c27583f70945 0x540818786822f 0x1e6c3f881c701fe 0x7c3b78023006e)) (q (w 0x3dc08b80ef0e1a 0x5600f876f0fd2 0x1dbc3f48203022d 0x1fca07bc015003e) (w 0x21c415682b91196 0xf7c28187c90122 0x3bc38681c3002a 0x1fe401b879b068a))) (q (q (w 0x8c1208755046a 0x129c07fc01f0ede 0x1f22081c0f70da6 0x50604881179416) (w 0x1f4048882f0f91 0x13b40fe88aa82ab 0x1fcc301846d0732 0x21c40d282b91012)) (q (w 0x3fc081811102aa 0x5411a82410eaa 0xd14077870d0386 0xdc3cd80f70da6) (w 0x8c3fc801f0ede 0x20244f787d681ff 0x70c37784890c06 0x1e6c1a280ef0e1a)))) (q (q (q (w 0x1fe400f876f006e 0x7f404041038046 0x3dc36980150206 0x224c19381a48103) (w 0x1f404040f79012 0x5541ef87c88207 0xbd44de41558122 0x16fc13b8bbb08fe)) (q (w 0xaa416a82c712fa 0x55405a8239114e 0x1ed407f81030102 0x1c34011801f0ede) (w 0x22e200ac01501de 0xae43cd4081825a 0x1f7c00f876f0016 0x105c2a240ef802a))) (q (q (w 0x112c323866109ca 0x9c071811881ff 0x40e0d2829d0346 0x4e425a856d0c71) (w 0xf8209cc56f003e 0x5043864155826a 0x1ecc4e386128283 0x4440d0808b0e6a)) (q (w 0x1dbc005879b0396 0x1e1c00a87df003e 0x1c342b788090282 0x9f447885428283) (w 0xce419f83430446 0x3fc2eb8b1d0c32 0x1ecc3f386030cc2 0x1dbc005879b0e6a))))) (q (q (q (q (w 0x3fe00a87df003e 0x1824126844b1181 0x164c1ce86550baa 0x44c08a813b00b2) (w 0x69414e81a30536 0x3fc40485e90282 0x1f9c2b781390da6 0x1e6c0e587350f66)) (q (w 0x1c3400f876f0016 0x1f2209cc0150fbe 0x12cc22286d30916 0x72c09c87f90596) (w 0x7c3b7800b0f36 0x4e600a87df0e1a 0x40c07b840f0b79 0xf7c3e480910862))) (q (q (w 0x20242f4889307a6 0xe740938603094e 0x1fe4259857b0da6 0x1e6c0e587b30fce) (w 0x1c3400f876f0016 0x1eb2081c0150fbe 0x5062c385830a3a 0x131425c840f09c9)) (q (w 0x182c42f88530fae 0x50419c839d0c06 0x72c3da87e9081a 0x7c3b7800b0f36) (w 0x128c23b80150fbe 0x606048842e82bb 0x15bc386815d0789 0x7c09c87f30206)))) (q (q (q (w 0x24420aec7e70f66 0x24416d87c908be 0x25cc45885bf0d5a 0x1e6c0e58339069a) (w 0x1f7c00f876f0016 0x5745a38111002a 0x1fcc08188ad0e1a 0x40e00f876f0272)) (q (w 0x4e621f84c509c9 0x57625182410509 0x4440f6c01f0ede 0x543ef81cb034a) (w 0x27ec05a42018e1a 0xd4c00a87df0016 0x2972101c01f0ede 0x2c05a87b51442))) (q (q (w 0x4b41a980150fbe 0x80e00f876f0406 0x2d4101824101d9 0x1e6c00a87df0016) (w 0x1e6a101c01f0ede 0x80c00f876f006e 0x4d409686348407 0x8ce00f876f0417)) (q (w 0x90419780ed04b1 0x7c3b78233001e 0x8ce00f876f13f6 0x7c3b7820b066d) (w 0x229c3b742398482 0x9c4453423b803e 0x8cc1ab834d0b7e 0x2e92121c01f0ede)))))) (q (q (q (q (q (w 0x24241cc86ef06ea 0x543ef86d303ba 0x12c459442478406 0x139c2728113022a) (w 0x182c4048853054e 0x107438682470c06 0x28c356820d0f92 0x254053806300be)) (q (w 0x1f9c007804f0486 0xce41c987350f66 0xd6436981dd069a 0x1f7c00f876f0466) (w 0x13e3fd8203002a 0x19fc121c1130b41 0x68c0d2805b0962 0x1c3421684e709ca))) (q (q (w 0x2a404d87c9083a 0x1ecc3f3801b0156 0x543ef81dd0e6a 0x224c404807d0406) (w 0x6e30588530c06 0x180c40482010405 0x10744cc409b80fa 0x26c18581290f92)) (q (w 0x543ef801f0ede 0x2a631a86031126 0x10b433f805b0b41 0x219c18240ab89ca) (w 0x1384222843f0fe6 0x1f9c25880ab087a 0x7742b787350f66 0x1dbc11983590da6)))) (q (q (q (w 0x80c00a87df003e 0x284c2ef40ab8ff6 0x2ac40a84e30886 0x1c340d181a5022a) (w 0x28404f82c70f92 0x16fc2b787b30fce 0x1f7c0ee8357069a 0x202403e8203002a)) (q (w 0x181434386031126 0x18d406d860b10a6 0xd6436987fb0036 0x13c00f876f0466) (w 0x107446184e4813f 0x26c05480ad02e6 0x214c00d8635013e 0xd6436981dd0c16))) (q (q (w 0x1f7c00f876f0466 0x13c3fd8203002a 0x1b4c0ee833907b6 0x7c3b7823306b2) (w 0x1fec10180150fbe 0xbac11c401b8476 0x268c30185f706de 0x6c135878706fa)) (q (w 0x77419c87fb009e 0x1dbc11983590da6 0x80c00a87df003e 0x13e12e822c8037) (w 0x38436983451161 0x2b2408881270e1a 0xe4c00a87df13f6 0x229c03e87f90406))))) (q (q (q (q (w 0x6c12082a3055a 0x22c204dc01f0ede 0x4cc093870d01c2 0x1f7c00f876f0222) (w 0x27e1018393002a 0x182c2bb885309cd 0x77c228839d129e 0xb2416387f30d5a)) (q (w 0xcdc12e83070b7e 0xab404d8339013e 0x1f7c45382a300fa 0x9043fc8203002a) (w 0x6e00f876f0036 0x6c0f682770415 0x69200dc01f0ede 0x2af204dc083104a))) (q (q (w 0x1b4a050c34d1506 0x72c0ee870d0242 0x543ef801f0ede 0x4cc38640a98406) (w 0x238a055c01f0ede 0x1dbc10580db8812 0x2443e4807d003e 0x48600d87550156)) (q (w 0x1f7c25884ad0205 0x7b600d8755002a 0x117c27387f301de 0x25c1ef8439087a) (w 0x6c3aa80150fbe 0x49c369820b0336 0x2024323801f0ede 0x2a40888121034a)))) (q (q (q (w 0x12b41e242018156 0x104425984b10417 0x8ce21684e709ca 0x274a105c4b30415) (w 0x256404f813f0606 0x80c39a85df068a 0x17442e1801b0eaa 0x110c21f820b0c06)) (q (w 0x18bc40486470466 0x2ac08881a50ba6 0x8043e480a90242 0x1f7c3b781270da6) (w 0x1f9c3d9801f002a 0xd145a387f8813f 0x1864246813f0672 0x1fcc10584e3013e))) (q (q (w 0x8cc2228443087e 0x1ecc3f382010f92 0x1b4c10180150fbe 0x170c00f876f024e) (w 0x191c2e9862f0ba2 0x44409081a51012 0x1fea04fc0ab0152 0x139c271844f1426)) (q (w 0x1ecc09386d303da 0x543ef801f0ede 0x92c17f82230336 0x9e439a8973116e) (w 0x80c2ad82b70136 0x69440486470fce 0x1d5404f86ad0106 0x2ac05481110036)))))))) (q (q (q (q (q (q (q (w 0x7600e82508137 0x164013824b13f1 0x68c14e829b01c6 0xbfc22c8877034a) (w 0x2a604d8a0a813f 0x27c04880ab8f92 0x1ecc3f3839d0736 0x6c3aa82030e6a)) (q (w 0x1f7c27386530c1a 0xfac0224121802a 0xcfc1cc83030286 0x16b44e585c10232) (w 0xa402d8593000a 0x60421681a301c6 0x2a43e480911692 0x224c09082b70566))) (q (q (w 0x191c30684590b8a 0x1ecc3f384e70ca6 0x543ef801f0e6a 0x1600d87550406) (w 0xa610183770f0d 0x167c02c820f053d 0x2d2407188770122 0x9ba022c5e308b2)) (q (w 0x4013829f06da 0x274c4e585e7008a 0x1ecc3f383990052 0xacc048801f0e6a) (w 0x2d2443b8203055e 0x1f2400d875508b2 0xa633f85748003 0x1f7c3d987e70ff6)))) (q (q (q (w 0xa7a022c203002a 0x4542cf80590c3a 0x16ec2fa8045068e 0x1ecc3f389d30b46) (w 0x26c00f876f0e6a 0x6c3aa82af0566 0x80c1ca833901c6 0xd0448887f8808b)) (q (w 0x11645a48001008a 0x24421e820310ee 0x1f24221801b0eaa 0xab400a87df000a) (w 0x11615689108003 0x1143fc83510ff5 0x1f9c000865309c6 0x1d5410187350f66))) (q (q (w 0x1f24221843d0036 0x600a87df000a 0x19641a0855f0a1d 0x1fec33f8a130b46) (w 0x1cd43d987e70ff2 0xacc29f80150fbe 0x80c00d8755055e 0x214c271891100b7)) (q (w 0x4303860b0cfa 0x143e48443087a 0x615680150fbe 0x191c271804500b5) (w 0x68c2e888090cfa 0x1d54048843d0002 0x143e484430036 0x1682000c0150fbe))))) (q (q (q (q (w 0xa6c071802700b2 0x17a45a481a3053a 0x1fea002c0911012 0x9e00a87df0506) (w 0x194c306809f0739 0x401384e310de 0x1ecc3f387c90122 0x80c00a87df0e6a)) (q (w 0x1c34054801b0eaa 0x12bc25581028003 0x1f7c25185c90ff2 0x26c00d8755002a) (w 0x168c13a8028804f 0x1ecc3f385bf05f6 0x80c00a87df0e6a 0xab429c854c8053))) (q (q (w 0x9a2022c001004e 0x16611e851706aa 0xabc15980290ff5 0x12cc3698059095e) (w 0x543ef89110ff2 0x6c3aa82b70d5a 0x401382ad0406 0x6022801f0ede)) (q (w 0xe741cd809f0c61 0x3dc1e986030302 0x1cd43d987e7094e 0x1d54048809b0406) (w 0x922013c70d0036 0x543ef80f70c8e 0x1c3400d87550122 0x405487c9087a)))) (q (q (q (w 0x135451240018ff6 0x15cc36981e10dde 0x17243fc84b30af6 0x1f7c4c884a30462) (w 0x404d8203002a 0xa3448840298ff6 0x18341ed4045927e 0x11421e84e70ca6)) (q (w 0x22b447c83390b7e 0x543ef8513168e 0x7c3b7809b0406 0x1f5a02cc7fb0052) (w 0x26640ad82830976 0x139c323889310be 0x1fec01480150fbe 0xf7c3e484a308ee))) (q (q (w 0x16e04d8001094e 0x1b4c37783451249 0x16c20e81e903c6 0x129c251823107be) (w 0x1f7c02c87f91322 0x404d8203002a 0x2322000c7fb0052 0x14e453140298a92)) (q (w 0xf0c4d7880080b3 0x176427887870cba 0xe6c17f825304fa 0x17f4329860d073a) (w 0x1cd43f3890100a6 0x3bc10180150fbe 0x6c3aa80010fe6 0x17a433084fa80a7)))))) (q (q (q (q (q (w 0xf402b83ef04a6 0x7c3b78735066a 0xe7417f83390136 0x1fe4054806d0736) (w 0x1f7c356845111a6 0x43f980ef002a 0x14c101801b0eaa 0x1f7c356845111a6)) (q (w 0x43f98203002a 0x167201ec01b0eaa 0xbfc129827d0ada 0x22fc1ce839b0a8a) (w 0x139c329864d0c1a 0x7c39a87e70e46 0x3bc10180150fbe 0x6c3aa80010fe6))) (q (q (w 0x15e12984f080a7 0x1f7c02984450155 0x14e00087f3002a 0xa6402dc445022d) (w 0x80c00a87df00a6 0x1d5400087f30136 0x16c16540538036 0x1d5410180150fbe)) (q (w 0x43f9809b0036 0x104c012405b80a6 0x3fc26988930c9e 0x1b4c25884ad0416) (w 0x8c40f181e90dde 0x26442ee84a30c2e 0x26c10187b30fce 0x9c02d87f9007a)))) (q (q (q (w 0x14c00d875501de 0x1fcc00a87df088a 0x26c08b801f0002 0xe7404f839a8003) (w 0x21dc5ae401b8c1a 0x28d431a40258c1a 0x1ab40d5832b02e6 0x77c38686d30dde)) (q (w 0x40e581dd03ae 0x543ef82030136 0xf42000c01f0ede 0x3240cc40159072) (w 0x9e4838036803f 0xf6275818702a1 0x6ba029c4451129 0x131c25c405b83d6))) (q (q (w 0x26e09a871e80db 0xefa04fc4470f85 0x3c438f40a98a26 0x5c433d882a8157) (w 0x3de248895281df 0x3fe08582870ef9 0x153a081c8590bd9 0x4140c8410b8a2e)) (q (w 0x15fc09e8586822f 0x48622884e48233 0x1d72081c1f90205 0x2df41d4413d8942) (w 0xaac04a82e8827f 0x4d43224143950e 0x5c43c24187825a 0x84c3ca41ab8faa))))) (q (q (q (q (w 0x7b643280fc83d7 0x80607e81611665 0x5c448a834f1301 0x7e066801e8407) (w 0x18fa066c0910861 0x7aa105c2c3101a 0x38436587070386 0x7ae249848081c3)) (q (w 0x83e3cc8b530735 0x1c1a0f5c1eb0b05 0x226c066421394de 0x2afc3ee42239692) (w 0x1c406a4231946e 0x59445b4071800e 0x8ce17e8b3481ab 0x10ba11cc1f11075))) (q (q (w 0xd642c3423b8892 0x9260768a22848f 0x27601b83530139 0x92e1dc83bb0875) (w 0x93621d841b0871 0x140c126894b07a1 0x22f43ab80270a32 0x9e125803706a6)) (q (w 0xebc4f581f30ffd 0x1ffc45b87068497 0x29b449e424d8fba 0x19c126858310d6) (w 0x6dc0d480af0026 0xd4c45e823d1292 0x1f401c82350222 0x21720d4c0b50016)))) (q (q (q (w 0x1cba060c9770182 0x9360058207025a 0x31427b812d0451 0xe405a824d10e6) (w 0xdc01381a9012e 0xebc1448ad684a3 0x304128824d05ba 0xe401381a9012e)) (q (w 0x2d401b8353117a 0xe65d1885c804f 0xe2060c35303de 0x7b448b403986a6) (w 0xdc3968a728353 0x9844a44027804e 0x936540803683db 0x9461d782551291))) (q (q (w 0x2a22013c0270499 0x174c2f5829d046a 0x1b94381816516de 0xd4c0db81ff03e6) (w 0x2c3e0877b006e 0x27405a80271702 0xdc04e835303da 0x5943338b6e83db)) (q (w 0xdd437287031432 0xea40db81ff03e6 0x94e3bd8353075e 0xbac1298b7d03d9) (w 0x9c00587c1006e 0x1c0a0f6c09d016a 0x9440db81f301aa 0xcc45398111046a))))))) (q (q (q (q (q (q (w 0xdc1a98b8103da 0x2d400580270f82 0x11343e240d5813a 0x21741d782dd0512) (w 0x9c3e080d5040e 0xd4c04e80b50016 0x4440d44027806e 0xd4c539833505d6)) (q (w 0x9c5de8036813b 0x1cdc2aa868a804f 0x225c343837101ab 0x20ac0b885cf0bf2) (w 0x7ec09f41ed898e 0x4fe1a4838b05a2 0x1b8437e81bb0d3d 0x5cc0cf42518af2))) (q (q (w 0x1c61158070833f 0x502115c2fd1339 0xab41254141877a 0xadc40681a28497) (w 0x24405a42538106 0x9960ff84ea84ab 0x2e92133c5a7034d 0x2064197426980be)) (q (w 0xd4c2b78a09174e 0x21c355426b806e 0xa24226826a84df 0xdc42e8353075e) (w 0x206a135c03704c2 0x1f5401185590aa2 0x1bb43c287f7128a 0x8e13581ff006e)))) (q (q (q (w 0xdfc2c784cd0e09 0x1a1c15386d90e22 0x2854335866308b2 0x39408885590a1a) (w 0x2bcc12689450b0e 0x6dc01b8353004e 0x8c13581ff03e6 0x6dc02580b4849b)) (q (w 0x8c3bc80e50892 0x7cc37d803706a6 0x922011c02704d6 0x2b744fd8a4301e6) (w 0x9343bc80230482 0xdc1a9856f1412 0x8fc295850a8047 0x13342a887368097))) (q (q (w 0x2ddc32186a70002 0x8d412080b502ca 0x1ac45568161013a 0x10a401186930d3a) (w 0x6dc01b84df004e 0x9ac0ff820703e6 0x1ba409f8a888047 0x44438380910402)) (q (w 0xcd42d882eb0efe 0xdc1a9802714e6 0x2d400587e30f56 0x1294483409d8046) (w 0xdc1a980fb065a 0x274122872f15b6 0xdc1a980b50016 0xec025409d8046))))) (q (q (q (q (w 0x2b744fd88af13ee 0x27401b83530482 0x2ab40d486e88097 0x304175811103f6) (w 0xd4c53983350072 0x6dc3bf80b7006e 0x2a2201cc0370072 0xe401b835316fa)) (q (w 0x8c05a800b0fc6 0xe45d189768073 0x290a01cc03706a6 0x282453980390492) (w 0x4c01b83530ade 0x14201cc04b001e 0x1ffc3548abf010e 0x9c11a80370852))) (q (q (w 0x90405a800b0fba 0x2dba028c0230072 0x7bc38380910b4e 0x584133409d836e) (w 0x20ec38340b78122 0x21741878111016e 0x8f455286e9013a 0x2824025800f000e)) (q (w 0x1dfc02883530ade 0x8d412080b50016 0xdc01380230072 0x8d4013809d10d2) (w 0x14455286e90efe 0x12c0078007047a 0xdc1a9856f1412 0xe412080b50016)))) (q (q (q (w 0x1bdc3e7409d8046 0x17e444b86870fbe 0x6dc0488b6f0b9e 0xab412583af0e0e) (w 0x1f8c3ee8027013a 0x14455286e90efe 0x12c0078007047a 0xdc1a9856f1412)) (q (w 0xe412080b50016 0x2e01b8bbd0046 0x5f40bb80610331 0x9e49484ba8047) (w 0x1a7c35888570d4d 0x25a40d140378d3a 0x18c0be403995e2 0x2400780b08097))) (q (q (w 0x2764b1879c80a3 0xda058c43d0089 0x1a5201bc6a9146e 0x2de37e870b0586) (w 0x1f1a060c4c70f99 0x1e2a072c70b0122 0x3ce45486df070e 0x12e02f804b032d)) (q (w 0x1efa011c0230325 0x78c37340c18182 0x4fe263879e81f7 0x1ba43ca81d30d51) (w 0x11143c841778742 0x9dc0a141938f32 0x1ad41a2870e8287 0x7ee0998ac48353)))))) (q (q (q (q (q (w 0x7fe16382cd1459 0x8060938359134d 0x217c34386f70df5 0x30c30186050bee) (w 0x1c2c115820106c6 0xe1c382870d133e 0x273c36c800b0dfa 0x207438487010e22)) (q (w 0xc440a8420194ce 0x2c1c36f423f82ae 0x58e577877d02c6 0x1a6a105c1c70415) (w 0x1d92122c75d038e 0x6f4376424996c2 0x19c199424b8e16 0x9363a9886b0872))) (q (q (w 0x1b02133c1c704a5 0x9ae35986cb03ae 0x1e72138c1cf0dd1 0x71c38542758ace) (w 0x1be213cc7990d56 0x10244ed4245848a 0x26408f81ac8507 0xa1e0b884be823f)) (q (w 0xa264d1880b1021 0x652146c03311ad 0x1de03b8295084a 0x65617e839109d9) (w 0x8043cb81bd0dd5 0x233427684eb0722 0xb9c1b18251036e 0x8060058363024e)))) (q (q (q (w 0x8c2147c56b0001 0x283a14ac43d09d2 0x93214cc81915a6 0x19bc2c3424d87be) (w 0x7bc038429b8a3e 0x79c55140718126 0xabe0f883e2853f 0x1fe03e82a100fd)) (q (w 0x6cc0da81e50e49 0xfc55c42a18262 0x7f60fe8a98807f 0x48615d88870241) (w 0x7741a284b30051 0xace0c581588053 0xe14071816f0039 0x6940d180bb0602))) (q (q (w 0x16e434388c90736 0x194c324860d08b2 0x20c15b84c709ca 0x38e183887a803b) (w 0x2e2121c24306cd 0x81427640b9810a 0xa9c0428326840b 0x2ae03180aa8577)) (q (w 0x63c02589b70419 0x1e3c1a58b390622 0x28c456e82410f2e 0x12e02f80950016) (w 0x112450a850d00fd 0x12c51782c90f32 0x22fc31786f70dc2 0x174c2fc88970d0e))))) (q (q (q (q (w 0x1e4c0b881a70b9e 0x1e4434f80010f3e 0x1c7c37e80a7012a 0x28cc08887751462) (w 0xa8c156807d15ba 0x21ec45380ab0482 0x12e43d812d0016 0x1e3c02582771379)) (q (w 0x12e523800b0482 0x2a2412c82f70b35 0x284447407f845e 0x265401a89f70286) (w 0x1e3c33a82f5060e 0x2c02582410f2e 0x12c12088a700fe 0x26c4ca4035809e))) (q (q (w 0xd413b828105ea 0x9040058797009e 0xd5c44740358096 0xa8c18382730cea) (w 0x1e5c02580351486 0xd600587450482 0x6c2025c591071d 0x159c000407f84d2)) (q (w 0x1b040f986b4812b 0x183422c8909054e 0x116c126409b836e 0x44cf89cc814f) (w 0x2b72055c6cf09d2 0xdfc35f414385d6 0x26e266809b0d1a 0x1b0435a80b90d7d)))) (q (q (q (w 0x26c359826503ce 0x1a4436280a70d8e 0x6dc36b80ab08da 0x1564251811109d6) (w 0x24e44cf85c90672 0x1b243678971168e 0x2ae4c886b88137 0x1b5a05cc28f0d79)) (q (w 0x180c42f874b099a 0x1b2435982c313fa 0x128c0ba869108ee 0x2e409988350472) (w 0x1b4400786bf0d82 0x9431841a78136 0x4cc0d78999036e 0x1aec45a84490172))) (q (q (w 0x28c03186910d8e 0x69c03e8093014a 0x69e360809b0da2 0x6bc41b81f10165) (w 0x69c46c86c5121a 0x224c4cc41b1852e 0x112435989fd0c06 0x6bc34886c703ce)) (q (w 0x6c405a82af111a 0x1afc360809b0da2 0x6d40d8c1a711b2 0x1b0404d86d10586) (w 0x6c20f9c1a711b2 0x7c435d81ad0572 0x1b440f986911062 0x69c46c86c10136))))))))) (q (q (q (q (q (q (q (q (w 0x128c07c80aa8363 0x2ae0d881a711b2 0x1b3c0db840306c5 0x165a0d3c0ab0d8a) (w 0xdcc010805505e2 0x58448b8b6f01fa 0x15fc4a58a7e8043 0x10f4344850d11ee)) (q (w 0x26dc34884e90586 0x17dc01086b303fa 0xdf406186031012 0x1b3c36186b70dae) (w 0x1b0404d86d10d8a 0x15ac35e80ab0d6a 0x40d385670daa 0x107c27c40218d7e))) (q (q (w 0x8400580b880ab 0x130c26285d48137 0x14d450086b88157 0x121c1c9826b11d6) (w 0x2e60db839f0d96 0x3f635780850f95 0x58626b846109d9 0x27620d3c2fd133d)) (q (w 0x1d720d8c8fd02f6 0x7ce000856b0402 0x1a4205cc0b90d81 0x1ad212cc6950386) (w 0x96612c81d9038e 0x9a60b8837d06e1 0x7b2135c2c9159d 0x9bc3e3427786fa)))) (q (q (q (w 0x1d3c579823284df 0x209c3c24207840e 0xa9e55a84808467 0x19ca15fca450e2d) (w 0x15ac3ad42c590c6 0x23ac29a8716858f 0x76c37c869b1402 0x28ac25141c5838a)) (q (w 0xb2e0db899a83b7 0x6b4068806f142d 0xb4651a89ba859b 0x72416ac4eb0ecd) (w 0x15f43b342d98df2 0x7444a986bc85b7 0x3e436e81bf0df2 0x28d450b871700b6))) (q (q (w 0x75434d81d10d7a 0x1b743b381bf0df2 0xb74049884a85bb 0x75434d81bf0df2) (w 0xb763b381d10d7a 0xeac18b858315fd 0x6dc16b8a9513da 0xb8c1658afe85c7)) (q (w 0x1af40e882d485c7 0x74636e81b705c6 0x7340ea82db0d79 0x74636e81d10d36) (w 0x1af43b38b3f0d35 0x1be40dc81bf0376 0x1b720dfc6dd03a2 0x27b40ac41d185ba))))) (q (q (q (q (w 0xf42065c2d70196 0x1dac3b088b301ee 0x7560e881bf119e 0x26438b812b0329) (w 0x29544ea80710362 0x6dc43981d503a2 0x6c604a877080e3 0x81c57f407180e2)) (q (w 0x1c60e88071152a 0x1a6c0e689470d79 0x75636e81d100e2 0x81e0db84ed03a1) (w 0xd6c091803d0c75 0x81c487802b01d2 0x1a6c0e686bd03aa 0x1b740df81b700e2))) (q (q (w 0xd944d8402b83a2 0x296c24c80cb15ca 0x1d843b5800109da 0x6ec34d81bf036e) (w 0x1b740e881b90d7a 0x295a015c02b0df2 0x73c35e8b3f01ee 0x1a6c0db81bd0df2)) (q (w 0x1d740eb876703a6 0x13ba015c6dd0056 0x6dc0ac403d8566 0xb344bd875c80e3) (w 0x1c40838185152a 0x6dc06880d7007a 0x47c4bd403d8056 0x4141d387170eba)))) (q (q (q (w 0x1bc0db8189030a 0x3240db81590056 0x3245b48a5a8193 0xac0db87610ed6) (w 0xb440db896c8193 0x41c54a875d12f6 0x324067853700e2 0x6dc3b0876b007a)) (q (w 0x26438b403d8056 0xebc3ae40998126 0x314082809912f6 0x6dc0158537007a) (w 0x1c5a062c76b0ec2 0x32603180f10066 0x3160db80c502b1 0x1d74065ca9912f5))) (q (q (w 0x1c5c03780d9152a 0x6dc3b0876b0066 0x41404c8107018a 0x55c01e802b00e2) (w 0x47c38b403d836e 0x285c0a88105030a 0x1c6015806f036e 0x316084818b0829)) (q (w 0x1bc092811d0e2d 0x1d8401580c502a2 0x1c44bd81b70ed6 0xac03a89ed0eba) (w 0x1dac54c406f807a 0x1c601581b70ec2 0x1c44bd88eb142d 0x3240c740718056)))))) (q (q (q (q (q (w 0xd8454a89e5019e 0x51c01581b706b6 0x314038875c818b 0x25ea038c06f007a) (w 0x1dac0688a5b0366 0x544084806f0ec2 0x31601581b700e2 0x1dac06280990195)) (q (w 0x1c40a881050ec2 0x33a062c02b036e 0x3143ae8a95121a 0x6dc038806f047e) (w 0x18c03b80148193 0x33c064871700ca 0x27b454a89e501b2 0x414062875d06c2))) (q (q (w 0x1c40a8823f0212 0x1d843b5803d00de 0x178200ac02b036e 0x1d744bd80991376) (w 0xac0db81b10596 0x14dc00a80bd008e 0xf601587610ed6 0x1dac01587610a6d)) (q (w 0x25ec4dd896c80cb 0xac0db89e50eba 0xf400a8049008e 0xa4c50b404980ca) (w 0x6dc4dd81ad028a 0xf400a80470056 0x52c1d5403d8092 0x19401e897b0eba)))) (q (q (q (w 0x11e00a8049036e 0x124015818f03b6 0x27b40a9406f836e 0xac0db806f00ea) (w 0x19401e897b0eba 0x2a541d34047808e 0xac0db8107029a 0x31c4f683a680df)) (q (w 0x1bc023819900ea 0x12401e897b0eba 0xac0db801500ca 0x97c50b814e802b) (w 0x279416c86110d02 0x1a6c01581b70756 0x22ec16c403d802a 0x27b41c681990516))) (q (q (w 0x1a6c01581b7007a 0x77c16d403d802a 0x1a6c01e875d048a 0xfe4428403d802a) (w 0x77c3b389cf0ce2 0x1d843b5875d048a 0x5434d802b036e 0x261c2394047807a)) (q (w 0x12601e841f002a 0xfe40ac806b13d9 0x6dc024810308e2 0x1d8402380150056) (w 0x12601e841f0ed6 0x1ac4ea882d0c21 0x1d9c0e486f9165a 0x19601581b71092))))) (q (q (q (q (w 0x19420f83c908e9 0x1dac0248a110d36 0xf400a802b0ec2 0x5d431d4049808e) (w 0x72437c81b700cb 0x11c02482050ece 0x1ae00a869b0056 0x1be40358a170ae1)) (q (w 0x12410287670392 0x1a6c0db803d008e 0x25fc38b403d802a 0xac50b803d020a) (w 0x11e01581b700ca 0x6341d583650361 0x1d9c12281b709d6 0x1a6c02386f90392))) (q (q (w 0x56015803d002a 0xf63b0876b03f9 0x1d8427683cd0bd9 0x6c40db802b0ed6) (w 0x11c0e28766808f 0x5435e802b036e 0x13ac4c289ce802b 0x79c276876b0ec2)) (q (w 0x11e19c87488057 0x160c2bf82c301bd 0x29c4df84930eda 0x543b0876b127a) (w 0xaea024c4e9087a 0x4f2035c8091126 0x1d6a037c50d0a26 0x161c19c87731346)))) (q (q (q (w 0x1ac301866100de 0x10f43ae80490ec6 0x26dc274869b04ca 0x1d843b58aff007a) (w 0xae01586f9002a 0xf630286870b19 0x12637881670fb1 0x1c639781c90031)) (q (w 0x1e5203ac1dd04e1 0x1d605c8075154e 0x6439781df0e3d 0x24e4189829880ef) (w 0x26616782c9168e 0x29e07988e50f3d 0x25617e80950fd9 0x257205ec3090e5d))) (q (q (w 0xf7c26f85c9118e 0x1a540fd80290e1e 0x1884033886b087a 0x3ac01980b50dfa) (w 0x932014c00b01ea 0x31604a83bd02f2 0x31e19c85830351 0x159c4a788df0e1d)) (q (w 0x117412c80b7018e 0x208438584e9087a 0x31400084930922 0x2de093800b0dfa) (w 0x11d4062c09701b5 0x159c387824d1272 0xf2c1e780010926 0x3d40aa8621016e))))))) (q (q (q (q (q (q (w 0x277c27240c7877a 0x55420486208193 0xa447140cb81ea 0xa606580b70e0e) (w 0xa404b84550869 0x127431080c70196 0x25407a83bd02aa 0x5541de85268053)) (q (w 0x2de3a88a0c812f 0x1bc43ec893b0ff9 0xdd419c81970b06 0x225c23b88451162) (w 0x44401481a50b9e 0x31c05b8798818f 0x174c45f800b11ea 0x2d445b8235034a))) (q (q (w 0x276c031805f0ace 0xa424a84930922 0x2574000811100fa 0x1e544ba86e0816f) (w 0x3cc42240c78f26 0x2dc1068191018e 0x17c093800b087a 0x257424a849100c6)) (q (w 0x1f40148111012e 0x94205bc3bd049a 0x1392065c1b70322 0x31c4ff82b71306) (w 0x10cc106843d0322 0x202427e864711ea 0x2d406581a5016e 0x4444ed806300be)))) (q (q (q (w 0xa404b81270016 0x2574248849500fa 0xce415688b0816f 0x964063ca1f0546) (w 0x26e410b871f015e 0xef4088807d016e 0x49c0aa800b01ea 0x25e4718029012e)) (q (w 0x2ee405bc1710cf5 0x26a065c6a70d3a 0x33e1fa825913c2 0x5541de80db0665) (w 0x2de05b881081a3 0x85c38f80c7015d 0x34403e80671372 0x3d41de8111019e))) (q (q (w 0x49c0aa80290016 0xef41994029812e 0x314014406782aa 0x2dc3bf402980ce) (w 0x7d415240678f9e 0xa624e8028812f 0x29e05380f30ee9 0x2be3548b4d09c9)) (q (w 0x10ec21e83fd0191 0xee019803b051a 0xb4c29640b7898e 0x19c0b18980818b) (w 0x83403d88c314ca 0x11dc088817d018a 0x4dc01980070f06 0xea03dc0f507fa))))) (q (q (q (q (w 0xee383870514de 0x2be407780b70f15 0x44403380cb0106 0x1274019843b07fa) (w 0xa409b87830076 0x1ec05a847701ea 0x1d4c21d843d118e 0x3d401481370066)) (q (w 0x25742488495079e 0x9fa01dc49d0002 0x21fc272813f067a 0x1ee04a83390282) (w 0x3163ca813f09c9 0x1d7c3b3801d0ee5 0x22c403d87690e2a 0x180c32380c5056e))) (q (q (w 0x22840d2843d1012 0x64200ec2970106 0x58c25d407b83ee 0x1d0c3bf40839186) (w 0x12dc17740c589ca 0x19e3b380670efe 0x1dcc5d482ef0f15 0xdd40628067098e)) (q (w 0x7404181f70046 0x17e444b8647015e 0x22842e78809087a 0x7623b82971772) (w 0x1ef438d84c70405 0x7405a82830e5e 0x25742488495079e 0x231c126401d95f2)))) (q (q (q (w 0x299c4ae83bd003a 0x18c02f807a803b 0x1882011c4090876 0xfd44f8802300e2) (w 0x44401d8125003a 0x124424a80f50052 0x7624e800112ba 0x894113822916d9)) (q (w 0x3d401483bd024a 0x15ac3b94023812a 0x2be457d80b70077 0x8c09b800108ee) (w 0x52011c0f50052 0xa401180678ad6 0x127400e83290002 0x8e1de8836803b))) (q (q (w 0x8c21d85291409 0x2bfa011c49d1372 0xef412640718052 0x7ac0a484ea80f7) (w 0x1c403d81790922 0x1c09b801d077a 0x25407a80290046 0x140200ec133000f)) (q (w 0x8e00383bd0262 0x7421d803304b5 0xcc052821a803b 0x21b407a801d0876) (w 0x1e0038023093a 0x1d943ad80dd0ee5 0x7637c80150ece 0x1cfa003c0071279)))))) (q (q (q (q (q (w 0x2540fe4023812a 0xce04a83d08053 0x296a038c0950ce9 0x254534407b812a) (w 0x29604a85368107 0x119a057c09515d9 0x2544e740b7812a 0x31e04a8a6a818b)) (q (w 0x2062064c0950501 0x25414c40cb812a 0x34604a89b6819f 0x26206bc09502c1) (w 0x1c5054095812a 0x2662b387b6800f 0x3661db83b5050d 0x1b61db83b500d9))) (q (q (w 0x1b8a06fc0070f41 0x1bfc0ad816713ba 0xedc1da80d9097e 0x1e9426387ba81b3) (w 0x3bc0e386a081d3 0x1b43dd40eb8dfe 0x1a84074809e80db 0x6bc03e81b703c6)) (q (w 0x1d7c09983b5106a 0x239c300409f851e 0x4cc0ba8173132a 0x37c04f828f0ebe) (w 0x23e4254409f8f52 0xa3c3af81330a26 0x20144aa80c281d3 0x1ddc1bd80e90f5e)))) (q (q (q (w 0xec41da83b30f42 0x1b8c0eb85670f6e 0x1d7c005878d013e 0x282c00087a9051e) (w 0x3a6147875f0266 0x2fe14780bf0ebd 0x201421580b10f5d 0x1ddc33b86031126)) (q (w 0x159c3db834d0196 0xce412b80bf0f42 0x4cc0748331066e 0x75c00083b50766) (w 0x2c3c6809f0dc6 0x27e3d4828f0ebe 0x334316889700d9 0x27c37f83b50766))) (q (q (w 0x1b606f87a50f52 0x1f43d789050d41 0x10c440280850163 0xecc31880070f42) (w 0x27c37f87a9076a 0x1d1c147875f0482 0x111c05840bf80da 0xecc2158431100a)) (q (w 0x15c59b40b1876a 0xde41ce82fb0f5e 0xab406489050736 0xaa43508777009e) (w 0x1c8403e8085114e 0x1e3437f81cb0782 0x224c33080bf0c1a 0x1d1c12080b10ace))))) (q (q (q (q (w 0x2c04f87a900da 0x13e000828f0ebe 0xe7403882ad159d 0x27ec19c830706ae) (w 0x13c0d2811110f6 0x72c00085670f6e 0x2c3c6809f0dfe 0xa3c3af82410f52)) (q (w 0x1164306806d0e8e 0xa1448e404f817e 0x1d7c03687470482 0x1c602787a1051e) (w 0x1f450280db1775 0x1e840388111034a 0x90405f8459009e 0x1bfc0e5806d0e8e))) (q (q (w 0x1d7c005878d013e 0x262027c7a9051e 0x1a843d7846d1222 0x9415682b70572) (w 0x2c02780010f1a 0x444036c28f0ebe 0xecc21886310446 0x4cc0364071876a)) (q (w 0x10c431880710dfe 0xa3c3af83b50766 0x1a840f88b1080db 0x1f404880870dfe) (w 0xa3c3af804f00da 0x654350406d81be 0x1b8c10081d30266 0x1e341d884eb01a2)))) (q (q (q (w 0x6dc147875f0016 0x404c8071809e 0x2036c74700da 0x1c406140858132) (w 0x1f406c40998c1a 0x180c449885f0862 0x281403887a10186 0x1e341d883b50766)) (q (w 0x1b4120804f0016 0x3aa038c28f0ebe 0xedc1da8a71015a 0xa3c3af800b0f1a) (w 0x13e03e806d009e 0x1e8421880990c61 0x14a4453807d009e 0xed41d980710a56))) (q (q (w 0x1d7c005878d0762 0x161a027c06d051e 0x283c135851315ce 0xdf43d2804f0f5e) (w 0x214005878d0f76 0xa3c3af82410eee 0x5bc0d1404f80da 0x44c0af406d8112)) (q (w 0x23ac38f4071809e 0xc52042c19f01f6 0x1bf40b886e103e6 0x64c2a040998eea) (w 0x1e544d580e1098e 0x261c0198099110a 0x14e43cc879f0a62 0xd450d80010f22)))))))) (q (q (q (q (q (w 0x1e4c3c7853b000e 0xa1417c8a4a8133 0x26409984a3094e 0x1e4a04cc713145e) (w 0x1e540c98595098e 0x14f428685591266 0x2d1c2c385830f32 0x8bc3cf8531000e)) (q (w 0x68a04cc099069a 0x78c325409f9026 0x136c24884a2815b 0x1a7c0e086fc8163) (w 0x1b1205fc2590d82 0x293a065c7011132 0x5cc0078009033e 0x25e447b40cd8252))) (q (q (w 0x54a06dc91101b3 0x4140fc891f04c6 0x2d4c2d581a281bf 0x3a63fb870b0496) (w 0x60c180841905e5 0x171c5a9873101d2 0x242412785cf0d0e 0x180c10786ed0fee)) (q (w 0xe4c38581a31012 0x180c10780e904f6 0x1c2c1c981a31012 0x3ae147876c81d3) (w 0x2622077c11b1415 0x194c119816705d6 0x2cc272878510f6 0x1bb441180ef0462)))) (q (q (q (w 0x6dc0f481b50fba 0x3ac4e1884f0656 0x1f54007800900b6 0x3e44a9405b8236) (w 0x6dc500405b80b6 0x3c60958a0a81df 0x1db4094815d0199 0xfb2079c0f1051e)) (q (w 0x1bb43ea87dd0c7a 0x2724059883481eb 0x3c00484a301f2 0x73c0b3823301e2) (w 0x1b44376800b0f32 0x16c07981290faa 0x7c454289c281e3 0xe8c32080f501e2))) (q (q (w 0x4a43cc8233039e 0x59c02d86d10016 0x3ac3ea80f30dda 0x94c05a405b8f0a) (w 0x61c01489c90d56 0x16c385800f002e 0x6ac1be800b0f32 0x1e643c2805b0e16)) (q (w 0x292078c7f70016 0x70c3688279002e 0x1e6402d870b01e2 0x3a200bc0eb0016) (w 0x2dc22984071106 0x1e64125870b16aa 0x1fdc266805b0016 0x3c0c386ed0faa))))) (w 0x29600b856b0eda 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(2,8377647825138995449960361045000223),(3,207),(5,1581239),(8,9150512881256066572303),(10,12214255649),(11,1080987616164339824),(12,657604719695413264),(13,71946493676246668789299004826024402958),(14,8264961087020848300054),(15,66498631664601462463430801),(16,123707944271896),(17,869298643206905995),(18,1072111387911702669827462397966),(19,279803768724232379098615513114),(20,123708078530705),(21,123707273224246),(23,109962371203209),(25,116561924391106),(26,12281446446),(27,594278926303804279850212261904),(28,1288115257482665998),(29,12214829171),(30,1445724207648178236),(31,673463562802440916150704545799),(34,136905372598445),(35,13577925096685221388336),(36,1116978477548396571),(37,1121528811252850868),(38,827035228701664509740657795086),(39,67),(40,927828394523099279),(41,34155733468823776454246414),(42,9187559534127987933328),(43,36271648728984866989113378),(44,136905372336301),(45,131952066846832),(46,1445699466153213966),(50,720663362091032715),(51,12214755361),(53,15237370936287136309265),(54,10551947481160811274251),(55,911199133143421478429101522998),(56,15089589791725851959306),(58,1008911880117485601),(59,67706930105748257946779681),(60,86871888060443),(61,1013426478418247825),(63,3813538712263556332951467646402699),(64,14295687315),(65,1085491220020101314),(66,7084373970457988309056),(74,136905372344495),(75,66496713050082214595928203),(76,1121526612229546048),(77,15100739608),(78,9150593972440189042721),(79,19647110820264355939172366),(80,1121528810648805542),(82,8855450579106062557296),(83,12886179901),(84,16712081603),(85,117269494288334069109948482),(86,100615985537169),(87,98967590625448),(88,123160135041174),(90,1425454),(92,1008911879848075288),(94,67706930159792552986853409),(95,864778000075456545),(96,113256207982670),(97,96721223730091791860858912),(98,1013431425616593053),(99,1085484072456175761),(100,98967926169768),(101,878307491057958945),(102,7600882812768327278739),(103,1121528810447405224),(104,123709890773149),(106,517286689366230118061172669833153459150879),(107,8892344074953217540253),(108,9187523506980236411024),(109,75264524646612466807472272),(110,309514329630138465305336471574),(111,8301796027828255506579),(112,1008911880251703329),(113,833266548525621398),(114,8855364983772758269967),(115,127242468005662085500534803),(116,4868169541081054531924159178686478),(118,136901480063142),(119,87421711704097),(126,9150512881256066441231),(127,1288115257482666006),(133,132505111232681),(134,4462655056206179551408873255616652),(135,64078972100324597892792456),(139,66496823744058005826723980),(140,9187523489386238115992),(144,279803768724034196522601160718),(156,12986944727088460570656),(161,101167352111155),(177,86871887831067),(178,927828394320977935),(180,117570471193471488694116358),(187,1008911880117420065),(192,12322785372643577421855),(195,1080964526017429616),(201,8855365002463449587776),(202,1121520013012025489),(206,1008911879848984609),(207,824246153520504977),(211,16712081629),(246,2535585955985303143781221217329166),(255,6641625099887354978334),(256,100615918420001),(261,34155069282443883503108113),(265,123155906273310),(266,873790146729820294),(267,873792345753075846),(268,614076899472173896322188918918),(269,124804368777350),(275,873793445264703622),(277,16712007901),(278,101167352111273),(280,1080987069696835665),(283,96218408804491),(284,1013410532143808657),(285,12322933991431280402446),(289,136129065463146919049809389030130734678022),(291,136904768413849),(292,100059182260251),(293,8855148809891133005857),(296,864778000343892001),(298,95662813470735),(304,136902151053472),(307,2398346971400487780369),(308,94905288935630121780789279),(309,132502896615590),(311,8855364976076176875535),(314,136352327688256),(315,2535585955985303166299219354181646),(324,309512515282083774287235506198),(327,55),(328,1085495066498539680),(330,1080984870673580113),(333,136905372598441),(335,1013410532143898771),(336,106113543553159),(339,8855450581309045489808),(343,1013406134097363089),(344,16644964464),(346,12282282134),(351,716152614362857526),(354,37782326473739374294351901),(355,12214755386),(367,1121528811319795872),(370,7084382987553988771984),(371,1008911880251736097),(380,16443400372),(384,114859759342597481028821024),(397,12987016787981637378080),(405,824246153520562329),(433,864778000343957537),(435,123314123386405014953541657),(465,1059731987518848873676346228762),(466,96218408640561),(491,179225227747334),(494,115462211027079),(498,1932159145617358880),(506,1008911880251637793),(517,114912791191690),(531,57491443542417847953778846112267059206),(539,55501070103245936139949264476014116878),(544,13577366650333038239821),(556,3547423),(572,616566981956874076480680189984),(576,14228807826),(622,7859263322892843270280),(632,36271648728982117673140258),(633,37480722217142522764345388),(638,1080969473349263407),(648,1621361843598065704),(656,702645114417717281),(666,87971601719431),(680,4612203982417885093917),(686,15101198369),(712,136905372442797),(713,14351864145614343323654),(720,15089733908562725388294),(724,3547451),(740,16712081619),(742,3023135),(746,14315123807345938333762),(747,11806425149669892284448),(749,14499591248083033849922),(756,3383599),(763,3383611),(764,3416379),(767,3350845),(774,3547457),(775,3187015),(781,15052993570294320398402),(784,711649014735487006),(786,1121523863517569184),(788,23576857725373137717116934),(797,87971601793177),(800,3514715),(802,1080944184179867760),(808,1116972981198831736),(820,29319698112917294823981078),(831,123315045737123898500644930),(835,3416445),(836,309519165813032273038830600224),(870,7158165463546794860682),(877,1945599024791339022),(883,824246703410520199),(889,1121524412534620214),(891,940939013525403965817992208413),(907,819735405792378934),(911,864771402066083904),(915,136355548913776),(916,594266228819058088618557308960),(919,1008886590141939808),(923,12765561280206010277919),(925,824246703410585742),(928,14295490707),(1001,136349106462736),(1028,3383583),(1032,10551947470165694996502),(1034,12986944725439260139551),(1035,29319698112917294823981070),(1037,4612208486017445355549),(1038,16644292638),(1039,123616834470152191827386402),(1041,1080949679992873053),(1043,8855301932278463569979),(1044,1253511),(1045,10551947470165694996494),(1048,1013406134097330321),(1049,1080977166776877137),(1050,100615985512590),(1052,14027399318),(1053,824246703410528401),(1055,19647258443765338347929626),(1057,127558516924591),(1058,19647258394216945615552526),(1059,1715924790516776992),(1065,3514721),(1067,309514329630138468605683433504),(1069,1292586425543950368),(1071,3383643),(1072,2892123),(1082,7708172398804647232075067671666717),(1083,3547439),(1090,1080987619922919581),(1092,1121502422235340957),(1093,1597590),(1095,16644571200),(1096,19647258394225192422604814),(1097,3383631),(1099,3416411),(1101,2744607),(1102,97022716900882642953830431),(1106,127556637876399),(1107,100617059385486),(1110,136905372393641),(1112,19647110820264355939139598),(1119,3481969),(1121,15033663581),(1122,131957301846188),(1134,1080943079768596527),(1136,104579684157838665634660411),(1140,116008946983050),(1141,87421711687819),(1145,19647258430245742634549270),(1148,1121523862846480534),(1154,1085463728604979342),(1158,1171591),(1160,136905372598448),(1161,869298094524833945),(1167,720662262310920328),(1168,13577312604388730871887),(1174,1022417732472496279),(1180,16712106225),(1183,136905372827856),(1185,24181431293125797785845777),(1187,123705729687694),(1192,29319808829428677921341469),(1193,14094164121),(1195,1499271),(1198,1736902),(1199,1558361475721682970),(1202,13289054361),(1203,1646742),(1205,1085495067505336465),(1209,2398328957001978265617),(1210,3579078221848289452046),(1212,1008923428546789520),(1218,1712329),(1221,4178651795082777512440015679045646),(1223,1855584755664781344),(1224,1302663),(1226,100616455241874),(1227,12282224775),(1233,11806479192865622130720),(1236,10588940040805330313248),(1237,16711606425),(1239,11806479192865622065184),(1251,123615100291544634567647238),(1252,453138950417373309717425946650),(1266,7121294492848293650486),(1268,87971601760391),(1273,1360178899908419598),(1277,101167352111254),(1278,11806208973588706598929),(1280,87971601817747),(1281,5866749245605387747352),(1287,136905372745894),(1290,13577312602188029493265),(1293,7600923336362504347663),(1295,7158165463545855164550),(1299,788217906391597191),(1302,810742502202261534),(1313,101167352119471),(1314,824246152782233734),(1318,824246152782291087),(1328,12987016787981905813536),(1329,136905372827824),(1348,101167352152230),(1349,941344690761965702),(1351,8892344068353730928655),(1353,8855364996965891448886),(1355,7600878300365559554063),(1357,16644685902),(1367,828762947488833683),(1369,788217906391654539),(1381,13087727775),(1382,62266173752288553118916752),(1385,124806650757288),(1401,195),(1404,12214755418),(1405,123157517066336),(1407,2031798),(1409,136354475171936),(1412,16643940442),(1413,2031706),(1418,16643940410),(1422,11806425149670160719904),(1426,1288112508703596570),(1429,13577312602188029632529),(1437,86441553765684210439553055),(1443,16712081592),(1445,7600923328665922953231),(1447,8265136755452319170704),(1449,1080949679992610877),(1450,1080949679992332315),(1463,10551803340134145040398),(1471,927828388549615631),(1484,15570616391),(1499,8117414155483744403483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x39405bc9c90169 0x92c3858b5501d2 0x2c3cc8b5300b6 0x1bb43ea87f7099a) (w 0x1e14052800f030e 0x42b5876d002e 0x6840368070802f 0x39602785a0814b)) (q (w 0x186a074c04f0ba9 0x13c2ed40eb809e 0x3ce027859281e3 0x19fa07ac04f138d) (w 0x13c0b440f7809e 0x40e02784f281f7 0xd9a00dc04f0035 0x13c0024105809e))) (q (q (w 0x2ae02780aa800b 0x2792027c04f0485 0x66c0b141078016 0x21600580848227) (w 0x86206bc0d709d5 0x3c03f411b8016 0x47e2b387fc80ff 0x229a050c2410141)) (q (w 0x1dca034c0690146 0x36a034c069051e 0x1bea051c513012a 0x85a06dc7750396) (w 0x216c415413795e6 0x2b2c380413d898e 0xbfc1f78056827f 0x191c1cd839d0636)))) (q (q (q (w 0x211c2c541418c06 0x2d1c1898938828b 0x38e07189fa828f 0xe22085c2e10215) (w 0x41402785ff043e 0x52608a84c7098a 0xf5c1ff860f01d1 0x191c449842f085a)) (q (w 0xe6415e814909ca 0x69408a813b073a 0x183422c806d1056 0x11144ba84b1095a) (w 0x1444081892080db 0x50208ac2c1057a 0xe6c2a3854504fa 0x20240018603022a))) (q (q (w 0x183c32b81a307ae 0x3a407884c7096e 0x10bc216813909ca 0x1b431886530cd6) (w 0xe22284b1095a 0x1b633581030a89 0xcfc09d88110711 0x183422c839b073a)) (q (w 0x17340d0406d80da 0x394288816b0a8e 0x1b410e822100e2 0x41407885ff0cae) (w 0x12b426384c9098a 0x23404484450962 0x2184213406d8006 0x39c2e840e589ca))))) (q (q (q (q (w 0x131c0a240e78202 0x298c21e87730a62 0x4642ac825d0536 0x1db43798939168e) (w 0x3c62b3809c81d3 0x52080c00b15fd 0x4560058103851e 0xa209cc9850189)) (q (w 0x1374251413b95e6 0x6dc4f4410f821e 0x73437041318262 0x1dfa0a2c5210d3e) (w 0xa405f40db81b6 0xb4253414986c6 0x4540a4402d8062 0x322018c131001a))) (q (q (w 0x32615482ab04ba 0x13ac062848107b9 0x54400680090212 0xb40db8031024a) (w 0x6dc0188125021e 0x382004c02d0012 0x4c400481151052 0x3e44a980748013)) (q (w 0x6dc0d7811502f6 0x3608a80750246 0x48c00680930365 0x4540db807502ee) (w 0x340568102801b 0x240778076805b 0x6740db8065022a 0x36006802d022a)))) (q (q (q (w 0x280a016c13909d5 0x1a8c445895303b2 0x4541de80130f1e 0x124401940318012) (w 0x19609189531072 0x19403bc1450135 0xc42758115005a 0x45403b4031836e)) (q (w 0x6bc03188e880cb 0x1940918953128e 0x13ac26c803080cb 0x6dc032855d036e) (w 0x23142974031801a 0x1d0410d8137044e 0x2bcc236800900f6 0x342ae845d0816))) (q (q (w 0x20ec081400d8062 0xc400681b7001e 0xc644d8180801b 0x34000820100cd) (w 0x37c54540658276 0x240db811d123e 0x640e3871e80ef 0x6dc01640198c42)) (q (w 0x2403b80190026 0x3403280bf04a2 0x45c2404013822a 0x661e7841f0846) (w 0x20408480970179 0x6dc00c80330162 0x49c1fa82e70012 0x3c2004c11501c2)))))) (q (q (q (q (q (w 0x12041e7846f0b92 0xee4000800901f2 0x454006801307e2 0x4c07081270946) (w 0x26081800d022a 0x38400489650205 0x1c08a800d0026 0x38406581488013)) (q (w 0x26004855c8027 0x45407889ab00cd 0x4c0008009001a 0x1c5a004c115001a) (w 0x14d450080ad051e 0x1fa006c8eb03c6 0x4e0f2802302ea 0x27ea00cc3790735))) (q (q (w 0xd6452140238192 0x9040718022805b 0x1f448280fc8047 0x19613b87fc8067) (w 0x19e21482410066 0x19c05a809100c9 0x1f643f0809d0f12 0x66c2b3827515fe)) (q (w 0xe9432840658002 0x44409a812d108a 0xce12089c90066 0x1a1c01486f70de1) (w 0x173c3e985f9112e 0xcc05a8b3b04ce 0x2bfc3dc87fd06fa 0x5c4214856704ea)))) (q (q (q (w 0xce0048065162a 0x2032c1111391 0x19407f40338066 0xcc58540678226) (w 0x1de02889948067 0xa2413483390285 0x19440885cf0bf2 0x2a6a032c17106fa)) (q (w 0x2d2019c0070066 0x29c479407b80ca 0x24b4453407f8226 0x19408f40938046) (w 0x1ff4222813c812f 0x26e04885670e4e 0x2a6c04d80970169 0x2c545848b030066))) (q (q (w 0xfa402b409795fe 0xde41bb88bf1656 0x250c10585d3013e 0x1abc41582c30892) (w 0x26e39c817101fa 0x202459d80670169 0x1bc41bd80c30c06 0x1fd404d80290f72)) (q (w 0x2c5454d85670f72 0x2c2457f80970066 0x132c3144033800e 0x9d4004803280cf) (w 0x5042a340338002 0x4440114097888a 0x1dc011409b80fa 0x134427240238482))))) (q (q (q (q (w 0x198404b4077887e 0x6a00cc6030032 0x6e05a80910572 0x217c34380d504d1) (w 0xdf430186050bee 0x14c401e8398812f 0x28c1728b46807b 0x144c06c80451222)) (q (w 0x51c067409d8066 0x33a04fc0450216 0x12c456801f00b2 0xc4c24d801d00fe) (w 0x2d1c49c81110672 0x31c0d385c90946 0x66c2b5809f087a 0x404e80330152))) (q (q (w 0x166449823a803f 0x39a03fc56b1525 0x29440f847b05e2 0x2ac075804f01e6) (w 0x234072806d098a 0x12c400184ad0112 0x13e13980ae8007 0xdf4032825503d9)) (q (w 0x1b622287f70f0a 0x3041be80970185 0x1f1c3d1877b0f9a 0x1b6419806d0113) (w 0xdf4032889d0185 0x1f043e787e30fba 0x1afa04bc77f0f56 0xab440f802d020a)))) (q (q (q (w 0x1c643c085470882 0x13c4160839c805b 0x15bc01683ef00ae 0x1de406183850e32) (w 0xa8c1a6804e805b 0x146c2a382ad1486 0x14a027c2410a1a 0x22941e9809300fa)) (q (w 0x6c016804f1086 0x183445f86870602 0x1394329864d0c92 0x1df43c58785098e) (w 0x95200dc7810e32 0x1f543fb813d00ca 0x19a404d8816805b 0xc4d586d6809f))) (q (q (w 0x1943f7873d009e 0x62001c1710ade 0x2cec42b88090e7a 0x15bc00180b50572) (w 0x1c404681a48007 0x272200cc16d01ea 0x1b240828019164a 0x663e8872b1356)) (q (w 0x60434483e901ed 0x6405a82b9000a 0x214c40a84e500ee 0x180c30588091126) (w 0x1f443ed837d0186 0xb400187a70e56 0x2243df40038036 0xe04b806d0006))))))) (q (q (q (q (q (q (w 0x191c251885f12bd 0x131c06e84e50222 0xb1c01d8af902e2 0xcc0018afb00fe) (w 0x128a001c001003e 0x8b2002c93905f2 0xf4531401986ae 0xdf419c85590037)) (q (w 0x1dcc5a38939012a 0x13342a982c4803f 0x11dc3b9802d9036 0xac36e87650946) (w 0x1dca01dc00b0eb6 0x17e444b86870dee 0xec08880ff0b9e 0xac3b2875b0dba))) (q (q (w 0xee000800b0ad6 0x172426380270ed9 0x1d9425184770ee6 0x1a6a013c00b0ec6) (w 0x2a4c223851312d6 0x740058763087a 0x92408080270222 0x66c005828f0ece)) (q (w 0x41c489401d8076 0x1c00e402786ca 0x8d42868b98803b 0xee14e8a150476) (w 0xa8200ec0090039 0x1894067403d921a 0x13e16f85130522 0x9c50080130e2d)))) (q (q (q (w 0x1a1c37b86dd1112 0x192401e85a910be 0x298413086530c8e 0x1dcc3b284c715fe) (w 0x7437c87630eb6 0xa3c00587670eda 0x2bfa009c001000e 0x4e009800b009e)) (q (w 0x9e3c488750ff9 0x2ca01ec2730169 0xa8c05a404f852e 0x15e12080b480a7) (w 0x2d2032c2370169 0x210c05a406d9062 0x1de0ff80b480e3 0x2d203fcab30169))) (q (q (w 0x9ac05a4089855e 0x24e14b80cc811b 0x2d2034c0690169 0x32405a40958142) (w 0x26e51380b4812f 0x2d2011c0230169 0x2b3405a40198032 0x7e00f80b4813b)) (q (w 0x217c34386f70001 0x194c32386490b52 0x1c3b1844709ca 0x1d6c3b284c90ee6) (w 0x1a6c0f286dd0ece 0x1be400a801303de 0x4e005828f003a 0x1dcc00ec5510059))))) (q (q (q (q (w 0x1d6c000802d8eca 0x2c147802b0dba 0x743b2400b8026 0x27e0f380d68027) (w 0x2c3ba80030df5 0x28e00580db0143 0x29609185c90945 0x2ae10d8215141d)) (q (w 0x67439788eb0dd1 0x2ae05480aa815f 0x2c3ae80030df1 0xd4058c007051e) (w 0x214c1098a608167 0x1c441be80c30c16 0x1c04381870b0e0e 0x1c00580a10006))) (q (q (w 0x1e4a058c0b30162 0x286c3cf80b3827a 0x2c37e87950326 0x2d600380b10146) (w 0xae438888570e09 0x1c0c3858707088a 0x2c05180b50006 0x1d72058c0070162)) (q (w 0x2d6147800b006a 0x2f609980570569 0x7434d800d0db9 0x1dcc3b288570586) (w 0x1c549828f0eb6 0xa3c05880b50eda 0x2fc05e80b0817f 0xa3c05e8766817f)))) (q (q (q (w 0x1d9205fc0b1017e 0xae43ad877310ae 0x1d743b680071526 0x31614780bf0016) (w 0x265427e8b4b13e5 0x194c049808510ee 0x131c00e8a610dc2 0x2c00387910eea)) (q (w 0x2fc005879f0f26 0x31e06280b10266 0x1dea012c0250db5 0x128c530847711c2) (w 0x180c305885f10a6 0x2c46180a7163a 0x9406040c9800e 0xf4c41a807d0242))) (q (q (w 0x8c401b823502ea 0x2b44ca82bf094e 0xae44cb80c90126 0xa3c0058133018e) (w 0x2c40628007017e 0x34a060c727006f 0x56c03083a307ca 0x2b441a88271046)) (q (w 0x1e6415688dd149a 0x92030c13300b6 0x31e3e3823104de 0x23c32084b1084d) (w 0x56c44883a312a2 0x20d441386ed1046 0x1840638a4d015a 0x140c12386d1005e)))))) (q (q (q (q (q (w 0x19143ea84a707a6 0x265411a899712ce 0x1f9439880bf0266 0x16c3c2800b0f32) (w 0xdc00387c70162 0x92017c0c50182 0x1f0411886a9010e 0x1f8a01bc7dd0572)) (q (w 0x16e3e786e9003a 0x2b425383d3006d 0x1c3bf813300b6 0x1e54058828f0ece) (w 0x405f802f0016 0x46c097809a805f 0xde0f3829f00fe 0xbc0058029014d))) (q (q (w 0x2c019881c80b7 0xdec02480b680c3 0x159c3c486f10266 0xbc0308037006a) (w 0x223a01bcaff0002 0x9c37840498016 0x4401d4027815a 0x1a1c45f80270fa6)) (q (w 0x17a42fb889310be 0x26bc30186050c12 0x2a6c15c8aff0ffa 0x42b38789000e) (w 0xac401b80610092 0x1b74016875a804f 0xbc147802b005b 0xf402940378002)))) (q (q (q (w 0x202401c8077145a 0xa402d80c30c06 0x25c03e8019006a 0xdc02b80ed1512) (w 0x1a5201dc02f004e 0x262c1e9860300b2 0xab424f839d1162 0x144088809d054e)) (q (w 0x1c005803b0046 0x25c03e8339006a 0xbc01380ed1512 0x2dba011c03700ae) (w 0x2a5c36e837b1352 0x1d743ad802b0df2 0xd6003828f0016 0x1dd43c9801d0f3d))) (q (q (w 0xde014800b0dc2 0x202430180a70185 0x2c37d8b7f0072 0x12fa01dc035000e) (w 0x1efc372873700ce 0x1c01c80910116 0x1b6400e87108073 0xbc42ab80390e0a)) (q (w 0x20242fb885f06e2 0x20fc301821104da 0x29c03c82b9163a 0xdc014800b0076) (w 0x250a01bc02f0046 0x195430780fb07ae 0x285402180410a22 0x16d433080bb007e))))) (q (q (q (q (w 0x1e4434f844900d6 0x2c3ba871d0dfa 0x1542754039800e 0x11c2eb403b89da) (w 0x10da01ec6030cc2 0x1c0b2895d07a6 0xa5401e88091126 0xec10480d1110a)) (q (w 0xdc27e81650072 0x1c00589ab0042 0x8c01a80270ade 0x1fda010c001005e) (w 0xa3c3b687d500f6 0x1c2c3c2800b0f32 0x1bdc3fb40238042 0x225c2fc80290dda))) (q (q (w 0x1e1459d85cf0d0e 0x1c01187c70002 0xbc010870b0faa 0x13f44d787f6806b) (w 0x2cec4048603006a 0x1f1c38580230faa 0x2c01087990f0a 0x4c3ad4021800e)) (q (w 0x4ac0bd80690dba 0x1b404480290266 0xa3c0164013851e 0x4c01d81e7017a) (w 0xbc0138021000e 0x22fc037804c8027 0x180c30485e91126 0x1b74224808713fa)))) (q (q (q (w 0x1d743ad87630d36 0x8e003828f0016 0x14343ae82b90e51 0x65421e822b0266) (w 0x2c0f884ed09d6 0xbc0138021051e 0x13c41a40298026 0x128c153800f01f2)) (q (w 0xec0f380230266 0x2644009802909fa 0xbc01380070016 0x8e2007c0010042) (w 0x3c3b6802f002e 0x128a009c021051e 0x4c00382a70266 0x84007876d002e))) (q (q (w 0x4fa007c02f051e 0x2bcc00740138066 0x67c475811a801f 0x2abc0318a1e802f) (w 0x861ac863b0e76 0x67c04281dd015d 0x8405c807502fe 0x1b32011c1b70dce)) (q (w 0x674195817506b2 0x6dc005802302ee 0x3a00ac28f002a 0x234569400f8012) (w 0x9e00380a08047 0x25402b80190045 0x2d400f801980e2 0x3c289828f004e)))))))) (q (q (q (q (q (w 0x24fc21e80b28047 0x1e7c147875d0132 0x1e5450d800f0016 0x18401180a30016) (w 0x2c0014023800e 0x1d6a001c023000e 0x2d4007828f003e 0x6600785130032)) (q (w 0x2dbc5a38809131d 0xac54b86dd06f6 0xa3c005875d0eb6 0x7e00c800f000e) (w 0xf4c0398bb71285 0x1a7c10480ab0096 0x126c1a680cf093e 0x172421e846d0102))) (q (q (w 0x20c5a38939115a 0x69c4ab84eb09d2 0xc00f8513048e 0x2c0038791001e) (w 0xc4352401f80c2 0x4441e98973034a 0x2a3c19c84a3093e 0x2d1c2e4843d08da)) (q (w 0x6400381a709d2 0x7c00780610006 0x1c1c10984788007 0xf4c02e401f8e22) (w 0x2a3c19c849f1346 0x13a45a385c9087a 0x6438881a7003e 0x1bf437d8061001e)))) (q (q (q (w 0x1c00187030016 0x4a415a40038012 0xc4cb80650236 0x9d200fcaff00ae) (w 0x743fe40238016 0x1e243ec801d8de2 0x2bfc4cb80170ace 0xf4c01240178006)) (q (w 0x4cc15b8447094e 0x159c54d87d30022 0x2bfc00f80070046 0x4658180170006) (w 0x44001809f001d 0x159c3c487d9003a 0x78401040098012 0x27c00a80188023))) (q (q (w 0x5e0018009001e 0x1d9200cc0a5001d 0x14fc005801901d2 0xc04f8767002a) (w 0x76147800f0012 0x16444bc8b4f0219 0x23e402f80cf008a 0x144c4b3823d036a)) (q (w 0x4cc522899502ea 0x1c049800f001a 0x24007809f0022 0x265c00b8003003a) (w 0x1dca003c003003a 0x6408c825d0036 0x2d1c49c83390ab2 0x1d743ad86dd06f6))))) (q (q (w 0x3c289828f0016 0x4cc47c8004801b 0x1c006800f0a26 0x13aa002c0030012) (w 0x140db8015034e 0x4001800f0012 0x1d8405480128003 0x2c147800f0002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z820,Z1867,Z3613⟩,⟨Z307,(R u82 Z1103 82),(R (R Z2115 u109 109) u121 121),Z3866⟩,⟨Z462,(R u18 Z1303 18),(R u115 Z2624 115),Z3968⟩,⟨Z694,Z1513,(R (R Z3119 u123 123) u128 128),(R Z4057 u93 93)⟩⟩,⟨⟨(R u1 Z99 1),(R u18 Z890 18),(R u98 Z1943 98),Z3647⟩,⟨Z336,Z1161,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3904⟩,⟨Z544,(R u59 Z1350 59),Z2699,Z3989⟩,⟨(R (R Z747 u31 31) u47 47),Z1644,Z3327,Z4079⟩⟩,⟨⟨Z158,(R u115 Z961 115),Z2014,Z3739⟩,⟨Z387,Z1200,Z2329,Z3925⟩,⟨Z590,Z1407,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z782,(R u34 Z1714 34),Z3427,Z4105⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1009 82),Z2051,Z3826⟩,⟨(R u1 Z414 1),Z1227,Z2446,Z3946⟩,⟨Z621,Z1437,Z2989,Z4037⟩,⟨Z804,(R u107 Z1790 107),Z3496,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z824,(R u117 Z1894 117),Z3617⟩,⟨Z315,(R u82 Z1113 82),(R u34 Z2128 34),Z3875⟩,⟨Z498,(R u82 Z1319 82),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3974⟩,⟨Z714,Z1525,(R (R Z3123 u108 108) u128 128),(R Z4063 u93 93)⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z903 82),Z1958,Z3670⟩,⟨Z343,(R (R Z1180 u95 95) u119 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3909⟩,⟨Z550,Z1370,(R u125 (R u117 Z2743 117) 125),Z3994⟩,⟨Z755,(R (R Z1654 u95 95) u128 128),Z3339,Z4085⟩⟩,⟨⟨Z184,Z970,Z2021,Z3759⟩,⟨Z395,Z1212,Z2333,(R Z3930 u109 109)⟩,⟨Z597,Z1421,(R (R Z2906 u119 119) u128 128),Z4021⟩,⟨Z786,(R u98 Z1735 98),Z3456,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),Z1021,Z2055,Z3831⟩,⟨(R u65 Z434 65),Z1234,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3952⟩,⟨Z630,Z1441,(R u63 (R u59 Z3025 59) 63),Z4042⟩,⟨Z808,(R u34 Z1802 34),Z3536,(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z3632⟩,⟨Z320,(R u82 Z1120 82),(R u98 Z2148 98),Z3895⟩,⟨Z512,(R u82 Z1328 82),(R Z2671 u51 51),(R Z3980 u126 126)⟩,⟨Z719,(R (R Z1551 u93 93) u126 126),(R (R Z3201 u61 61) u64 64),Z4067⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z912 82),(R (R Z1984 u47 47) u55 55),Z3688⟩,⟨Z348,Z1185,Z2241,(R Z3917 u126 126)⟩,⟨(R u107 Z556 107),(R (R Z1390 u95 95) u123 123),Z2753,Z4009⟩,⟨(R (R Z774 u95 95) u111 111),Z1659,Z3375,Z4096⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z984 18),Z2031,Z3763⟩,⟨Z401,Z1216,Z2343,Z3936⟩,⟨(R Z613 u108 108),Z1426,(R u59 Z2915 59),Z4027⟩,⟨Z790,(R u98 (R Z1745 u66 66) 98),Z3463,(R Z4125 u109 109)⟩⟩,⟨⟨Z276,Z1052,Z2059,Z3849⟩,⟨(R u65 Z443 65),Z1254,(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R u59 Z3073 59),Z4048⟩,⟨Z812,(R u98 Z1826 98),Z3560,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z3639⟩,⟨Z331,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3900⟩,⟨(R Z536 u43 43),(R u82 Z1334 82),(R u115 Z2681 115),(R Z3985 u93 93)⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),Z3320,Z4075⟩⟩,⟨⟨(R u65 Z128 65),Z948,(R (R Z2009 u111 111) u119 119),Z3725⟩,⟨Z375,Z1191,(R (R Z2297 u47 47) u61 61),Z3921⟩,⟨Z565,Z1394,(R u117 Z2783 117),Z4013⟩,⟨Z778,(R u98 (R u65 Z1689 65) 98),Z3399,Z4100⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z999 82),Z2044,Z3799⟩,⟨Z405,Z1223,Z2370,Z3940⟩,⟨(R Z617 u108 108),Z1430,Z2965,(R Z4033 u126 126)⟩,⟨Z794,(R u107 Z1777 107),Z3488,(R Z4131 u109 109)⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1081 18),Z2070,Z3856⟩,⟨(R u65 Z450 65),(R (R Z1286 u93 93) u121 121),(R u98 (R u82 Z2583 82) 98),Z3964⟩,⟨(R (R Z668 u93 93) u109 109),Z1502,(R u59 Z3080 59),(R Z4052 u93 93)⟩,⟨Z816,(R u98 Z1838 98),Z3591,(R Z4165 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z821,(R Z1875 u53 53),Z3614⟩,⟨Z308,(R u82 Z1107 82),Z2117,Z3868⟩,⟨Z472,(R u18 Z1305 18),(R u115 Z2630 115),Z3969⟩,⟨Z695,Z1514,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4058 u93 93)⟩⟩,⟨⟨(R u1 Z100 1),(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),Z3651⟩,⟨Z340,(R (R Z1177 u95 95) u119 119),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3905⟩,⟨(R u107 Z545 107),(R u59 Z1351 59),(R u125 (R u117 Z2731 117) 125),Z3991⟩,⟨(R (R Z748 u31 31) u47 47),Z1646,Z3328,Z4080⟩⟩,⟨⟨Z159,(R u115 Z962 115),Z2016,Z3741⟩,⟨Z388,Z1202,Z2330,Z3926⟩,⟨Z591,Z1411,(R (R Z2881 u55 55) u64 64),(R Z4018 u93 93)⟩,⟨Z783,(R u34 Z1719 34),Z3434,Z4106⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1010 82),Z2052,Z3827⟩,⟨(R u1 Z417 1),Z1228,(R (R Z2458 u47 47) u64 64),Z3947⟩,⟨Z622,Z1438,Z3007,Z4038⟩,⟨Z805,(R u115 Z1791 115),Z3498,(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z825,(R Z1900 u109 109),Z3618⟩,⟨Z317,(R u82 Z1114 82),(R u34 Z2131 34),Z3878⟩,⟨Z501,(R u82 Z1322 82),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3977⟩,⟨Z715,Z1538,(R (R Z3198 u61 61) u64 64),(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z906 82),(R (R Z1979 u47 47) u55 55),Z3680⟩,⟨Z345,(R (R Z1181 u95 95) u119 119),Z2235,Z3914⟩,⟨(R u107 Z551 107),Z1375,(R u125 (R u117 Z2744 117) 125),(R Z3997 u109 109)⟩,⟨(R Z771 u95 95),(R (R Z1655 u95 95) u128 128),Z3341,Z4086⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z972 18),Z2025,Z3760⟩,⟨Z398,Z1213,Z2338,Z3931⟩,⟨Z599,Z1423,(R (R Z2907 u119 119) u128 128),Z4022⟩,⟨Z787,(R u98 Z1736 98),Z3458,Z4112⟩⟩,⟨⟨(R Z270 u2 2),Z1023,Z2056,Z3832⟩,⟨(R u65 Z437 65),Z1235,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3954⟩,⟨Z631,Z1446,(R u63 (R u59 Z3031 59) 63),Z4043⟩,⟨Z809,(R u34 Z1803 34),Z3540,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z3633⟩,⟨Z328,(R u82 Z1121 82),(R u98 Z2151 98),Z3896⟩,⟨Z513,(R u82 Z1329 82),(R u115 Z2678 115),Z3982⟩,⟨Z720,Z1606,Z3317,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),Z3697⟩,⟨Z349,Z1187,Z2242,Z3918⟩,⟨(R u107 Z557 107),(R Z1391 u123 123),Z2767,Z4010⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z3380,(R Z4097 u121 121)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z985 18),Z2039,Z3764⟩,⟨Z402,Z1217,Z2344,(R Z3937 u121 121)⟩,⟨(R Z614 u108 108),Z1427,(R u59 Z2916 59),Z4030⟩,⟨Z791,Z1746,Z3464,(R Z4126 u109 109)⟩⟩,⟨⟨Z281,(R u117 Z1053 117),Z2060,Z3850⟩,⟨(R u65 Z446 65),Z1259,(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126)⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),(R u59 Z3074 59),(R Z4049 u126 126)⟩,⟨Z813,(R u98 Z1828 98),Z3561,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨Z88,(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3641⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3901⟩,⟨Z539,Z1337,(R u115 Z2682 115),(R Z3986 u93 93)⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z3321,(R Z4076 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u115 Z950 115),(R (R Z2010 u111 111) u119 119),Z3726⟩,⟨Z378,Z1192,(R (R Z2299 u47 47) u61 61),Z3922⟩,⟨Z575,Z1400,(R u117 Z2789 117),Z4014⟩,⟨Z779,(R u98 (R u65 Z1692 65) 98),Z3405,(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1000 82),Z2045,Z3800⟩,⟨Z406,Z1224,(R (R Z2376 u109 109) u126 126),Z3943⟩,⟨Z618,Z1432,Z2966,(R Z4034 u93 93)⟩,⟨Z795,(R u115 (R u107 Z1780 107) 115),Z3489,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1089 18),Z2083,Z3857⟩,⟨(R u65 Z452 65),Z1288,(R u98 (R u82 Z2586 82) 98),(R Z3965 u93 93)⟩,⟨(R (R Z669 u93 93) u109 109),Z1503,(R u59 Z3081 59),(R Z4053 u93 93)⟩,⟨Z817,(R u98 Z1841 98),Z3595,(R (R Z4166 u121 121) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z822,(R Z1877 u53 53),Z3615⟩,⟨Z309,(R u82 Z1108 82),(R u34 Z2125 34),Z3873⟩,⟨Z486,(R u18 Z1306 18),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3971 u109 109)⟩,⟨Z702,Z1515,(R (R Z3121 u108 108) u123 123),(R Z4061 u93 93)⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z901 82),(R u98 Z1948 98),Z3661⟩,⟨Z341,(R Z1178 u119 119),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3906⟩,⟨(R u107 Z547 107),(R u59 Z1357 59),(R u117 Z2733 117),Z3992⟩,⟨(R (R Z749 u31 31) u47 47),Z1649,Z3335,(R Z4083 u109 109)⟩⟩,⟨⟨(R Z164 u2 2),(R u115 Z963 115),Z2019,Z3756⟩,⟨Z389,Z1210,Z2331,Z3927⟩,⟨Z593,Z1413,(R (R Z2883 u55 55) u64 64),Z4019⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),Z3439,Z4107⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1011 82),Z2053,Z3829⟩,⟨(R u1 Z426 1),Z1229,(R (R Z2459 u47 47) u64 64),Z3949⟩,⟨Z625,Z1439,(R (R Z3016 u121 121) u126 126),(R Z4040 u109 109)⟩,⟨Z806,(R u115 (R u107 Z1792 107) 115),Z3506,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z828,Z1905,Z3619⟩,⟨Z318,(R u82 Z1115 82),(R u34 Z2135 34),Z3879⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2647,(R Z3978 u121 121)⟩,⟨Z716,Z1540,(R (R Z3199 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z907 82),(R (R Z1982 u47 47) u55 55),Z3682⟩,⟨Z346,Z1182,Z2236,(R Z3915 u121 121)⟩,⟨(R u107 Z554 107),Z1381,(R u125 (R u117 Z2746 117) 125),(R Z3998 u109 109)⟩,⟨(R Z772 u111 111),(R (R Z1656 u95 95) u128 128),Z3351,Z4090⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z974 18),Z2028,Z3761⟩,⟨Z399,Z1214,Z2339,Z3932⟩,⟨Z605,Z1424,(R (R Z2909 u119 119) u128 128),(R Z4024 u109 109)⟩,⟨Z788,(R u98 Z1737 98),Z3460,(R Z4113 u126 126)⟩⟩,⟨⟨(R Z272 u2 2),Z1037,Z2057,Z3842⟩,⟨(R u65 Z440 65),Z1236,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3957⟩,⟨Z632,Z1455,(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4046⟩,⟨Z810,(R u34 Z1810 34),Z3542,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z3635⟩,⟨Z329,Z1126,(R u98 Z2152 98),Z3897⟩,⟨Z517,(R u82 Z1331 82),(R u115 Z2679 115),Z3983⟩,⟨Z721,Z1617,Z3318,Z4070⟩⟩,⟨⟨(R u65 Z126 65),Z917,(R Z2006 u111 111),Z3704⟩,⟨Z352,Z1188,(R Z2247 u43 43),Z3919⟩,⟨(R u107 Z558 107),(R (R Z1392 u95 95) u123 123),(R Z2776 u53 53),(R Z4011 u121 121)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z3392,(R Z4098 u121 121)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z997 82),Z2041,Z3793⟩,⟨Z403,Z1218,Z2345,Z3938⟩,⟨(R Z615 u108 108),Z1428,Z2922,(R Z4031 u121 121)⟩,⟨Z792,Z1753,Z3465,(R Z4129 u109 109)⟩⟩,⟨⟨Z287,(R u117 Z1059 117),Z2063,Z3854⟩,⟨(R u65 Z447 65),Z1264,(R u34 (R u18 Z2561 18) 34),Z3962⟩,⟨Z646,Z1500,(R u59 Z3075 59),(R Z4050 u93 93)⟩,⟨Z814,(R u98 Z1829 98),Z3582,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z886 18),(R u98 Z1936 98),Z3642⟩,⟨Z333,(R (R Z1154 u31 31) u55 55),(R u107 Z2211 107),(R Z3902 u93 93)⟩,⟨(R u107 Z542 107),Z1341,Z2690,Z3987⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),Z3323,Z4077⟩⟩,⟨⟨(R u65 Z130 65),(R u115 Z952 115),Z2011,Z3733⟩,⟨Z385,Z1197,(R (R Z2300 u47 47) u61 61),Z3923⟩,⟨Z586,Z1401,(R Z2805 u126 126),(R Z4015 u126 126)⟩,⟨Z780,(R u98 (R u65 Z1694 65) 98),Z3422,(R Z4102 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1007 82),Z2046,Z3813⟩,⟨(R u1 Z408 1),Z1225,(R (R Z2380 u109 109) u126 126),Z3944⟩,⟨Z619,Z1433,Z2977,Z4035⟩,⟨Z796,(R u107 Z1781 107),Z3491,Z4137⟩⟩,⟨⟨Z300,(R u18 Z1094 18),(R Z2088 u43 43),Z3860⟩,⟨Z459,(R u18 Z1297 18),(R u98 (R u82 Z2587 82) 98),Z3966⟩,⟨(R (R Z670 u93 93) u109 109),Z1504,(R Z3097 u64 64),(R (R Z4055 u93 93) u109 109)⟩,⟨Z818,Z1852,Z3596,(R Z4167 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z823,(R u117 Z1881 117),Z3616⟩,⟨Z310,(R u82 Z1109 82),(R u34 Z2126 34),Z3874⟩,⟨Z497,(R u82 Z1316 82),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3972⟩,⟨Z704,Z1516,(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z902 82),(R u98 Z1949 98),Z3665⟩,⟨Z342,(R (R Z1179 u95 95) u119 119),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),(R Z3908 u109 109)⟩,⟨(R u107 Z548 107),(R u59 Z1361 59),(R u125 (R u117 Z2735 117) 125),Z3993⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1653 u95 95),Z3337,(R Z4084 u109 109)⟩⟩,⟨⟨Z172,Z964,Z2020,Z3758⟩,⟨Z391,Z1211,Z2332,Z3928⟩,⟨Z594,Z1418,(R (R Z2884 u55 55) u64 64),Z4020⟩,⟨Z785,(R u98 Z1730 98),Z3452,Z4110⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1012 82),Z2054,Z3830⟩,⟨Z429,Z1231,(R (R Z2460 u47 47) u64 64),(R Z3951 u109 109)⟩,⟨Z628,Z1440,(R u63 (R u59 Z3019 59) 63),Z4041⟩,⟨Z807,(R u34 Z1801 34),Z3517,(R Z4147 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z3620⟩,⟨Z319,(R u82 Z1119 82),(R u34 Z2137 34),Z3881⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),(R Z2670 u51 51),Z3979⟩,⟨Z718,(R (R Z1548 u93 93) u126 126),(R (R Z3200 u61 61) u64 64),Z4066⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z910 82),(R (R Z1983 u47 47) u55 55),Z3684⟩,⟨Z347,Z1184,Z2240,Z3916⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R (R u117 Z2749 117) u119 119),Z4000⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z3359,Z4095⟩⟩,⟨⟨Z194,(R u18 Z981 18),Z2029,Z3762⟩,⟨Z400,Z1215,Z2341,Z3933⟩,⟨Z612,Z1425,(R (R Z2910 u119 119) u128 128),Z4025⟩,⟨Z789,(R u98 Z1739 98),Z3462,(R Z4124 u109 109)⟩⟩,⟨⟨Z275,(R Z1048 u53 53),Z2058,Z3848⟩,⟨(R u65 Z441 65),Z1248,(R (R Z2487 u108 108) u128 128),(R Z3958 u121 121)⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),Z3071,(R Z4047 u121 121)⟩,⟨Z811,(R u34 Z1813 34),Z3543,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3637⟩,⟨Z330,Z1129,(R u98 Z2160 98),Z3899⟩,⟨Z518,(R u82 Z1332 82),(R u115 Z2680 115),Z3984⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),Z3319,Z4072⟩⟩,⟨⟨(R u65 Z127 65),(R Z941 u51 51),(R (R Z2008 u111 111) u119 119),Z3706⟩,⟨Z353,Z1190,Z2285,Z3920⟩,⟨Z559,(R (R Z1393 u95 95) u123 123),(R Z2778 u53 53),(R Z4012 u121 121)⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),Z3395,Z4099⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z998 82),Z2042,Z3794⟩,⟨Z404,Z1222,Z2368,(R Z3939 u126 126)⟩,⟨(R Z616 u108 108),Z1429,(R u59 Z2928 59),Z4032⟩,⟨Z793,(R (R Z1770 u43 43) u51 51),Z3467,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨Z293,(R u117 Z1065 117),Z2064,Z3855⟩,⟨(R u65 Z449 65),(R Z1282 u93 93),(R u98 (R u82 Z2577 82) 98),Z3963⟩,⟨(R (R Z667 u93 93) u109 109),Z1501,(R u59 Z3079 59),(R Z4051 u93 93)⟩,⟨Z815,(R u98 Z1837 98),Z3589,(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z887 18),(R u98 Z1942 98),Z3644⟩,⟨Z334,(R (R Z1155 u31 31) u55 55),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3903⟩,⟨Z543,(R u59 Z1345 59),Z2691,Z3988⟩,⟨(R Z746 u47 47),Z1643,Z3325,(R Z4078 u126 126)⟩⟩,⟨⟨Z146,Z960,Z2013,Z3735⟩,⟨Z386,Z1198,(R (R Z2302 u47 47) u61 61),(R Z3924 u93 93)⟩,⟨Z588,Z1406,Z2859,(R Z4016 u126 126)⟩,⟨Z781,(R u98 (R u65 Z1695 65) 98),Z3424,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1008 82),Z2047,Z3823⟩,⟨(R u1 Z411 1),Z1226,Z2435,(R Z3945 u93 93)⟩,⟨Z620,Z1436,Z2978,Z4036⟩,⟨Z797,(R u115 (R u107 Z1789 107) 115),Z3495,(R Z4138 u121 121)⟩⟩,⟨⟨Z304,(R u18 Z1095 18),(R u107 Z2094 107),Z3861⟩,⟨Z460,(R u18 Z1299 18),(R u115 Z2623 115),Z3967⟩,⟨Z671,Z1510,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4056 u93 93)⟩,⟨Z819,Z1854,Z3604,Z819⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
