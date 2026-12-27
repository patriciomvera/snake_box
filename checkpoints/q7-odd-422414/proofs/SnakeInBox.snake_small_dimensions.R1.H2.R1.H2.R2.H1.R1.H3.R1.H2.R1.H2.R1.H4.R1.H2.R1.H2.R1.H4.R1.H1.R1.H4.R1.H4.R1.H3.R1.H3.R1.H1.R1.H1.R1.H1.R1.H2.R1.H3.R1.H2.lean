import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362083414) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 58829174317131) (lf 7986896983)) (node (lf 1140973575) (lf 35737416622125) (lf 50033618231379) (lf 3326245)) (node (lf 47830433718291) (lf 100617260679318) (lf 977398781112287384) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 1581121) (lf 132506789404873) (lf 11677769774))) (node (node (node (lf 13355786375) (lf 827488) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 14027432139) (lf 136904835801273)) (node (lf 113811198697607) (lf 132504104607919) (lf 14564368595) (lf 3342663)) (node (lf 118209782145171) (lf 101717107974297) (lf 14832738461) (lf 100066027552796)) (node (lf 4362346513) (lf 614467) (lf 62129722712141) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 16644874360) (lf 1138699) (lf 1138699)) (lf 95669055742114) (lf 4058707078566841466894) (lf 1056887)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 4353854988144777773078) (lf 3309933)) (node (lf 119307817394325) (lf 9150449853405433594024) (lf 4722803383716721328160) (lf 12215148598)) (node (lf 105563922038928) (lf 98530627489893313900199942) (lf 7449731119) (lf 933946))) (node (node (lf 15944059559947) (lf 1433647) (lf 53331750395921) (lf 3187075)) (node (lf 12013756563) (lf 16443154581) (lf 53332287348761) (lf 113259361976336)) (node (lf 3959644179) (lf 12953559221) (lf 4353927054535982596166) (lf 868387)) (node (lf 1876137) (lf 5973286983) (lf 531488535422451794) (lf 786499)))) (node (node (node (node (lf 1204363) (lf 14362165334) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 99740291179273090748661770) (lf 7986667575)) (node (lf 3154239499) (lf 62125695688721) (lf 63228026183699) (lf 3211577)) (node (lf 47832447000599) (lf 35737953558569) (lf 51133398212635) (lf 10201284632)) (node (lf 423372451980984342) (lf 4722659250934311682080) (lf 136905372803273) (lf 131953073193006))) (node (node (node (lf 11208417415) (lf 16107044960) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 14832771277) (lf 1121530463204868280)) (node (lf 927837190414786694) (lf 132503030833297) (lf 14832836821) (lf 3277139)) (node (lf 963870385950048390) (lf 136902151184567) (lf 6510338127) (lf 117658213859356)) (node (lf 53328528777241) (lf 1679561) (lf 132507057627309) (lf 136351656640566))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 936862535504150670) (lf 974911)) (node (lf 7674638256168252833928) (lf 100067571941522) (lf 119311441748119) (lf 3309941)) (node (lf 119309428007049) (lf 32439015923739) (lf 106994141352965631956762658) (lf 12886237248)) (node (lf 811043) (lf 127007486189767) (lf 132507057856721) (lf 117660629778496))) (node (node (lf 95118293049483) (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 3293443)) (node (lf 46730922074131) (lf 65424767508503) (lf 66526963769417) (lf 15369109520)) (node (lf 6107389979) (lf 12685058205) (lf 128108608413863) (lf 933923)) (node (lf 1026919682631073954) (lf 14564270279) (lf 2007157) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 786522) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 13691871370) (lf 66528306077785)) (node (lf 5301985295) (lf 62126769446929) (lf 14363033811) (lf 3178821)) (node (lf 5838659591) (lf 66524279136281) (lf 423388398255423514) (lf 126454038577176)) (node (lf 1318945) (lf 106115557105825) (lf 9150634525732254580904) (lf 105565330604086))) (node (node (node (lf 9740205152083120300038) (lf 15436914790) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1400875) (lf 15906480269) (lf 2007261)) (node (lf 97316511015053) (lf 132504104607889) (lf 16443416725) (lf 3211609)) (node (lf 84122774184073) (lf 106115288703129) (lf 778331) (lf 126454307012636)) (node (lf 53330676293657) (lf 1876173) (lf 7584211047) (lf 14362001466))) (node (node (node (lf 13624254603) (lf 16107061360) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 113813011087502) (lf 576525630872207422)) (node (lf 5570256915) (lf 12416622771) (lf 972895731106496662) (lf 3219847)) (node (lf 7969822186296669536392) (lf 279255615845777434) (lf 893029) (lf 14362632278)) (node (lf 1859747) (lf 127008023109831) (lf 132506990739664) (lf 15369502784))) (node (node (lf 112711552868493) (lf 97318524477583) (lf 114912858284177) (lf 3244303)) (node (lf 99516339658901) (lf 4353710855362368028694) (lf 136903762043093) (lf 9664610320)) (node (lf 3394471143134332141580) (lf 4362592303) (lf 127008761233574) (lf 100067235512366)) (node (lf 56628540153895) (lf 15638077641) (lf 136905641074869) (lf 13825253454)))) (node (node (node (node (lf 4764917767) (lf 868442) (lf 4764917767) (lf 4764917767)) (lf 7046766631) (lf 6241755211) (lf 4722911483302723125304)) (node (lf 96216999387271) (lf 106114751783081) (lf 1744981) (lf 3293509)) (node (lf 118207768879251) (lf 66524816023593) (lf 53332555816989) (lf 136349643374616)) (node (lf 6509830173) (lf 106115490054304) (lf 495455339820105770) (lf 12214550582))) (node (node (node (lf 92919001391241) (lf 16108003440) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 44535523139599) (lf 1810621)) (node (lf 97316510998665) (lf 8855301943827363070096) (lf 48934106587159) (lf 3309923)) (node (lf 119307817394327) (lf 136902151184553) (lf 53332555735073) (lf 136349911810076)) (node (lf 106113677893777) (lf 56630687899719) (lf 7449960527) (lf 1876026))) (node (node (lf 11476885643) (lf 12684992653) (lf 62128917192783) (lf 8657969249)) (node (lf 14161191059) (lf 12685090997) (lf 1777753) (lf 95667175669776)) (node (lf 1946378251) (lf 35738222026781) (lf 1941733) (lf 1335392)) (node (lf 1417379) (lf 963883583378350214) (lf 1085497268139327664) (lf 12885835840))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 1080978823360118984) (lf 3195173)) (node (lf 954848893111279762) (lf 100617327796375) (lf 136903762043033) (lf 10939990040)) (node (lf 121506572181645) (lf 516155) (lf 62129454243881) (lf 113261375242286)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 8121147495) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 58829979639883) (lf 7986896951)) (node (lf 3154255887) (lf 35737416622121) (lf 63228026200147) (lf 3162407)) (node (lf 1677910023) (lf 1515577) (lf 1117012018828214424) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 132506789404841) (lf 15369355310))) (node (node (node (lf 10134610055) (lf 1876064) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 14832738507) (lf 136905574121688)) (node (lf 783705509597364358) (lf 132503030849681) (lf 14832804051) (lf 3244363)) (node (lf 118209782145159) (lf 136901614297269) (lf 121510263619740) (lf 10469457948)) (node (lf 6509830161) (lf 680003) (lf 13429734148748914294828) (lf 12214681654))) (node (node (node (lf 1812062219) (lf 15435907174) (lf 1812062219) (lf 1812062219)) (lf 94569476931722) (lf 4058707078016750108686) (lf 1056879)) (node (lf 7674638247921714299016) (lf 100617462112403) (lf 4353854988144777674774) (lf 3342701)) (node (lf 101715094446217) (lf 9150418326558640242840) (lf 4722803383716452892704) (lf 475171)) (node (lf 319523) (lf 98531217785703672605851654) (lf 1974385) (lf 16643981370))) (node (node (lf 24740957921293) (lf 61026049777679) (lf 62128917192777) (lf 3195139)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 66526426882073) (lf 117657408552976)) (node (lf 6107127827) (lf 106115557073053) (lf 4353927054535982596134) (lf 1335402)) (node (lf 1482925) (lf 5973352521) (lf 531488535422451762) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 99740291233316286277107722) (lf 113038991888536552793096246)) (node (lf 5301723147) (lf 62126769446957) (lf 102157552558725185994768402) (lf 3277117)) (node (lf 3691175955) (lf 35737953558553) (lf 423388948615282762) (lf 10201333784)) (node (lf 423372451980984334) (lf 4722659250934043246624) (lf 136905372803241) (lf 11677876270))) (node (node (node (lf 13355901063) (lf 933984) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 15906513101) (lf 136904768684216)) (node (lf 927837190347636870) (lf 106114751733905) (lf 16443449557) (lf 3293523)) (node (lf 1253401) (lf 101717107875993) (lf 794719) (lf 10469720092)) (node (lf 53328528777233) (lf 1745097) (lf 15906480301) (lf 12885426234))) (node (node (node (lf 9597722763) (lf 16107044970) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 936862535504150670) (lf 909407)) (node (lf 1204243) (lf 1482805) (lf 119311441649815) (lf 3162487)) (node (lf 6789122479188201341064) (lf 279256166205636650) (lf 15302680738) (lf 13825064995)) (node (lf 1368227) (lf 113812943986823) (lf 132507057856689) (lf 12885639232))) (node (node (lf 112710479093899) (lf 4058562945234340462606) (lf 132505178595533) (lf 3326211)) (node (lf 86321931657363) (lf 65424633159703) (lf 53332287234073) (lf 126453501706256)) (node (lf 10470252690) (lf 12684992669) (lf 127558852821190) (lf 1335410)) (node (lf 1368103) (lf 15638012103) (lf 13724918087123332661300) (lf 117661569302606)))) (node (node (node (node (lf 2617368583) (lf 827482) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 13826089098) (lf 4722911483303528562776)) (node (lf 81605370723237347941498886) (lf 106114751783085) (lf 117661972979858) (lf 3195205)) (node (lf 5838921751) (lf 35737953542169) (lf 1810525) (lf 10201415704)) (node (lf 2214830105) (lf 106115288670369) (lf 9150666052578913616040) (lf 12214362166))) (node (node (node (lf 84122371432583) (lf 868453) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 8707854109071898132620) (lf 2007229)) (node (lf 97316511015049) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 3277145)) (node (lf 101715094462613) (lf 136902151184565) (lf 778327) (lf 10469851164)) (node (lf 53330676293649) (lf 1876181) (lf 7584211023) (lf 737338))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 1712209) (lf 8658034801)) (node (lf 10134659219) (lf 12685058227) (lf 118761685926038) (lf 83572547584016)) (node (lf 7969822190145161576584) (lf 1548349) (lf 958565) (lf 737315)) (node (lf 434211) (lf 118211393151111) (lf 132506990739632) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 96218744414351) (lf 132505178595473) (lf 3162391)) (node (lf 117108525703317) (lf 4353710854812276670486) (lf 119311441764505) (lf 136349106503696)) (node (lf 86322065875085) (lf 532543) (lf 1908841) (lf 11677417518)) (node (lf 30239724199943) (lf 14027399305) (lf 16443416757) (lf 15369617486)))) (node (node (node (node (lf 4765048839) (lf 16107044954) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 7315497035) (lf 136905641238745)) (node (lf 113809185431687) (lf 97318524493969) (lf 5973385299) (lf 3342661)) (node (lf 100615582834823) (lf 66524816023577) (lf 53332555767837) (lf 10469269532)) (node (lf 2214797329) (lf 106115489988768) (lf 495455339819909162) (lf 12214599734))) (node (node (node (lf 110511187435657) (lf 933989) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 61028197556239) (lf 16443613373)) (node (lf 114910844559501) (lf 1466419) (lf 48934106488855) (lf 3211625)) (node (lf 101715094462601) (lf 136902151184537) (lf 4722803383716721393744) (lf 11677319203)) (node (lf 106113677861009) (lf 56630687948871) (lf 7449960495) (lf 15435874362))) (node (node (lf 13624369291) (lf 15906349229) (lf 53331750412305) (lf 8657969217)) (node (lf 10403111059) (lf 12416622741) (lf 53332287348821) (lf 100065222246416)) (node (lf 3959660571) (lf 33539064438813) (lf 2007269) (lf 1876131)) (node (lf 1482915) (lf 1035941177416278150) (lf 64329148424243) (lf 136352327729216))) (node (node (lf 1171471) (lf 96768768655502) (lf 941365585509941392) (lf 3227941)) (node (lf 954862087250813074) (lf 101167352135846) (lf 136903762026649) (lf 95667712540696)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 66527500755017) (lf 117659421818926)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 8121147479) (lf 13825359950))))) (node (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 50033081278475) (lf 7986798679)) (node (lf 5301739535) (lf 35737416622097) (lf 63228026216531) (lf 3309863)) (node (lf 3691192343) (lf 35737953558581) (lf 51133398278219) (lf 113259898847256)) (node (lf 8117414157133615890572) (lf 4722659250934311747632) (lf 136904835915977) (lf 126455514972206))) (node (node (node (lf 11208351879) (lf 15435874400) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 15906480331) (lf 136905574121656)) (node (lf 927820697673220230) (lf 106114751766673) (lf 16443416787) (lf 3342667)) (node (lf 819738705199775878) (lf 106115288719529) (lf 6510338139) (lf 105563585773596)) (node (lf 6510092321) (lf 811075) (lf 16175177933) (lf 131953610063926))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 114912858267791) (lf 1056831)) (node (lf 7674638256168252850316) (lf 100067639189666) (lf 4353854987594686316566) (lf 3285391)) (node (lf 119307280490633) (lf 9150449853405299277976) (lf 1859683) (lf 1335354)) (node (lf 352291) (lf 98531217821732469624815622) (lf 62129856716849) (lf 12885450816))) (node (node (lf 86321394720907) (lf 4058562945784431853606) (lf 53331750363153) (lf 3227907)) (node (lf 14161436819) (lf 1499191) (lf 66526963769429) (lf 9664413712)) (node (lf 3959644171) (lf 12953559213) (lf 4353927054535982366758) (lf 16107044899)) (node (lf 1876141) (lf 7047159881) (lf 531488535422320690) (lf 868419)))) (node (node (node (node (lf 1335443) (lf 14362230870) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 113813212455051) (lf 2039929)) (node (lf 3154239495) (lf 35737416572945) (lf 102158438002440724053245970) (lf 3326269)) (node (lf 5838659603) (lf 66524816023607) (lf 423388948615282714) (lf 10201374744)) (node (lf 423372451980951566) (lf 106115557171377) (lf 132506789159081) (lf 136351119769646))) (node (node (node (lf 13356032135) (lf 16643981408) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 14027432077) (lf 1121530463204868280)) (node (lf 79724190736521) (lf 132504104607913) (lf 14564368533) (lf 3342675)) (node (lf 48932092846103) (lf 136901614297257) (lf 6376087639) (lf 10469769244)) (node (lf 53330676293661) (lf 1876169) (lf 1080994217999302828) (lf 548922))) (node (node (node (lf 10403029131) (lf 933994) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 114363102478478) (lf 909375)) (node (lf 1812127763) (lf 7852171315) (lf 118211661586583) (lf 3252619)) (node (lf 7969714099905612644488) (lf 279256166205636634) (lf 827491) (lf 13825761358)) (node (lf 1400995) (lf 127008023060679) (lf 132507057660081) (lf 12885688384))) (node (node (lf 95118293082253) (lf 97318524510375) (lf 114912858316945) (lf 3350935)) (node (lf 117108257235091) (lf 4353710855362368127014) (lf 66526963769369) (lf 9664544784)) (node (lf 10470252682) (lf 4362592315) (lf 127558852821158) (lf 16643981347)) (node (lf 30239724216359) (lf 13490512009) (lf 16712114389) (lf 13825163342)))) (node (node (node (node (lf 4764852231) (lf 1876058) (lf 4764852231) (lf 4764852231)) (lf 8486322024707295297670) (lf 1679437) (lf 4722911483303528562744)) (node (lf 96216999387275) (lf 97318524526737) (lf 14228807826) (lf 3227973)) (node (lf 84023517546404981246148614) (lf 66524816023605) (lf 53332555817045) (lf 131951596797976)) (node (lf 2214830097) (lf 869298094524989600) (lf 61030076604459) (lf 113261912113206))) (node (node (node (lf 92919001325703) (lf 1876074) (lf 92919001325703) (lf 92919001325703)) (lf 58827831877675) (lf 1695823) (lf 1941725)) (node (lf 97317584773263) (lf 8855301943827497320616) (lf 1761367) (lf 3318163)) (node (lf 119307280507029) (lf 136901614280857) (lf 778319) (lf 131951865233436)) (node (lf 88521223381137) (lf 125358554317000) (lf 7584210991) (lf 786490))) (node (node (node (lf 11476787339) (lf 16643981426) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 53331750412365) (lf 8658034785)) (node (lf 10403094675) (lf 12148170901) (lf 118761685827734) (lf 85771570872336)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 1876195) (lf 1335386)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 132506990543024) (lf 12885770304))) (node (node (lf 918820095555379338) (lf 96768768688294) (lf 132505178579089) (lf 3211543)) (node (lf 117110136348821) (lf 101717107957927) (lf 136903762043081) (lf 85772107743256)) (node (lf 103914386186389) (lf 4228341815) (lf 66528037642343) (lf 105564793733166)) (node (lf 56628540203047) (lf 15638143177) (lf 1117027413064843444) (lf 126457662455886)))) (node (node (node (node (lf 10134560903) (lf 933978) (lf 10134560903) (lf 10134560903)) (lf 12416524455) (lf 6241787981) (lf 136905641238713)) (node (lf 113811198713999) (lf 132503030849705) (lf 6241820755) (lf 3162439)) (node (lf 118207768879239) (lf 94300641405253634983526424) (lf 53332555702301) (lf 10940022812)) (node (lf 4362346521) (lf 106115221553312) (lf 495454789460115498) (lf 12214640694))) (node (node (node (lf 900812294115631238) (lf 1876082) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 4058707078566841499718) (lf 15906611389)) (node (lf 114910844690577) (lf 63225878454323) (lf 65426915254295) (lf 3309929)) (node (lf 119307280507017) (lf 136901614182553) (lf 3579091739248066953248) (lf 11678277678)) (node (lf 88521156264080) (lf 56630151012359) (lf 7449927759) (lf 868410))) (node (node (lf 13624500363) (lf 15906218125) (lf 62127843434513) (lf 8657838145)) (node (lf 12013723795) (lf 16443187381) (lf 53332287348809) (lf 9664151568)) (node (lf 6107144219) (lf 11658617006051033448476) (lf 1892455) (lf 15435874339)) (node (lf 1417385) (lf 1035945575462789254) (lf 65428660183123) (lf 14362001475))) (node (node (lf 1140973579) (lf 96218677297294) (lf 1080978823225868432) (lf 3260709)) (node (lf 1237015) (lf 101167352135830) (lf 136903761928345) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 516151) (lf 108807751488355205353373736) (lf 11677679662)) (node (lf 100617059377319) (lf 1663051) (lf 8121147447) (lf 136353267253326))))) (node (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 58829979607051) (lf 7986798647)) (node (lf 43433863553039) (lf 62126769446959) (lf 50033618214931) (lf 3244331)) (node (lf 5838675991) (lf 66524279136309) (lf 51133398278171) (lf 117657945423896)) (node (lf 1812127759) (lf 4722659250934311747616) (lf 136904835915945) (lf 11677810734))) (node (node (node (lf 13355835527) (lf 868448) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 13758980237) (lf 136905573990584)) (node (lf 927837190414786698) (lf 132504104607917) (lf 14295916693) (lf 3244369)) (node (lf 963853893275631750) (lf 106115288719513) (lf 6510338135) (lf 113260167282716)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 16175177901) (lf 12214747190))) (node (node (node (lf 5033287691) (lf 15435972710) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 114363102478534) (lf 974959)) (node (lf 7674638256168252850312) (lf 98968060313746) (lf 119311441748167) (lf 3277173)) (node (lf 119309428072601) (lf 33539064422427) (lf 63229100089443) (lf 12885426211)) (node (lf 417827) (lf 118211393167559) (lf 62129722695761) (lf 113262583201856))) (node (node (lf 112709673787531) (lf 4058562945784431853582) (lf 62128917192721) (lf 3260675)) (node (lf 7748434236364146507923) (lf 65424767508519) (lf 53332287332377) (lf 9664462864)) (node (lf 6107127819) (lf 12953559197) (lf 4353927053985891008550) (lf 16107462768)) (node (lf 1876149) (lf 14027399367) (lf 531487984525656114) (lf 933955)))) (node (node (node (node (lf 89070240874630) (lf 136353804124246) (lf 89070240874630) (lf 89070240874630)) (lf 8486322024707362447522) (lf 113263389532298) (lf 66528440164409)) (node (lf 5301723143) (lf 62126769446953) (lf 118211795902611) (lf 3350935)) (node (lf 3691175943) (lf 66524279136297) (lf 423388948615217178) (lf 15369175064)) (node (lf 423372451578298382) (lf 106115557171361) (lf 8855486620552901755048) (lf 12214288438))) (node (node (node (lf 7305658333200028598407) (lf 15435874405) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 15906611405) (lf 2007277)) (node (lf 88520417992845) (lf 132503030800529) (lf 14832803989) (lf 3178841)) (node (lf 3246771085906328846344) (lf 136901614297241) (lf 6376087631) (lf 15369207836)) (node (lf 53328528744465) (lf 1745101) (lf 7584211051) (lf 13825065018))) (node (node (node (lf 11476770955) (lf 16643981418) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 114363102445710) (lf 778303)) (node (lf 5570224147) (lf 4094107701) (lf 118761685926086) (lf 3187075)) (node (lf 7969822190145161576596) (lf 279256166205571098) (lf 860261) (lf 14362001443)) (node (lf 1466531) (lf 118210990497927) (lf 132506789224625) (lf 12885729344))) (node (node (lf 112710479126669) (lf 97318524510351) (lf 132505178595529) (lf 3293449)) (node (lf 99516339626131) (lf 4353710855362368126998) (lf 103972048106303450790821912) (lf 131951059927056)) (node (lf 10403070090) (lf 4362592311) (lf 1044962122311188646) (lf 16644333688)) (node (lf 56628003282983) (lf 14564335817) (lf 16712114357) (lf 13825212494)))) (node (node (node (node (lf 2617434119) (lf 15435874394) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 5436448843) (lf 4722911483303528431672)) (node (lf 113809185431691) (lf 132503030849709) (lf 14363025554) (lf 3260741)) (node (lf 100615582834835) (lf 35737953443865) (lf 53332555817037) (lf 10201481240)) (node (lf 4362346525) (lf 106115490054320) (lf 495455339820105802) (lf 117659958689846))) (node (node (node (lf 110511187370119) (lf 16107044965) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 61028331806795) (lf 1941693)) (node (lf 114909770817679) (lf 8855234388183685070992) (lf 65426915254355) (lf 3162467)) (node (lf 101715631349911) (lf 106115288604825) (lf 53332555800657) (lf 10469916700)) (node (lf 106113677893785) (lf 1630279) (lf 7449960551) (lf 827450))) (node (node (lf 13624270987) (lf 15906250925) (lf 53331750412361) (lf 8658034753)) (node (lf 12013707411) (lf 16443154611) (lf 118211594469526) (lf 10939924496)) (node (lf 1269787) (lf 35738222026797) (lf 1908965) (lf 786467)) (node (lf 1384611) (lf 127008023044231) (lf 132506722107568) (lf 131954281152576))) (node (node (lf 918828891648401546) (lf 792729753094504590) (lf 132505178546321) (lf 3178789)) (node (lf 810733705035423890) (lf 101717107859607) (lf 119311441666201) (lf 10200834072)) (node (lf 103914386137229) (lf 4228341807) (lf 62129454243913) (lf 11677491246)) (node (lf 56628003266567) (lf 14564270217) (lf 8121147507) (lf 13825294414)))) (node (node (node (node (lf 11208302727) (lf 16643981402) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 7315628109) (lf 136905641107641)) (node (lf 113811198697611) (lf 106114751783057) (lf 7852433491) (lf 3211591)) (node (lf 118209782161559) (lf 106115288719541) (lf 14832803997) (lf 95667980976156)) (node (lf 6509830169) (lf 581699) (lf 1941613) (lf 15369420854))) (node (node (node (lf 900812294652502150) (lf 16643981413) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218878664843) (lf 4058707078566841499662) (lf 134156258083004)) (node (lf 6493974569610265067656) (lf 63225878470707) (lf 4353854988144777773126) (lf 3178861)) (node (lf 119309428007063) (lf 7084382990303170461848) (lf 4722803383716721393696) (lf 12214255651)) (node (lf 105563922071704) (lf 56630687883271) (lf 7449927727) (lf 16107044922))) (node (node (lf 7453250302387237781643) (lf 8707709976289488486540) (lf 62128917192781) (lf 3162371)) (node (lf 14161207443) (lf 16443220149) (lf 66526963769431) (lf 105562780467216)) (node (lf 50031738724379) (lf 106115557138589) (lf 61029808365607) (lf 15436374118)) (node (lf 1482921) (lf 5436416071) (lf 63228563054643) (lf 737347))) (node (node (lf 25839664226315) (lf 1450033) (lf 1728595) (lf 3309861)) (node (lf 1677910035) (lf 101167352037526) (lf 1117012018962530504) (lf 10201022488)) (node (lf 8117414157133615939732) (lf 516143) (lf 136905372803303) (lf 11677728814)) (node (lf 127005338443943) (lf 50033081294923) (lf 7986896999) (lf 14362034262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e37382890efd 0x216614482910ee9 0x216436c82870dbd 0x16cc294843c90b3) (w 0x16cc3fa485b88b2 0x7242b1485d8b62 0xfbc1da485f8386 0x11441f3844c90c3)) (q (w 0x21962fc856090c7 0x219e42285b50f09 0x219c2d885bf0f11 0x21a6041826690cf) (w 0x20b2435c2850715 0x1c42436c8250aea 0x5a40c4486f89da 0x14940d2837310e3))) (q (q (w 0x1c52439c81f0f86 0x21d6429882909da 0x209243bc46d0899 0x1ed2437c84910de) (w 0x13dc1da487982d2 0xdc41b7877090f7 0x21fe295854290fb 0xdcc0c64881834a)) (q (w 0x211423386ea9107 0x221e10e82fc910b 0x1942444c0830dd5 0xc34176488b8b62) (w 0x8842c9488d86de 0x2246011844e911f 0x113c449c42110c1 0x11b423883b4912b)))) (q (q (q (w 0x22661db84be912f 0x150a44dc1f504c9 0xa1c1c5489d88a6 0x206c28c8734913f) (w 0x69408988709143 0xedc22748a38a4e 0x119c0d78542914b 0x229e1be8790835f)) (q (w 0x1e3a454c11d09a9 0x201a455c36d06de 0x2112456c5f90bf6 0x203a457c5af0b6e) (w 0x22b645688490c0a 0x694458c1690315 0x17ec30487a89167 0x203c2fe8796916b))) (q (q (w 0x225422848b5916a 0x17e42fe87a0912b 0x1ea43038848916f 0x14c440848b7916e) (w 0x8dc13348b98a56 0x6940d086e69177 0x1b8c1e886ea917b 0x1ffc1e88816917f)) (q (w 0xfac2b485909183 0x231620684469187 0x174a463c28704c9 0xfa464c5d70856) (w 0xfbc26a48cb803e 0xf3410848cd87ce 0x15d42b248cf805a 0xf6c23583b491a3))))) (q (q (q (q (w 0x4140c648d387ce 0x235e1be819f11ab 0x15b246cc1b70f99 0x1f4c2bf88db840e) (w 0x1f6c3eb87750f22 0x237e27c862a91bb 0xe22470c32b0295 0xab41ce48e386da)) (q (w 0x1c0432e870a91cb 0x1eac32e87b491cf 0x204432e87ca91d3 0x1d563aa800e91d7) (w 0x3a3a4c749001d 0x1d1400748ed8eb2 0x23be1e884468e8b 0x9d243dc4f310f5))) (q (q (w 0x240b548f1840e 0x1d6c007416b82da 0x1d04007416d876a 0x1d6e11f82788e83) (w 0xd94479c2930735 0x1e5c186880e91eb 0x81c18048f78f92 0x1e5c26f87a891f3)) (q (w 0x13e431348fb8f36 0x1f34186882c91fb 0xa4c0f448ff8f36 0x20143a881e89203) (w 0x240e34883a68ea3 0x1f0a482c3650735 0x1a02483c7b10bf6 0x2402336c1d50cda)))) (q (q (q (w 0x73c18046818532 0x16942e849018396 0x242e1bd87749213 0x24363ed85f70fb1) (w 0x243e3c885fd0fb5 0x24463cd85fd1059 0x244e3e486010fb1 0x143248ac2a1072d)) (q (w 0x15fc4034917890a 0x196441649199016 0x19543ed491b8ca6 0x195c416491d8f9a) (w 0x1ea248ec91d0cba 0x241248fc79b0caa 0x208c3bf81e90d02 0xa9c1cd47598eb2))) (q (q (w 0xbea490c365120b 0x28a491c1cb039e 0x28e227844700ae 0x1dca492c2d305f5) (w 0x24a61bf892786f2 0x248c10389250d01 0x14cc29887fe8d03 0x2496103827c9247)) (q (w 0x113c22683dd00ba 0x121440b492b813e 0xd64398492d908e 0xd643e0492f8f76) (w 0xdfc3ba49318e6e 0x1cf4007493386e6 0x2406480800e8e7b 0x209a3a6c74d001d)))))) (q (q (q (q (q (w 0x57440849358a8e 0x195442449378e5a 0xdfc1344939904a 0x24f646985d69277) (w 0x24fe290836b0305 0x13cc4a0c48f09a5 0x8460e582109287 0x17542e983f10b21)) (q (w 0x16dc2d8884a928b 0x252616b82c6928f 0x252e30285ff1019 0x25363dd815b0e61) (w 0x246c414865510a5 0x155c2ad86249237 0xfbc1fa85d6929f 0xfbc210847c92a3))) (q (q (w 0x1e224a9c44f08a2 0x1e1a4aac84b0b76 0x25564aa85b50b5e 0x255e3bd84df0f19) (w 0x25663bf85bb104d 0x256e1d583af08f9 0xd0a4aec3d5089d 0xd324afc1dd03c6)) (q (w 0x88c1594961857e 0xfee11583fa92c7 0x19dc4b2c6cf0cbd 0x8e44b3c1d50002) (w 0x15cc30a42398466 0x213c18687d492d3 0x198432f800092d7 0x19861f383dc8cbf)))) (q (q (q (w 0x113a4b6c5470b31 0x1984226496f8056 0x92c121466188a2 0x25ce0f582f092e3) (w 0x1c624bac27f0715 0x83a4bbc30b061a 0x8dc3c6420f8396 0x11bc1da49798f86)) (q (w 0x25f615f835092f7 0xe2a4bfc1f504d1 0x8c413e4981861a 0xd641c3498383d6) (w 0xbb615f82ec930b 0x17824c3c2bf0bcd 0x12ac2fa49898c22 0x263608282ee9317))) (q (q (w 0x464268498f8622 0xafc17744d190f6 0x264e04186e69323 0x179a4cac21b04f1) (w 0xc941cb499788fe 0x266e237844e9333 0x17424cec5cd0b59 0xd4c1c4499f8b02)) (q (w 0x268e2b986189343 0x21643c482850ddd 0x18562f4861490b3 0xbf24d2c23704c9) (w 0xc443ed49a78576 0x221e44382109353 0x135a4d5c3d108a1 0xed24d6c029005a))))) (q (q (q (q (w 0x233426989af8952 0xf1c22349b18852 0xa401684d49367 0x17541138590936b) (w 0xf4c26b49b78ba2 0x26ee15d83009373 0x158a4dec4a30769 0xafc2f249bf83ea)) (q (w 0x189c115858e9383 0x221c18049c38c46 0x1be637c800e910f 0x27161ce82d90735) (w 0xe9c00089650d21 0x1a41b1817a8d23 0x75e0eb800e92cb 0x271e1ce82530731))) (q (q (w 0x27263ff815f0e51 0x150a4e5c3e907b1 0x16c22849cd88ce 0x22a643d88a8939f) (w 0x2746311822b0c4d 0x274e29981070311 0x19424eac2c305f9 0x101434849d78bee)) (q (w 0x56c4e943ff87fe 0x276632d8650880b 0xd262ce83490bcd 0xfa4edc2ad0ba5) (w 0x8a44eec02107da 0x277e2bf85d68453 0x5a44f0c3790311 0x27960db839893c7)))) (q (q (q (w 0x1a424f3c1690a1d 0x1672240c4870902 0x8fc0f444878806 0x27a610481ff001e) (w 0x25442e985a90769 0x27b6042818a93d7 0x27be1bc815b0311 0x27c62ba84ed0c31)) (q (w 0x27ce36981950de9 0x9f24fac3d109ad 0x940514995932a 0x14c22649f7889e) (w 0x1a3c35249f980b6 0x102600084090cd6 0x130a352c5f90ca1 0x5740c449fb8212))) (q (q (w 0x27fe042818c93fb 0x622500c1130985 0x15b2501c37d0226 0x150a502c2030b06) (w 0x13b429f4a0788ae 0x282e155839c9413 0x14fa506c5730ac1 0x86c1084a0f8a26)) (q (w 0x284e0cf86fa9423 0xe9a50ac5bd0ca1 0xcc0a5469b8d36 0x28661be8770942f) (w 0x1e24433857510c9 0xdf44c648658f0a 0x28760d883869437 0x150250fc07b0319))))))) (q (q (q (q (q (q (w 0x17243114a2188a6 0x28960d185429447 0x134a513c3bb0879 0x111a514c4cf0056) (w 0x14ea515c44d004e 0x8c2284a2d88a6 0x28c61568396945f 0x28ce51483db099d)) (q (w 0x28d62238a2b07b9 0xbec17e80290421 0x28e60b4850c946f 0x1dd251dc3bb097d) (w 0x28f60c881a50736 0x18aa51fc0df05f9 0x29062c3856d043a 0x161c521c2030ad9))) (q (q (w 0x1a5634a83a6948b 0x15ac2b6802d07b1 0x29261ea8570948f 0x223e2b5888f0ae1) (w 0x113a525c57f0c45 0xca417f4a4d804a 0x29460b48350949f 0x163a529c8670ca1)) (q (w 0x47c2814a558442 0xe9a52bc4cf09ae 0x67c29f46998d32 0x159c10c857c94b3) (w 0x195429d42198ac2 0x283650686228afb 0x1582510ca210ba9 0x57c2874a5b8776)))) (q (q (q (w 0x297e289854094bb 0xab4530c22b072d 0x29961e884ce94c7 0x1102533c57f0ba1) (w 0xca43134a69876e 0x232e10f88ca94d7 0x832163c1cf058d 0x72c10a420d8396)) (q (w 0x17d62ad85f4842b 0x9022a5c1d10a95 0x7341214241839a 0x84e0e582128487) (w 0x230a164c1cf0591 0x73c16248c38aae 0x16b62ac85ac858b 0x164a2c7c5570b1d))) (q (q (w 0x155c2c845938aae 0x25260e789488b23 0x262a42cc38110b1 0x7344b8498b8ab6) (w 0x8f60e2823c92e3 0x2202467c1cb119d 0xe7c1e248818cba 0x102e1d0840a878b)) (q (w 0x168a2f5c5530bd5 0xe8c24545a38aa2 0x12361d1848c8917 0x7e20fdc1c303f5) (w 0xe7c1e141f98386 0xf061cf83c08787 0x235a2a4c1c90a91 0x4644a148d78a56))))) (q (q (q (q (w 0x24fe039893e9287 0x278a4cec5591339 0x19640d74a6d8a62 0x273632c89cc835f) (w 0x228a459c52b1165 0xe3434048a386fa 0x27a60e689e88d03 0x263a204c3a10811)) (q (w 0x71411c498f86fa 0x29be1be82ee8473 0xffa538c5270985 0xde420243ff8742) (w 0x29ce32e853e880b 0x27b253ac5290a85 0xe8c24049ed8a6a 0x29de29581888903))) (q (q (w 0x143253cc6590a75 0x18245004a7b8a4a 0x27c632a89f09403 0x24fdc4e113f5) (w 0x19ac00046698cd2 0x198e33180008cd7 0x2332c6650001 0x19dc0ea40018cce)) (q (w 0x19de33c81d48ccf 0x75233cc67b03a9 0x19fc0ea467b8cfa 0x19f634983a683ab) (w 0x182a1d3c697074d 0x1b3c35b460b8d96 0x1a4e367869c8cff 0x1a0a339c6cf0ce5)))) (q (q (q (w 0x1b3c30546838d9e 0x198e36886628c17 0x19f233bc6d10ced 0x1b34332467d8da2) (w 0x19e636686788ccb 0x234ac6cd0d29 0x1b1433d40018d8a 0xe9e36283a68cf7)) (q (w 0x1aaa337c6b50cdd 0x1ad433446978d6a 0x1a6635a86988cd3 0x19aa346c68f0d19) (w 0x72c007466b8d1e 0x76e0ed800e8397 0x3a0e8c1d1001d 0x73c00741cd839a))) (q (q (w 0x7660ec800e839f 0x3a347c75f001d 0x1d9c007469d8ed6 0x1ad638e800e8d57) (w 0x3a35bc76f001d 0x1b5c00746c58ec6 0x1e00381e8801f 0x7a2005c00b03d1)) (q (w 0xe942a4400d801a 0x15542a541e98a9a 0x152e11088c28a93 0x2232365c42b1339) (w 0x14cc50146cd8bfa 0x1b461bc88b28d9f 0x24aa36bc53113cd 0x64c202471d8006)))))) (q (q (q (q (q (w 0x1d7e0d189ec880b 0x245a3b1c5331401 0x17e44f847678a5a 0x1dbe30489fa8ed7) (w 0x289a446c3b7088d 0x1942459c5b70806 0x1c0e748c38b6e 0x14c43be49178016)) (q (w 0x267621785d49257 0x221a4f3c5a5136d 0xd32443c00501be 0x100c28849f182d2) (w 0x28060ae86ce93f7 0x1942501c11314dd 0x25543284a278b72 0x29fe02b841094fb))) (q (q (w 0x10f2540c44f088e 0xd8c1cd4a83876e 0x2a1e06f8492950b 0xff420188ef0ef1) (w 0x2a2e4ba85d49513 0x2c00680070e79 0x2a3e2fe8650951b 0x274a548c1570a21)) (q (w 0x44c0c649d382ba 0x484091873c9527 0x2a5e10d82fa952b 0x178254cc3d709ad) (w 0x12241ff4a9b8a8e 0xccc19c8a8c87ff 0x57c2864a9d8f06 0x296e2db8a5a953f)))) (q (q (q (w 0x15c00183dd089d 0x2a8e51a84111543 0x1942552c0fd0311 0x3f426a4aa78b66) (w 0x2aae01281ca9553 0x1cf251dc4851475 0x1ec4524aad80ae 0x151c2cb48a58986)) (q (w 0x2ac6181838a955f 0x10f2559c03d02a1 0x29f255ac5b90806 0x94c15b4ab79252) (w 0x178255cc39d0732 0x41c0c64abb890a 0x19ac35083c2957b 0x2b065588626957f))) (q (q (w 0x1e1a561c5ff0ca1 0x3944434ac5944e 0x2b1e19389e4910f 0x6140c080d501f5) (w 0x2b2e01384d69593 0x1e2c3c685f71589 0x1a7c1e24acd9252 0x284e5098a74959f)) (q (w 0x16742cb82490b45 0x2a363c18a8c95a3 0xf12569c1ad14e5 0x10fc42d83c5802a) (w 0x1a8256ac4590b66 0x122402180150cd6 0x143c42d843f15aa 0xed256ac4590a16))))) (q (q (q (q (w 0x142a56bc51f0a42 0x8b40a94ad988fe 0x2b7633686c295b7 0x133a56fc3490a21) (w 0x2b8e1db8ae188fe 0x135426780df0929 0x2b9e2c0856a95cb 0x23c3354ae9879a)) (q (w 0x2bb608f820c95d7 0xd9c577c2b10735 0x2bce1b3877495e3 0x2a3257ac3cd0ad5) (w 0xf9c2e84af78662 0xfc42e94af987d6 0x1a5c35c4afb8baa 0x10f234bc1e9091a))) (q (q (w 0xed21e2c43f078a 0x47c26a46b98b4a 0x103e212840e95fb 0x30257fc35f0015) (w 0x48c54c4b01884e 0x2c0e1db84d49533 0x107e20f84190b2d 0x8ba582c1a5070d)) (q (w 0xfac2b64b078072 0x116453c4b098ae2 0x2c3622c85429617 0x1cf2587c3d709a9) (w 0x2b92588c11d0232 0x2b92589c3ab07ce 0x10fa1e6c3ab079a 0xac41ce4b158806)))) (q (q (q (w 0x19e4343823c962f 0x19e622c8540847b 0x17fc50a46878f12 0x2c661948396942b) (w 0x15b42b5802d0419 0xbfc16882c69637 0x12844494b1d8602 0x2c862c483b4963f)) (q (w 0x2c8e27a84f10769 0x15aa592c4d91101 0x161457a4b278b0a 0x2ca60918b0e95eb) (w 0x2cae2b583e9148d 0x2cb627e84fb0769 0x2182597c33b0739 0x18aa430c4a90852))) (q (q (w 0x15a417f4b318676 0xcbc08f862b09aa 0x2cd62dc8ac29667 0x2cde2f783230c49) (w 0x30a59cc49d0d35 0xc8c3134b3b80f6 0xcb43154b3d8be2 0x54a5a0c587167f)) (q (w 0xdac5464b438072 0x12243354b4586d2 0x1a6c3b98adf0476 0x1ddc3c085170a2a) (w 0x16b25a3c59d0e76 0xebc39e818300d2 0x2b9459484a7091e 0x17742888157099e)))))))) (q (q (q (q (q (q (q (w 0x167c42d83b70b2e 0x1dec3c384030b72 0x1dc42ff87850c02 0x1a63c4878b0c06) (w 0xbfc17d81211291 0x17b430e8ae50ad2 0x1c7c5a280690c7e 0x18043bd85130a32)) (q (w 0x161c2bf86030ee2 0x1a63c585ff0f0a 0x216c53c83e115a9 0x1a422c84030b72) (w 0x17fc3c2857f0f12 0x1cec3bb8ac50c02 0x1dfc3be87870f16 0x114c5414069959a))) (q (q (w 0x24fa2eec5d10ad6 0x134c24a80e301b2 0x2bd41da856d05ee 0x17b42f78b41151a) (w 0x18ac3bd87850ee2 0x18042ff86030c46 0x1e0c28c871f158a 0x1dfc2a4877d0f16)) (q (w 0x177253cc069159a 0x17bc5a08a8d0b56 0x1e0c31185ed076a 0x1bec3ba81b10d0e) (w 0x1dc457a832f0652 0x2b1430086030ef6 0x16e42a4878b0c56 0x1dfc3be87870806)))) (q (q (q (w 0x1a653c8069159a 0x1e2c0348b350f09 0x120c1ff40698f0e 0x1b640c880c087ff) (w 0x10fc0d7854300f6 0x216c1db85711196 0x2d1431f84310856 0x2c2c28985190e3e)) (q (w 0x161c3c484590a92 0x13643be861b0afe 0x1e0c59186470efe 0x1dec27c86fb09ea) (w 0x1a4566878b0c02 0x13e426c8a128bbb 0x1e22343c6010ef6 0x1a1c22984591212))) (q (q (w 0x1dec591877f0bba 0x2b34034878b0c02 0x100c3c340698f06 0x18fa034c77d00d2) (w 0x1a456245dd968a 0x1a1e2ff8a3a80d3 0x1e2c0348a150f09 0x216e5208b1a80d3)) (q (w 0x2fa2ecc2a90bb1 0xff44464a1380da 0x1364446c4bf0a16 0xbf4072873c942b) (w 0x15c454a820b13ea 0x1e143b883d1118a 0x163a51dc5ff0c06 0x15fc3c24a79844e))))) (q (q (q (q (w 0x2a0e3c385b712aa 0x12fa54ac3d10ad5 0xfa451a4ac5890a 0x152454a4acd888e) (w 0x2b563c585ff0f0a 0x1dfc27c8a590df5 0x28b450a4a5989b2 0x29643bd8601090a)) (q (w 0x1e2c3bf80690ef2 0x15c250ac77d09b2 0x189c17b8a598a92 0xf4457284d5094a) (w 0x1dec3c2877114ca 0x1e2c30085ff0c06 0x1e142a385609617 0x2cd622388ef076e))) (q (q (w 0x13525a4c5f10c4d 0x270a448c3d31122 0x1e125a5c3ab0bda 0x152454185b7152a) (w 0x1a43bc86510f0e 0x2d3e04b8450969b 0x2d325a8c4a50769 0x285403487791616)) (q (w 0x162c2bf8210969b 0x179c16685ea96a7 0x17b41da42cd8bc2 0x2d5615485d48bd7) (w 0xcbc37d84e1097d 0x1e142b5885b076e 0x152454185b70c56 0x1dec24286510f0e)))) (q (q (q (w 0x1a43bc8b0b169a 0x285650a878b0efe 0x216e315832f10b5 0x113a50aca150ef9) (w 0xf444778891155a 0x3be07782e29507 0x130425f80190785 0x2a0c06f84d48787)) (q (w 0x2b9225fca6507a2 0x1132541c3ab078e 0x2c4437d4aad80aa 0x2c4626c84ed09aa) (w 0x8341d78ad914ad 0xfd402b80250822 0x12fc477844f1512 0x15c41108787142a))) (q (q (w 0x1de42a48a9507a2 0x1dfa544c77d00d2 0x2a2654484530a76 0x135437d800315d9) (w 0x2b6626c84ed1622 0x2a542b882211512 0x28543c6877f07a2 0x2a2603487790a92)) (q (w 0x1214034888d0ef1 0x1dec51685f70efa 0x1dfc54489570f16 0x1e12446ca150f1a) (w 0x19f434f4a2d9186 0x1e1c4468a2c8d3f 0x1e2c50a878d0bee 0xd941b08a8c911b)))))) (q (q (q (q (q (w 0xa2c147866c942b 0x2bb61fe844c9513 0xe62588c3b70ac1 0xca41cc4b4d8372) (w 0x2d6621189ae96af 0x134a5adc3eb088d 0x10942e84b5d8242 0x2d7e235857f11de)) (q (w 0x2d8632885b70f0d 0x26ca4bdc46b12f5 0x88c2eb49b388de 0x23bc53f844e96c7) (w 0xf1c5404a7f87a2 0x2296452818c96cb 0x2bda5b3c4231379 0x28f41cc82ab054a))) (q (q (w 0x1b640cf86fb0322 0x28f60d287750346 0x2b6257bc57f1529 0xf4454a85710b06) (w 0x292256ccaf70f1a 0x10ac51d4a498416 0x161c5a285490c7e 0x2b5459186210c36)) (q (w 0x17fc3c687851616 0x28ee3c587830bee 0x27d456ac4a10929 0x113c02b873d0046) (w 0x12fe1e888ef097e 0xf4426a80df14c9 0x1c7c51d8a7c9617 0x144c3bf877d0a32)))) (q (q (q (w 0x1dec0348779111a 0x83406c8a5696d3 0x109c01283af0306 0x23bc2278a7f097e) (w 0x15242b585710442 0x12ac5324b6b87a2 0x17241da863f094a 0x8845a28b6b08d6)) (q (w 0x15c42b58af715d2 0x144c3c18b690a92 0x22343be85190e3e 0x1a43bc83d10efe) (w 0x36c4fa4af78ef6 0x227425f4b6981c6 0x1dec3bf8af716d2 0x19aa25fc0690ef2))) (q (q (w 0x158436184890036 0x168c56f823b0ac6 0x174412487730ae6 0xff42d285970b3a) (w 0x1cec3bb84471502 0x16dc2e1877d0a2e 0x1e12124c7870a8e 0x1dec51d84bf16c2)) (q (w 0x1dfc3be85190e3e 0x1a43bc888d0a26 0x1b0e17b8626897f 0x223c1108029041a) (w 0x2b6457284d5094a 0x29941e685710ad6 0x1cee26c878307a2 0x11fc2838aa509a5))))) (q (q (q (q (w 0x15cc31185e90bc2 0x223443285610f1a 0x1e142db854709b2 0x15d457082cc8a0f) (w 0x1b241e0801b0ac6 0xf8448186990d26 0x1e043c48507076e 0x223428a85170eee)) (q (w 0x1364034877b0efe 0x141e3c285b70a8e 0x17b44e88a230bb9 0x6340408b468bbb) (w 0x135407e8aa50a12 0xed42ee878d09d2 0x11cc235846f0db2 0x1c7c28987830492))) (q (q (w 0x16dc26c877d0a32 0x2b42040c7870a8e 0x86430885e10a0a 0xf9434c86bd0d82) (w 0x170c04083b70ac2 0x1e142db85470a0e 0x12fc3c385490e76 0x1ddc3c0877b1476)) (q (w 0x145c28980690ef2 0x146438f878b0a2a 0x2063bf888d0efa 0x9262b583f5111d) (w 0x12fe2bf88990ad5 0x17d41708a910305 0xff42138b450c7e 0x111c2c183af0b4a)))) (q (q (q (w 0x15243be856b1502 0x146438f85131132 0x15244468a7d097e 0x1e2c300877d090a) (w 0x1a43bc877f0102 0x1e1c516877f113a 0x1a63c580810c02 0x109e2c3833d0c55)) (q (w 0x152442d857f14f9 0x1e1c2a382cc897f 0x1bec36484bf0f0a 0x255c26e84e10d32) (w 0x121403484d909be 0x145404084b50c02 0x1ddc3c0877d0a2e 0x1a63c5888d0efe))) (q (q (w 0x832040c3c9164d 0x10ac1da43c98436 0x7a60f4859c897f 0x28f2283c4850981) (w 0x146438f81a515e6 0x1dfc034888d0efa 0x1776456865080d3 0x184630081070a0d)) (q (w 0x2a0235ec35f02f5 0xaec17d46c187d2 0x1b061d486c08df7 0x89c3108a150731) (w 0xe6239dc5d50ba2 0x1cec2d38637153a 0x1dde30d863e8e77 0xe462ea85d10722))))))) (q (q (q (q (q (q (w 0x2a7431285cb072d 0x1e0631785a70c6e 0x6441c885130a79 0x1e343c084d90e76) (w 0x1e2432e87750caa 0x17bc313453d8cb2 0x116c29e8a9d0f0b 0xa9c1588a8d0db2)) (q (w 0x1e042ea85d1044e 0x19543c6865d0eea 0x18b229ec6590f12 0xab454e8a8d0bde) (w 0x1b662e885d70b4e 0x18842c58a15072d 0x17bc31f485b8b9e 0xa9c50a8a8d10cb))) (q (q (w 0x218442d85d313b6 0x1b5a42dc7810f06 0xe5c30e863f0a26 0x1e042e7858b142a) (w 0x1de43c384030ee6 0x18ac1538a9c911b 0x1e0442d888d0ba6 0x19743ba87790a7a)) (q (w 0x19643c486550f1a 0x17bc312453d8efe 0xa9c1568a9d151a 0x14f629e877c911b) (w 0x1a24abc15f0ecd 0xe4439d453d8a7a 0x10bc2e843918f02 0x2cd4566473b876a)))) (q (q (q (w 0x15fc2c483b50846 0x1e043c585d10ae6 0x1e0c1c884a90f0e 0x19743ba86430c82) (w 0x19643c486550f1a 0x1e3432e877510b6 0xe4632c87890caa 0xa9c54e87851519)) (q (w 0x1b643c0858b0baa 0x274450a863e8db3 0x3f417747818f02 0x1d9c3bd47879362) (w 0x57c3b882bf0f0e 0x1e2c3b983030652 0x1c7c28987830c4e 0x17b43c0851f0946))) (q (q (w 0x1b64235846f076a 0x1dd43c687890722 0x1e0c32e86550cb2 0x14f43be80690c82) (w 0xce431540698efe 0x14f633486c88723 0xe5a36cc61b0ba1 0xb7c312471f84fe)) (q (w 0x1df623385408ee7 0x1e0601480df0395 0x1e523c1c3d309a9 0x1ea23c3c7a30b72) (w 0x14642a047898636 0x216e53484d48f1b 0xe2250ac23104f1 0x5943354a2d850e))))) (q (q (q (q (w 0xa0c3334a3b82c2 0x14645694a3d8502 0xa0414181d494d3 0x34005874094fb) (w 0x16bc3d14a918f3e 0x9c41e44ad18f4a 0x109454043c9804a 0x2b4e2b883c90baa)) (q (w 0x2b4a56cc2a104e9 0x1e842d787a50a92 0x1e5422784470b6e 0x29ea569c7a30b72) (w 0x2a4256fc1690a32 0x26413d4a91800e 0x2bce151827895c3 0x9e257bca6d0f1d))) (q (q (w 0x13645124b27852e 0x1e6c229864b0c86 0x16bc3d284730db6 0x1e8c2dc879515a6) (w 0x2b4e04f8450944b 0x1e9a59ac4a10925 0x2d161e88797158a 0x2d1e4ca821304f9)) (q (w 0x1e82484c57f1211 0x1e643d185b7168a 0xedc325864709b2 0x11c204464b944a) (w 0x9ec4b8827c944b 0x2d16121827492e3 0x9ea5b0c2510485 0x7fc2b64b6b8546)))) (q (q (q (w 0x192e325878696db 0x1042543c4a1150d 0x1e7c5484b6f8842 0x2dc619b839c9523) (w 0xcc41cc4b738556 0x2a125bbc35f16eb 0xd7c1cc4b79854a 0x2df604e827a96f7)) (q (w 0x2dfe1b1835f1521 0x2e060c080d50309 0x166a5c1c2210425 0x7fc13a44018802) (w 0x2e1e12985d4970b 0x2a42283c6010a0d 0x62a5c4c331066e 0x17d25c5c15d0a62))) (q (q (w 0x8dc2cc4b8d894a 0xf4c04d8448971f 0xf4c04d844e8893 0x133c3c084d49723) (w 0x25ce4b985709727 0x25125cac2370b39 0x73a5cbc1dd052e 0x2dbc2274b9981ba)) (q (w 0x113c58f84d496df 0x134c1f483da963f 0x91c4b34b9b89ae 0x2e7e10382fe973b) (w 0x2e860e681cb04f9 0x11341e8805d168d 0x173c3114ba3889e 0x15c4110820c974b)))))) (q (q (q (q (q (w 0x6c4384420d8ad6 0x26964d28826974f 0x53a5d4c237104d 0x128426a4bab81d6) (w 0x1b9a5d6c3d31372 0xa144148baf88e6 0x2ea43da4bb1850e 0x2ece1e885709753)) (q (w 0x8325dac2371135 0xb1c17e4bb787a2 0x2c7410881df043a 0x7dc0f789669773) (w 0x2ef614486dc9777 0xf025dfc94f1081 0x11f21e0c39f0d3e 0x2a54418447d8852))) (q (q (w 0x27d234fc5550aae 0x2c7e1e889ab163e 0x2f061d2854d12cd 0x13525e1c1f50ac9) (w 0xd2a5e2c3f507d6 0x9c2b84bc7846e 0xa1c1334bc9804a 0x2f3607284d29797)) (q (w 0x2d925e7c50309a5 0x992466c3a9119a 0x7ac37d4b6583d6 0x266a37dc2650696) (w 0x15fc2b6499b8796 0x26ee0f589ba97a3 0xf725e9c4230821 0xfa41ee4bd587d6)))) (q (q (q (w 0x184031896697af 0x18e2a385e280c3 0x1b824b3c5890ba1 0x1e425ecc0910106) (w 0x2c3243ec87d1216 0x2440c6490b8cb2 0x1f340d186de97b7 0x1efc0ad873497bb)) (q (w 0x22f645e8bdc97bf 0x1f1a5eec1910192 0xa7c3ec4be18122 0x1c34e4be38de2) (w 0x1a5f2c83d0016 0x245a5f3c2990526 0x1d125f4c2990526 0x2fae3dc800b000e))) (q (q (w 0x2fb600580070ea9 0xdd63a083750e89 0x1c0e681cb04e9 0xdf45484bef8016) (w 0x9d40298aaa97e3 0xde43c74aab84f2 0x2faa5fac37d17e7 0xdfc50c4bf7801a)) (q (w 0x2fbe0068bee9433 0x1d22453c8ab114d 0x1f44003800b001a 0x2fee1bc87aa97f3) (w 0x46c1804bfd86e6 0x100c3e54bff840a 0x300e2a384869803 0xf62602c3d5005d))))) (q (q (q (q (w 0x87413a4c079612 0x6ac3c64c098446 0x303625184929817 0x2e5a01bc0370299) (w 0x119c3fc4c0f8b4e 0x13b437a4c1188b6 0x13b43844c138e72 0x2f142c84c15903e)) (q (w 0x2fac1b68bf8982f 0x1ed428c872286db 0x306e10283009833 0x307658586211529) (w 0x307e5fc83711519 0xea41d78495179d 0x30862a387a0979f 0x2fc063842d00f1))) (q (q (w 0x3096201859a9847 0x193e32786451411 0x492613c3390739 0x9ea614c4d31452) (w 0xa413d4c2b8412 0x30be5cc8c2d8046 0x189431383f514a9 0x30ce1d7847a9863)) (q (w 0x302413d80550485 0x3026111821d03ba 0x174a61ac03b0299 0x14bc58a4c378afe) (w 0x30e632e8650962b 0x274250ec65d1439 0x4244c84c3b8bda 0x30fe2428a9e987b)))) (q (q (q (w 0x17bc31f82d90c49 0x310e23b83b49883 0xbfc04f80a11731 0xf6a622c27b05f6) (w 0x311e24a8ae5000a 0x188411583f50b25 0x312e2c3856c9893 0x1406f82fd1705)) (q (w 0x313e02d816e989b 0x2a02628c09d0899 0x314e51a83dd0846 0x18fa62ac64513a5) (w 0xbea62bcad706d6 0xdb41ba8c598652 0x164a1b6c1cf0396 0xd841cc437587e2))) (q (q (w 0xca43154c5b863e 0x137c271870a98bb 0x1c64270882c89c7 0x13b438344e389c6) (w 0xc941ce4c5f9002 0xb1a631c29918c3 0x319e16b8c6581ca 0xfc42c785cf04f1)) (q (w 0x138c62f880e98d3 0x1c1427087ea89c7 0x31ae16b82fa98bf 0x31b638b84e11055) (w 0xa4c637c365072d 0x31ce02a827498e3 0xbfc17d80dd058d 0x31de2d6863e98eb))))))))) (q (q (q (q (q (q (q (q (w 0x9ea5d1c09f1745 0x10c403b4c7398e6 0x89c110827a98f3 0x2f54634844e98f7) (w 0xea4208886297ab 0x29c61dd8a7098fb 0xecc2ab85010c45 0xf263fc3ad0ab6)) (q (w 0xa9c5484c8187da 0x11643ca4c83855a 0x68c0c54c858f4a 0x32260ad834c990f) (w 0x322e34d80890cd5 0x1b2a646c5bb1175 0x132454346cb84ae 0x29562ab8a54950f))) (q (q (w 0x2dda5c4c3271711 0x6ec5b94b77836e 0x245e0068916991f 0x141a648c46f12cd) (w 0x7946074c938a5a 0x306e0918c1a981f 0x2c4a459c52f1165 0x14c44584b1387de)) (q (w 0x1a1e29786869163 0x274a562c6011589 0xfbc36049d38326 0x2a4e2998a928d83) (w 0x2f02485c5291215 0x196433c4bc18392 0x149e293876e8cf3 0x2e8a3b7c3b31695)))) (q (q (q (w 0xdc45e54b4b8006 0x2f2e4a78c309747 0x315a618c19318a9 0x7944f54c5583ca) (w 0x2a9e32c8aa693d7 0x184262bc52d0a21 0x70c5dd46118a62 0x14ce2998abc9777)) (q (w 0x227a55ec6550a85 0x195c545489f86e2 0xdde1bb86fa9517 0x2a237dc5fd12e5) (w 0x22c2053c0a70006 0x14b456240a986f2 0x25ce27a8a828a5b 0x19e2549c37d1525))) (q (q (w 0x16ec5c746798a52 0x29a62928a68958b 0x2e8a5c7c1e5172d 0x16e42434b978b6a) (w 0x14a62948aa69747 0x2232513c52f144d 0x17fc461488d8542 0x227e32d889e9187)) (q (w 0x1942553c99517a9 0x9442d64bd58c02 0x19943388092992b 0x326602d8410992f) (w 0x2b2a5fbc7b917ed 0x81458e4acb8046 0x2e0a64ecbf51937 0x2a3264fc02d0ad2))))) (q (q (q (q (w 0x17542ab825b17de 0xd841cb4ca18bae 0x2fbc652c31f1947 0x1b5422d8726994f) (w 0x32ae02e8b609953 0x2d8613a8c7316c1 0x2fba656c31f072d 0xbf2657c325063e)) (q (w 0x32bc5f7839705a6 0xc9418f8a8c9963 0x32d623f8b9a9967 0x31d416380050421) (w 0x155c2ac85d2996f 0x32ee22285709973 0x9d412885d50a92 0xf6c26a4cbd840e))) (q (q (w 0x268e4d185d2997f 0x96c12688f1171d 0x81c0fe894491e3 0x330e01182fe9983) (w 0xf72662c2071795 0x1743304cc798fa 0x332e66282fe9993 0x315a666c45914e9)) (q (w 0x33462268ccf87fa 0x334e2b68b090b25 0x19245384cd58a92 0x335e10d8c7494e3) (w 0x1fba66cc57f0c49 0x315a66dc6e708ba 0xb0c17d4cdd890a 0x189416b82fc99bf)))) (q (q (q (w 0x338e2a4856c99c3 0x81c66a4ce5840e 0x339e0068ba099ab 0xa4c14c8be70016) (w 0x2c00686b697cf 0x33ae4208ce9800e 0x2002603cc070ae1 0x33b641588111926)) (q (w 0x60a677c4450149 0x12942694cf195ae 0xbec0fe8bf699e7 0xde41c7835f06c6) (w 0xbdc5b089a299eb 0x2c6448a87c30606 0xa84324864519ea 0x4843d884e101ba))) (q (q (w 0x268e1bc81170dfe 0x1ebc1038a710f75 0xde405b847304f6 0x24541b08ca094e3) (w 0xa8413081fd05ee 0x6f453885d516c2 0xa843da84e11346 0x3f409086ff0f62)) (q (w 0x268e5fa8379022e 0x2fd4657832911e1 0xa8465c839d0736 0x29c6639874491e3) (w 0xa84616837905ee 0x23c44d18c711943 0x33de1fc803e99eb 0x2fda67cc4f114d5)))))) (q (q (q (q (q (w 0x1d1463981fd06c2 0x24541508c2d06f2 0x33d447889a31942 0x11cc0de49a397ea) (w 0x32862188078985b 0x32c267ac09d0185 0x7f44d182a11972 0x303a658cc7117ea)) (q (w 0x81c6588caf0652 0x32c65fa82a11972 0x32bc65e8251171d 0x9d417f82a11972) (w 0xbfa5c7c2a104f6 0x32f64d18bf51962 0x2dc05280051939 0x32f465782510baa))) (q (q (w 0x268c4788cb9171e 0x31cc13d827517ea 0x32c452782a11962 0x23c649489a317ea) (w 0xbf24ccc2ad1331 0x169c2ea49a3823e 0x2e3e0158126949f 0x1c005800d03a1)) (q (w 0x81c6694c9d8aaa 0x32f600681ca9963 0x151c2f34cfb8016 0x19ee33d868a99fb) (w 0x1a2e19c8299072d 0x2d6e2c783f116b5 0xbfa67fc1030cd5 0x138c29f4d018056)))) (q (q (q (w 0x341626581269a07 0x341e2f684a90c4d 0x18aa661c0251985 0x9f21f8c3f107de) (w 0x89c6694d09840a 0x343609082fc9a17 0xbfa687c20705f5 0x2dc0524d118246)) (q (w 0x344e1bc86fe814b 0x1c3c005800d0df1 0x1b1268ac70f000e 0x20d4006800b000e) (w 0x3400381cc9a2f 0x2c003874c9a33 0xd3a3a6c7f3001a 0x181c4df4d1b86f2))) (q (q (w 0x34762dd89bf8a8e 0x1d0268fc5cb0c49 0x31d40af823712fa 0x1ad4362875506da) (w 0x76c39e8beb0d3a 0x113404387ae86db 0x9a411b807b0dba 0x25f61bd873d84ca)) (q (w 0x25f43c783790e79 0x1fc1ad8bba8e7b 0x1841bc8c8d02e2 0x57c0e181ef03ee) (w 0x1e4c3ce86db0f42 0xd42030c7210f1e 0x20bc11c82bf02be 0x1eec39887e3108e))))) (q (q (q (q (w 0xdec0fa81f303da 0x1e62030c73d00c2 0x18440e8817137e 0x21c22687f680c3) (w 0xde40fa826900f6 0x1bb442187bd0f46 0x16ec421406180c2 0x186030807f8b7e)) (q (w 0x3e20b8c92700d1 0x1c0a0c2e30282 0x7b6107836d0592 0x32c00682cb00c1) (w 0x22e40b8819103da 0x345a98cde80c3 0x46c0de41ed800a 0x56c39541ef85fe))) (q (q (w 0x83e0c580a903e7 0x1ec42ff854714b5 0x1ef43e087bb0f5e 0x26b44788bd9041e) (w 0x6441588a2b03de 0x2d4c1b641ef9172 0x1840f6849503de 0x173c2b9851304fe)) (q (w 0x162456b8b590afe 0x341c3068bbf0c4a 0x5c451882b1054e 0xe6431f86271172) (w 0x6f2030c915072e 0x7be5dc81ed8272 0x2c0f782c90281 0x2b5c03080030012)))) (q (q (q (w 0x189431385890afe 0x183431f8d07177e 0xe5c15882a70732 0x3232030c9151462) (w 0x347c030414186f2 0x151c5624061872e 0x8e617d8c8283df 0x1a3a1adc57f1635)) (q (w 0x180c15f835b00c6 0x72c64e823905ca 0x2f9468b8745054e 0x245c006800b000e) (w 0x1842f4855b0bde 0xe5c1538a31122a 0x8e61bc8bc680c3 0x2b64546436d857e))) (q (q (w 0x2fdc1a98d1706da 0x1c0e58be5039a 0x18345df800d0016 0xdb6030836106ca) (w 0x72c1b682fb1521 0x2c48b800d000e 0xd841b2860d177e 0x20c49d436d80c2)) (q (w 0x1f8e34387ba8e7b 0x162c312863b13b5 0x166a030c36d00c2 0x20421b6c2370b76) (w 0x7ca31dc7ef0806 0x2b1454e41f382d2 0x1a3c2a38bf717de 0x345c2cf85cb0afe))))))) (q (q (q (q (q (q (w 0x2c00680070d3a 0xccc19c85a70ab2 0x223413a492780c2 0x1c0e681cb151a) (w 0x15642d3800d0016 0x249c03083390666 0x1a3c0f78bf6911b 0x249c44682611636)) (q (w 0x340038d170d3a 0x167c2d38c9d0016 0xce419483330ab2 0x7d4176488d80c2) (w 0x2fdc493c37b0c0e 0xc0c347897d97ca 0xccc19c83291522 0x249c5f249ad80c2))) (q (q (w 0xce41948a910606 0x20c43dc80610666 0xce419989ad000e 0x25f441849ad80c2) (w 0x2a4418189ad0016 0x18419983390652 0x2fdc493883c92fb 0xc0c4be800d1062)) (q (w 0xca419c83331522 0xca4130835b00c2 0x1841998339193a 0xa8465c8bee92fb) (w 0xce4199897d151a 0x2dc0de497d80c2 0x141098c5504f6 0x7641098c72935b)))) (q (q (q (w 0x28a43b38806937f 0x148c0af84a3137e 0x315440b85130e62 0xde461e4767908e) (w 0xafc1bc898c9457 0x1c8461f8796931b 0x263645c898d0f32 0x1c2437a8c3f0e0d)) (q (w 0x15024c6c8b9131a 0x207438b880d1862 0x2634518c82b0e6e 0xed42518a291296) (w 0x22e43b389bf18aa 0x144c2298afb03ca 0x324a3b3c5d50852 0x28a24c6c10909c2))) (q (q (w 0x84c53849bd937a 0x1ecc4c687b1137a 0x1f043da86ff0f1e 0xe6c0c889ad0ece) (w 0x188431f81710852 0x2bec2ea861d0afe 0xcec19483030ba6 0x79445c80610672)) (q (w 0x22344be8365054e 0x1e5c3018a1a8ecf 0x174a4d6c80d0e0e 0x181c42349bd8c3a) (w 0x44c082870694b7 0x28c645c8a3094e3 0x180c515898d0f69 0x1ec44938806931b))))) (q (q (q (q (w 0x1c4449386fe9457 0x1ecc4938816953b 0x26365158a9d131a 0x1e843cb88b30f29) (w 0x28c44c687a30f32 0x11cc29184a31466 0x10a422985130372 0x180c17745238322)) (q (w 0x148c0de42ef857e 0xe6c2bf862118aa 0x18c42e98afb0baa 0x18419d83290606) (w 0x22344be8365054e 0x26f431f45238ece 0x25f415383650a46 0x1ad2291c061111a))) (q (q (w 0x1adc0c286551816 0x23b403b800f0eaa 0x1c1d784b11172 0xb742fa800b001a) (w 0xac415384530ab6 0x174c2e8863f0726 0x150235bc52313b6 0x249c42447678caa)) (q (w 0xc7c58d888d8f52 0x152442a87c319d2 0x1954504497d8606 0x22e43da86ff131b) (w 0x21bc49c853e937b 0x1c5a49cc8b9104a 0x282645c882b131a 0x7bc413898d0e25)))) (q (q (q (w 0x22e44de89391412 0x26f60f7868e9273 0x1c68b8bf717ca 0x24e4198800b001a) (w 0x5c44be85491636 0x263447649399172 0x3454005800d000e 0x25f449c8327063e)) (q (w 0x1d5249cc8b902e2 0x263635a88ed0a32 0x2826005800d000e 0x1cdc39981ef0e61) (w 0x205a515cc190a32 0x206440e87b303de 0x20ac0f788249463 0x30645158a9d904e))) (q (q (w 0x282418f8b1b1462 0x28ae45c81710a92 0x2c006800711d9 0x69c38583311463) (w 0x3a0d3c6e70e5a 0x3400386b50356 0x6a43694ad98016 0x7bc3914beb8356)) (q (w 0x2fac39b87330e62 0x2b64198831f1636 0x15245158939034e 0x1da0d3c8b902e2) (w 0x2b660c2817f009a 0x2f940e5856d1379 0x340038d1717ee 0x69c56c82db0016)))))) (q (q (q (q (q (w 0xac415088b902e2 0x15642a482230726 0x13b455e41a78b3e 0x340038d1511da) (w 0x1ed24dec8b90016 0x7bc38b4a9d953a 0x13b45f5c7130dfe 0x2c6c54e8abd10de)) (q (w 0x28ac0db89bd063e 0x6442a4893912fa 0x1ea249cc8b902e2 0x13b442a87c3124e) (w 0x1f0a4dec86f17d6 0x26f455e8855111a 0xc9410e856d153a 0x15240b88939066e))) (q (q (w 0x223645c81910606 0x24e61bc860305d9 0x26f642a87c30f52 0x26f2176c37905d9) (w 0x22e40c88303157a 0x2a762fb82ec9457 0x13b437f87170dfa 0x7ac1818a2b137a)) (q (w 0x20b454e879a937b 0xcc44de87b51056 0x30245b08bef03d6 0x1564181888d195e) (w 0x574391488d8b3e 0x1bf40838796937b 0x114c4464a2b94e2 0x16940d385d70736)))) (q (q (q (w 0x69e29186b70b4e 0xe3435bc6370ba5 0x66c0cf86e6911b 0x2a761bc826694e3) (w 0x15f25f5c00b001d 0x208c518457d89da 0x14ee45c853a9463 0x114c28984ed0caa)) (q (w 0xc7c68a8ceb1462 0xa9c4ed8523064e 0x69c31a85d10ba6 0x1c3474c0b911a) (w 0x30f6418800b001a 0x22e451886550ca1 0x2a346758bf10b76 0xbb2546c8b71a2e))) (q (q (w 0x1c5c37e871103ea 0x5c44be857d0dfe 0x15f645b83031172 0x1ed44138bb51049) (w 0x25f603f837f0f36 0x79c198857d0efe 0x114c6058b1b151a 0x174413f82a1054e)) (q (w 0x144c31a89db0ba6 0x1524291888d034e 0x69c35b8396834f 0x15f64958170834f) (w 0x2e2a446c00d17c9 0x8dc528492b8106 0x24ae495872294a3 0x8dc546c0830dd9))))) (q (q (q (q (w 0x1b940418c8c976b 0x2a725f2c8190f66 0x302e11b8a9d8106 0x209c37389590efe) (w 0xa84158827f0f6a 0x23c43284c3f834e 0x20c0d180a89907 0x320e45c8c82995f)) (q (w 0x1bb40b48083190d 0xac42fb8c830b76 0x320e32a88f11172 0x1bc4605c5bb1815) (w 0x302c3794c87909a 0x9fc6438c83109e 0x15b43dd4c838562 0x58c11981eb1776))) (q (q (w 0x62c133826902ce 0x16ec16580830346 0x1edc3d686dd17ee 0x23c45f28c830f7a) (w 0xa8461f88b902e2 0x9fc15682b1054e 0x8ce2918549034e 0x110a165c4730bad)) (q (w 0x1145ce4bbb8a6a 0xd325f2c26904ca 0x6741c3434d86f2 0x161c1c84c3f8616) (w 0x320e2f7891c8723 0x321e41385af1051 0x24ea674c0910fdd 0x622683c5c10122)))) (q (q (q (w 0x20c4414d1f926e 0x270624289c09a43 0xed2691c3790ca1 0x18244064d258102) (w 0x56c1a64d278c06 0x156c2ab86229a53 0x17042dd87f69a57 0x30411282b49a5b)) (q (w 0xa7c1cd4d2f818a 0x34ce152839a9a63 0x34d61bc8a2b0311 0x202469bc5af1015) (w 0x60269dc5a71a73 0x15041ac87290a26 0x114c45c865d0712 0x297e32e8a5e9a7b))) (q (q (w 0x34fe0b480830315 0xbfa6a0c07b0151 0x81c6854d438236 0x4c0fd4d0b91b6) (w 0x334a0fdc26504ce 0x7ea6a2c56d18f6 0x227a0fdc6670d06 0x26c4ae46838606)) (q (w 0x2bb603d8aec92bb 0x9e26a3c1690ffd 0x2f246034d49813e 0x353610d8b1a9a97) (w 0x197a6a7c0a112e1 0x22742ea4d5182ca 0x312e0ff8c4a9aa7 0x1d426aac379070d)))))))) (q (q (q (q (q (q (q (w 0x1ffa6abc29d052e 0x20024f8c37913e2 0x9fc13c4d59834a 0x35761b187509ab7) (w 0x62c1a7807b1429 0xcdc3a8434f86f2 0x2ddc1cd839d06c6 0xc0c4d64a15836e)) (q (w 0x203415f8397142a 0x1d424d6c7b10f2e 0x28545bb82990526 0x35761af8d5c942b) (w 0x67c3948a150e0d 0x2ddc3944d5f8332 0x1d440cd81950e0e 0xa6414f82930dc6))) (q (q (w 0x358e087865e9ac3 0x1ffa174c2e9070d 0x14ac4f14d6594da 0x35965158d6493c7) (w 0x2d842db81ff100d 0xde44d04d679012 0x3ac09449a18cba 0x200432e83889ad3)) (q (w 0x945c14d6b86f2 0x201c2db88089adb 0xec0634d6f83fe 0x35ce32d838a9ae3) (w 0x35ae13f8d6b0f91 0x15b448c85af1011 0x15140f5855f100e 0xd44022818a8abf)))) (q (q (q (w 0x42c0878bc102ca 0x20242e58d369783 0xbca69bc63f0c4a 0xde42f1855f1782) (w 0x17a440682bf1a4e 0xc0c47b83091a6e 0x9fc3cb83790716 0x22e41aa835706a6)) (q (w 0x348c3e488010cba 0x349c45c88010cba 0x20022afc7c90f2e 0x157c6b54bc18cba) (w 0x34de6a3834e8abf 0x202461b85b7100d 0x34dc3d84d6b8c5e 0xc0c07882e29a6f))) (q (q (w 0x7ac6b782ed0ea2 0x1ec431f8d3b16c2 0x160423785d685db 0x16dc1da87eb100e) (w 0x1d4440485f30b72 0x34e44028d670b4a 0x23dc4b44d399a76 0x202c6b585d3101e)) (q (w 0x17a469c88090b5e 0x1e5c693880d05da 0xbb669b83530c86 0x1e5c40682bf13e1) (w 0x2f0469148f78f62 0x1ec43cb8d270f92 0x1ec445c855f05da 0x157e2d3875085db))))) (q (q (q (q (w 0xbb439483591911 0x203415f87c906f2 0x31e2176c7b10f2e 0x5fc0c1863f036a) (w 0x38406b81e305ae 0x1ca416482c50012 0xbb447b835306b2 0x2032162c7c90f62)) (q (w 0xb263cb87b1057e 0xc2c4068d271321 0xde416287071456 0xb163e487970f62) (w 0x43c32f804506a1 0xde40c4818b0216 0xc2433382ed82d2 0x1e5c3a788030fba))) (q (q (w 0x11dc6b847078f92 0xa3c371880b036a 0xbb403d8667051a 0x1d3c40187dd0316) (w 0xe2c13f816906f2 0x1ffc400865d0e0e 0xd641aa872915ae 0xde440289f106ae)) (q (w 0x359449187c90f2e 0x35643d882c9058a 0xde44ba428f8f92 0xbb61bc8960858b) (w 0x202c50a84e31399 0x358414f86e30542 0x1ffa383c8011172 0x22e440786530f1a)))) (q (q (q (w 0x1ca4405880108ce 0xa7c3718d610e0e 0x11f422647078542 0x1c1c147447d90c6) (w 0x28546a38d348e0f 0x20046af88b90f62 0xcc469a48f7851e 0xd3a491c361072e)) (q (w 0x357c1a9815b1172 0x23dc1a7c7291002 0x25863d8828f0e0e 0x18fa2afcc090abd) (w 0x69c2d385730c2a 0x1d4469185af1016 0xe5c18188091812 0x1ca40ad892312c2))) (q (q (w 0xa3c3d88d5f11ee 0x195445c8707116a 0x340a0d3c80f1002 0x200432a88b90a26) (w 0x169c5104615901e 0x1df440548b58a26 0x6ec3a886e3116a 0xe5c30a8331066e)) (q (w 0xa3c6af89610736 0x22e40d385130e0e 0x69e40788010caa 0x136445c89cd1001) (w 0xccc1cc81910c4e 0x1b8c3a883610bde 0x202c14c829f0526 0xd9c1a746158a46)))))) (q (q (q (q (q (w 0xa3c0d386150f62 0x56c4d68728869f 0xd3c1cb833b1a6a 0x22e43d886151abe) (w 0x69e14781a71002 0x2022147c3650ea1 0x1514562434f8b76 0xdb6201836c8a8b)) (q (w 0x17544a8842f0769 0xafc1bc834a885f 0x185615882ca8697 0x358a383c1611aa1) (w 0xccc1cc477d8216 0x23de2f6897a916b 0xa3a1a7c34f0ca1 0x12a4217428f86c2))) (q (q (w 0xd4411b8808885f 0xb243bd8d4706f2 0xbb20d3c1a70f62 0x197458242c986a6) (w 0xc8c19687509247 0x19f435884ee92c3 0x175c2d48b208d63 0x11d462149698baa)) (q (w 0x29b24d6c9691323 0x31cc61749f181fa 0x28561038b9f05f6 0x9ea510c3791585) (w 0x169c14b85d5088a 0xc842718618960b 0x15c42b98b050ea2 0x1fac403820711b6)))) (q (q (q (w 0x152460485b90b6e 0x200432e83031012 0x2c16323880f034e 0x2c8632e88e30f61) (w 0x173c1ea871d1731 0x152458488db0ae2 0x81c5cf8a1505f6 0x16e42db87eb100e)) (q (w 0xf560d38b051012 0x2c1645c8c391001 0x1ec41bc89d71019 0x203c400865d1172) (w 0x17dc58243d587aa 0x2d124ebc379101a 0xf544054b0598e6 0x261439443d58f92))) (q (q (w 0x174c57d861d18aa 0xc8c4b08d570abe 0x19743d883790606 0x252c328455f834e) (w 0x355c59b89190b6e 0x69c405865d06f2 0x348a48cc7b11012 0x201c2db8b459296)) (q (w 0x1ec44048919142a 0x202c2af81a70cba 0x1f2440088b907aa 0x197416287b087ab) (w 0x157e2fb880c858b 0x24660d38c0919a9 0x1ec432e83790bb9 0x202448c85dd8b5e))))) (q (q (q (q (w 0x170c40088b90f92 0x177248cc77b07aa 0x342a2eec8011172 0x69c2e18a150a92) (w 0x1f2448c88090bba 0x20322eec77b07aa 0x24661bc88071586 0x20242d787b10cba)) (q (w 0x1b8c2338a5e9587 0x1874603863f013a 0x9342a488db1792 0xb1413d827516c2) (w 0xc0c4b08ac3040e 0xfd431342c5834e 0x297e59b85ef0b1e 0x150c29f845f1671))) (q (q (w 0x18ac15e84d90cda 0x15e412285e30bc2 0x1d442f485730aee 0x7ac0fe8bcb0ac6) (w 0x1d3c40187dd18ea 0x252c40681a70b86 0x297a15ec7b1100e 0x20342a382bd03be)) (q (w 0x200445c81a7100e 0x34f215ec5af0b86 0x164027871d017a 0xae45cc809d124a) (w 0x78c169802b07b2 0x31d45228b090ae2 0x285417d827f0a92 0xb1415e8207173e)))) (q (q (q (w 0xf542e185dd1012 0x69c3d883790ef6 0x1f24400865d1172 0xb161158a42857b) (w 0x203a1eacadd0b45 0xf663d885bb13ae 0x174c2b6859f0a89 0x175a2a2c5830406)) (q (w 0x20222bbc58108ee 0xf6615e87c907b2 0x201c3d885bf1689 0x15143a845798cba) (w 0x238c13f8c370b4e 0x69c2bf8b370f62 0x23dc62a45459012 0x169c5338af9148e))) (q (q (w 0x1524522856b0ea2 0x2cdc2a283590e52 0x1ec440285790afe 0x69c400865d1172) (w 0x15e61438b208a8b 0x17763d882871341 0x1d3e40585b51231 0x109403d844d0fd5)) (q (w 0x16b45cb890b0856 0x189c56b84d90c7e 0x1d4459b85ef0b0a 0xd643948549148a) (w 0x8dc40289610af2 0x202c2ee874f1012 0x200432e81a70a8a 0x31d22bcc7b11172))))))) (q (q (q (q (q (q (w 0x78c13281eb1562 0xa1c40482370af2 0xf642a2880b0b6a 0x69c3d88379057a) (w 0xaf63e488010cba 0xcbc2c284fd0c55 0x20040d282bc87b3 0xde444542bd8f92)) (q (w 0xb4c16c82fa8a8b 0x177604880a88af3 0x3f44b880091639 0x81c0548a6d00f6) (w 0x1dee0fe8c748e9f 0x61248cc13d0181 0x34cc3a8496180da 0xaf418f83251aba))) (q (q (w 0xaac6ae49a1834e 0xaf44d08399073a 0x1d441478d329343 0x69c15e831f064a) (w 0xe74155828e93af 0x275e15e89d70732 0x22be45789471085 0x290e42685b90ff5)) (q (w 0x2152561c30d0e41 0xb2a56ec5fb0c02 0x16ec5ea4b218b06 0x2d16461884e9673) (w 0xe2a050c0a11855 0xdcc328428d851a 0x19ee33d835c972f 0x60a4cac09f1329)))) (q (q (q (w 0x10541da4bc1809e 0x280e3048a029857 0x30be12d8253186d 0x30e60f5804904d5) (w 0x632503c4dd140d 0x2f840c64c438106 0x16bc40d4c7980d2 0x16e42d787f89913)) (q (w 0x1e842bf87a499ab 0x342e1fc803c9a07 0x304437084590ddd 0x34d626f881e9823) (w 0x34de30486050f41 0x175a69cc45b0fd9 0x34ee239858b055e 0x34f63ca890b0f49))) (q (q (w 0x1e264bb87890df9 0x25de4bb89a90e01 0x245a4d4c5b90e25 0x49c17f4d47865a) (w 0xa6c0fe827a9aa3 0x34660058d189aaf 0x35662f783350c4d 0x5426aec6cf0f21)) (q (w 0x14326afc039067a 0x1b3c3cd4d618972 0x25fe2df897e9ac7 0x126c20b808d1915) (w 0x14342878b8b0912 0x14642a0853f07c6 0xabc48b4c8b82ba 0x1d846454d658552))))) (q (q (q (q (w 0x213439988330fca 0x35ae1db852c9acf 0x358629f8d610311 0x150a446c83d1119) (w 0x16d43fc4d6f9822 0x16342eb4d718b82 0x103e02e840e8b1b 0x2c6bac1cb05f5)) (q (w 0x21c36f4d77800e 0xe1c5fc4d798f8e 0x2442018bba9af7 0x1afe32f86be9afb) (w 0x147628e851b0d35 0x35fe400865d0f91 0x2f0a6b0c1691ac1 0x2a440e4bc38776))) (q (q (w 0x360e30087369b03 0x184a6c2c20318e9 0xbfa2a7c5530a9e 0x9a41c581eb0606) (w 0x361e2ee88108c27 0x362e3da8d898fde 0x36365f080a90f95 0x1e626c7c57f0c55)) (q (w 0x9926c8c7ff0226 0x105c2874d93842e 0x30126cac5170a82 0xcc08d809b0416) (w 0x365e0368180980b 0x53a6ccc039017d 0x345f54d9b8252 0x140b74beb800e)))) (q (q (q (w 0x5a43c74d9d8006 0x368601181289b3f 0x189a6d1c06f02f9 0xdac6cb4da58bda) (w 0x10cc5c08c4e9b2f 0x36a6078814a9b4f 0x31d26d5c2851815 0x245c6bb4dad8442)) (q (w 0x73e0e78d749aef 0x24ae36e892b0f65 0x19a24bcc979109d 0x341a61cc2ff1872) (w 0x160c2eb42e785ce 0x36be2fb87fa9aeb 0x4525a1c32b1685 0xabc59046758cea))) (q (q (w 0xdde11b83769643 0x6026d8c0650181 0x157c4074da79b4e 0x2d9417f455f95ba) (w 0x143c1ff850c9b67 0x12a4257814c87ff 0x2b0e56187388a1b 0x36d63ca830d0ff9)) (q (w 0x34dc40386070f2d 0x1c00686b48f2f 0xda45fb4d378016 0x18044234db786d6) (w 0x1ca24a5c94b100e 0xdc41c44d839b06 0x1c00686aa9b73 0x180467e4dbb8016)))))) (q (q (q (q (q (w 0x280267ec485057e 0x6643924dbd8332 0x370628c87249b7f 0x370e0b384070a21) (w 0x1a72125c24b1a31 0x1c005800d0c06 0x17fc3d04dc59522 0x296c3d34dc78c06)) (q (w 0x148c4274a5b9b8e 0x34fc3764dc99096 0x6641074dcb8f7a 0x1ecc3f6872b0122) (w 0x207c2fe87989b9b 0x6640d186d49b9f 0xd941b08cea9ba3 0x37560dd839a9ba7))) (q (q (w 0x1b726e6cb8b1b99 0x8dc4254dd78346 0xd845ba4dd98f7e 0x376e0af881096eb) (w 0xada6bbc00d1aed 0x2c5a15bc1df03c6 0x2443d74ddd8376 0x2ef65de87be9bbf)) (q (w 0x32326f0c5ff1085 0x2e2c3d94c8d84fe 0x6644f74de38e46 0x83c6e687229bcb) (w 0x379e0ca872c9b9b 0x20624e4c9c90f61 0x11ac2ea4dcb9b96 0x37ae15383969bd3)))) (q (q (q (w 0x37b60d2819f0e01 0x1c1438485dd0dfd 0x21440d786f09bdf 0x1b8a6f8c4e10c02) (w 0x345f64c439886 0x67c0cc86f497db 0xe5c15881bc9be7 0x20e46dd4df58732)) (q (w 0x1fac586880a9b77 0x2c362af86508fd7 0x37de38284ed0ff9 0x1f0a6e6c37f1b99) (w 0x2fb26fcc81f02d2 0x13b43e14815902a 0x37dc6f785dd17db 0x2a43d54def982a))) (q (q (w 0xc8c3c24dfb8f96 0x37fe3748bea9bfb 0x380668a81a91a6d 0x36ea5f6cbed0dfd) (w 0x30a701c2a50562 0x6e46134e0584ba 0x67c3694e078556 0xc944724e098346)) (q (w 0x207c2fd87fe9c17 0x34540d4872e9c1b 0x15e463a41a99c02 0x60425780fa9c03) (w 0x2efc48b40fb82f6 0x6e41528394895f 0x38461af888c9c1f 0x2c5a709c0830a65))))) (q (q (q (q (w 0x114c4524b178372 0x29b43f648a58a86 0xd9c5a64e158f5e 0x37c44fe8d83169b) (w 0x67c1948061103a 0x157c3008107096a 0x3852030c4b506fe 0x29b43de4d8397b6)) (q (w 0x1fb464987fa9be3 0x13840cf837f17b6 0x67c4524e15820e 0xdfc030810709c2) (w 0xb45cd40619c2a 0x2682452c2ff09ae 0x13d42c749a18372 0x38561948a6b0c4a))) (q (q (w 0xd8c1cb82550305 0x30c12c83969c2f 0x385c0de4259854a 0x38664f18c149c2f) (w 0x383a70dc42300bd 0x3f46c14e0f86c6 0x232270ec19f06fe 0x140c1da84d50ad2)) (q (w 0x23260f28ae9054e 0x1752574c37f1b05 0x360e53f88ef084a 0x135270fc4730562) (w 0x6e45bc4e218492 0x372e1bf8dca96f3 0xfc11483f709a9 0x1b940b486dc9c47)))) (q (q (q (w 0x38960c681890106 0x389e2fb85f9108d 0x62257fc36315fd 0x21524e4c9a11392) (w 0x17dc3794e298bfe 0x1fec22d86f09c57 0x8dc2dd82649c5b 0x25ea717c7b11012)) (q (w 0x1a7c4fb84d50942 0x27d62ae89f507a2 0xebc48b847904b1 0x277446785030766) (w 0x39405584d709a6 0x96617e82c70012 0x233e1e8869f1c41 0x1a7c12483cd111d))) (q (q (w 0x2402124c55d07a2 0x62a447cb1d0416 0x233a4fbc26b0092 0x2244fb48cf8aba) (w 0x2c740168bb893ef 0x77c6c24e21910e 0x2ee444384d29b0b 0x389c71488489c63)) (q (w 0x3612719c6511c53 0x17dc4294e35864a 0x36be6d787fc9c6f 0x1fea71cc5ff1089) (w 0x294a71dc7f50bfe 0x15a45724a5384c2 0x2f6c07e885a9c7b 0x216e6fb809108b2)))))))))) (q (q (q (q (q (w 0xf4453284a515c9 0x39061e884d49c7f 0x37aa721cde11099 0x8dc68d4deb86ca) (w 0x2a7654e86f29c8b 0xdfc6fa8b4d1c49 0x2c0038cbc9c8f 0x391c1b08d76997b)) (q (w 0x8cc2ab8e351bd6 0x39260b48a769c8f 0x392e29187c3103e 0x36bc4268d7d1039) (w 0x34b43288d2d0bee 0x27264e48c429c9b 0xedc7258e4d1766 0x3f472382f70ae2))) (q (q (w 0x310e2a4852306fe 0x172c723cad70c7d 0xd8465682d71bea 0x155c6f582fd122e) (w 0x354a6fac2330b02 0x148c67585a7054e 0x223425088c89aa7 0x17dc2b884d509ae)) (q (w 0x393432883b70abe 0x27d2464c5491a5a 0xd3a4facbb31c3e 0x354c46489f50abe) (w 0x38d46218df5063e 0x1524291837f04c2 0x38a403f8650869f 0x148c1bf834f1193)))) (q (q (q (w 0xd3e095819f00c2 0x35f2552c1691549 0x27d426a8df7076e 0xdfc1308c15154a) (w 0x213c2dd84e309b2 0xb324fac5490a46 0x1aec363821915c6 0x166420d867d074e)) (q (w 0x21bc71485470b3a 0x2fb44bc885513ea 0x138c26c85c304c2 0x213c2dd883f0fd2) (w 0x139c27584ed0a46 0x8660cf812b069e 0x140a1a7c19f0fd5 0x166626984d707d2))) (q (q (w 0x1b8a33ec3291bdd 0x9fc3948c0b169a 0xa3c3ff8b1913fa 0x369235dc7b11012) (w 0x2252363c495150e 0x13c450f89f587a2 0x1aec09086c714ca 0x361407e837f129e)) (q (w 0x1aec12489c88d77 0x1aee2a480fd06fe 0xca419282f719a5 0x67c70e85490d76) (w 0x125235dc21900c2 0x1b1e0728c6719f2 0x2d5c49f82a50379 0x18cc07080d71632))))) (q (q (q (w 0x2cdc31282c7122e 0x134c26b8b230ad2 0xbfc17e8d850d8e 0x4ac1a789c9929e) (w 0x27f635d821900c2 0xd842d684a30c7d 0xb1c5e7849503c6 0x31da2d6c0e518ce)) (q (w 0x2ae250fc1e306c2 0x245c12c80e11c2e 0x12b42548a1f058e 0x16641d983af0956) (w 0x82c17e8d8509a6 0xbf44fe85ad05fe 0xd3c35d812b04c2 0x15aa12cc0610432))) (q (q (w 0x3732263c4c71892 0x35bc5bc80c300f6 0x27f631f825d04ae 0xecc251800b06ca) (w 0x223c5e7849508f2 0x1d344858dba8767 0x16ac507863e911f 0x7941d9848f076a)) (w 0xf345c6888f06ca 0x82c711831f098e 0xc942a4832919a6 0x767)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(27,65289410570967669760229511),(48,477900168243207539112190271513),(49,4353954082181329248306),(52,95663820357678),(63,15435948079),(64,1121523315976560841),(80,1040445325188653191),(81,7674777888649368436870),(82,7711666852854114631814),(83,113261375783055),(84,50031738748942),(119,73751411801025943633633427),(125,465519862336850895076083253388),(160,481917598943272974),(181,1278107),(182,7822338331537795268742),(184,11677712430),(211,14362787926),(212,54408008319310178454085665),(215,4169401061505165893649),(229,91819019944070),(230,94018043199622),(231,828762946549137542),(232,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,106994141388998277467815978),(246,977369640295653520),(247,4243237584543737667631),(249,10469466139),(252,10847144907794660253702),(253,1226679837741495606097674426274549346397913122),(262,8523413684433464967302),(263,5755807523451173077006),(264,1035923583082487942),(265,1035927981128999046),(266,1035927981531652230),(268,596745436358434543421679329305),(276,109413823348873),(281,16175136961),(284,481918149437308975),(286,2150183021712667094620374800023562),(288,11678351531),(289,11544125578),(292,9150666051479267893455),(293,1026919682966642856),(300,314455138570799272576193872814739617603609),(326,38688024583651681806581777),(327,963876435814318166),(347,1080963428250927248),(350,14362869846),(354,1040455771153162409),(355,12081062034),(356,851243555451494426),(357,1085495067438088337),(358,112434528974226188065734738),(371,4390680905253208326191),(372,316948617998546871340302073879),(374,517946946456313882),(375,4243030392569445408790),(420,2393609092689340831520927024373787),(421,517946946456313898),(422,32989308665882),(423,4868308205477617558042116084121625),(429,75264524642109965081100456),(438,3984978655114472939567),(442,1117024664621293736),(443,455617246872032924813159170095),(456,1121523315305357481),(467,14794739153262386675778),(473,12053451518723563235337417501333851818473974616741666835783712),(480,247614002861602096447494873094),(481,6612357715470792692375182931247176),(482,6612337908430164117279736798462024),(484,100067437764751),(486,127008090284233),(490,277331515718200797126260490274),(492,1121523314298642585),(504,136903225057464),(509,65289669010057027776749704),(511,19109680913129066877200494739113328646),(512,4058770143805031686186),(514,47832715468825),(516,262466865186225991416331452422),(517,12175328519691929477130),(519,130305953980587),(527,495454789460271181),(531,1121523315305160857),(535,8892357585753643548848),(548,7933036814230610911367),(574,8855432564711244300430),(576,2028466291749516060052333485178886),(579,4058765635258407313450),(581,12470404365078758055954),(582,12470512451469814947858),(599,6789212565475876470904),(607,1067478470241165512),(616,68916704763853643288092819),(625,136353804386393),(643,4243174525351855054870),(646,8154420235271450837128),(654,123314123386407213708361757),(657,16712081601),(659,436896997308817433),(660,531486884946894910),(662,517963990832963654),(665,391847254589382670),(669,576514084792107088),(670,13761568335255637671942),(674,4722897969754994884667),(676,227),(677,136355079839911),(679,576527280676577368),(687,16644751479),(699,1085494517279621265),(700,103916131229862),(702,1425454),(710,1085481872895901865),(711,1080992019110232232),(712,1117020816129196200),(713,1117024664621220008),(716,9150553451042148909206),(721,1639371844329504812),(726,614090802967775811431816167574),(748,8892393620597372199057),(750,409871000759820320),(757,1121531012692148424),(762,136355885252788),(773,117572463712091412198244406),(776,517963990832963609),(777,30409133081966396258690910418658131982),(778,1085495067438227601),(797,113256879095883),(805,119309226336310),(807,4464548965583329427481),(815,14351864145614343323654),(816,8486466158039661658246),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,3318025),(825,3186967),(826,118477903405421912725274630),(827,14499591230488700059682),(828,508960090381475872),(829,247606446115881701997610811420),(830,4178654279126979614227297500258336),(831,3187043),(832,69823878667341090608521391),(833,833228057832972320),(835,4243215057748501389391),(837,1121502422705234089),(838,3350845),(839,1035908187906162790),(840,2028448957264014187361744988487686),(841,3187015),(842,14647165200672710262850),(843,34458149440711615975153682),(844,14942313105852063088706),(845,15052993570294320398402),(846,80273610948722),(847,125908511481958),(850,4722911478904609554494),(853,1080944184179867760),(856,2434136767347830231678982132613144),(858,702641815480746012),(859,132506721951920),(860,1085497817626738888),(861,4685714518612627765311556062404633),(862,58337349238422802915295372),(863,13466420430076284846086),(864,14564319433),(865,9187577545775973195927),(866,80273610948714),(867,9187446938638671601843),(869,15906513073),(870,544971292731129894),(871,47832447057946),(872,436899195996561422),(875,50583642390587),(876,9187582063123053093072),(892,684627416971264024),(893,571996609764109536384279568406),(899,14351864159359312551942),(910,64685206127272410331078795),(911,106115490054193),(925,72846340947973834312122568),(926,495422350444249105),(928,819735405792378934),(930,80273610948666),(932,864771402066083904),(934,927840490828922958),(935,8523220016998996467744),(936,963869287847886934),(938,80273610948698),(940,7121253952754528550958),(941,792729753295634571),(943,436892598725197841),(945,48384350666807),(947,4464548966684787605536),(949,4464621029226963206169),(951,1121528264047395029),(953,1121523863249158325),(955,9187541526327286505660),(957,828762948831142057),(958,14351864157160289263626),(960,116009685147786),(961,972895730904776839),(962,136903694680245),(963,113261912383542),(964,1116992773347090489),(966,38689205319406831364472861),(971,126458199982199),(1009,69517477788854081183932474),(1013,4868308205477617558042116084121632),(1034,98967590600794),(1067,783705507583754289),(1068,1080959577744744497),(1069,22655684151787502795561008379876799772841237405728),(1070,126457662546031),(1071,531485236149411875),(1072,125359158403281),(1073,113813011112078),(1074,1121526064352821429),(1075,131956831797359),(1076,4058562945784431853585),(1077,38688024583651682209234961),(1078,1117019159009239136),(1079,1117019161626460249),(1080,3468397747512306565142),(1081,1116958684795641878),(1082,1117024659184681049),(1083,932357836364718222),(1084,6443196443),(1085,1026940026482163865),(1086,105565331505215),(1087,576514084523606048),(1088,53332220182593),(1089,423374101248393230),(1090,8855473062466563088465),(1091,1035943925054292115),(1092,1035907085977903119),(1093,4722897969754994884670),(1094,98967590600818),(1095,594273485178295263390910316576),(1096,972895730972352647),(1097,1026940026280878283),(1098,8412692695292820635790),(1099,1026937277300465809),(1100,7342335617775384059986),(1101,33249260347934903160397866),(1102,7711315536895518900256),(1103,508942495779250208),(1104,1080949679992873053),(1105,3579078225698862096439),(1106,69521167673662056447795350),(1107,12886392895),(1108,8412683683694915035271),(1109,12214345791),(1110,136354878636151),(1111,16108011631),(1112,409861654910861326),(1113,3948067152569081397327),(1114,1121502422705283232),(1115,136354878374007),(1116,95),(1117,33249407921889691860066318),(1118,12886081569),(1119,7637848342013284106256),(1120,932354531118497878),(1121,4722884455657577889854),(1122,936862535705477259),(1123,34156212980577554080808998),(1124,9150620958849285734447),(1125,109962371203209),(1126,118211393167510),(1127,74962256293718162583183510),(1128,36574359983911165934223398),(1129,72846267160992591470190726),(1130,3468267139273010126862),(1131,53330005139470),(1132,725165861937872960),(1133,1044962122311065775),(1134,559606930624056423382736355374),(1135,1121523864993988761),(1136,55314591967526261657600136),(1137,4722659249834732945440),(1138,1085473625417785504),(1139,105563317870616),(1140,12885958714),(1141,12885958746),(1142,80273610948704),(1143,1040449725382910154),(1144,16174817343),(1145,869298093920985248),(1146,106114617548960),(1147,9187582063122516156623),(1148,1040432131183337622),(1149,1117010367546597430),(1150,1121530462063755417),(1151,1116998272918749241),(1152,824241204979908742),(1153,14315123807345938333762),(1154,1085473625686253728),(1155,136353804116026),(1156,1121528813870252237),(1157,508960090113040416),(1158,136352327721024),(1159,1116998272918937664),(1160,136351656632416),(1161,117660630048832),(1162,1085473625686343855),(1163,1026919683100868776),(1164,537328847096122237376208683148),(1165,16644964481),(1166,16644571265),(1167,136351656714294),(1168,132504104575136),(1169,436884902144081976),(1170,1040432130981970062),(1171,4243215040154167599151),(1172,1425471),(1173,5756032703432474615840),(1174,126450683011155),(1175,1035913683047817277),(1176,85769557909565),(1177,12886327359),(1178,63228831621216),(1179,10469769243),(1180,517946396499173414),(1181,495422350444249102),(1182,596757225119620152176533700742),(1183,923333041904107668),(1184,972895731307430035),(1185,118211795427475),(1186,74962293209726508034556072),(1187,16107036775),(1188,16443138194),(1189,15436791927),(1190,126454307012635),(1191,16711983288),(1192,132505715417264),(1193,8855414550312466382990),(1194,16107552879),(1195,4243165518152532975645),(1196,11677851744),(1197,131955691233424),(1198,1040445877024596103),(1199,1116994424628682904),(1200,66497856833787026402869393),(1201,7084382987553988771984),(1202,58337054090517623562469515),(1203,1121528814205796553),(1204,75264524628591471362441389),(1205,1116998267818156087),(1206,4243246592293017018410),(1207,936862532081139847),(1208,96218408665226),(1209,136903627759817),(1210,6530723898583773806624),(1211,1116998270905163831),(1212,136351119769643),(1213,1085492868750647503),(1214,1035927976296185903),(1215,3800308532600855977998),(1216,38690090632502035633012768),(1217,96216797241383),(1218,38688024583653332080656413),(1219,4353949569234174959671),(1220,36574359992915616074506322),(1221,136355885293748),(1222,702641815480746077),(1223,545000429789265945),(1224,1085492868750647441),(1225,79171280035855),(1226,932341341543014539),(1227,950324400279535666),(1228,1085473625686335657),(1229,1085481323139809415),(1230,1085489020191482032),(1231,1085497268072218825),(1232,963876433666646102),(1233,968375087236792473),(1234,33249002093520070249930790),(1235,101167351906355),(1236,83570333442072),(1237,1040449725315760270),(1238,75264524628591469214933137),(1239,1026942225639637192),(1240,8412710711340798976150),(1241,1085485721589465289),(1242,118761685573767),(1243,74962293209726508034818248),(1244,968389382498336903),(1245,100615380688935),(1246,85768014348315),(1247,569507430690109531080629567622),(1248,35667591841220652035432503),(1249,75264635363109006095352008),(1250,106115020226720),(1251,106115221528736),(1252,616563962963171369325144768662),(1253,977398780709625990),(1254,4169401061505165950993),(1255,932353984919879819),(1256,136905573990569),(1257,409875399007510553),(1258,828762948898046099),(1259,117658482778198),(1260,4353940568632795340862),(1261,1085497268139204777),(1262,109412682498185),(1263,1121528813870252208),(1264,423370802713542678),(1265,436899195593687062),(1266,869298094524833945),(1267,74962293182703809416765640),(1268,69823878608786598065922194),(1269,8892375597952793968813),(1270,355818457570426897),(1271,423370802713567254),(1272,83019235287072),(1273,702645114417455128),(1274,69823878775441777262977166),(1275,33248928306537177670746123),(1276,114363102093451),(1277,3948026620172099510298),(1278,1495895257304269818333639659171310942180524081520771981344),(1279,3468343704314966097937),(1280,409875398537773085),(1281,47832514355250),(1282,1085494518957400233),(1283,38689205319404632274444320),(1284,8412526040113757782109),(1285,869295894494970001),(1286,616567892008640794358029500486),(1288,1035925232752582790),(1289,53199119357155448965939336),(1290,1040432681274704047),(1291,55616491349509745386070151),(1292,12215238719),(1293,531455546046693401),(1294,3578961118364319547417),(1296,4722884457306845331515),(1297,9187577559523492823249),(1298,262466865186225991416331493382),(1299,4722897966455654572094),(1300,118761685926023),(1301,117659959230487),(1302,38689795484596856615723040),(1303,932356186828890247),(1304,98967590600800),(1305,8486475169637500305608),(1306,8486466158589753508040),(1307,8486331036855090659496),(1308,423388948615282747),(1309,15089733922307694616582),(1310,117269494144196338226946082),(1311,950360688727310483),(1312,1121523315976634537),(1313,13825359983),(1314,1121523315976364201),(1315,8560329705974331457736),(1316,1040455772629557383),(1317,1121530463808970968),(1318,936862535235461255),(1319,132505111232685),(1320,3948013093428755054639),(1321,72544035255677286674317359),(1322,1080992019110232231),(1323,74961333870937287085834423),(1324,15503769766),(1325,15436529783),(1326,3468402267055859392541),(1327,75264487744095128357609640),(1328,1049444828667314345),(1329,1085495616254476457),(1330,1040450275608510671),(1331,1121528814205984976),(1332,436899197540114461),(1333,1121530462130938039),(1334,50031738748950),(1335,531455546046693398),(1336,9663946777),(1337,3579091739248066830368),(1338,4722803380417381130272),(1339,436883250863095830),(1340,1080992019110232241),(1341,436899747497394202),(1342,122105197422654854925770786),(1343,1040449725382910156),(1344,114363102494918),(1345,118761685901513),(1346,869291496716894365),(1348,123616834470152191827386402),(1349,596758433233301061579059953696),(1350,79171951124495),(1351,4722911478904005312567),(1352,819754099772031030),(1353,47832447057934),(1354,1044962122311327951),(1355,828762948696940713),(1356,1040449725516931207),(1357,4353954082181329248338),(1358,614061785242768749088372809770),(1359,3468402267056396263453),(1360,69521130771167260804972683),(1361,8486466158589753524424),(1363,576949579437753854169768378502),(1364,118761685827607),(1365,792729753094414482),(1366,936862535503929483),(1367,4243246592293017018442),(1368,6825871803763126566944),(1369,4381495706021261461097490666356870),(1370,3948026620171965292614),(1371,1080959576671436894),(1372,72542670448848202592682128),(1373,4353954082180725170263),(1374,4464548966684519170080),(1375,2068998919981883390543564107759622),(1376,616567892008685805612539707424),(1377,9150404801458388541468),(1378,486447590205251631),(1379,869298094457725081),(1380,544757697290793403921059741836),(1381,118211594018951),(1382,8486479672687237652682),(1383,14462706768234112671750),(1384,131953610055734),(1385,932356186829086859),(1386,14564352146),(1387,125359158263965),(1388,544755279439118145865691332752),(1389,70427898814747242860322966),(1390,16643973207),(1391,436899197137412125),(1392,792729752825897095),(1394,118761685942470),(1395,1085494518957547718),(1396,927793203439206422),(1397,123615579938415747535069194),(1398,114363101437967),(1399,1085473625686147217),(1400,1085473623807074449),(1401,1085463728873414798),(1402,1121523315976626377),(1403,819705163584634902),(1404,132506990485703),(1405,132506990485680),(1406,972895730301067417),(1407,8412584596254762442891),(1408,62871706699349633019265160),(1409,118761685434439),(1410,96768768704678),(1411,70124486732194071539032209),(1412,127008761258150),(1413,1040450275608486035),(1414,9150548901256321810494),(1415,1040450275608019079),(1416,7342335626572550955106),(1417,14430118089),(1418,4058765631409378418702),(1419,1085473625417687185),(1420,1121502422705299632),(1421,8560329705972183711912),(1422,100616455241874),(1423,8523422700980246069390),(1424,1085494517682217105),(1425,1121521666105204940),(1426,119303521828929),(1427,1085463729074946190),(1428,1040450275608289415),(1429,8560329705974532849870),(1430,1121521666105114777),(1431,1121502421899804825),(1432,1121523865061171353),(1433,9187518998982964994201),(1434,119311374639250),(1435,136904768413877),(1436,38689869460741929801596975),(1437,7674638247921580048399),(1438,1121515068766740661),(1439,1121523865061089449),(1440,1121523315305275561),(1441,65288746528717261354746001),(1442,74958123723085062593036350),(1443,8486322025257252274310),(1444,1121515068766748853),(1445,7933036814229268979851),(1446,106115221397649),(1447,932356186828841099),(1448,1103507267192979656),(1449,9187564044322335940742),(1450,1085497266528428177),(1451,1121502422705299616),(1452,1026942225639629000),(1453,8855486620551492485288),(1454,972895731106373779),(1455,9187564043225576104141),(1456,130303940485286),(1457,1085495067505270953),(1458,6161707950666083065898),(1459,1026942225236975816),(1460,1040449725315375251),(1461,1085463728604979342),(1462,1044962122311000233),(1463,932356736584630410),(1464,869291496448458905),(1465,869287647553724561),(1466,106115020095641),(1467,106115020071065),(1468,106114483200145),(1469,869295895300276381),(1470,932341891634348177),(1471,7121294492848293650486),(1472,8117414157133615882380),(1473,1049465169229701254),(1474,1040428282691272873),(1475,1085497266528559277),(1476,869296444452053046),(1477,409861653098897422),(1479,963879731866034322),(1480,968388282986668167),(1481,972895730300936330),(1482,4058765635257266298927),(1483,576525630872207425),(1484,98416425255046),(1485,8486470663288824971398),(1486,16616688737389691836617105506075492358),(1487,1040432681274695830),(1488,788210208669253766),(1489,481939042305957930),(1490,9187577559522083479729),(1491,684600475714592801),(1492,6442836011),(1493,65288783381671362860073107),(1494,968391031765778567),(1495,1085482423053713424),(1496,7711671320714378879023),(1497,1040455773166624934),(1498,648550785088839695),(1499,69823804979453883109982342),(1500,8486326528305781686406),(1501,495439394686681102),(1502,1080943079298834479),(1503,15369437304),(1504,66497856824778177679360139),(1505,292187098568775833105761493039),(1506,128107534688406),(1507,3947882487940049682479),(1508,127008760782983),(1509,9187577558973266985127),(1510,972895729025728659),(1512,1121528813870399654),(1513,14832722058),(1514,4722884457306241294398),(1515,1035947225669755014),(1516,113259361722383),(1517,3468343704315972812822),(1518,7674710322558048206881),(1519,131951865233435),(1520,927847080649941007),(1521,797233348962942992),(1522,10048938883754731715258243558865563937642545037318),(1523,8412584591307564245134),(1524,68915892971992665942253714),(1525,8412526040113757683728),(1526,1116976276981882938),(1527,8412526042313250930856),(1528,819754099772031039),(1529,12214329398),(1530,1491007),(1531,98967590600762),(1532,864790096045736000),(1533,12885426239),(1534,1572927),(1535,824256600088977543),(1536,864749957629435968),(1537,34760676079558595959185450),(1538,8523328107792261324935),(1539,8523413693231168536710),(1540,12416573609),(1541,481917598943272977),(1542,121510397894802),(1543,1117025214175502509),(1544,1080977169931051089),(1545,9150287705671201398812),(1546,1116976276981891161),(1547,9150634525731381903510),(1548,85768148836410),(1549,968374537145409671),(1550,75264155684704447117074579),(1551,7084360467906450227263),(1552,8486321992267675230262),(1553,435806883542358030672054009992),(1554,4058770143805837008938),(1555,1121502421899878560),(1556,7969961829223346929810),(1557,125358554284109),(1558,8892272009660383592600),(1559,1121528813870096557),(1560,581014385548566553),(1561,959381633421082768),(1562,65289410570967669760229521),(1563,1121528814205984944),(1564,36996312112608362776636199268972924544131107241990),(1565,136903694917801),(1566,1035926881885814886),(1567,4722659250934311739417),(1568,1121526065158389941),(1570,7637780809464317075622),(1571,69521204589671502350762184),(1572,131957033476281),(1573,1121523315976298665),(1574,70428415445186744212054163),(1575,13624369298),(1576,936862535503962257),(1577,69521389052606440527167622),(1578,1099008064873668765),(1579,409875400350056474),(1580,1121502422369714342),(1581,106115154485408),(1582,1121523865061171383),(1583,7896134288640320413774),(1584,869295345208991904),(1585,869295345141883040),(1586,14161445043),(1587,16443400371),(1588,70428415436174596618125454),(1589,1103483076057931942),(1590,83570534850647),(1591,106115221553325),(1592,106115221545133),(1593,96768768655499),(1594,101167352152230),(1596,510089331044808486663254966294),(1597,128104850071694),(1598,113812943519882),(1599,136904567341208),(1600,896308694488260742),(1601,134703060787329),(1602,8855364996965891448886),(1603,16107036768),(1604,131948845293658),(1605,1427404239212061086554714628394816128761987101),(1606,6530629321342130184206),(1607,106114214731921),(1608,1121528814205788361),(1609,517963990832963606),(1610,131957301805227),(1611,1582191371073917348503010435743750),(1612,13691871387),(1613,824254949143756935),(1614,124806650757288),(1615,128106460790951),(1616,1067447680156934282),(1617,106115221594288),(1618,106115154485424),(1619,68915892985501815422681256),(1620,7600761199081552486428),(1621,15906463915),(1622,869298094457921712),(1623,436899195593809937),(1624,74962256293718160435437736),(1625,7121276478999942758446),(1626,8486470661086043488339),(1627,69520023853918002529812648),(1628,16175112368),(1629,8523413690482456576143),(1630,1026919682631073959),(1631,69521204589668203077222534),(1632,614091105974070521880817033383),(1633,101167351849095),(1634,75264635363083714307678375),(1635,69521130766659259036942470),(1636,69521130766643865874161798),(1637,75264635363083714307678358),(1638,4722875442959758254112),(1639,914280757974417434),(1640,62871780211568413543907354),(1641,9150666051479267508390),(1642,131955220668523),(1643,828762948831158441),(1644,1121530463808970936),(1645,927820695659610193),(1646,517963990765748250),(1647,828762948898177171),(1648,9187523484988258820246),(1649,15571148966),(1650,127558852468911),(1651,564555066033151200969620537478),(1652,113256140496911),(1653,1116991675178483832),(1654,117654187343894),(1655,7711635318310874202246),(1656,68916151262426398723309708),(1657,1103500670391722134),(1658,62871780364736984255660168),(1659,1049431082355728518),(1661,8412526040113757872262),(1662,34760565381073157854027831),(1663,123615100178949695544115210),(1664,896317493198766215),(1665,9187527987483609186358),(1666,8006783227888810475654),(1667,43433930907686),(1668,824254950485901447),(1669,1049431081818857606),(1670,968375087236792467),(1671,1040432681274720431),(1672,968375087236694151),(1673,10201063448),(1674,810742502202212376),(1675,98967590600810),(1676,1026919682631098536),(1677,32989308600346),(1678,4243233079294842822703),(1679,5755816548242815189014),(1680,3468280645673845702673),(1681,576525630872207419),(1682,75264155693717694021492940),(1683,14362271799),(1684,32989308665885),(1685,16711983320),(1686,13825335343),(1687,4868293345967603203088656224075916),(1688,869298093920878737),(1689,869298093786661009),(1690,1116946039942357079),(1691,8412526040113757782044),(1692,927794855592730641),(1693,1121528812259319953),(1694,72543150055144583219036192),(1695,28413114347620816388358161),(1696,78621188775968),(1697,828762947891437703),(1698,74962256293718159898493070),(1699,75264044819574826139541676),(1700,932341891634380939),(1701,8523413693231168536719),(1702,70126220951324129169359015),(1703,932341341274325127),(1704,64684320575451787437424774),(1706,4722659249834733010976),(1707,824254950418817166),(1708,136903694655641),(1709,96218677100593),(1710,7084369427269700288538),(1711,75263602025642968384438417),(1712,2596388618048186549767325765558304),(1713,819707914578296858),(1714,8892357563211104788625),(1715,3164372842859830955012515072172064),(1716,64684246671374755394920582),(1717,896279553872953431),(1718,1049465169229701263),(1720,131955220668463),(1721,4169256928722756698144),(1722,1085494517749383337),(1723,8412544060560386654376),(1724,7600923328665922953231),(1725,3894668354305272384229498044219424),(1727,117660630130774),(1728,62676122468366),(1729,8892371093253386789040),(1730,127005942538409),(1731,432388998896672800),(1732,927794303756263456),(1733,113256140496928),(1734,7600923284685122297888),(1735,1121528813870317752),(1736,117659958722583),(1737,33247747692399012482465833),(1738,38689205319406831163146266),(1739,8117346603139205382289),(1740,53198971783200660266270860),(1741,4381530368342877992106098368331910),(1742,1269895),(1743,100061665476635),(1744,963870385950048399),(1745,66498483964537087903039633),(1746,136903694917816),(1747,584374197137547170308611612812),(1748,55617266144289887205113992),(1749,481920898216353809),(1750,1049439880529477801),(1751,136353267245134),(1752,62870046285209169762017416),(1753,455617248347785962607578832938),(1754,9150512902143969075257),(1755,103915124400186),(1756,4722659249833994739744),(1757,1080962878159519856),(1758,436899197472923677),(1759,864776896872185889),(1760,7084252339178893434944),(1761,481936843282726923),(1762,8412535051711327567991),(1763,126456051982451),(1764,106110926061674),(1765,648576626766241824),(1767,136351656632410),(1768,85771571437601),(1769,1116998823144915064),(1770,869298093987930257),(1771,79171347234849),(1772,131948911910955),(1773,52780517793819),(1774,1085473625417654417),(1775,113253590360079),(1776,126451824091242),(1777,702595630622834702),(1778,436900844861104150),(1779,85768349687825),(1780,1085497266461581488),(1781,132504104665261),(1782,105563317608481),(1784,58280223440918),(1785,85772108308513),(1787,9150512885652569923662),(1788,16643981339),(1789,105557411495950),(1790,136903694672053),(1791,810742502202146832),(1792,103916198355110),(1793,7121253957702868148336),(1794,71636529450430093679771784),(1795,1121502421430018193),(1796,83572548182049),(1797,1085473625350676640),(1798,136353804116058),(1799,869295894763380881),(1800,7121294487350735511666),(1801,3210012717843029893137),(1802,616567892894588970784754426024),(1804,74959009063203512617533462),(1805,66800715464475091397607563),(1808,8486452642841458229398),(1809,64986588856281901023961222),(1810,5313085665681338531862),(1811,15436030071),(1812,16644882551),(1813,1116971880411979792),(1814,927820695726727249),(1815,7895593807203724025894),(1816,69521204589655556948672646),(1817,9150620958850359738430),(1818,127006546518185),(1819,1117024656970113136),(1820,1080990362393010288),(1821,126457662595150),(1822,8597223188624259580071),(1823,1103508916796055759),(1824,1040450275608486038),(1825,15436013674),(1826,481918149437284378),(1827,9003074082840069505181),(1828,3579078211954563874838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc254847913f9 0x135c2cc83e91316 0x223c1b283b309a6 0x1524669820b1c46) (w 0x9641928329063e 0x1840cf812b069e 0x1ffa12cc6bb0432 0x27243d8880914a2)) (q (w 0xd3e17e82bb06fe 0x233c147871f1c5d 0x361417f81eb069e 0x2c32147c54906fe) (w 0x9641478329119e 0x184095837f0d76 0x98410c89550a92 0x9fc6838c5e84b3))) (q (q (w 0x7ac2b48b1915ca 0x17bc2f68c750c66 0xa3e26c8c5d0c4e 0x213c0488c8d072d) (w 0xa3c5f68df71ba6 0x13b4095837f1b0a 0xa3e0cf812b0cfa 0x9fc1528c0b0dc5)) (q (w 0x1ec440487511632 0x189c2f78e3f0c66 0x924271434f9b0a 0x13642a4834f0767) (w 0xd3c19483b2869f 0x4ac2a48259051e 0x229212cc21900c2 0x2ba407e82fd0d8e)))) (q (q (q (w 0xbf42d688a4851f 0xa3e1478ae901fa 0x1fac14783291c65 0xa3e130886706fe) (w 0x84451b8005058d 0x189c2f78c750442 0x216c271434f98ba 0x1364130886710ea)) (q (w 0xecc194834e8767 0xdfc130828f09b2 0x864030819f0256 0x146c1e0428f84b2) (w 0x158c2b0872903ee 0x2b1437185c71342 0x151c231846708be 0x1ec440485430a7e))) (q (q (w 0x20344a588071016 0x7de13088671006 0x28dc70a85ef058d 0x112c2068b228767) (w 0x634229898d00f6 0x2c641b385430a7e 0xecc0ef8c750436 0x3f409181210996)) (q (w 0x1f021d9c34f129e 0x2f1c3dd44c7978e 0x146e72184c70bfe 0x632263c4c71099) (w 0x1a6c3358103011a 0x7241d2854d093a 0x118c26385e30bca 0x150c29f89f71142))))) (q (q (q (q (w 0x2c641a983670a36 0x26e406582110436 0x17bc6338415058e 0x7ac5e58b230bd2) (w 0xecc17e82ff0576 0x67c4a7834f03ee 0x7de21a826110ce 0x294a1d2cc190f65)) (q (w 0x7de0fb83b39c52 0x6240c6808d1475 0xb3423f84d301fa 0x106c34c869b0d92) (w 0x213c2a38ac50b3a 0x1fa43b6883f12f2 0x2fb44378e2910aa 0x13ac276834f09c6))) (q (q (w 0x4ac0fb84d909ce 0x7de1308867033e 0xd3e4c58cf30be9 0xa3c0fb83290765) (w 0x864030837f04b2 0x7de71e8c7480c3 0x1c00681cb18b1 0x2ddc1b1800b122e)) (q (w 0xac26589ca8433 0x1ba45bb8bea84b3 0x2d92147c1a31ba2 0x116438243b3846e) (w 0x6dc57f83948837 0x146e08b89d4898f 0x2c622ccc57f18b9 0x1c222d6c2b705be)))) (q (q (q (w 0x171e36981a31a7e 0xbfc33ec02d0421 0xdfc32846bb89aa 0x1b2665b8a368d8f) (w 0x2d3413f88690da5 0x171a374c367072e 0xc7c1928d1516f2 0x1c4c2dd82370dd2)) (q (w 0x2b1c030837f0dfe 0x322c38445c786ce 0x1bdc386837f0e2e 0x171c37a8df30e06) (w 0xaac69b406180c2 0xe744e3872f06c2 0x6440cc8dd10732 0x1c0e28c881c8dd3))) (q (q (w 0x1c7e4f78a6d0e55 0xd423f4cd671031 0x8dc0c380fd134e 0x1eca0c3c20f0e3e) (w 0x1eb439187c11916 0x1fa40c387430f6e 0x18419385c706fe 0x18419385c70dd2)) (q (w 0x61e113856c80c3 0x34da2e3c1bb1415 0xfcc01f46e98e5e 0x24121f9c0bf018a) (w 0x108c64c47e986c6 0x216e1168cf68fd7 0x380a43ac25d1941 0xde41a8488f8556)))))) (q (q (q (q (q (w 0x22862978ab486a3 0x370a295c52b1bc9 0xc8c67045318a62 0x24161b78c3e919f) (w 0x2512435c37110d5 0xde410749459972 0x25fe1bd897e841f 0x2f0a4c6c1a11a41)) (q (w 0x15441ea49a18b7a 0x154665c893c87ab 0x99a49ec6550c2d 0xdbc4c049a78b82) (w 0x25a60f289689393 0x2f6a4d6c1e51359 0x149428345358a6a 0x272e2fc86188a0f))) (q (q (w 0x110a4dfc1dd137d 0x149464544438a5e 0xbbe1bc82ee8a4b 0x27024eac0e51899) (w 0x18144d049c18c12 0x272632b89c89343 0x10ba491c3731245 0xaa44d6442f9972)) (q (w 0x27de1bf8534935b 0xffa4fec1991715 0x66429243ff8a5e 0x14be1d58c328a4b) (w 0xe7c3f3852d0fb9 0x282e1288d188fbb 0x1f0c37f83a50c9d 0xadc656464f86f2)))) (q (q (q (w 0xaac6304a0f86c2 0x77c1928dac943f 0x31944524a51982e 0x29441194a5385fa) (w 0x2a1e6ed8d1a94a3 0x56c38588d90e59 0x184440d48d9820e 0x1c2c0838d1e8c23)) (q (w 0x62a552c1bb0372 0x23660c8818d11b2 0x23640418aa50dcd 0x1841c088010f6a) (w 0x1ed246cc37f0322 0x1bb2552c81114da 0x2ad611b8dd90512 0x27ba562c19b0da9))) (q (q (w 0xd7c1ca4ae38326 0x27cc0c98ac4961b 0x25542af86c693e7 0x18451846c784c2) (w 0x1b1c62d8e0b1242 0x86c65e46c791b2 0x2d5c1ce836518ea 0x316c3638329129e)) (q (w 0x8e43da46c791b2 0x193c3da48d9904e 0x27343da464f86f2 0x2b161bc87bf0dba) (w 0x1ec63d884df0f69 0x1fe25b2c379158a 0x217642e88450b7a 0x211a5c5c4df1925))))) (q (q (q (q (w 0x1fba5c6c84d0b6e 0x1b9a5e1c8250b7a 0x1c525e3cdd11bce 0x1f0a308c80b0c22) (w 0x151642988490a8a 0x2c12405c36311e5 0x16dc3dd48f38442 0x16dc3994bcf8f7a)) (q (w 0x16dc40c4bdb8e62 0x64c3964beb902e 0x2aa61db8aa897db 0x1cb260bc90b0f5d) (w 0x119c3694c139826 0x17e46914c3389da 0x1dee0ef877a987f 0x2dea621cc0b104d))) (q (q (w 0x16e43fa4b7b863e 0x317e192877a989b 0x209c0a082a51325 0x264e13f87b51462) (w 0x28da55bce29156d 0xaec11c4a97952e 0xde45b287c28473 0x20a42d8882498c3)) (q (w 0x31860c88c6098cb 0x64463081b90c9d 0x193c0dd8b648c9f 0x19441bc87c30322) (w 0x1f0a327c8ad115e 0xa641ce47b18f62 0xde4456888a96cb 0x318c6dd8c3d17ee)))) (q (q (q (w 0x193c62d8ab711ea 0x2b1614f8ac48c9f 0x2fdc63883030ed5 0x1bfc3e187bb0f6a) (w 0x1dac1938c708ed7 0xde45628ca517ee 0x6447198ab718be 0x214451087be8ed7)) (q (w 0x1dae457876b108a 0x33aa562cc170f69 0x318c5fb8c3d187e 0x22bc3b58c5b11ea) (w 0xaec4cb476b956e 0x47c19389a309a6 0x1eec3de86ff0a8e 0x2c0c2b049978f82))) (q (q (w 0x1c4c4f7854701fa 0x2c0e26c8c130e2e 0xbfc1db81eb11a1 0x304e08f832709aa) (w 0x107c07e89ff0781 0xedc00d876709aa 0x15842b18c330da6 0x1c3458185470372)) (q (w 0x15d460987170e26 0x13b40c884d9096a 0x6e1bc84e909ca 0x2214398878d102d) (w 0x6c43781bb036e 0x136445784ed132e 0x193c71481910ed6 0x3f453688108037))))))) (q (q (q (q (q (q (w 0x15841db84d50783 0x209c436882b0a8e 0x22bc00d87b5104a 0x38a40c8876b09b2) (w 0x26ec2b3401b8c9e 0x135423f83b70bce 0x47c70c441f89a6 0x20b42a3841f01fa)) (q (w 0x212442a884f0f86 0x193c4578e290036 0x6e0c8876b09b2 0x214220fc1691021) (w 0x212c3df83791186 0x304c68a44e5908a 0x30f467584ed0bf2 0x316c47a8c630eb2))) (q (q (w 0x1dac26c84e50036 0x2adc32788af04c2 0x13960f589708037 0x29422b3c1f30699) (w 0x1b1c3da81910782 0xf060b880610036 0x382c62d89211461 0x5c4030801b0782)) (q (w 0x329462f8bee8783 0xf041508c0f1972 0x9246c4401b8036 0x1843da81910a92) (w 0x6c0b886c702e2 0xd944c9839a8783 0x18462d8e351462 0xf0600d83c102e2)))) (q (q (q (w 0x32c2327c3651a65 0xf04363c54918be 0x17dc69143c18036 0x1ed44ac882d1056) (w 0x33ba386c17100c2 0x24845278027016e 0x2fbc2b88c7304f6 0x1c341508207194a)) (q (w 0x8cc71a85490aae 0xe5200dc01b0782 0x310c3da40b78556 0x1c360fe8c728783) (w 0xfce13c824f07e5 0x31c0618065037d 0x1eac0d886fe8eb3 0x21b600d8bfc8ed7))) (q (q (w 0x2c72442c11f1201 0x22824c9c30101ca 0x29a4398499788b2 0x1ebc43887ec9377) (w 0x1944307889e94a3 0x3ac0da814a956f 0x304e71386509607 0x136426f84d30579)) (q (w 0x21b44578c12982f 0xe2c13f8aaa9827 0x221644286f89867 0x198261fc1b502f5) (w 0x17141c54c61999e 0x4ac1a245c58a86 0x22140e781d703b6 0x22166e087ca868b))))) (q (q (q (q (w 0x36fa2e2c5c50ca1 0x6943e34c63834a 0x322e0d287d298ef 0x1f543e589fb0f8d) (w 0x32360d2874893f7 0x19c450384650125 0x43433586650d36 0x11a42a140938022)) (q (w 0x1a6c353866b00fa 0x444e5857b0d2a 0x145c18d86d114da 0x31822a1c53f0a2a) (w 0x2a0c1da457b9a82 0x1512338c94310f6 0x32fa2a2ce291826 0x128624a83ab0942))) (q (q (w 0x71e0e381c90bcd 0x4341dc869b0cd6 0x1214649852d0222 0x1f4c2db87d48773) (w 0x281e02e8aac9397 0x6c49988c900d1 0x24ce04a8af29193 0x2a0e34785b70d89)) (q (w 0x1f4c3ec88c30fa9 0xe2c13f8550955b 0x1a9440b4551955a 0xefc1ef84809827) (w 0x324c26184c10ed2 0x2e6a1dfcc93108e 0x24c05444818942 0xee43e087690127)))) (q (q (q (w 0x10429f85170a2a 0x24c3dd43b984c2 0x153c1df83b90eba 0x2af428a85170fba) (w 0x137c13080410a7e 0xee62048c568127 0xa32049c0930579 0x21b4328428d8632)) (q (w 0x147c0c143199c52 0x2c5ed836901ea 0x103414b83b514d2 0x281c226827900a2) (w 0x20d41dfc89d013e 0xefa250c8cd0b6e 0x23340fe84a11062 0x244f88481163a))) (q (q (w 0x23242a28e290126 0xc6400d89cb179e 0x544190800a877f 0x24cc13c803d052e) (w 0x11cc1908ab28943 0x128411f8a071a32 0x2c7424a84a703fa 0x153e04f88cd182e)) (q (w 0x20d438987f7023e 0x136400485b70b7a 0x153c3fa47dd89da 0x210c43785b9023e) (w 0xefc26c87dd1062 0x2400d80930632 0x24e2a288c91c52 0x1c4a1dfc9e70769)))))) (q (q (q (q (q (w 0x1c322a7c86f0b6e 0x10944db470d853a 0x2a0422383a90762 0x15ee0b4857a90db) (w 0x2f3c2db85bd0fee 0x21be00d82bd090a 0x210c2dc857b0fe9 0x2f3c5c6848510de)) (q (w 0x15ee00d82bd0632 0x38a43d58bcf172d 0x11ac1df486f8036 0x150c38943bf875e) (w 0x1fdc46683bf0ce2 0x1d8441988350fca 0x32c2e185b70b7a 0x150e00d89cb0242))) (q (q (w 0xb0c61e8c090ef5 0x123c26984ad01ce 0x1fd446683bf076a 0x150c41888430b72) (w 0x1514607886f0632 0x232404983450242 0x1ef2073c57b0036 0x1eec3e083731186)) (q (w 0xde42a845438f56 0x34342a583030a86 0x135424780e51326 0x48407384d9182e) (w 0x24c00d857b068a 0xde460940938a8a 0x24e0498beb0f66 0x2ee2072c0e5147d)))) (q (q (q (w 0xd6468d40e7910e 0x150e6268842868b 0x1fda223c97b088d 0x150e2a185b70b7a) (w 0xc642a1889d13f1 0x18fa2a8c09302de 0x3c4250457b86d2 0x1c343ee8831187a)) (q (w 0x5c4431811f181e 0xc6403f85430a9e 0x313c0b7805300b2 0x137c27682bd02d6) (w 0x151400d855109b2 0x34e437244a18126 0x227444c886c89db 0x2fac5c68543090a))) (q (q (w 0x305c71482bd0632 0x128406d801b01c6 0x2b622a7c5450126 0xa8c33885518382) (w 0x15642d286350c6e 0x152c44e8a8b0bae 0x303c68683010606 0xc6403f89cb02e2)) (q (w 0x2ff42a784d71736 0x3540718c1702d6 0x6c25080e101b6 0x1982049c0930a8a) (w 0x1a9206ac05b00a6 0x322c4e5801b17fa 0x24c0d2801b0126 0xc6601d83dc8127))))) (q (q (q (q (w 0x113a250c1a50fa1 0x2d14424454588e6 0x6c3ed837310aa 0x16dc427454b8126) (w 0x19c61028d4e8a9f 0x145d684951371 0x1c3602b844e8d4b 0x1d6e5f3875b0015)) (q (w 0x17423eec1eb18e5 0x2eca3f2c5570ab2 0xf445858b9303a2 0x22661628d8490df) (w 0x29fa44ec30305dd 0x1042211c8ef0846 0x15fc59548c98006 0x26de0f58938919b))) (q (q (w 0x15fc2f8833f0c55 0x18fa4dcca4b1482 0x22e432849e79446 0x25de4bb87908ca3) (w 0x28fe66a85b31095 0x17524d3c237134d 0x8c26a4ab396c2 0x22e438f4b0b804e)) (q (w 0x6840cb86d48e3f 0x63404286e48dab 0x1c3a5a2c8b910e2 0x29425cbc79f020a) (w 0x28e2528c8b9168a 0x2a3c4164a399172 0x29c43854a8f8f36 0x31dc3f74a719c12)))) (q (q (q (w 0x2ee60d287d4968b 0x6943e54c13904e 0x1f1c0d986e0989b 0xd7c45a4c4f8fde) (w 0x1c940c9870098c3 0x32660ce86f498ef 0x21c252ec8b914b9 0x2e9c3e54871820a)) (q (w 0x14fe45c853e974f 0x1f52650c10514d9 0x1fb265bc7c70b72 0x204265fc8190b72) (w 0x10a44ce4ccf989a 0x1f1c2de87d2933b 0x33be4e28a3099c3 0x1fda679c58b167d))) (q (q (w 0x348a51fccd5147e 0xcbc4d14cd59172 0x270e69589c29347 0x326267bc8b90a81) (w 0x6c4884c99832e 0x116440d49119172 0xcdc5b24cf98fda 0x22e42ee817096cb)) (q (w 0x347e1e788a89a0f 0x318c3e681970e59 0x1fbc2dc882698c7 0x62645c81889a43) (w 0x532691c2a30aed 0x3552699c0eb0232 0x22e44f04d3786b2 0x196432e87d693c3)))))))) (q (q (q (q (q (q (q (w 0x34fe303879a9a73 0x353e3f786550ff9 0x354e518865519d5 0x8dc4bc8655104d) (w 0x20420b8c8b902e2 0x6226aac81f0caa 0x34c45384d67820a 0x21c43854d6f8322)) (q (w 0x21c645c83790f36 0x2a2a6bec1b91a61 0x2bbc5384d85861a 0x31de64c8c769b7f) (w 0x2a3a516c3711459 0x8245704a8f9172 0x62e45c818a95c3 0x32663d581a50f69))) (q (q (w 0x2092285c8b90a15 0x8242b84d3f9a7e 0x6dc1a1420987ae 0x128c2548a329b83) (w 0x3736099817a9b87 0x23526edc0910315 0x69441648d59172 0x379e0d2879a9bcb)) (q (w 0x370e5198dc3188d 0x37be2fe860310a9 0x37bc3d385f70f51 0x37de2dc884e9beb) (w 0x10dc2a04e038ffa 0x10de45c850f1172 0xc0460d81210399 0x63645c818c8a83)))) (q (q (q (w 0x6ba0c7c8b9031d 0x22e428741af9172 0x130e45c84c28a1f 0x1302262c8b90989) (w 0x22e428844c19172 0x10fe45c843e8a23 0x10f2220c8b90881 0x22e4441443d9172)) (q (w 0x29ce45c8a729107 0x27ba4e6c8b91399 0x22e41e249ef9172 0x288645c8a20878b) (w 0xf0a034c8b900d1 0x22e454f43c39172 0x230e45c88c2953f 0x2f5255ec8b91579))) (q (q (w 0x22e41074bd59172 0x1d9e45c8766841f 0x2ce23c6c8b90f19 0x22e46b04b399172) (w 0x31e645c8c789837 0x26326b0c8b91b29 0x22e44ff498d9172 0x276645c89d893ff)) (q (w 0x1826cac8b91b95 0x22e444540619172 0x372e45c8e249117 0x2ba2571c8b915c5) (w 0x22e400d4ae99172 0x24e45c80928037 0x27ea556c8b91559 0x22e42e249fb9172))))) (q (q (q (q (w 0x2ade45c8ab68b8b 0x34222a5c8b90a95 0x148c42848b98046 0x2d22704c6591a13) (w 0x56c0c54b498666 0x34060168d009c2b 0x1b7a299c19b0a65 0xc5e94e178336)) (q (w 0x6325e9cc53146a 0x83c6f14c5381fa 0x386601282129bc7 0x1b221ddc3bb0985) (w 0x16645358a3705ae 0xccc5f745998652 0x35b413c4a378672 0x26843cc4d6d84ea))) (q (q (w 0x1e8a3ffc8170ffe 0x29b44de49a18806 0xff428549bd8312 0x3876041818c8a17) (w 0x99a70fc0830dc5 0x2072711c6450c86 0x4143248a7702ba 0x6ec41587370e2e)) (q (w 0x2dba712c1910372 0x349c1e886a50046 0x38be00182e514b6 0x1ec0d881051105) (w 0x13e441589f50e2e 0x349c6f7883d09e2 0x2b02719c2e514b6 0x17432486411ab6)))) (q (q (q (w 0x38fc2a4820d00ae 0x38cc717886f1bde 0xb9452d8d2707a2 0x65c0be87369583) (w 0x14402d8ac10322 0x20f45b38e2f10de 0x2b942538def12e6 0x296c7198a6507a2)) (q (w 0x6f20cbcd2705ca 0x9c41ce839706ce 0x8345d98c1d013a 0x13c427c89f50a92) (w 0xf4441e869d10de 0x1d6e5a4875a837b 0x2c8c1da820d1896 0x6f420680570a92))) (q (q (w 0x38bc0cb87d912e6 0x349c1e88def107a 0x2eda0cbc2e514b6 0x65c1e88ad30a92) (w 0xb9452d8d270006 0x836585886e837b 0x11b442881af0de1 0x2c8c41584470e2e)) (q (w 0x20f426c84f109f2 0x65c47783d11bde 0x2b0669382e514b6 0x26ac56081bd0419) (w 0xb9452d8d27032e 0xa1c59787d8832f 0xb7c6e241bd84fe 0xa1c173889e841b)))))) (q (q (q (q (q (w 0x9a4175853485cf 0x1924378828905d7 0x65c3fd80910c8e 0x191c32482ea8513) (w 0xa240dd81bd0122 0x363c42881970ff6 0x296c69384f90676 0x8320decdef05ca)) (q (w 0xe445978399054a 0xcec31382e514b6 0x20f46f78d2709f2 0x64455c81bd0322) (w 0x363c1c88261037a 0x37bc69384f90676 0x8320dec2e514b6 0xe4459783990526))) (q (q (w 0xcec31382e514b6 0x8366f78d2709f2 0x1cdc04289fd1039 0x6ec0db86f11056) (w 0x20f40de8069041a 0x6f60cb87fb0c92 0x1cdc49882e913dd 0x8363e086490c82)) (q (w 0x1fec0428d810f81 0x6440da86f1032e 0x6f410687d88513 0xa260c8828905d3) (w 0x1102175c54906b5 0x1940be4aa99552 0x2cbe2a48af49583 0x349c6f782e514b6)))) (q (q (q (w 0x2d2456b82e89693 0xa5c17542e9907a 0x37141da85ab186e 0x20f452585ef0bda) (w 0xbae1728a5b1bde 0x2b9440e83b71141 0x2d260cb87fb1a4e 0x315431383351b89)) (q (w 0xb9452d8427107a 0x2d9e6f78d2709f2 0x2d9c2f68b491099 0x11640de87d9041a) (w 0x296c21382eb10a2 0x37bc27c882b05ca 0x2d260cb87fb1a4e 0x250c55581810419))) (q (q (w 0x97412b825b076a 0x1a45a48a0b0b56 0x1924175885105ce 0x6f43ec81970ff6) (w 0x35646e282e90512 0x13e41728a5b084e 0x2cbc41e8def1a4e 0x37bc69382e514b6)) (q (w 0x8340d2882a841b 0x1bc20dec1bd0fb2 0x192429a420d93fe 0x67408281970ff6) (w 0x26e212ec1bd0e2e 0x10ac59183b50a92 0x348c1518c370bae 0x349c6f7883d0afe))))) (q (q (q (q (w 0x97403481bd0702 0x9761728a5b0c92 0xa2627384eb0d35 0x1f02173c64110fd) (w 0xbae54482e986aa 0x67432486410715 0xa2417589049373 0x20ac4dc86410ed2)) (q (w 0x1f9c0de87170616 0x10641e242eb9076 0x116432386a10cf2 0x19041748904878b) (w 0x18240ce83c51512 0x20ac42889b90ed2 0x1fec0de87170616 0xbac41d8607032e))) (q (q (w 0x6f438b882b09d6 0x214422c887f10a2 0x65c3fd864104ba 0x20ac0de8717033a) (w 0xbae16e833e84bb 0x19240ce825d0419 0x1c5c08281970ff6 0x66c0c6420d837a)) (q (w 0x148c6f7419b810a 0x2b841f98a3684bb 0x2440348be3073a 0x1bc43ec883d00f6) (w 0x83471287d8878b 0xf1446b882a8833 0x37bc32483910832 0x1c5c0cb87fb14b6)))) (q (q (q (w 0xb9410687d9037a 0x67c66643918de2 0x19041c884d91056 0x6f438b81970ff6) (w 0x8343ec825d10a2 0x65c3fd86490336 0x65e0de8717020a 0x16620dec5a714cd)) (q (w 0x2854034420d99e6 0x63212ec30304fe 0x9741c3439180f6 0x220a12ec389145a) (w 0x4845e643c580f6 0x31cc13a869d0a82 0x189a20cc1970f4e 0x301a2ccc32318d6))) (q (q (w 0xa5457086798a92 0x241625284948d43 0xfc452a85ef18e9 0x18ac31381970f4e) (w 0x2a26536881c9373 0xe1a570c097089d 0x2cbe32486411262 0xcbc1148e051119)) (q (w 0x135425286270646 0x2d260cb87a709a6 0x1a743ac875b0419 0x47c091812110b6) (w 0x20f459183b51692 0x16242ea81970f4e 0x268a106c5d70b16 0x166431388cb05ae))))))) (q (q (q (q (q (q (w 0x232c688475b8646 0xc8c3ad84f910b6 0x10c42d480c3111a 0x17540cb87a7041a) (w 0x8362eb858b0b12 0xb540298183037d 0x15e417d81db1632 0x3432218ccc319be)) (q (w 0x2540e58b678586 0x330c446843116a6 0x13e42178621135a 0x162c0cb87a709e2) (w 0x72a218c0af0bae 0x2d4c16b80951a1a 0x2d4e19185990c4e 0x22324a0c1211281))) (q (q (w 0x10c45858b530b4e 0x17542eb858b041a 0x1f62218c1970f4e 0x1e9c3208061050e) (w 0x60a5a9c82b032e 0x188c39b86330c62 0x2f1407180d913fa 0x4841ed84d3103a)) (q (w 0x106434e82071726 0x2bc585809d012a 0x65c3d3864900f6 0x93c06140af9056) (w 0xc8c1978229111a 0x2e4c09084d301ca 0x8a60cb87a70d3a 0x1d6c1edc3f90c55)))) (q (q (q (w 0x13c44680c30646 0x9ec4da8229047e 0x1e9c0578d5704f2 0x48446740af832e) (w 0x1c4033888d0d3a 0x814465858f0186 0x1c66ab827b040e 0x1c404e890b0ff5)) (q (w 0x136427c8b2309ea 0x21445a98069015e 0x1e9c324883d0862 0x1c60c8882b032e) (w 0x2be061806d037d 0x1f02114c6490311 0x20ac0d1822902d2 0xfe60d1818c8453))) (q (q (w 0x8a637882291039 0x81c5cf811b0cf1 0x19243fd809100d2 0x10664a581970f4e) (w 0x365c1da805b10ed 0x2d041ec888d0bda 0x1cdc0da8d590c4e 0x20ac41e85130a32)) (q (w 0x10c60cb87a7065e 0x17aa33cc59918e9 0xf64285844d08da 0x10c4197883d0c4e) (w 0x65c3d38c050d3a 0x8a44a584b7103a 0x12d456e8c6d097a 0x287c10c443189b2))))) (q (q (q (q (w 0x6643ec873713ca 0x20ac41e8191034a 0x6340cb87a7065e 0x10c420c42198c92) (w 0x12f4114821900f6 0x1e9c636832f096a 0x2eaa10ccadd032e 0x1f044f78737036a)) (q (w 0x1e2c03087d9034a 0x19041978117173e 0x8a641581970f4e 0x1bc41fcc08307f1) (w 0x45c5cf878b0452 0x12f44a5832f0432 0x192425a8add18da 0x136441581970f4e))) (q (q (w 0x5c06681148433 0x4560c682690316 0x129c3148d5f0b1d 0x1fec1e383b5094a) (w 0x45404180910de2 0x182c1d3855d082a 0x135435786b30ce6 0xcbc08f84ef09a6)) (q (w 0x1f9c41d883d0256 0x203426c86470c92 0x1843ec81a50432 0x20ac0cb87a70c82) (w 0x1e0a08ac60d0b86 0x295431542298246 0x2c7c073441985fe 0x1ec130883d09a6)))) (q (q (q (w 0x1e9c04887fb0452 0x145c40e40e7832e 0x20ac22f864119ee 0x197c0b1881c8863) (w 0x3f40c484311206 0x1da43f3883b01ce 0x1843ec81a50c92 0x224046882b0c82)) (q (w 0x39e0cb87a7101a 0x39c0c6812d0715 0x136432481150e2e 0x1843ec81a50432) (w 0x20ac0cb87a70c82 0x39c55b885481cf 0x1f640d286470c92 0x65c3d3864100c2))) (q (q (w 0x183c1c540e79056 0x1f640d2864910aa 0x65c3d3864100c2 0x30ac1d341159056) (w 0x134c2c486b3094a 0x47c46f84ef0c4e 0x183426c812b065e 0x189c2c48b50874f)) (q (w 0x105455884318c56 0x1f640d28649107a 0x65c3d3864100c2 0x110225bc4d31056) (w 0x91444644bd8122 0xc5c313866d0bde 0x20ec1c583030626 0x1a6c32486410ed2)))))) (q (q (q (q (q (w 0x1843ec81a5096e 0x1364679882b0c82 0x214408a83a70e2e 0x1e9c10c880d01ce) (w 0x20f441d87e7032e 0x1fec239820c896f 0x1bc403d80910552 0xc8c4c68883111a)) (q (w 0x190403087d9034a 0x3f441581970f4e 0xed42f8888c841b 0x11343ac840d0552) (w 0x1ec04887fb08e6 0x694324818d107a 0x20ac32080610fb2 0x189c0cb87a719e6))) (q (q (w 0x1bc2277c62b0b12 0x18ac42d84ef131a 0x48c090869d041a 0x1843ec84b701fa) (w 0x1364679882b0c82 0x39c4288115074e 0x65c3d38219101a 0x39e41e883b0fce)) (q (w 0x45622a851719ed 0x2232106c0fd1105 0x12de16b83a798e2 0x190403080691346) (w 0x1e9c19486491056 0x12dc17e44ef832e 0x20ac320806100d2 0x65c3d383290c92)))) (q (q (q (w 0x13bc38b819f18a6 0x1f6453586491056 0x19e225bc1970f4e 0x1a425b894b040e) (w 0x1924415864100c2 0x65c3d387d90652 0x2d5c0c889cc896f 0x20f450a8be30d02)) (q (w 0x20ac320806100d2 0x1e9c3ec83290c92 0x6bc5f144ef832e 0x18403482df1632) (w 0x65c3d386410fb2 0x13e438b882b0c92 0xe9c26c84ef1296 0x252c27a858f0c4a))) (q (q (w 0x18403484d909de 0x170c324882b0c82 0x65c3d387d90652 0x31c43bd888c874f) (w 0x1e9c320806100d2 0xca4324882b032e 0x1fea277c1970f4e 0x9c425b8085089e)) (q (w 0x2c644dc83eb17c6 0x166416f820714aa 0x18403484ef03be 0x170c324882b0c82) (w 0x1f6462e8a6b0652 0xe9a1f5c1970f4e 0x1a419483eb0ef6 0x1e9c32087d900c2))))) (q (q (q (q (w 0xe9e324882b032e 0x170c1d386c71c51 0x19043ec806100d2 0x192441581970f4e) (w 0x67c45887c0874f 0xc9c40e807b0e2e 0x38a41038a1504f6 0x1a41d388510542)) (q (w 0x65c3d3864100c2 0xfae3ec86491056 0x1f641f583a71a11 0xfae2298cf6874f) (w 0x135c278844512d1 0xb1c07288a509a6 0x9e40fe888d05fa 0x65c3d38a151296))) (q (q (w 0x20ac32481a518a6 0x12de13c807b074e 0x1cda277c64918a5 0x1d7c0e0815b02f6) (w 0xb543e0862709f2 0x13bc17e82d305ae 0x12c37888bd0ff6 0x72c5558933013e)) (q (w 0xe9c1c0882b0c92 0x1ec1028a151296 0x12dc0cb87a704f2 0x28544a584b716ce) (w 0x14fa25bc1970f4e 0x26740c187370e06 0xb5431384d91646 0x190441e82d305ae)))) (q (q (q (w 0x13be41583a7034a 0x1f043248e491039 0x3f441583a7034a 0x16427782fd0a17) (w 0x252c5b381cb009e 0x65c3d38205142a 0x21843bb44ef896e 0x48407284d30be3)) (q (w 0x8fc2ea85d30396 0x13bc4468a0b049a 0x20f40fe8205096e 0x65c3d38a151296) (w 0x13be090869c896f 0x9ec63982ff1986 0x1e9c50a894b096e 0x19241c844b7832e))) (q (q (w 0x1a6c2d084008723 0x6340c4808f1476 0x139c27586470c92 0x1fec5ad862a8803) (w 0x1f9c41d84d90802 0x8c4428882b0ed2 0x132c315440180ba 0x9e402e845116b6)) (q (w 0x1a741c88c7303fa 0xe046f681230242 0x252c08f882b074e 0x1e9c50a84b701fa) (w 0x116444045a1832e 0x213420085a10ff6 0x31cc0fe82790f82 0x48c090869d0722))))))))) (q (q (q (q (q (q (q (q (w 0x20ac1d383811bda 0x28544a5811f0e2e 0x214407e81970f4e 0xb5c5e54391896e) (w 0xbfc25b82c70803 0x1e9c50a839105fa 0x20722d0c009032e 0xe9c415807b0da2)) (q (w 0x294c4a5460b8f82 0x1bc2307c1970f4e 0x21fc4e6845319ea 0x13e44ee882b0c82) (w 0x183c26984d709b2 0x22343058279049e 0x16840e580e50586 0x21441d3882b034a))) (q (q (w 0xbfc10281fd096e 0x28544a5839105fa 0x13ba072c1970f4e 0x2b5c0c243918246) (w 0x20f41c4893100d6 0x7041d386490c82 0x162431384f91646 0xb5c16982d50d3a)) (q (w 0xa5c4468b67119e 0x9fc1c0883d0546 0xbf441583a7034a 0x39417f820503fa) (w 0x1e9c2858b9f1296 0x100417f42d5832e 0x1e9c28582fd173e 0xb1a16ac2d5032e)))) (q (q (q (w 0x142c16a82fd0012 0x2b5a200c1970f4e 0x70427c815107b6 0x35c498817b0306) (w 0xe2420081cb01c2 0x223414a825304aa 0x7f4102894b05aa 0x142c17f8b9f05fa)) (q (w 0x20f4072827f034a 0xe0441586490c82 0x3960cb87a7074e 0x25c416ac07b1b01) (w 0x20ac19787170362 0x39417a87c1074e 0x25c217ac1970f4e 0xc0407e83db878a))) (q (q (w 0x39419787170362 0xe9c41581970f4e 0x13544a088d28803 0x169c2ea85d30c42) (w 0x2b7c39b44b7852e 0x223441e83b5127e 0x1f04415832d0646 0x13be0cb87a701ca)) (q (w 0x13bc1e389970ff5 0xedc23f80e301b2 0x20ac26a876f09a6 0x12dc40e884d10a2) (w 0x20f4191888d040a 0xcb410382f71296 0x3660cb87a701ca 0x13d430f8c55165d))))) (q (q (q (q (w 0xc8c446830301b2 0xcbc38b81b1065a 0x252c1d3882b01ca 0x3660cb87a7040e) (w 0x36450582d504f1 0x20ac19787170362 0xcb419187c1074e 0x20f40cb87a701ca)) (q (w 0xc0c324864112ea 0x20ac19787170362 0x65c3d380e5074e 0xbd420082050396) (w 0x287206cc1970f4e 0x190461941cb86a6 0x1c5c0d883030c92 0x241d3882b065e))) (q (q (w 0xc8c44680d9047e 0x65c3d380e5065a 0x27f407d8736840b 0x1ec04a804b0382) (w 0xe9c1c0882b0c92 0x1e9c072832f0646 0x25d207dc009032e 0x6c418186490c82)) (q (w 0x1e9c072832f0e2e 0xb561d3882b032e 0x8fc13c80fb1039 0x3941968323111a) (w 0x81416a81970f4e 0xc0c32481cb01b2 0x1e9c072832f0e2e 0x3661d3882b032e)))) (q (q (q (w 0x1dea072c0ff0cd5 0x37b444140fb8446 0x2e7c0e5c0fd023e 0x157c1d383811056) (w 0x364714892500f6 0x1e9a102c1970f4e 0xe0441581970396 0x6cc1c541cb874e)) (q (w 0xb4444682950de2 0xc0c0e583010446 0x9d403d827f040a 0x20ac3248641124a) (w 0x38a4103855f074e 0x72e0cb87a701b2 0x81c17f85490589 0x65c3d380d91c52))) (q (q (w 0x3845848cf0840b 0x2c74498854901ae 0xd4c102888d049e 0x1924320883d070e) (w 0xb4418181cb074e 0x38a410382ff0602 0x6940cb87a701b2 0x1bc206bc3a71056)) (q (w 0x32c43fd80850546 0x3ec2a489ab1106 0x154639805d1bda 0x35c07e8391023e) (w 0x38a42af82070396 0x20ac0cb87a701b2 0x2c8a06bc3a70702 0x162c67985d30b4a)))))) (q (q (q (q (q (w 0x72e02e89aa81b3 0x8160018009024d 0x34624e80d10d21 0x20ac27584e701cd) (w 0x2e72073c0d70f16 0x3340248017042e 0x6340c5826904ce 0x2c7c7134049859e)) (q (w 0x43407f880d063a 0x199c33b865f0d12 0x1da43f3883b107a 0x36ca127c50b032e) (w 0x1e9c3238649048e 0x142c06b878b032e 0x157c2bf82ca848f 0x2cb45a442c5963e))) (q (q (w 0x31c21283b510b6 0x1c416585d5078e 0x2e4469d844d089e 0x20f4162894b1c52) (w 0x1bc4239827f0a16 0xe9c06b878b050a 0xb16173882a80e3 0x19ea165c2e9074d)) (q (w 0x334383866902b2 0x1f020acc6490a6a 0x56400b826b068e 0xe1c1658a7d147a) (w 0x19043b487e71076 0xa0414180910c8e 0x35c3c58535074e 0x1ae200bc6490ff6)))) (q (q (q (w 0x20f471385d50aee 0xc740818c3882b3 0x1a64344849902b2 0x1f9c41d8a7d0cee) (w 0x1e9c32386490ed2 0xa0c13f850b032e 0x33406b878b0502 0x1aea066c3a70606)) (q (w 0x252c46f84f90b16 0xc4c42a871713be 0x5c18180cd062a 0x65c3d386490a6a) (w 0x38b4229850b074e 0x115c06b878b0122 0x20ac16287fb08aa 0xbfc3d3401784fe))) (q (q (w 0xed2066c50b032e 0x16944468b23167a 0x65c3d3883d0b4e 0x62a0acc58b0b12) (w 0x1e2c0488649002e 0xe2200bc7fb01ae 0x20ec024c38b0092 0x192432087690fce)) (q (w 0xa0604883a70c8e 0x5c3fd80d70f16 0x35941618948802f 0xa0e31f85d505fa) (w 0xb2e41586410a7d 0x12ac2d285491a49 0x20f45338cd91b1e 0x1924320838b0606))))) (q (q (q (q (w 0xa0c05142cf874e 0x1c5c43d84250d4a 0x23bc1e8831b09aa 0x20f4167855f10aa) (w 0x142c06b81970f4e 0x144c00b82c508a6 0xd4c1c583030596 0x19041d386490712)) (q (w 0x186c4488e308147 0x18aa141c5d10c7e 0xa0c0ac85a51646 0x35c0cb87a7107a) (w 0x28c714894b0a16 0xe2c1c4830306a6 0x114c1d386490c82 0xb2c2898017058a))) (q (q (w 0x5662d38b868147 0xa0e4ef8d830abd 0x84406686211c61 0x252c71480d90bae) (w 0x1c4378809b0506 0x5c051827f050a 0x1e9c41e82c508a6 0x35c3c583a7032e)) (q (w 0xf4471040178a16 0x65c3d384d509a6 0x203426c850b01ae 0x31a00bc0170432) (w 0xcac5834071815e 0x2072051c2030b06 0x5c3fd87c10bba 0x292a00bc0d70f16)))) (q (q (q (w 0x2adc43f40af8bda 0x33632386490c82 0x213206ccd9303f5 0x20ec1c580d9046e) (w 0x191c32486410ed2 0x35c3c58b53032e 0xd5c00b88510aba 0x28b41d387c106aa)) (q (w 0x5c42883a70c82 0x9220fdc0d70f16 0x39c38b42198a92 0x13541e38419065e) (w 0x142c0cb87a709b2 0x1e2c00b885116a6 0x7ec4a58e2901ae 0xf1c341841881cf))) (q (q (w 0xe9c0cb87a709aa 0x214428580d70f16 0x7ec4a58e29002e 0xc4074812e8507) (w 0x19bc17384630d36 0x2f9433681d5049e 0xc5c17f81eb048e 0xe2c1c483030626)) (q (w 0x19043b487e71076 0x65c3d386470c92 0x23420a850b074e 0x39c38b81af0112) (w 0x1e2c00b885116a6 0xa0c591882b01ae 0x252c03d8e29107a 0x1924320861303f6))))))) (q (q (q (q (q (q (w 0xe9c0cb87a70c8e 0x5c4288b530a16 0x1062018c0d70f16 0x13e419784d5078e) (w 0x142c0cb87a70062 0x7ec714894b002e 0x1e2c5a982808063 0x5c42880310ff6)) (q (w 0x20ac1d381a501ae 0xc62da8650802f 0x1942046c0170ca1 0x196401840d78b82) (w 0xe72073c01706f2 0x1f645f180bf0276 0xaac44640e98de2 0x4cc07880bf1c1e))) (q (q (w 0x39c428412f8262 0x131a073c7d90562 0x39c05f80390276 0x14c3e080e90f16) (w 0x1c5c3ec883d00ca 0xcc444640e78de2 0x39c0b740e9866e 0xe72073c73701b6)) (q (w 0x2d3439b419781d2 0x6be39b806d01d2 0xd7c44682ab1b31 0x6bc097817b06c6) (w 0x21840aa412f8e6e 0x3c435e41af82fa 0x65c05882ab111a 0xd8c6e68e0e832f)))) (q (q (q (w 0x39c097819700da 0x66438b86f10e6e 0x1f640c8819f0346 0xd9c1ca40e7834a) (w 0x3a4078888d0556 0xe4708412f96f2 0x3a4097814b02f6 0x2dc446412f96f2)) (q (w 0x3a40788177016f 0x2e4586888c82ef 0x4bc0bb814b0072 0x1bc439b8b7901d2) (w 0x1f640c881a30332 0x2232097c0e7034a 0x3a40a5803916ee 0x5d407880b682ef))) (q (q (w 0x1cdc5bc80e902ee 0x6440d181990de2 0x4bc07381a50fb2 0x2dc0cf8716816f) (w 0x2ee05d8184816f 0x6a05bc0b71055 0x5a440e40e798ba 0x5de04b8db0825f)) (q (w 0x22320cbc5b30ca1 0xdc44ec41d58642 0x91e1fb803e83f7 0x7ea127c3790119) (w 0x382442a41fb8b6a 0x22e409342818caa 0xb165b784508507 0xb12165c45d0881))))) (q (q (q (q (w 0x8c4243427384e6 0xb5626c852c859f 0x2af2173c2070ae1 0xbf43c842e988a6) (w 0x144217ac0fd0226 0x152459543158806 0xe4635f85a2863b 0x339a1d3c26900d1)) (q (w 0x2282200c00b000e 0x14443a441988a6 0x28c222ec44d0186 0x1b9a25bcbf90cba) (w 0x18c421944c79886 0x302c36f44ef881a 0x142e263865d0faa 0x1a413f853591d2))) (q (q (w 0x320c25b8645052e 0x168631586270b16 0x169c3118c83096d 0x182e64885890b47) (w 0x148403d8c63041d 0x84c5a5863f12e2 0x12dc19182d911d2 0x18745af889112c6)) (q (w 0x182c1da85a50ba2 0x1684695897b0446 0x14d403445a1923a 0x9fc32285a1052e) (w 0x17542c486b88a6b 0x34ac4bd85350bae 0x196c3e64535923a 0x14d42d0cd391052)))) (q (q (q (w 0x4cc06980f68a6b 0x25f207bc4d30966 0x1e42307c65d1762 0x184e3e987d9124e) (w 0x1334710860f8c1e 0x1914222827900d2 0x183c034464991d2 0x191419f811d137e)) (q (w 0xcfe47484b70606 0x183e3e68adf0e49 0x142c307865d1761 0xcfc17b827500d2) (w 0x11fc247864909aa 0x23a4475863901ee 0x31540ac8253049a 0x191416c84b70b4e))) (q (q (w 0x189c18189d10756 0x168448e80af0bda 0x249c3cd40f78a6a 0x184a19fc8251056) (w 0x1a4307c33f0cba 0xc8c0ed821318e6 0x172425b889111d2 0x128c31f85a70b96)) (q (w 0x27443118645091e 0x2bc2f686270606 0x1e42309c5a1123a 0x1e6a324c7d905de) (w 0x192432e882b05de 0x3f4313830311d2 0x1f3429587248c93 0x1cb4571870a8a57)))))) (q (q (q (q (q (w 0x3154474852b0cba 0xcbc19184b70b4e 0x184c26980fd0c92 0x17b44e8862701ee) (w 0x14d41d585a1123a 0x111c02b88ec81ef 0x132c0918121112a 0x2754700452b9046)) (q (w 0x135c5ac863f092a 0x2c444bd85d1088e 0x190c320882b0a8e 0x2c8c5af882509ea) (w 0x1744310861b0ae6 0x1684295882312f6 0x29b4475452b89e2 0x14ac3cd8535820a))) (q (q (w 0x13e432e88270e16 0x14d629a87908a57 0x231417d8acb1731 0xedc0f5889509ae) (w 0x2d9c24a85610ac6 0x151c0348297096e 0x190c32087d90a16 0x18842b9827f0c8a)) (q (w 0x1f4c2e885350b16 0x13c44bd85d516be 0x1c043e88b230b42 0x22f429587d509f2) (w 0x56415942fb81ee 0x7840f284b68567 0x169417d450b83ce 0x3dc28585a11646)))) (q (q (q (w 0x90a07bc91d11d2 0x255c39642fb940e 0x1f62295c65d1056 0x332229ac72512ae) (w 0x9041218003013e 0x209432e87d28c93 0x214432d87d88cdf 0xcf419a8d188ce7)) (q (w 0x209c32e87d48cef 0x357432e8d628cf3 0x1cb44e9870a8cf7 0x30c438046818c8a) (w 0x1a06340865d0e4a 0x22f40b4867b065e 0x189c16c84b718aa 0x35fc2e9858b11d2))) (q (q (w 0x17b45d288eb01ee 0x142c237846b076a 0xed42f68a23123a 0x2474285846f08d6) (w 0x144c56b852a8cf7 0x17b4511863f11d2 0x142c237846b076a 0x23a42898ad70a6a)) (q (w 0x35fc33d8a230c7e 0xed42f688eb01ee 0x2474285846f08d6 0x14d62c58b628a57) (w 0x175c2d285891545 0x12da33dc5d513be 0x18fa341c15905b2 0x15fc2e5861d17a6))))) (q (q (q (q (w 0x1742344c67b0b12 0x3dc34186890b46 0x168e48e852b0a6a 0x1a663cd865d0f21) (w 0x7ba357c5cb0c55 0x1e6c184830507aa 0x7be32e87571056 0x7bc3ec8cfd0f21)) (q (w 0xa5c03486c90c1e 0x23a42f784b7048a 0x23ac33c866f0c4e 0x2a8420884151afe) (w 0x299c2e88a350b16 0x19ec2d186af1922 0x3dc32285c30a56 0xafc3df41ef923a))) (q (q (w 0x7be0f785a0860b 0xc2664183350c59 0xf56415865d0fb1 0x14ae48e85350d05) (w 0x338a29ac6c103dd 0x12ac66c896304e2 0x299c0de85a5076a 0x28d4226867b0afe)) (q (w 0x7bc29a850b123a 0x15242b545a381ee 0x14b41ea462d8afe 0x35fc26c862d076e) (w 0x18b60f788eb01ee 0x14d42d38c550d01 0x12ac47580f71afe 0x6429e468383de)))) (q (q (q (w 0x18fc1b486808033 0x18942c585c9096e 0x88c35b453d9afe 0x84a340c2d9096e) (w 0x9e425b80250646 0x12da357cc0916c2 0x1a4307832d0646 0x173447486490d5e)) (q (w 0xc0c31086810c7e 0x23ac32286830a7a 0x12ac2358b2d10c2 0x142c2d1862d12f6) (w 0x168448e80f703de 0x151c5ca87aa8b47 0x168c1fe86430ce6 0x162c159863e8c93))) (q (q (w 0x169433d85d10c36 0xace0f780f708d6 0x2cb43e589630a79 0x12ac07b84111542) (w 0x1f445ac82b3076a 0x1adc0f785a30a6a 0xda41b5800b0b16 0x3dc06a80510306)) (q (w 0xed425684110006 0x1f445ac82610566 0x14f60f785a30a6a 0x1c0429e8c310e49) (w 0x1f2432482b3165a 0x2d643e987cb01ee 0x14d40f785a30fa2 0x29b229ec91d04c2)))))))) (q (q (q (q (q (q (w 0xb4c39281ab05ea 0x18fc31088e906d2 0x12dc2d28c831882 0x2a8414b829d0822) (w 0x1b7c07b87c90cf6 0x7bc2d18b590f96 0x1f5429e80690a6a 0x1f342d086450fa2)) (q (w 0x30c40be87248357 0x14406a87010382 0x12b427d84110006 0x16840d5889308d6) (w 0x2d643e580f70f92 0x1f4429a81ef0b46 0x40400c40d5923a 0x1214649852d059a))) (q (q (w 0x1c2c02083d50a8e 0x11ac24c84fb0822 0x195c26c86411126 0x3dc6bf85a1123a) (w 0x1d5c3f0866f11d6 0x142c41381ef0b46 0x73a00cc0d50cba 0x28043cd851b17fe)) (q (w 0xda4169872d117a 0x186c31084b70c7e 0x14042e88297053a 0x10441d784250566) (w 0x2d6400c8aa10cf6 0x16842858d7f11d6 0x3dc06a865d123a 0x662d1853503de)))) (q (q (q (w 0x6448e862d0b41 0x12140b48c568033 0x6423985a08083 0xc8c181860e81ab) (w 0x23a425b8a670c4e 0xaa41518069123a 0x18c42ea85d1044e 0x35400c86450c6a)) (q (w 0x14ac31f40f78b42 0xaa425b8c830c4e 0x3dc48e8d3b0baa 0x4062d0801901aa) (w 0x1a2416d86130965 0x12dc1da86230c4e 0x169c2d286370c5e 0x247469d860b0202))) (q (q (w 0x142c06a801901ee 0x14b46bf40f78b42 0x16945408b23076e 0x3dc26c850b01aa) (w 0x168448e83d511d6 0x2f5c4648acc8203 0x11320d5ca811646 0x16741fe84330162)) (q (w 0x1a42a382370356 0x175453382a30cde 0x23a433c83d50202 0x643228643123a) (w 0x3dc2d0850b01aa 0x1a403d88ba8163 0xa8c22688e90cf2 0x2c42178b5904fe))))) (q (q (q (q (w 0x168428580f70d82 0x1914321801901aa 0x1f1c32e87ee8033 0x19042b040b18032) (w 0x179a06ac5470c86 0x3de32084890582 0x40611d82350721 0x217c32180f7090e)) (q (w 0x190406a839f077a 0x2c42d085c30c86 0x17442b985970a8e 0x35fc59184150b4a) (w 0x136432185470d0e 0x100c48e850b0b42 0x19e447583d50162 0xc7206ac8e90cde))) (q (q (w 0x15fc53385a51646 0x168448e801901aa 0x197437340d58a16 0x2c400c80871af2) (w 0x3de466866e810f 0x2c43218b1511d5 0x7be06a867908a6 0x2c426c868701ed)) (q (w 0x6447584f11afe 0x168406a899107aa 0x3de2a4891d0a16 0x12da043c1ef010e) (w 0x30dc6258c41052e 0x7be2d0891d0afe 0xa5c14e8c41096d 0x8d62d0891d0b9e)))) (q (q (q (w 0x190c13c807b087d 0x23ac20182cf0477 0x19bc11a86790a8e 0x10ac1ea854903de) (w 0x21c03480f708f6 0x354229886107de 0x1914321850b0162 0x190c60140198032)) (q (w 0x21c118823a810f 0x4243c840878806 0x1e244bb40d58e02 0x7be1ac82ec81ef) (w 0xd4211ac085087d 0x311c248423b857e 0x19bc55783d48567 0x24742d086430afe))) (q (q (w 0x1b7a160c6790806 0xf52166c6e70cba 0x2bc3378679010e 0x142c00c84531322) (w 0x21e2d082a3123a 0x175c2ea859f0581 0xb3415180870b42 0x23ac048808500d2)) (q (w 0x1f32043c5a10c8a 0x239c160cded033a 0x54c0148d68859b 0xe446f822f02aa) (w 0x162c67982af067a 0xb3e2a48a40845f 0xcf447388d50d31 0x33cc04386450c56)))))) (q (q (q (q (w 0x247400c85a10b16 0x318c11782cc85eb 0x24742d08019117a 0x174a117c2f50322) (w 0xc2425b85a70552 0x8bc48e85a10032 0x26b217ac2cd117a 0xc262d38c550bda)) (q (w 0x16241848d59096d 0x22f463182cd05ea 0x8bc48e85a10032 0x21c05488e88033) (w 0x10fa00cc8eb0032 0x5a4391408788a6 0x64058415d82ba 0xa5c43587788033))) (q (q (w 0x26b461b86e1189e 0x643e3874d0b4e 0x292c2f782cf015e 0x5b2058cd8f0606) (w 0x2c00385a50102 0x6f45338c9d001a 0x156c2f780b112f6 0x2c652580af059e)) (q (w 0x188a0b6cc1f0ca1 0x5b2117c5d10c5e 0x2a0c44685ff17de 0x340058007187a) (w 0x1f9400c85a70b96 0x19420b6c22f0b16 0x2a0c44685ff06e6 0x2c0038bf9187a)))) (q (q (w 0x162c3f28019001a 0x296c32842cd845e 0x2ff4034807f0032 0xb342ea829705eb) (w 0x13bc1da431d82da 0x27cc1c543918bda 0x189c62a8303065e 0x9fc00c831d0722)) (w 0x17545fe82550552 0x16240b682cd03b2 0x18ec7e5045e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,974962),(12,1572993),(13,136352395354240),(24,576525631073271855),(27,65289410570967669760229511),(32,517963990765748283),(36,174242850776866923984185120144642984378382),(48,869295341987176495),(49,4353954082181329248306),(52,11677450286),(56,515041091276092816812334497928),(63,15435948079),(64,1121523315976560841),(67,941312800562167822),(70,70376395489342),(73,74961887142613322904313953),(80,1040445325188653191),(81,72846303851798961763590289),(82,7711666852854114631814),(83,113261375783055),(84,50031738748942),(87,1121528813870317781),(88,9187564043225643089998),(91,933921),(93,544756790596415182150296567953),(102,299617459219596615550576746528),(104,16617236416925606785221221818539524102),(106,7084369463005371957271),(107,576525628791570479),(108,1226679837741495613525919272475096149085470754),(114,123615100178949695544049670),(115,1044953873759264896),(116,869296444452053106),(119,73751411801025943633633427),(123,1116998272919207993),(125,100617193644201),(128,18611402988577760685609519626504519686),(138,4722803382066581446688),(151,7650893851),(160,481917598943272974),(172,132505111339181),(174,10469728283),(181,1278107),(182,616566986089543795921378607284),(184,1116988373757026347),(187,62871780292669494613074056),(195,1040455770616176806),(196,34087008157718),(197,34087008157710),(198,34087008124942),(199,34086605471758),(203,576525631073411134),(205,355818457100632081),(211,14362787926),(212,54408008319310178454085665),(213,75264118800224598531629260),(215,37887237359087562859652910133361606792),(222,1121528813870252205),(227,64878904229923),(229,8523364149784627757195),(230,94018043199622),(231,828762946549137542),(232,124804368777350),(234,6826119560573618430066),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,106994141388998277467815978),(246,977369640295653520),(247,4243043903368260198426),(249,10469466139),(251,576949881743031783260824199348),(252,10847144907794660253702),(253,64878769872943),(258,117657945956491),(260,1040455773166362759),(262,83017490235406),(263,85765866651662),(264,1035923583082487942),(265,1035927981128999046),(266,1035927981531652230),(268,1117024664487125199),(276,972895730905047175),(279,1121528813937426640),(281,16175136961),(282,495439944778072081),(284,806203161198420015),(285,517946396431958042),(286,2150183021712667094620374800023562),(288,11678351531),(289,11544125578),(291,977373488317800582),(292,9150666051479267893455),(293,1026919682966642856),(295,70376395489339),(300,119310837670039),(302,571983611228968481653965422624),(313,7637843855460718141578),(320,106111530057825),(321,64684283645937042022654098),(324,123314123386405014953541657),(326,38690090632502034693357585),(327,58337017233056073467568161),(345,8486475167988299972808),(347,1080963428250927248),(350,14362869846),(352,105563317084185),(354,113812742193290),(355,12081062034),(356,851243555451494426),(357,4169459600052776476686),(358,616566985831226324095541346476),(359,136904701575337),(362,977344347165614150),(371,1040455772025577647),(372,941318849084194848),(373,9039769388963176186008),(374,517946946456313882),(375,517946396499173398),(378,126456723587246),(381,114363102232747),(386,1080927140004159539),(388,9187564026180326891665),(394,481935193411280922),(396,69521130730605173451858054),(398,338961285112116792008828254773683441156161),(415,8486321981819093188655),(418,292766414190911514),(420,2393609092689340831520927024373787),(421,517946946456313898),(422,32989308665882),(423,1117027412192166038),(424,32438948806682),(429,75264524642109965081100456),(438,3984978655114472939567),(442,1117024664621293736),(443,455617246872032924813159170095),(466,10469744698),(467,6419962367698016714766),(473,50476711734526233094258735),(476,144294845307702643187520784326029677248518),(477,4353895520541424082966),(479,74962293182703809349656776),(480,52779779743761),(481,807172572689278726433099333704),(482,78619443724310),(484,100067437764751),(486,127008090284233),(492,1121523314298642585),(493,6457108099207151222806),(501,941322697374924832),(504,136903225057464),(505,3570137421548684402711922130141318),(508,436883251869696017),(509,65289669010057027776749704),(511,2332724720236450689190755142156294),(512,8412526041763293757582),(514,47832715468825),(516,262466865186225991416331452422),(517,12175328519691929477130),(519,130305953980587),(524,941311152100073542),(525,7600743167640612773912),(527,6442934299),(529,1040453024387563727),(531,1121523315305160857),(536,75264524628593670587252920),(539,316946201327634387832225923098),(542,495439944778072134),(543,495439944778072078),(544,495439944778039310),(545,4058693567217867997198),(547,8892357580805170086086),(548,7933036814230610911367),(558,586846450401634976841080094856),(574,8855432564711244300430),(576,8486470661086043586694),(581,12470404365078758055954),(582,12470512451469814947858),(592,125906967076897),(599,6789212565475876470904),(606,495439944778039343),(607,1067478470241165512),(608,531473140380483606),(609,531473140380385302),(610,531472590289027094),(611,648571126859300911),(616,68916704763853643288092819),(625,136353804386393),(626,96216798019623),(630,927820694585819217),(643,4243188036150737166358),(646,8154420235271450837128),(647,50583642390554),(648,50033282596890),(654,123314123386407213708361757),(657,16712081601),(658,21269980657280401574366069714254577693),(659,436896997308817433),(660,531486884946894910),(662,517963990832963654),(663,117112015798416),(664,58829979664395),(665,391847254119555086),(669,576514084792107088),(671,576514084792107040),(672,64986515114354248252702858),(673,15436726383),(674,1085481322938507406),(676,227),(677,9150620989088540393569),(679,136347495817319),(680,4462635250374772020399927075176592),(687,16644751479),(691,85765933981746),(699,1085494517279621265),(700,103916131229862),(701,1099008066215911581),(702,1425454),(710,1085481872895901865),(711,1080992019110232232),(712,1117020816129196200),(713,1117024664621220008),(716,1121515066753458342),(726,616568195125877223662843969680),(738,2596440617272418632826203694104608),(739,869295894494912657),(748,8892393620597372199057),(750,409871000759820320),(757,1121531012692148424),(760,75264340183677529101050044),(762,136355885252788),(776,8855401009271444209752),(778,1085495067438227601),(797,113256879095883),(805,119309226336310),(807,106114483224721),(808,70376663924798),(815,14351864145614343323654),(816,8486466158039661658246),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(824,932345739924816007),(826,118477903405421912725274630),(827,9187505471138766872729),(829,9187564033879257505968),(830,1035937327380496551),(831,3187043),(836,616566985941897781339550613689),(837,1121502422705234089),(838,3350845),(839,1035908187906162790),(840,2028448957264014187361744988487686),(841,3187015),(842,14647165200672710262850),(843,34458149440711615975153682),(845,15052993570294320398402),(846,80273610948722),(847,125908511481958),(848,69823362217046124644319377),(850,118211392749703),(853,1080944184179867760),(856,2434136767347830231678982132613144),(858,702641815480746012),(864,14564319433),(865,9187577545775973195927),(866,80273610948714),(868,8486331036855224877224),(869,15906513073),(870,544971292731129894),(871,47832447057946),(874,85771571175457),(875,50583642390587),(876,9187582063123053093072),(884,810742502202245148),(892,684627416971264024),(893,571996609764109536384279568406),(902,936862535571259531),(910,64685206127272410331078795),(911,85765866651670),(925,72846340947973834312122568),(926,495422350444249105),(928,819735405792378934),(930,80273610948666),(932,864771402066083904),(934,927840490828922958),(935,8523220016998996467744),(936,963869287847886934),(938,80273610948698),(940,515041091275998237371667669128),(945,48384350666807),(947,544988887400448032),(949,864774697848881185),(951,1121528264047395029),(953,1121523863249158325),(957,101167352111273),(958,14351864157160289263626),(960,116009685147786),(962,136903694680245),(963,113261912383542),(966,4722803382066648186909),(971,126458199982199),(984,136353803870266),(1006,96768768434215),(1009,69517477788854081183932474),(1010,16175112400),(1012,1085473624679514269),(1013,14832722075),(1023,69521130654017038060216367),(1029,869290946961080477),(1034,98967590600794),(1067,783705507583754289),(1068,1080959577744744497),(1069,128103306305670),(1070,131956832059503),(1072,125359158403281),(1073,113813011112078),(1074,1121526064352821429),(1075,131956831797359),(1076,4058562945784431853585),(1078,9150670554527931424966),(1079,8523368657784717525126),(1080,6715299442756302626848),(1081,1116958684795641878),(1084,6443196443),(1085,1026940026482163865),(1086,105565331505215),(1087,576514084523606048),(1088,53332220182593),(1089,35736275566606),(1090,864776896872423488),(1091,1035943925054292115),(1092,1035907085977903119),(1093,576525631073607742),(1094,98967590600818),(1095,869293696008462448),(1096,972895730972352647),(1098,8412692695292820635790),(1099,1026937277300465809),(1100,127008761110697),(1101,33249260347934903160397866),(1102,833229156942012438),(1103,508942495779250208),(1104,481935193277063238),(1105,3579078225698862096439),(1107,12886392895),(1108,8412683683694915035271),(1109,12214345791),(1110,136354878636151),(1111,16108011631),(1112,409861654910861326),(1113,3948067152569081397327),(1114,1121502422705283232),(1115,136354878374007),(1118,12886081569),(1119,7637848342013284106256),(1120,932354531118497878),(1121,576523981403512894),(1122,936862535705477259),(1123,34156212980577554080808998),(1126,75264524642109967430238414),(1128,36574359983911165934223398),(1131,53330005139470),(1132,52780585074735),(1133,1044962122311065775),(1134,559606930624056423382736355374),(1136,55314591967526261657600136),(1137,4722659249834732945440),(1138,1085473625417785504),(1142,80273610948704),(1144,16174817343),(1145,1049435481946030249),(1146,106114617548960),(1147,9187582063122516156623),(1148,1040432131183337622),(1149,1117010367546597430),(1150,1121530462063755417),(1151,1116998272918749241),(1152,824241204979908742),(1153,14315123807345938333762),(1154,16443400338),(1155,136353804116026),(1156,1121528813870252237),(1157,508960090113040416),(1158,136352327721024),(1159,1116998272918937664),(1160,1116998819050872928),(1161,117660630048832),(1162,1085473625686343855),(1163,1026919683100868776),(1164,537328847096122237376208683148),(1165,16644964481),(1167,136351656714294),(1168,132504104575136),(1169,53330676514872),(1170,1040432130981970062),(1172,1425471),(1173,5756032703432474615840),(1174,126450683011155),(1175,1035913683047817277),(1176,85769557909565),(1178,63228831621216),(1179,10469769243),(1180,517946396499173414),(1181,495422350444249102),(1182,4464643554371925901368),(1185,118211795427475),(1186,9150670557827942449320),(1187,16107036775),(1189,15436791927),(1190,126454307012635),(1191,16711983288),(1192,132505715417264),(1193,8855414550312466382990),(1194,16107552879),(1196,11677851744),(1197,131955691233424),(1198,1040445877024596103),(1199,1116994424628682904),(1200,66497856833787026402869393),(1201,7084382987553988771984),(1202,58337054090517623562469515),(1203,1121528814205796553),(1204,9187564032779745624237),(1205,1116998267818156087),(1206,4243246592293017018410),(1207,936862532081139847),(1208,96218408665226),(1209,136903627759817),(1212,136351119769643),(1213,1085492868750647503),(1215,463901001410535438),(1216,38690090632502035633012768),(1217,96216797241383),(1218,38688024583653332080656413),(1219,4353949569234174959671),(1220,36574359992915616074506322),(1221,136355885293748),(1223,545000429789265945),(1224,1085492868750647441),(1225,116010759012502),(1226,932341341543014539),(1228,1085473625686335657),(1229,1085481323139809415),(1230,132505983885488),(1231,1085497268072218825),(1232,819705165262708790),(1233,1121514516997619865),(1234,33249002093520070249930790),(1235,32341680539510592244146190),(1236,83570333442072),(1237,1040449725315760270),(1238,1121528812594897041),(1239,1026942225639637192),(1240,8412710711340798976150),(1241,1085485721589465289),(1242,118761685573767),(1243,752164363649351735),(1245,69518990471412669339074625),(1246,702611573809872918),(1248,4280162589091381600311),(1249,9187577558973267247304),(1250,106115020226720),(1251,106115221528736),(1252,544971292731113504),(1253,126456723005504),(1254,508960090112655377),(1255,932353984919879819),(1256,136905573990569),(1259,117658482778198),(1261,1085497268139204777),(1263,1121528813870252208),(1264,32437740716054),(1265,436899195593687062),(1266,869298094524833945),(1267,75264635367607107359219900),(1268,69823878608786598065922194),(1269,8892375597952793968813),(1270,355818457570426897),(1271,32437740740630),(1272,83019235287072),(1274,69823878775441777262977166),(1275,43433863675926),(1276,114363102093451),(1277,927847081858039834),(1278,436899195794989070),(1279,355818457570394129),(1280,409875398537773085),(1281,47832514355250),(1282,1085494518957400233),(1283,114363102224523),(1284,8412526040113757782109),(1285,1067478468093370536),(1286,616567892008640794358029500486),(1287,8855306450726129352848),(1288,1035925232752582790),(1289,53199119357155448965939336),(1290,1040432681274704047),(1291,55616491349509745386070151),(1292,12215238719),(1293,531455546046693401),(1295,869295344739156113),(1296,576523981604839483),(1298,262466865186225991416331493382),(1299,4722897966455654572094),(1300,118761685926023),(1301,117659959230487),(1303,932356186828890247),(1304,98967590600800),(1305,8486475169637500305608),(1307,75264044855604722401665196),(1308,50583642456123),(1309,15089733922307694616582),(1311,16107815023),(1313,13825359983),(1314,1121523315976364201),(1315,8560329705974331457736),(1316,1040455772629557383),(1317,1121530463808970968),(1318,936862535235461255),(1319,132505111232685),(1320,7600707110803496763414),(1322,1080992019110232231),(1323,74961333870937287085834423),(1324,15503769766),(1325,15436529783),(1326,414381198463688733),(1327,75264487744095128357609640),(1328,1049444828667314345),(1329,1085495616254476457),(1330,1040450275608510671),(1331,1121528814205984976),(1332,436899197540114461),(1333,1121530462130938039),(1334,50031738748950),(1335,531455546046693398),(1336,10201727009),(1337,436899747295928352),(1338,4722803380417381130272),(1339,436883250863095830),(1340,1080992019110232241),(1341,436899747497394202),(1343,1040449725382910156),(1344,114363102494918),(1346,869291496716894365),(1347,432378553536167965),(1348,62676122468374),(1349,596758433233301061579059953696),(1350,79171951124495),(1351,9150404786068245971006),(1352,819754099772031030),(1353,47832447057934),(1354,1044962122311327951),(1355,8486331036855090684078),(1356,1040449725516931207),(1357,4353954082181329248338),(1358,614061785242768749088372809770),(1359,414381199000559645),(1362,6442713110),(1363,576949579437753854169768378502),(1364,65289926854581615318982670),(1366,1035933476001939518),(1369,1085481871218172070),(1370,8855085706165807865899),(1372,72542670448848202592682128),(1373,4353954082180725170263),(1374,544988887132012576),(1375,2068998919981883390543564107759622),(1376,66496823744058005491163275),(1377,9150404801458388541468),(1378,927803651551346720),(1379,869298094457725081),(1380,544757697290793403921059741836),(1383,14462706768234112671750),(1384,131953610055734),(1385,932356186829086859),(1386,14564352146),(1387,125359158263965),(1388,544755279439118145865691332752),(1389,70427898814747242860322966),(1391,436899197137412125),(1392,936862535235281035),(1394,118761685942470),(1395,1085494518957547718),(1396,113252852039702),(1397,123615579938415747535069194),(1398,114363101437967),(1399,1085473625686147217),(1400,1085473623807074449),(1401,1085463728873414798),(1402,1121523315976626377),(1403,819705163584634902),(1404,132506990485703),(1405,132506990485680),(1406,972895730301067417),(1407,8412584596254762442891),(1408,62871706699349633019265160),(1409,55616380669045303061651592),(1410,96768768704678),(1412,127008761258150),(1413,118761685377159),(1415,1040450275608019079),(1417,14430118089),(1418,4058765631409378418702),(1419,1085473625417687185),(1420,1121502422705299632),(1421,8560329705972183711912),(1422,100616455241874),(1423,8523422700980246069390),(1424,1085494517682217105),(1425,1121521666105204940),(1426,119303521828929),(1427,1085463729074946190),(1428,1040450275608289415),(1430,1121521666105114777),(1432,1121523865061171353),(1433,9187518998982964994201),(1434,119311374639250),(1435,136904768413877),(1436,4722884455656503885871),(1437,7674638247921580048399),(1439,1121523865061089449),(1440,1121523315305275561),(1441,65288746528717261354746001),(1442,113262583201825),(1443,8486322025257252274310),(1445,7933036814229268979851),(1446,106115221397649),(1447,932356186828841099),(1450,1085497266528428177),(1451,1121502422705299616),(1454,972895731106373779),(1456,130303940485286),(1458,869290946692645017),(1459,968375087236817043),(1460,1040449725315375251),(1461,1085463728604979342),(1462,1044962122311000233),(1464,869291496448458905),(1465,869287647553724561),(1466,106115020095641),(1467,106115020071065),(1468,106114483200145),(1469,869295345544462493),(1470,932341891634348177),(1471,7121294492848293650486),(1472,8117414157133615882380),(1473,1049465169229701254),(1474,1040428282691272873),(1476,869296444452053046),(1477,4464630033127280664598),(1478,15435972719),(1479,963879731866034322),(1481,972895730300936330),(1483,125906296438807),(1484,98416425255046),(1485,8486470663288824971398),(1487,1040432681274695830),(1488,788210208669253766),(1489,481939042305957930),(1491,864774697849143329),(1492,6442836011),(1494,968391031765778567),(1495,1085482423053713424),(1497,1040455773166624934),(1498,648550785088839695),(1499,69823804979453883109982342),(1500,105560230600737),(1501,495439394686681102),(1502,1080943079298834479),(1503,15369437304),(1504,66497856824778177679360139),(1505,126457662529632),(1507,10470162465),(1508,127008760782983),(1509,9187577558973266985127),(1510,972895729025728659),(1511,15435948090),(1512,1121528813870399654),(1514,576523981604708414),(1515,1035947225669755014),(1516,113259361722383),(1517,126454307086364),(1518,7674710322558048206881),(1519,131951865233435),(1520,927847080649941007),(1523,8412584591307564245134),(1524,68915892971992665942253714),(1525,15435948122),(1526,85768349687833),(1527,8412526042313250930856),(1528,819754099772031039),(1529,12214329398),(1530,1491007),(1531,98967590600762),(1532,864790096045736000),(1533,12885426239),(1534,1572927),(1536,864749957629435968),(1539,8523413693231168536710),(1540,12416573609),(1542,121510397894802),(1543,1117025214175502509),(1544,1080977169931051089),(1545,12885770273),(1546,1116976276981891161),(1547,7748497284557959864409),(1548,85768148836410),(1549,316941969902793790093227679776),(1552,8486321992267675230262),(1553,435806883542358030672054009992),(1554,4058770143805837008938),(1555,1121502421899878560),(1556,7969961829223346929810),(1558,8892272009660383592600),(1559,1121528813870096557),(1562,65289410570967669760229521),(1563,1121528814205984944),(1565,136903694917801),(1566,1035926881885814886),(1567,56825306493165181198278796),(1568,1121526065158389941),(1570,7637780809464317075622),(1572,131957033476281),(1573,1121523315976298665),(1574,105559626563617),(1576,936862535503962257),(1578,1099008064873668765),(1580,1121502422369714342),(1581,106115154485408),(1583,106115154436265),(1584,1121502422235349149),(1585,12886179873),(1586,131956831281248),(1587,16443400371),(1588,70428415436174596618125454),(1591,106115221553325),(1592,106115221545133),(1593,96768768655499),(1594,101167352152230),(1595,105563586494497),(1596,62266764043539230660755478),(1597,128104850071694),(1598,113812943519882),(1599,136904567341208),(1600,896308694488260742),(1602,8855364996965891448886),(1603,16107036768),(1604,131948845293658),(1605,1035933474257379361),(1606,7084207325725359611937),(1607,106114214731921),(1609,517963990832963606),(1610,131957301805227),(1611,1582191371073917348503010435743750),(1612,12885377057),(1613,824254949143756935),(1614,124806650757288),(1615,128106460790951),(1616,409860005374984217),(1617,106115221594288),(1618,106115154485424),(1619,68915892985501815422681256),(1620,7600761199081552486428),(1621,15906463915),(1622,869298094457921712),(1623,436899195593809937),(1624,74962256293718160435437736),(1625,7121276478999942758446),(1626,8486470661086043488339),(1627,113262583472192),(1628,16175112368),(1629,8523413690482456576143),(1630,1026919682631073959),(1631,13825335386),(1632,614091105974070521880817033383),(1634,75264635363083714307678375),(1635,69521130766659259036942470),(1637,75264635363083714307678358),(1639,12885639201),(1640,62871780211568413543907354),(1641,9150666051479267508390),(1642,70376663924795),(1643,828762948831158441),(1644,1121530463808970936),(1645,927820695659610193),(1646,517963990765748250),(1647,828762948898177171),(1648,1035941176878686272),(1650,127558852468911),(1652,113256140496911),(1653,1116991675178483832),(1654,117654187343894),(1655,7121235940555579719776),(1657,1121528812863414441),(1658,62871780364736984255660168),(1659,576514084792041504),(1660,1080977166776877137),(1661,8412526040113757872262),(1663,123615100178949695544115210),(1664,109413756493959),(1665,9187527987483609186358),(1666,8006783227888810475654),(1667,783676368243613728),(1669,1049431081818857606),(1671,1040432681274720431),(1673,10201063448),(1674,810742502202212376),(1675,98967590600810),(1676,1026919682631098536),(1677,32989308600346),(1678,4243233079294842822703),(1679,8412683683695116361863),(1680,13825335392),(1684,32989308665885),(1685,16711983320),(1686,13825335343),(1687,4868293345967603203088656224075916),(1688,869298093920878737),(1689,65289927079803932852248712),(1690,1116946039942357079),(1691,4722659249284775673885),(1693,1121528812259319953),(1694,72543150055144583219036192),(1695,126456051982432),(1696,78621188775968),(1697,828762947891437703),(1698,74962256293718159898493070),(1699,75264044819574826139541676),(1700,932341891634380939),(1701,8523413693231168536719),(1702,70126220951324129169359015),(1703,136353267327054),(1704,64684320575451787437424774),(1705,1116991675178483841),(1706,16644055130),(1707,824254950418817166),(1708,136903694655641),(1712,4722803382066446860314),(1713,819707914578296858),(1715,279253415614431257),(1717,896279553872953431),(1718,8597218666330316988586),(1719,869298093920813089),(1720,131955220668463),(1721,4169256928722756698144),(1722,1085494517749383337),(1723,8412544060560386654376),(1725,3894668354305272384229498044219424),(1726,869298093920854161),(1729,8892371093253386789040),(1730,596758433233301061579059945504),(1731,432388998896672800),(1732,927794303756263456),(1733,113256140496928),(1734,7600923284685122297888),(1735,1121528813870317752),(1736,117659958722583),(1738,79171951124512),(1741,4381530368342877992106098368331910),(1742,1269895),(1743,100061665476635),(1744,963870385950048399),(1745,66498483964537087903039633),(1746,136903694917816),(1747,584374197137547170308611612812),(1748,55617266144289887205113992),(1749,481920898216353809),(1750,1049439880529477801),(1751,136353267245134),(1754,9150512902143969075257),(1755,103915124400186),(1756,4722659249833994739744),(1757,1080962878159519856),(1758,436899197472923677),(1759,8892199941620918059041),(1760,614076596982460083579682824349),(1761,8486497688185728516296),(1762,8412535051711327567991),(1763,126456051982451),(1764,106110926061674),(1765,648552434356191254),(1767,136351656632410),(1768,85771571437601),(1769,1116998823144915064),(1770,869298093987930257),(1771,79171347234849),(1772,131948911910955),(1773,355818458577109018),(1774,1085473625417654417),(1775,113253590360079),(1776,126451824091242),(1777,85766067978254),(1778,136347495440417),(1779,100059920646177),(1780,1085497266461581488),(1781,132504104665261),(1782,105563317608481),(1784,58280223440918),(1785,85772108308513),(1786,16644489335),(1787,136347495817295),(1788,16643981339),(1789,105557411495950),(1790,136903694672053),(1791,810742502202146832),(1792,103916198355110),(1793,136353267253359),(1795,1121502421430018193),(1796,1121502418745311329),(1797,1085473625350676640),(1798,136353804116058),(1799,869295894763380881),(1801,3210012717843029893137),(1802,279255614637711374),(1803,864770297587572761),(1804,1035927981128999055),(1805,66800715464475091397607563),(1806,279249017567887377),(1807,963849490866233359),(1809,580990743364321294),(1812,16644882551),(1813,1116971880411979792),(1818,127006546518185),(1819,1117024656970113136),(1820,1080990362393010288),(1821,126457662595150),(1823,1103508916796055759),(1824,1040450275608486038),(1826,481918149437284378),(1827,9003074082840069505181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c3ec85ff0ca1 0x2ff4034807f063a 0x175416682970032 0x2d74344431d82da) (w 0x17545088c75110e 0xe7e00c86508723 0x8bc18e839105e9 0x17541668159052e)) (q (w 0x151c3d342f582da 0x22242b2856103ea 0xc7603f88bd1b2a 0xe46034807f0ca1) (w 0x175414b801910fa 0xb3417a88911296 0x1a2454b43d582da 0x1754448829702b2))) (q (q (w 0xbd400283d5058e 0x566117816d059a 0x15440b6c20f1255 0x83e03d809714e2) (w 0x29c42a8831d02d9 0x123c0ed820f0eb2 0x2a04259857d076e 0x15cc31a8ab30cf6)) (q (w 0x229c16c82db03c6 0x16941da85cb14b6 0x162c10987e50b12 0x216c2f786270646) (w 0x5b611781591ab2 0x31dc1cf838b1395 0x2b5c52d88a70032 0x5b42ea863f04fe)))) (q (q (q (w 0xc0c6ac86891122 0x17bc31382d90646 0x1f94117858902b2 0x33dc3e641598162) (w 0x641c388bd0032 0x114c1a98bfd117a 0x28c20b6c15908e6 0xdac6bd420f99ee)) (q (w 0x11cc45e83ea845f 0x36944bd42c78032 0x5b418182c71046 0x2614396416d82b2) (w 0xb1e00c87cd0f6a 0x17b4313830319ee 0x114c00c81e512f6 0x83c5fe8473117a))) (q (q (w 0x11cc45e84530032 0x2b5c2f689e6841f 0x34ac166c46f12f6 0x5b60ac816d041e) (w 0x5b40f08c3b12f5 0x24dc0c4416d82b2 0xbd64de87b2841f 0xc762f782d90c4d)) (q (w 0x28aa17ac71f05e9 0x83a1eac0fd1362 0xcd419183d507d6 0xb344f386270946) (w 0x79c2f7897b063a 0x11cc45e801902da 0x23da0b6c15917fa 0x248c44242cd8ab6))))) (q (q (q (q (w 0xe946b68069067e 0x282412682530c46 0xd4c00c822f06a6 0xc0c5fe88bd13a2) (w 0x279c313847305b2 0x35ea117c513059a 0xe1c442431d8032 0xc741b58019058e)) (q (w 0x11cc45e822f19e6 0xb64181835317fa 0x144c16689e70c4e 0x564058816d1a56) (w 0x5b62db882682b3 0x1fea117c87d00d1 0x1fd43d785431442 0x2c605881590032))) (q (q (w 0x1942163c3710ca1 0xf9c2b5431d8c0a 0x36d43e3433f948e 0xf9e5fe839e87ab) (w 0x33da1f5c4730ba9 0xcc06341ad835a 0x6444eb44258132 0x1b8c0d18800885f)) (q (w 0x46c470442f885e 0x8c0a64035806a 0xcc06480c702e6 0x121e075817c82e7) (w 0x122640486090f45 0x33da247c2d90ee5 0xbac315449188ce 0x196424842eb8c46)))) (q (q (q (w 0x7fc0c38b848923 0x9e470c8274830f 0x13be2d78650896f 0x9ec2eb84450add) (w 0x142e2e5856c89f7 0x19421e4c3c9089d 0x16fc328451b8b76 0x14d62df889a8a57)) (q (w 0x2ef229ec3311229 0x9a6134826b156a 0x33c24d80470d21 0x446b08a9f0dae) (w 0xf8c0ad81890316 0x1a6a1f1ccf70a7e 0x92a24dc4db09ba 0x136e1cd83990446))) (q (q (w 0xd122a8c51914b9 0xe041cf434582be 0x11842328902873f 0x11964e3801888c3) (w 0x8d22b7c2b7072d 0x1fe46088a3f0806 0x24922c5c6ef1096 0x6740c645a19792)) (q (w 0x48409186aa8b47 0x1f0c18687aa8c17 0x1e9c05b8a928c1f 0x206c0b487be8c27) (w 0x7742d389448c5b 0x19be3018cd48c93 0x14fa339c5ff002d 0x2c7c406467989be)))))) (q (q (q (q (q (w 0x1a062dd8cd48cf7 0x1c5c42a8b2d1b1d 0x20f4181830b061a 0x3f4089867a8d07) (w 0x1a0c1c5467b907a 0x1a1e048843e8d07 0x30d2344c4211601 0x14640d64691836a)) (q (w 0x1a661858a1a835b 0x52c0a783f7135d 0x2ee05e80ba87ef 0x632355c1bb0191) (w 0x19cc32846af86fe 0x1ade14b89168d67 0x1c2a35cc8670ca1 0x1aee6f682c18582))) (q (q (w 0x5a35ec9351049 0x2cb409346bf8c02 0x18c40c46c79646 0x1afc2614063903a) (w 0x179424280628da3 0x1b8e250882280c7 0x1c0e6088cdb1051 0x1c1e0c880bf1179)) (q (w 0xf7238fc5491765 0x10b422543dd8996 0xea420683dd00be 0x31fa1eec0030d8e) (w 0x1823acc94f065e 0x28c46758cb30caa 0x21a3adc325063e 0xca463840878806)))) (q (q (q (w 0x1dce2fc888a8ebf 0x1cb23bbcb15104d 0x2efc6bb477993de 0x38223c1c60d0652) (w 0x184603086590c22 0x1e2637388570e79 0x23623f0c99d08f5 0x25e454e47e580c2)) (q (w 0x18432a86430f86 0x131c3da47f58afa 0x148c13f82b10fea 0x1ed2263c57d194a) (w 0x5c64bc81710caa 0x25c242fc5231a9d 0x81c60380031792 0x12ac4a8850090d7))) (q (q (w 0xe5a280ccd91b1e 0x34144a94875946e 0x316400d48778272 0x1ed243ecbfd0c8a) (w 0x2d5c26c8191139a 0xa7c2bc85990dba 0x21f462280dd17d2 0x1ebc47887bf0f72)) (q (w 0x6c194892906f2 0x2f5a43ecbfd0c8a 0x17bc66248858996 0x24a4322801b0652) (w 0x2fda443cbfd11e2 0x7f4443888998e2 0xde400d832910fa 0x1e3c3228bfd1252))))) (q (q (q (q (w 0x222243ec37d06f2 0xbfc17e82d703fa 0x24a400d83291996 0x2ff4478887d17ea) (w 0x12ba43ec3790c8a 0x332c0fe82d718e2 0xca430682ff05fa 0x1d7c00d48878036)) (q (w 0x64452887ae8ebf 0x32b45ab829f10fa 0x7f4662874d05be 0x221c07e801b0652) (w 0x29642c7475f8ebe 0x96431283f51113 0xa645f4859905ae 0x316406e8329129e))) (q (q (w 0x38041cb488b8036 0x6c194875f1116 0x7f4582475f910e 0x18cc662488b97de) (w 0x6c19483971c02 0x254c01588769123 0x15c45d98b8e90ef 0x2cdc09c83f50b1e)) (q (w 0x31d406e8b570b32 0x6c1948c591c02 0x17bc5f348938a92 0x253c4498cc504e2) (w 0x224414c801b0652 0x113a3afc8870ebe 0x254a210c4510842 0xca453586250ad2)))) (q (q (q (w 0x387c49d48878036 0x27d41db89550da2 0x1a426c84ab12a6 0x10842f544ab81fa) (w 0x12ac07385850ad2 0x86c67d82a5110e 0xca44a7827f152e 0xbe401481eb0036)) (q (w 0x6c1948c6e81cf 0x253c014820319f6 0xbe600d832901ce 0xe5c17c86331795) (w 0x39e00d832901ce 0xbe600d85ad110d 0x225435f84f11001 0x253c53586250ad2))) (q (q (w 0x6e410744ab8652 0x12ac32845ad8322 0x18400d8b5705be 0x20a403085ad0b6a) (w 0x39c0ef821105f2 0xa407e806900c2 0x215c2da893a81cf 0x18403d81eb1052)) (q (w 0x2d45ab42df80d2 0x64410742f99632 0x632107c0fd00c2 0x45c385872d0326) (w 0x1a4030835f03b6 0x25c03d802901fa 0x6c07382df05f2 0xe741298cfa8327))))))) (q (q (q (q (q (q (w 0x6e410744ab943e 0xb7c17c81930956 0xca44a7802901ce 0x2e62073c0690036) (w 0x31d20c9c023012e 0x27d42c7420f8652 0x6ec1d483af040a 0xb5c5ab86c70c4a)) (q (w 0x83c0ef85790b32 0x374194894f1732 0x2d5a06ecc590326 0x1ed20c9c3291c02) (w 0x64c0c881b90ef2 0x64e00d80fd00c2 0xca458c82b718e9 0x1a407381930036))) (q (q (w 0x39c00d83291c02 0x9945da826881cf 0x64c39e86dc8327 0x9a612984ae8327) (w 0xade1ce821b1571 0x9a216fc0611349 0x2d5c1ce8a1f05a6 0x12ba134c3290c1a)) (q (w 0x1f92257c21b054a 0x1834257839706a6 0x39c17e82bb05fe 0x12be034801b0652) (w 0xb4c58c827f05bd 0xbf417f81eb095e 0x1ed400d832901ce 0x1a403088290b6a)))) (q (q (q (w 0x7ac41485b50f12 0x6c19480e705fe 0x1843f7806900c2 0x39e43e875f00d2) (w 0xb7e62d84ab16ad 0x12ae3fc86590fdd 0xb7e194894f05bd 0xb8c25680d301f1)) (q (w 0x34e2f783610f0a 0x3e615582a519f5 0x5ac0e7809707b9 0x2002171c329129e) (w 0x1ed4396870b080a 0x136417181210c22 0x8840348241167e 0xd9467d81fd0406))) (q (q (w 0x6ec06980f9072e 0xa42558b4d05be 0xca44a78c5905fa 0xbfa069c0e710fa) (w 0x2574227856901ba 0x39c48d83290fde 0x15a41e88d5081bb 0x19643fc895d089e)) (q (w 0xfd405e858f01ba 0x2cdc652878505f2 0x6ec19482d30586 0x39c48d80d304d2) (w 0xd941528b18817b 0x253c05e891681bb 0x246c06980dd0652 0x2f7c1a640bd81ce))))) (q (q (q (q (w 0x9a40dc82bb0f7e 0xaac1cb835301a6 0x39c48d8329017a 0x1ed4694872c81f3) (w 0xe5c1a980f90cb2 0x9a40dc80bd0556 0x246c19480d30576 0xddc41340bd81ce)) (q (w 0xe5c1a988570f6a 0x21f40fe821b00d2 0x196419280bd0c86 0xc940ef8c7501ce) (w 0xc940ef8c7481a7 0x7b411c82fc81f3 0xe5c59f835306ce 0x86c1108069056e))) (q (q (w 0x1efc42580f903fa 0xc9405e887d01a6 0x39a069c0e71236 0x9bc14140f99236) (w 0x337c2c788771766 0x332c66283f50272 0x17bc59b8ca50f0a 0x15241948a0f18b6)) (q (w 0x2c6413f81928273 0x7ac1058cfb06ca 0x1a44a78c750d92 0x190c43e8329141e) (w 0x39c07c80d3017a 0xfd412c888881cf 0x2cdc3c28ccb198a 0xca4638874d0bde)))) (q (q (q (w 0x81c09c8c748327 0x297c6bb41398652 0x39c63881930272 0xca44a780d3017a) (w 0x19f452640bd81f2 0x147c31f40d38422 0x203a073c5031316 0x3e637987191c26)) (q (w 0x1c2c3738e131001 0x18fc71f80f90caa 0x39c56b836700d2 0x1d6c2d3864915f6) (w 0xd9c563801b072e 0x155c29181b90322 0x1fd451840e78466 0x131c073827f054e))) (q (q (w 0x148c0dc83671332 0x1b9c32a86f281cf 0x24843ad839881f3 0x39e291836701ce) (w 0x382c4908c5b1aa5 0x148c4bc41398a46 0xac443486f28327 0x190c6e9839704fe)) (q (w 0x7b6291801b0caa 0x7f60ef8dad0465 0x1a432a819303da 0x64e291875b0036) (w 0x1ed44cc8353150d 0x21a437341ed817a 0x80e652827f0562 0x64c39681ed1462)))))) (q (q (q (q (q (w 0x21f4073864300d2 0x2f4291801b02e2 0x293c1938c2c8327 0x4e40c98deb054e) (w 0x148c00d887d01ce 0x217c03040e7817a 0x21f403480e70fde 0x148c00d40e7817a)) (q (w 0x9ea0c9c0bd10be 0x293c10385491976 0xca41928bef0c92 0x7b61508cb9063e) (w 0x113a108cc71194d 0x32e41084239813a 0x222a0f6c2a103da 0x32e40f681df03ba))) (q (q (w 0x2f407381930542 0x2dec0dc856e817b 0x213a073c31f06be 0x2c8c0ac41939302) (w 0x156450541ed886a 0x9a626f893c8423 0x34a141c2871bb1 0xcdc1ca42b78402)) (q (w 0x65436f42bb8556 0x2ff20cac6d50e4a 0xa0400c42d391e2 0x2c629180b08503) (w 0xaea16fc85f0031 0x190448842bb8376 0xbe62e084bc85c7 0x14d2051c2af0145)))) (q (q (q (w 0xca43ad42fd86f6 0xc961bc8e14863f 0x62165c5b30595 0x16c446841398272) (w 0x24e32a8092864f 0x231a1a6c3a91a3d 0x195c146437186e2 0xdde1bf8266851b)) (q (w 0x21fa1bdc37f1b95 0x2fec55643dd8cb2 0x12ae1be8188880b 0x3872257c379134d) (w 0x71411e44bd86fe 0x130e30084c2847b 0xeea0b9c1b502e5 0xde460d43bb8c0a))) (q (q (w 0x97632d825c898f 0x31e2068c3a301a1 0x19742e2450397f6 0xfce0ee83f28a6b) (w 0x40221bc643086d 0xdfc2924101838a 0x1261b980488a4b 0xe221b9c37907c5)) (q (w 0x22121c4c3810032 0x17e419343e38056 0x24e3068092864f 0xdc21a6c3ad0699) (w 0x194c3b943718b6a 0x101600c84048adf 0xfca2d6c32314bd 0x195429243f3852a))))) (q (q (q (q (w 0x171636781a68a4b 0x17ae19b8331000d 0x2e4a308c90b0f35 0x2f241e8800313ea) (w 0x1132320cbb71766 0x15f225fc863097e 0x7f451842038406 0x114c34341fd9bd6)) (q (w 0x7f418f8393149e 0x190c2be81710406 0x18ec48d81390c8a 0x10d400d8655104e) (w 0x82405241fd817a 0x81c435827b18e6 0x32944458a4f181e 0x15240fe80a58542))) (q (q (w 0x246c32a81391046 0x20b405e84350036 0x64432288b083fb 0x29403442038122) (w 0x195440f87c30406 0x4e42a4855703fa 0x6c322891b0466 0xc9200dc0bd086a)) (q (w 0x2f462d81910122 0x1752052c0e70e5a 0x41c38441398b52 0x80e63886c883fb) (w 0x77c00d832919ad 0xc7e3c1801a8413 0xc7a1c9c25914b1 0xe742d4cc5b0412)))) (q (q (q (w 0x196419287b48ca7 0x11942d446578322 0xca432b8465873a 0xca423245a98036) (w 0x24403446578036 0x6c19480bd18e2 0x197662f831e8cb7 0x1b9c33ec29f194a)) (q (w 0x2f404880850efe 0x194a32dc6450cb6 0x196a329c01b0652 0x2f22d4c5a90cb2) (w 0x19f4034465b810a 0x196c37780dd0122 0x376322801b017a 0x6c1948c710cb9))) (q (q (w 0x83e107801a8cb7 0x1efc06e81910649 0xa4c1d340dd8b52 0xc96322864304fe) (w 0x6c19480dd08c9 0x17bc6628a0e81bb 0xc7a1d3c01b0652 0x214192c21b064a)) (q (w 0xe9c1b386e7072e 0x2f432c872d169a 0x7ac06e801b0652 0xd9c192839688cb) (w 0x6e43778085074e 0x7ac32b84650e6a 0x37400d8329017a 0xca40f18c74864b)))))))) (q (q (q (q (q (q (q (w 0x242c39a43a78036 0x1e1407384d90e5a 0x37419480bd041e 0xc941d386530322) (w 0xe4c2d640dd8036 0x2f421a81df0f0a 0x39e00d832905fe 0x37619280dd0cb6)) (q (w 0x8242d68203063d 0xc7a101c01b0652 0x39e638820701ce 0x1ed441283790d65) (w 0x217406e857d00c2 0x2c641b2831f1c6a 0x2f421a801b194a 0x39a18fcca50cb6))) (q (q (w 0x80c104801b0652 0x2943da40e7863e 0x374073857d00c2 0x83c1d98826814b) (w 0x17043da8379014a 0x2f4073857d00c2 0x18618f827f01ba 0x8d2052c8b30f75)) (q (w 0x158a05ec4350c76 0x37641586730d7a 0x6e00d852300c1 0x1b9a030c0dd1049) (w 0x2f641387ef017a 0x18e2f280631259 0x1ed206ec87f19d9 0x4840ec40e78ed6)))) (q (q (q (w 0x2fb438542038246 0x4143cc42099be6 0x1340c2420f8e12 0x202a0b5c16f02d6) (w 0x17f4328431f836e 0x1fb40b487ae864b 0xc560b483148653 0xe4e0c88c271bd9)) (q (w 0x6441c98c270581 0xe4e65087148583 0x1e6c3858ca10f69 0x14c0b743a79022) (w 0x6440c08c628767 0x158e6f287da88cb 0x214a2d4c60f0f1d 0x17963d287d7061a))) (q (q (w 0x1fba1b9c51906e5 0x2fd2307c8110eee 0x1eea329cbfd0036 0x278a303c78f0c0e) (w 0x4645814657820a 0x197643d8d328cb7 0x1ada0b5c16b02fd 0xa14372467d853a)) (q (w 0x1ace5bb8bc68d0f 0x16c43e946b794e2 0xccc65146bf8fae 0x218439d46c7853e) (w 0x6c0d346c98952 0x11643e342bd857a 0x11643df46d18fae 0x25ec38689b28dab))))) (q (q (q (q (w 0x1b6431f43c7878e 0x1742386c5a50db3 0x16bc3de473b8c6a 0x64c3d1473d8f7e) (w 0xde43e041938faa 0x1eec54d87bc8eb7 0x54c16d814c8ebf 0x7cc0ae87b28ed7)) (q (w 0x1c9c1ac87c682bb 0x1dde6cf87988ee7 0xc6c390801b0e49 0x1464276431b8622) (w 0x13b629f887f1952 0x277a18dc31b0de9 0x1e8a3bccc370856 0x8dc17e477f9842))) (q (q (w 0x6418e87d285fb 0x10d467087c917f6 0x30dc10d835a863b 0x8b4685478397a2) (w 0x1f961978d428f13 0xba23fac4851471 0x330413d42e989be 0x203e00d89129003)) (q (w 0x1aea42ec41108a1 0x5a4288485f8036 0x21a626f8abc90c7 0x6421a887d0a35) (w 0x21de00d886b8faa 0x21f443b867100d1 0x203c00d8749086a 0xa140418048901f)))) (q (q (q (w 0xe4614b8390850b 0x204c41d8abb1005 0x22f22a6c5530a9a 0x6435c45538036) (w 0x6401846b98036 0x20ee0d288289007 0xc33848039006 0x189c25883b48ce3)) (q (w 0x1d64596815107e2 0xcbc08d80d30842 0x80410580250ce2 0x963f2801f005a) (w 0x10d443e86710d71 0x5462a48a48805b 0x25ba105c0051935 0x34c58e43f18046))) (q (q (w 0x19c40028151065a 0xadc17f40d387e2 0x19c40a883f101a6 0x208c42f887e81a7) (w 0x8a426c8b2309f2 0x11ac229801b0032 0x14ac38842b781a6 0x20921f8c2bd09c2)) (q (w 0x21f44a583f10a56 0xfc600d8019086a 0x21f441286050a55 0x217c1f8887f086a) (w 0xaf4338802500d2 0x21f40698453056e 0x54400d8019086a 0x34e09186a4804b)))))) (q (q (q (q (q (w 0x94069894b0059 0x1456a402582a2 0x225c3448448805b 0xcc04d83d31152) (w 0x2eb40c8801b0dc6 0xc846d440d38236 0x53425480ba82a3 0x94c060889701e6)) (q (w 0x13fa05dca1300da 0x2d0c01780f30796 0x2ec0038201006a 0x34c63186e302a2) (w 0x6442a9809b0066 0xbe08d80250036 0x217a01ac97b10d9 0x1274246402f805e))) (q (q (w 0x358420485110a1e 0x19546e440bb8cb2 0x6c63140d38032 0x19c503805e8403) (w 0x17e04b89f9081a 0x334a033c0cd058d 0x84a066c56d0456 0x7e00f821f0126)) (q (w 0x1bd4082815d0955 0x1bb414887d4843f 0x32f464e8bd0856f 0xf2e6a6856c858f) (w 0xf221f8c603002d 0xf4454a8bb30b9e 0x112621083b48793 0x1122246c69f0c81)))) (q (q (q (w 0x2c72224c3d10d3e 0x296460380050056 0x30bc6b644a98a92 0x2e8c3b044e1849a) (w 0x9ca0e2c1c50392 0x2320e4cbb307a2 0x8941ce408d8eb6 0x136e45a84da84e7)) (q (w 0x35a27fc2811055 0x1cda00bc0170eb6 0x39141b184090aa2 0xe6c1ce835301d2) (w 0x2ec42840d78ed2 0x1e9c13f82b105fa 0x1da400086a90036 0x6ec42380d70fce))) (q (q (w 0x44c08587170cf6 0x358403d80110112 0x2dc05481891942 0x1fec00d87a70eb6) (w 0x20ac27f878b02d2 0x1bc2000c81d0f82 0x1f043c58001195e 0x13fc00b882b103a)) (q (w 0x6404640018f16 0x145422b869a802f 0x454144853f10fe 0x21342dd80168177) (w 0x1442000c0010f16 0x5e0b18189019e 0x13ea046c2810119 0x33e2c181ff053a))))) (q (q (q (q (w 0x223206bc0b71511 0x16bc42880cf052e 0x42a4884d1486 0x1d6c03d818a819f) (w 0x1d6c33d818881d3 0x2e3410387a701d2 0x4560008ab31486 0x28440681cb10dd)) (q (w 0x9e442a8b8d09be 0x421a80e90162 0x114c43f8a4309b2 0x18fa074c82b022a) (w 0x11bc4bd8ad70be6 0x72e34187a6822b 0x20f42e681151485 0x414e8297111a))) (q (q (w 0x21546c287a6822b 0xb742f782d71a1e 0x43ad863f171a 0x2b5c4cf8b8c8503) (w 0xa843ec883d0502 0x414e8297111a 0x2e3446d81ca8503 0xa042e585a50a92)) (q (w 0xa843ec8931022a 0x346c1a980e904fe 0x3a612780010eb6 0x3a208ac1dd11e5) (w 0xcac0ea40e989fe 0x116425d84408397 0x72c5cf41d59216 0x41c08987170f4e)))) (q (q (q (w 0xcfa0e5c00101fa 0x23e2127c1bd0afe 0x174162428185a2 0x39414442d788a2) (w 0x9e403d861281cb 0x6dc5b2432b8002 0x9ec64f844e8813 0x4bc07444418bae)) (q (w 0x16bc42880b70f82 0x2de118808d109a 0x25ec4a1832b1019 0x360c40640e9907a) (w 0x235c38b80e90c26 0x1a7413c807b0f4e 0x9d410380a11a92 0x16bc4288b8d0002))) (q (q (w 0x2dc0468a43109a 0x72c06b87c08143 0x2e3405080cf03c6 0xb9c1e440b7811a) (w 0x214405b880d07a2 0x21345218b8d0b5e 0x404680a10a92 0x17456940019056)) (q (w 0x11142ea408d9a92 0x285410380cd05ce 0x28465b86508143 0x1dd42a48bfb0032) (w 0x30045dd40a18036 0xb9c1db87d50f8e 0x237205bc01b0eea 0xb94050860d09de))))))) (q (q (q (q (q (q (w 0x1f542ae8bfb0032 0x2da050c01b0a92 0x28432389131766 0x81c03d826f16c2) (w 0x28600d87750a92 0xb9c10382590b31 0x2ecc5ea87c8816f 0x183446e85af016e)) (q (w 0x15745fd801905ca 0x81c2a480010faa 0x1c0205bc01b0eea 0x1f1c603811f0336) (w 0xa8c2e786df089a 0x2c7407e80b719a6 0x92c001800900ba 0x2264050827b12e2))) (q (q (w 0x236c10387d117f6 0x28600d87750a92 0x2de0c6809d1c2d 0x301c4ff811f14e1) (w 0x24945fd809f0f8e 0xa8c36f80fd0b42 0x9d42a4818719a6 0x6c3ba82070142)) (q (w 0x1f242998700819f 0x33c0ed8121022e 0xa8c14b86df17f2 0x81c13a8bfb19a6) (w 0x1ec2a485a1030e 0x6c3ba80a1124a 0x301c05b8700819f 0x6c5fd8121022e)))) (q (q (q (w 0x2de07e807b040e 0x2543e382cb0dbd 0x237405b8749013e 0x157417280cf0c1a) (w 0x15242d082e7076e 0x1dd4050892500f6 0x14cc3e440b78036 0x1c0416587c71766)) (q (w 0x1f5c06686df065e 0xb445fc867d052a 0x1ec05b8b9f11f2 0x2844928275030e) (w 0x2fec2a482e7076e 0x6c3ba82070fa2 0x170c2da86bf0143 0x3361d583c6816f))) (q (q (w 0x27fa067c5af0e25 0x143a06bc0851552 0x240a074c43d0a72 0x1c2a090c5150a2e) (w 0x148c38a412f834a 0x61e32a86590e32 0x1c2a0cdce071a29 0x318468a41cb9be6)) (q (w 0x1942137ce0716f2 0x17f438581871a26 0x6440e5826f0e32 0x4bc380801b0dfa) (w 0x1b6c04287948397 0x1bcc04287fc84df 0xb2e43e818a810b 0xb463d286590f35))))) (q (q (q (q (w 0x20b20c3c1870e15 0x2042195c6f30346 0x280a1e3c81b0cb2 0x424676446f8606) (w 0x19645d444ef8e16 0x15f40b885231bb2 0x1bcc29186ee82e3 0x12f437386550cb2)) (q (w 0x196406944bd8afa 0x5c400c40d3904e 0x61c00c417184c2 0x13ee13f8e22830f) (w 0x378a27fc10505e9 0x319c269452b8c8a 0x1ed432a87c28a67 0x15462ab82328a73))) (q (q (w 0x2482295cbc70a55 0x78c0ee8deb1b82 0x12f22a9c5230036 0x1adc5bb8187020a) (w 0x298c6a944bd8032 0x14ac1b38553097a 0x148c00d891f0466 0x98407c80830032)) (q (w 0x61a07cc0190a46 0x6440dd81b909fe 0x247c322836115de 0x6429180f90036) (w 0x1abc03d845c8373 0x2d340c38191020a 0x8b400c85c7073a 0x169c0dc8d530456)))) (q (q (q (w 0xac430a83eb08e6 0x6c291891f01f2 0x166a07cc2df0032 0x100c6aa41b98c86) (w 0x34c07c81710372 0x13ea0dcc0190a46 0x8ae07c809102e2 0x190c2ea80871aa9)) (q (w 0x8ac00c85230122 0x3e406981b90b3e 0xab45308232810f 0x19643da40d38032) (w 0x196439640f98f7e 0x196451841b98e6a 0x5a41e3422b9b76 0xafc1a8808701f2))) (q (q (w 0x21c000817101f2 0x6c04382d082e3 0x1892043c1710032 0xccc11541718c66) (w 0x61a16fc0190672 0x247c29e845d9942 0x14e41cd81910036 0x1a448d82a11aaa)) (q (w 0x12f600c8645010e 0xd3c72087e10c7d 0x51c0f986cf034e 0xd0c2a981370376) (w 0x164429c84bd17de 0x174c2ea8afb01a6 0x245465c801b123e 0x246c150839b0322)))))) (q (q (q (q (q (w 0x64322808700d2 0x2d844db800081a7 0xc0c00d891f0a72 0x6406989150542) (w 0x246c322808700d2 0x12f6199878481a7 0x3e414f86b708b9 0x1a4149868b0456)) (q (w 0x148c1688645010e 0x117600c801b01a6 0x27940d38a010371 0x1adc25e845d09f2) (w 0xa7c11582d105be 0x1a4345801b0526 0x34c2918645010e 0x328407c40878032))) (q (q (w 0x6400d852305a2 0x34c1cb833b030e 0x64043839b0322 0x640698523078e) (w 0x34e57b8798810f 0x159a0c3c9c1034d 0xd9c1a98001057e 0xb42043c019010e)) (q (w 0x6400d891f0a46 0x148c07c4087810e 0x21c29c8019010e 0xdd2043c6510033) (w 0x3e62b5844f0b9e 0x3520dcc019144d 0x65a06ac109025e 0x67436941098032)))) (q (q (q (w 0x3cc56c41978342 0x8ae00c866e8343 0x1eba168c01919a9 0xc9216fc7950456) (w 0x152458d43258032 0xe2e00c838a86eb 0x21fa1c2c0190709 0x6429f43c78032)) (q (w 0x13ee00c861688bb 0x33da27fc0190c31 0x6429d452b8032 0xe1e00c83868a73) (w 0x29d229dc01911c5 0x64510453f8032 0x160e00c88c28acf 0x2ce22cdc0190f19))) (q (q (w 0x6426345a18032 0x171e00c8d60898f 0x152a2e6c0191b71 0x64024454b8032) (w 0x17ce00c8bd48093 0xdca306c0191a6d 0x6433c43738032 0x13b600c84ec8c27)) (q (w 0x2a3a30ac0190d01 0x640c946178032 0xe4600c83908327 0xc2142c0190509) (w 0x6403340318032 0x2ee00c80ba80cf 0x37228dc0190a35 0x640d640dd8032))))) (q (q (q (q (w 0x206411b83708033 0x14ca0d6c7b31036 0x23f44d1811f09f2 0x17dc0434371865e) (w 0x18662ff80868a67 0x21a1b7c36f17f5 0xdbc04346338a86 0x191630180868c87)) (q (w 0x19461b785b9010d 0x195651f857f0a85 0x2a32cc8a7010d 0x1ef2337c29b052a) (w 0x19ee3d786798b72 0x1e5233ecdf5010d 0x1645e046818372 0x37d45918a4a8d07))) (q (q (w 0x1a264d587950372 0x9ec3ca86cb1695 0x1a246e382130372 0x1e8c00181e703be) (w 0x1a2632585f28427 0x84c0d384970966 0x243c7879906f2 0x12a610384a88427)) (q (w 0x38ec2a1887d010d 0x1a2e69a88108967 0x167c612896d102d 0x12ce25985430462) (w 0x1ef234ec2b31465 0x150c2598de105a2 0x1ef4118823a8967 0x172c2cc8cb08477)))) (q (q (q (w 0x9ec58e84cb0422 0x81c46d82e71132 0x90402a80090a92 0x8ec3d146a584a2) (w 0x1ef425981690d4a 0x1ef40b4823a8d53 0x12cc35484a90f46 0x90c40c82510482)) (q (w 0xafc366423b84a2 0x1e3c1be81b88953 0x84a354c7af0f66 0xc0c16d83b51272) (w 0x156411989150b02 0x90402a84b3081e 0x18bc31a863704a2 0x6e43e342138b4a))) (q (q (w 0x1aa41bc82130f96 0x8ec2ac81eb13d2 0x98425980a10012 0x2d82109c2510482) (w 0x12a43cc440f8a16 0x142e6fa81b9103e 0x24e207ac0f50305 0x160628587951b6a)) (q (w 0x1aa63d781b90f65 0x37d410988ab0b02 0x103c10381eb0476 0x12cc12882410a92) (w 0x292c591833e8427 0x9b4109857f13be 0x15242ac85a5081e 0x18bc12882410966))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c27680bc8427 0x91c34180c318c6 0x19dc51b82db09b2 0xc2ac86250c46) (w 0x18bc31b8055009e 0x15246258211147e 0x944120826d0966 0x84c64a842b0c6a)) (q (w 0x1e543088d028187 0x135c27c8124848f 0xc0618c9f15ca 0x84c64a83af092a) (w 0x90425982070012 0x1a043cc40c384a2 0x17cc43a88a685b7 0x81c13680c3057a))) (q (q (w 0x94412084b30ab2 0x30e1098a3f0c6e 0x1364276c3c70179 0x136c25e87030322) (w 0x28fc31b85590d8e 0x152462582110426 0x12f612882410966 0x91c301822b0d51)) (q (w 0x13646ac8c28848f 0x194c25e8465048e 0x30c2b68c070d4a 0x15742a48c4b0422) (w 0x164001823b0966 0x18dc1288241009e 0xebc24a8a3f0c6a 0x30e0048213192a)))) (q (q (q (w 0x8463f6850b0f95 0x6e43ca83d51271 0xb6a0dccdf50422 0x6e41cb83031272) (w 0x9b43298df50d52 0x30c6a281eb040e 0x8ec25985490426 0x18dc128824100aa)) (q (w 0x19342dd80688187 0x94406182428373 0x23e46c840c38002 0xd641a5421181fa) (w 0x1ecc39587cb0f32 0x20b456f87388427 0x1464309423b8f86 0x57e0af81ee848f))) (q (q (w 0x91c3da87cd0f36 0x1c84254872483df 0x121411d81ef0e46 0x7bc16a80b083df) (w 0xaf407a81950426 0x8c44d5820713d2 0x18d431b8001086a 0x12fc02780590012)) (q (w 0x11441db84730ab2 0x17241198cab00aa 0x281c3658c7303d6 0x94412082430186) (w 0x1ed41a2872c83df 0x1ccc2c187308427 0x84e20282130032 0x1e8211dc2f10f45))))) (q (q (q (q (w 0x3f411d858305e2 0x129c07984d301ee 0x3d40c1888b095a 0x160c46040f59c52) (w 0x7b407a82131032 0x7ac0f78661096a 0x1724365823318e6 0x281c22884bf08a6)) (q (w 0xc02c804f00aa 0x169412182411956 0x156400086370c6a 0x10d443e82510462) (w 0x10ac17d40558186 0x9440618055192a 0x30e644881880ab 0x471483711b8d))) (q (q (w 0x2e040b7818081eb 0x1f2c0d6857c81ef 0x6b60f5801b040e 0x30c0008533103d) (w 0x4520f7c7b306f2 0x19140004115844e 0x84e3d983790186 0x16b2113cba71021)) (q (w 0x159c000423b83be 0x1eca120c7b30186 0x80c5e6424385a2 0x9d463985410eaa) (w 0x91c13f8d72848f 0xf5c62487b306f2 0x15b41218601057a 0xc8c40a832f044e)))) (q (q (q (w 0x1f2c181889903de 0x30c10987990036 0x42a485711036 0x15f2121c241102e) (w 0x206c1218247913e 0xcbc11383030f96 0x7bc10987990036 0x205c1098799035a)) (q (w 0x6b43cc42278482 0x6b612088170426 0x136426584c30579 0x31d41db80fd0b32) (w 0x89c0d6857105fe 0x84c3cc8241102e 0x6b6000854903de 0x13642a48d6b0ae1))) (q (q (w 0x84e00081ad057a 0x4561fa81150b1d 0x89e24286010ebd 0x178403182bf0efd) (w 0x17a42f7822718ea 0x89e00084850c02 0xaf430088af010d 0x34743c742418002)) (q (w 0x902121c7bd0f76 0x163c0ef8c751432 0x89c31283f5022a 0x77e15e81ad0426) (w 0x77c624856d0481 0x1f8c43e42138a92 0x31242b6821306f2 0x42a482bd03be)))))) (q (q (q (q (q (w 0x31520efc4d9035a 0x6c409742138b56 0x89e30c8000825f 0x26ea120c653115e) (w 0x8ec1968c3d0426 0x20941da80871b8e 0x6b400082411062 0x22bc27884f509b2)) (q (w 0x9060ef86530c3e 0x94654882130e41 0x87c08282131a29 0x29b45cb83b504a2) (w 0xccc1d3845d0a32 0x9460d6801b0672 0xc04109823b1a8d 0xed407e87250f22))) (q (q (w 0x1f3453683731942 0x1f3c3e287470e02 0x13d426c82510fa2 0x13e4120861f09e2) (w 0x2fda128c1ad03be 0xce41998c190426 0x1ed43d583b508ba 0x13d426c82510f72)) (q (w 0x77c120861f09e2 0x67c5184241835a 0x193c19c83331a2a 0x9040c886bb14e2) (w 0x5c2120c1df09f2 0x1aec1cc839d14f2 0x5c627c84f50322 0x9463da83a508b9)))) (q (q (q (w 0x1962136c23b18e9 0x4120826d1b8e 0x2d3439042d5915e 0x117423385190db6) (w 0x6b43d2879b078e 0x2d3465086d285b7 0xbec4e6839285f7 0x6b422e8519043e)) (q (w 0xbee30a857c843f 0x178c2f48625022a 0xafc10f88270d7a 0x46e384d905b6) (w 0x27345a686dc822b 0x4543df87b504a2 0x5c413682d509b2 0x4560ef84f90482))) (q (q (w 0x34f20b8cac50f7d 0x6b40b88871043e 0xd9c0d48a30843f 0x6441cc836106ca) (w 0x21c40d641a9843e 0x87e26c86bb02e2 0x34f451f822b0001 0x6a435d8171043e)) (q (w 0x161c624825905fe 0x4542b685711766 0x152426c81df09f2 0x6a60cc8732822b) (w 0x1a220efc64b0cf9 0x21a10fc1a717e6 0x11c66e42418c96 0x197c0b3818b04b3))))) (q (q (q (q (w 0x2af422e83df0242 0x9b6649810d0222 0x77a0a2c1450181 0x2de45c442d597e6) (w 0x1bf436d83670732 0x67c0d187910e42 0x6443cd8de70332 0xbfe25787a285b7)) (q (w 0x21a180c2a51ba9 0x1e845f987a50b62 0x2fcc04343459b8e 0x1ed41d2852a8697) (w 0xe5e23b85d886f3 0x21c65f89c10cf5 0x7401e82a907d6 0xdbc0d3814f02aa))) (q (q (w 0x77417281e30682 0x39c06a82ee803b 0xb940d38191003a 0x111c69685f2803b) (w 0x8bc31f817b0fd6 0xa5c1298255032a 0x79457d8af90552 0x64449081a70b4e)) (q (w 0x741d585f50756 0xfc42d381e305ca 0x760c8892106de 0x22f201ec07f010d) (w 0x39e57d80d58552 0xd060c889210b4e 0x31540ca847516a9 0x7940f185f5076a)))) (q (q (q (w 0xe960c889210b4e 0x12c41d3cc5518c5 0x169c00e8341074a 0xe9a00ec1911242) (w 0x17a40c889210b4e 0x24842d380e7003a 0x1cec31f401d8322 0x31541b583f507de)) (q (w 0x39e0f1898b0b4e 0x318a1a0c3f50e75 0x7407381911242 0xe9e1b58c62803b) (w 0xe9a00ec01d0001 0x258463143a786ca 0x262c2588e3f0a5e 0xfbe0c881e30c7e))) (q (q (w 0xe941f7851f18c5 0x3545278afb0c92 0xe9c49080d58b4e 0x7a200ec191003a) (w 0xeec33f8c930806 0x199c65b87d50462 0x97c1ea87cf0e8e 0x44c187830709be)) (q (w 0x1b415483eb034a 0x318c45e8563189a 0x3540d385a7048a 0x644490801d11fe) (w 0x190a00ec3a705ca 0xaa41f58c370a86 0xfc400e8523032a 0x16241cb40d58b4e))))))) (q (q (q (q (q (q (w 0x22f40f4c5a70612 0x35600e852301aa 0x1ed441382fd1049 0xa5c1178375078e) (w 0x1b644f5845304fe 0x77417284d90c36 0x18fc2f6852301aa 0x2c4c34e43078b4e)) (q (w 0x1ef405287b2861f 0xc3c0d38063057e 0x18e229843505ca 0x77461b829706b5) (w 0x1ffc4e08242814b 0xa5c2b981a7045e 0x259c2ea85d10d3a 0x2c421a80a500c6))) (q (q (w 0x17a42f68549060e 0x148c1f882e50c7e 0x18e1b585a70002 0x90e05884350c65) (w 0xfc412186311495 0x90e031852306de 0x2cb40d3845d09dd 0x148412184d91646)) (q (w 0x79417280630a26 0x39e073806381aa 0x2b5a121caf915cd 0x169c2a4824303ca) (w 0x32dc18682ee860f 0xc3e07e8a650c86 0x1ef43d784191515 0xb9418787ab0b52)))) (q (q (q (w 0x21a187ca6506de 0x134c532830f197e 0x1ec449e430f86de 0xb944e085a90f6a) (w 0x18c2f4855307e2 0x169c1b583070c7e 0x9a44084375896a 0xfc41ba87cb061a)) (q (w 0xc1c31f85e90aa6 0xc3a134c5a706d6 0x9a40d384cf076e 0x154c06a83f105ca) (w 0x78c2fa84a501ce 0xdac183863f00c6 0x380c04342698b4e 0x1f0c0c3836f14ca))) (q (q (w 0x17d42528269103e 0xb94183863f0bd2 0x154c2d383f103c6 0x39e073806306d6) (w 0x61e3e182fd1091 0x27243d582fd0fa5 0x8bc13f8193030e 0xdbc0738c0f0c92)) (q (w 0x18c06a82e50aa6 0x267431f40638002 0x7940f185f5076a 0x1b3a073c5a715f6) (w 0x36f43da418783e6 0xb940d387230f66 0xb940d381870327 0x18fc25180e6830f))))) (q (q (q (q (w 0x4dc0c3834f09a6 0x24846f58343028e 0xb942918365054e 0x3542d381dd03c6) (w 0x185411740e780c6 0x1f5430687bc826f 0x15cc27f41478e66 0xa5c0dc808683c7)) (q (w 0x1754229837884d3 0x3541f885a704d2 0x9a6073836f00c6 0x190c2dc8773070d) (w 0x166c3e642fd86de 0x20b2183c7cb0e4a 0xc34561881f0032 0xfc4172830705fa))) (q (q (w 0x9a4073806301aa 0xc1e14b813685fb 0x7240c3430f85ca 0x1d62a4807504be) (w 0x1d20c3c23f1a91 0x185411781870592 0xbf41f5846b03e6 0xc3c32485d508a6)) (q (w 0xfc42d382e504d2 0x4073806301aa 0x1d44b5814680eb 0x1d6073806301aa) (w 0x1ccc3ea815f0f79 0x407380631032 0x19442f880b081ab 0x39c1f881e509c2)))) (q (q (q (w 0x175406a82e500ea 0xfc409b85a70ba6 0xc1c06a82e501ce 0x35417280e707e2) (w 0x114c00c87b481ab 0x1c8c3d983910baa 0x1d405280d50f56 0xfc42d382e50a92)) (q (w 0x66073836f00c6 0xe04031cc8b1049 0x2962d28de880eb 0x426c8507102d) (w 0x2945918807020e 0x209459687111062 0x2c42a18831014a 0x14ea06ac8430b72))) (q (q (w 0x2092073c63f06a6 0x1eec073851314e6 0xc2c3d08b370b96 0x1d42dc80b109b2) (w 0xa7461e85ef04fe 0x148c3e980d5052e 0xe2c42181b9115e 0x35413f80750c9a)) (q (w 0x1d645785230fa6 0x29a439883691c8d 0x2cb441285a5102e 0x17bc03a871109fa) (w 0x35414e8297187a 0x148c05887d309b2 0x6e42dc88af1062 0x2a43cc40759086)))))) (q (q (q (q (q (w 0x1adc45e40d58f1e 0x38a401a863281cf 0x26441218af912ce 0x18d416981e715ae) (w 0x2bbc631851f0a92 0xd607381910c72 0x4de154806d0191 0x4dc00682af0b19)) (q (w 0x2b5c4c8803b006a 0x64445e86e30d76 0xcdc00641478a3e 0x15440afc3f70662) (w 0x1dc075817b01b6 0xb6c00e8af114e2 0x51c00d852306ce 0x51e00481910a42))) (q (q (w 0x61e41181990e5d 0x26441da803b0d55 0x1fd400041c98562 0x464394872303e7) (w 0x8bc076815e845f 0x144c03c81c90e56 0xac44ce422f8012 0x10bc0f981928487)) (q (w 0x3b4408815f0232 0x82411781c90332 0x90c03c81870a26 0x740048191178e) (w 0x318c00d82db0a46 0x324c00040ed828e 0x17ac0198154828f 0xcc419b800a82bf)))) (q (q (q (w 0x7ce11681548327 0x1ad2116c1930739 0x308a117c8ed0332 0xcc0e4850d0046) (w 0x8241168079045e 0xac412182db003a 0x2f1c0c3801b0a46 0x1e6076819118c6)) (q (w 0x17ac3a286150d89 0xac4698839500d2 0x68c007418787e2 0xab41ca400f91da) (w 0x3c400785eb000e 0x5bc0c3807702f6 0x148407682d30322 0x148c00e807906ce))) (q (q (w 0xe6203bc01b05b6 0xd9c0c880770326 0xb6c291801d00f2 0xd9c6df401d8036) (w 0x7600e819100f2 0x2d1434884f70639 0x194646809b0046 0x15dc5ee80c702f2)) (q (w 0xec03c80ed0322 0x1de0d288bd0d76 0x1dc157803517f1 0x1aec01d8137034a) (w 0x1de0c88079117a 0x4dc15780351461 0xd60c880790076 0x1940a6802311d9))))) (q (q (q (q (w 0xd45ee80c702f2 0x1dc35d803b0322 0x3b41da88bd1322 0x7403c851f0a42) (w 0x22f41da89910682 0x1e4290851f003a 0x208c11984a0803b 0x191200ec01d0aae)) (q (w 0x1de16d803586fa 0x1a403cc5b50455 0x1ed441483671ade 0xb6c0cf801d0d76) (w 0x82435d801b17ea 0x3b4018871481db 0x1a416d8603003a 0x6c5fa83671ade))) (q (q (w 0x28c2076c2090d76 0x114c1e3413786c2 0x37d459181a682df 0xf0a0bcc79f0c02) (w 0x2fd40434187890a 0x9020bcc1790c96 0x1dc40d3860106fe 0x299c6e382408393)) (q (w 0x1e6c22c87a50b4a 0x371a116c45302f2 0x152412085ff091a 0x1e5450c8179075e) (w 0x72450c81df045a 0x1e6c16d84d9078e 0x177c2ce87a282f3 0x11402383510a22)))) (q (q (q (w 0x72616d80a902d2 0x197c05d8461192d 0x40c07f81c90cd6 0xf1c0548a6d0a2a) (w 0x1e4c39f879d08ba 0x87c27c86fd05b6 0x192c3cd82610f1e 0xb543cc817909b2)) (q (w 0x726018882882f3 0x1e6a0efc5b30f49 0x5ea10fc8111382 0x8fc00580f106d2) (w 0xb74163404f809e 0xa7414b8d8f1496 0x8be2d78086845b 0x20c2067c0cf0e29))) (q (q (w 0x6c42e6424191b6 0x21045df832f0e1e 0xf9c30185f70f3e 0x2fe40348cb904fe) (w 0x2ff40f281e703c2 0x1a7c40241b19046 0x11ec04386010bfe 0x6c42e88cb90546)) (q (w 0x15642ab83b1075a 0x14fc3f941b197fa 0xcbc34f84d901da 0x2efc40288311496) (w 0x18042ff879f1082 0x21c2ad86030bee 0xd4c31f873b08a6 0x15642ab855b0362)))))))) (q (q (q (q (q (q (w 0x3b6000882317fa 0x20d20d8c1b91069 0x6c446d8c3d0b6e 0x7940f0855503ce) (w 0xbca121c0ed0aae 0x15b43a881eb0226 0x20d42db88310d3e 0x6c415f82a308f6)) (q (w 0xec41d685550f72 0x2ff40f281e703c2 0x15642ab85d10c8e 0x90c3cf80ed1972) (w 0x137c29a40ed8002 0x48c10541b1861a 0x16d430083e68247 0x2ff403480ed1072))) (q (q (w 0x16bc16887b88487 0x97e0768839106a 0x180c2ff82410f3d 0x42ab855504be) (w 0x1364097890a8483 0x1a7c695832f0fe6 0x17fc3cf8841177e 0x7845fc86030bee)) (q (w 0x20e441181e503ce 0x90c40283e701da 0x441a85af0482 0x1242076c0ed1072) (w 0x16bc41a412f8366 0x3b42ab82331072 0x6c0f28bf1010e 0xfc407681e103ce)))) (q (q (q (w 0x3b6076801b0f3e 0x25c0d9cc8d11d9 0x37c24b41e1917a 0x270c361871e83cb) (w 0x1d242d186f883cf 0x21f4228807b012e 0x6c06f80fd086a 0x90608f84c90452)) (q (w 0x75c10182b904e9 0x37c04f8781039a 0x73626482290036 0x73403488bd0d5d) (w 0x3f421a887d088e 0x3b403d82410036 0x6440be8194839b 0x21f4029804b031a))) (q (q (w 0x90400d80fd086a 0x73425184a700f6 0x1d240cb88828097 0x37c07e807b0096) (w 0x47c26482290036 0xdea025c4510482 0x65607e801b117a 0x10d443e8227102d)) (q (w 0xf9c33987ba832f 0x65c00d88bd14da 0x8a45d0805d124a 0x65403480df0992) (w 0x10d407e804b10fa 0x5b60b68824832f 0x65c45784310a96 0x17413e892505ee))))) (q (q (q (q (w 0x10840ca80691742 0x8a4025843510fa 0x65607680df0992 0x1ec02b88830e91) (w 0x37c07e88bd032a 0x12c26482290036 0x65e2ff8030832b 0x11cc03480010c16)) (q (w 0x10d443e844f1742 0x1324114886f0d1e 0x1be40ce83c501be 0x6c06f80fd0e92) (w 0x65408f84c90452 0x1efc0cb87ba833b 0x152c71481c8832f 0x1c7c03484a51386))) (q (q (w 0x9f444b847308e2 0x8a421a887d089e 0x65404b82f70992 0x67402e80ed033a) (w 0x29b43dd419d8096 0x219c04385ff102e 0x10d443e827d0e3e 0x1820e4c00101fa)) (q (w 0x20b441488250aea 0x22bc52a86290a96 0x79c124406183d6 0x132411481c900c2) (w 0x11c435d8549094a 0x6c227889708e6 0x65404b819d023e 0x73c076804b00ba)))) (q (q (q (w 0x37c2648229033a 0xaf427184c08097 0x49c01288ad00c3 0x12c06f847f01fa) (w 0x1d545368bf6824f 0x46c0eb81d903b6 0x49e06f80fd024e 0x744012847f00c1)) (q (w 0x29b448340618ae2 0x9408d80611c1a 0x3f4093857103a2 0x1863c0804b01be) (w 0x69435d811b11d9 0x6c06f880f00c2 0x273c0be40618096 0xc0f088bd00ca))) (q (q (w 0x46e00d8c630322 0x49e028805b02f9 0x303424984a70235 0x18a42a58aa48237) (w 0x9f44ca8c6905ee 0xc07e871d124a 0x12941d58b350236 0x17406f804b0926)) (q (w 0xdea0cac06100ae 0x1a417a8127036a 0x3f421a887d032a 0x129c60682050236) (w 0x37c02580610926 0x1a45a7837a824f 0x49c21a887d15a6 0x12c030811b01fa)))))) (q (q (q (q (q (w 0x6e4546404b81be 0x6d4560406180d2 0x12c26681e48237 0xac001885c8097) (w 0xebc02581290046 0x1f6a011c0df0926 0x6dc0be402b90e6 0x6560cf86fe824f)) (q (w 0x67637583f91049 0x15245db83c90119 0x27c16b8b46811b 0x2365c9808d042a) (w 0x8520e4ca6d0185 0xa7c6a441cd976e 0x46c0e682f518c6 0x25c228805d00b6))) (q (q (w 0x494540808d12b6 0x10d443e8b930052 0x152406f804b01fa 0x2b9425184a7075e) (w 0xa601184c9099a 0x27c046c2d704f9 0x46c01e80688237 0x371c266843510fa)) (q (w 0x152401180291766 0x151c4c3403d8096 0x1d04362868f0e8a 0x11fc01e8411145e) (w 0x133457283af01be 0xa45d98dc70992 0x402585490046 0x1645b2804e8047)))) (q (q (q (w 0xc00d8a65168e 0x3b404f8023036e 0x132c27988948053 0x27c014803d81da) (w 0xafc6eb87b48053 0xdec16d81f505e6 0x1eea025cdc7033a 0x13e3d0884500f2)) (q (w 0x2cc43df83270f85 0x15941798573057e 0xb6c06940df83ea 0x6c6e3804f01be) (w 0xa9c029847c809f 0x954152817b030a 0x27941cd81330326 0x2069c0ed036e))) (q (q (w 0xd9c069404f809e 0x34e00d8003024a 0x21f426783b7009d 0x1fc07e8a65086a) (w 0x21f4092802900d2 0x4a40118a65086a 0x276a014c01b0006 0x18f40c9800b03e6)) (q (w 0x5ec093835f06c6 0xa406683b501e6 0x34c02d840d00a2 0xc0948125036e) (w 0x2312014c0ed0036 0x3b403581b7035e 0x13c029803c809f 0x4d409f813d10f6))))) (q (q (q (w 0x49409480290996 0xa6076801b0006 0x3b456b836702d5 0x4a409a84f7036e) (w 0x13e00d8003024a 0x9ca069c27302a9 0xc092813b036e 0x3b457f40df8036)) (q (w 0x37c093c9e50237 0x6c00181250276 0x5544b2819281bf 0xc09281b701be) (w 0x37e076804f0036 0x271a025c3cd0095 0x386c0c0413b836e 0x12c1da406b80d6))) (q (q (w 0x6c133823100d6 0x407681b701fa 0x1a40538d7117b2 0x2c15d82991432) (w 0x4a41ca827f0276 0x4cc0278029036e 0x49406f80f301e2 0xd9c076801b0006)) (q (w 0x5d40c980d28097 0x3b40db83630236 0x21e329808680d7 0x1a413c8b7717cd) (w 0x194c04380ed1ae2 0xa4025805300b2 0xa6001801b024a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413281),(11,409868252181954579),(12,16174653495),(13,1581239),(14,16175046689),(15,1035919732711039073),(17,14161666199),(18,136903090692231),(20,72542670327238366793392246),(21,1116998268758007830),(22,14564352135),(23,113811735502881),(24,64878769848367),(26,7718420535),(27,65289410570967669760229511),(30,8006855315719552426126),(32,517963990765748283),(36,2231312664359215139258764009668622),(37,72542670327240016396435595),(39,8006756209039825322123),(42,1941675),(47,936862535705043083),(48,783705507449257999),(49,126456722931745),(51,299615645720186729164557377568),(53,65289115553669078959988875),(56,515041091276092816812334497928),(58,136904633606246),(59,100063276548129),(60,517976083514449967),(63,15435948079),(64,1121523315976560841),(66,1117005966950203407),(67,966766),(70,932353986262253710),(73,1035928528602734689),(80,127005874454574),(81,8892371075658583056529),(82,132505044361392),(84,50031738748942),(87,1121528813870317781),(88,136905372663886),(91,864791741353287744),(93,1010189298781438891347935494169),(94,927820695458283600),(97,16107036762),(102,8892357582454437519499),(103,131951596789784),(104,2028471242300489109506482273075206),(106,100059182268430),(107,534855080792732592695723425809),(108,1226679837741495613525919272475096149085470754),(110,963818704137879574),(114,16617317561419301641822431885672923142),(115,12147884065),(116,272376128451572561707622735898),(118,229),(119,73751411801025943633633427),(122,126458266853495),(123,8117414157133615825034),(124,614088083290492036487918715022),(125,100617193644201),(128,2271899778879121177442568313651206),(132,64878769987646),(138,136905305563302),(144,117269494288334069109948482),(145,118209782341767),(147,7121271967152837173387),(151,508960090381361169),(155,869298643475431520),(156,1085481873164337325),(160,481917598943272974),(162,537328847096122236276697055372),(163,50033685356566),(168,55315034689386229911437448),(172,9187564034978701901902),(174,1277979),(175,4624924238066569337966006432309383),(181,8117414157133615890578),(182,15435948128),(183,114905475383328),(184,1080977166172635168),(185,534852967607865303783185719431),(187,62871780292669494613074056),(188,119309226369078),(195,6612357719400096767539256075337800),(196,34087008157718),(197,34087008157710),(198,34087008124942),(199,34086605471758),(201,8412584594056007590027),(202,83569393745953),(203,8855473046520959811631),(205,616552476876518354750654259224),(208,4462657536922256616090412386558096),(211,14362787926),(212,85769021300769),(213,75264118800224598531629260),(214,1966170),(216,2454463750046856935354973307723808),(217,864771402066083873),(220,11677851755),(222,1121528813870252205),(226,6107553827),(227,64878904229923),(228,1080924937423945750),(229,684626865335574552),(231,828762946549137542),(234,279807697917595551329597710350),(235,92918531571846),(236,95117554827398),(237,99515601338502),(239,1080963973576777782),(240,7637816817918155997217),(241,1049405241550372920),(244,1121528809977520273),(246,75264524628593120563003584),(247,16644964442),(251,576949881743031783260824199348),(252,10847144907794660253702),(253,64878769872943),(254,83568924221463),(256,12282200097),(257,968374536809668746),(258,117657945956491),(260,10470228001),(261,100617059221639),(262,83017490235406),(263,100065759412247),(264,8523359630242349793303),(265,1098991022443438237),(268,1117024664487125199),(271,6715137323615413526587),(277,63229301055543),(278,75264524642111066874454191),(279,64878770217022),(281,16175136961),(282,495439944778072081),(284,936862535235526801),(285,1121528264047124661),(286,262473513392659557448776220682),(291,783688461931970592),(292,9150666051479267893455),(293,1026919682966642856),(295,75264524642109967228846253),(296,85767813021728),(300,4243161012349788348427),(302,69822218100018308717183008),(310,1349351631017203898130793459167348181902311456),(311,927841588460568591),(320,8523229028602338467990),(321,1080899647985541163),(322,272377034223537003753420095505),(324,123314123386405014953541657),(326,4464404833901102759953),(327,58337017233056073467568161),(345,8486475167988299972808),(347,864770300876505137),(349,869298093518168209),(350,1753174),(352,1121493075581141025),(354,113812742193290),(355,75264524642111064458494120),(357,42883101179918),(358,1121531013564604623),(359,136904701575337),(360,7919747131),(365,12214255649),(367,927841586514870350),(369,136352394829920),(371,1040455772025577647),(372,941318849084186656),(373,75264192533143952200892568),(374,517946946456313882),(375,517946396499173398),(380,43985767284783),(381,95665431339067),(383,55009039643771341608706062),(384,869298093786603665),(386,1080927140004159539),(388,9187564026180326891665),(394,481935193411280955),(396,69521130730605173451858054),(397,702645112874147868),(399,869290946961055897),(402,66527835963447),(404,13825064987),(405,136349106503713),(415,8560329705974331482318),(418,1080990366620868662),(420,2393609092689340831520927024373787),(421,100063477874742),(422,118210990121095),(424,32438948806682),(429,75264524642109965081100456),(438,3984978655114472939567),(440,136903627563161),(441,247617327665806401165731299357),(443,495422350444281870),(450,292768064666533936),(451,292768064666533920),(452,292768064666468384),(453,292768064398032928),(457,72541157491529348190494752),(463,64878568546366),(473,10403070095),(476,144294845307702643187520784326029677248518),(479,74962293182703809349656776),(480,52779779743761),(483,53332220182560),(484,72846304045475188767637681),(485,8560329705972183736494),(486,127008090284233),(490,9150512907648506642489),(492,1121523314298642585),(493,6457108099207151222806),(494,508960090113048608),(497,126458401448087),(504,974903),(505,52896887902249042893193350),(509,65289669010057027776749704),(511,2332724720236450689190755142156294),(512,8412526041763293757582),(516,869290946692620441),(517,12175328519691929477130),(519,8892398123648451731622),(525,7600743167640612773912),(527,6442934299),(528,113813212414094),(529,1040453024387563727),(530,62870636662092568835793031),(531,1121523315305160857),(535,14362001441),(539,33551270577037458050121754),(542,495439944778072134),(543,495439944778072078),(544,72845455409661261185933454),(545,4058693567217867997198),(548,69823399137573463825432678),(558,53332488683552),(562,8117432186925086769185),(567,101710664491058),(576,8486470661086043586694),(579,66496823744058005826723980),(580,117659958960234),(581,12470404365078758055954),(583,136904768463029),(584,508960090381090833),(589,123314123386405015691821122),(597,30238717460502),(599,3947959048583220944910),(603,8486322025807343861928),(608,531473140380483606),(609,517962341498273814),(610,531472590289027094),(611,3579082731498989117472),(616,68916704763853643288092819),(626,96216798019623),(630,7600707137193722380320),(637,545000433883217976),(640,75264524642103368145567896),(641,7600923345158597246998),(643,4243188036150737166358),(647,50583642390554),(648,50033282596890),(653,64878367195183),(654,123314123386407213708361757),(657,16712081601),(658,2454456318477612327340726353674269),(659,436896997308817433),(660,531486884946894910),(661,53332488618016),(662,517963990832963654),(664,58829979664395),(666,292188005004818560955529494560),(668,53332488683600),(669,292766965087731744),(670,8892199941622327533721),(673,15436726383),(674,1085481322938507406),(676,227),(678,14362263653),(679,136347495817319),(687,16644751479),(689,136352327729185),(691,63229301415995),(695,66528037625918),(700,103916131229862),(701,1099008066215911581),(702,1425454),(705,63229100089406),(709,8855364976076177285211),(712,1117020816129196200),(713,1117024664621220008),(720,517972786858672175),(724,1116998272918437945),(738,963870379506663450),(739,436899196801646618),(750,409871000759820320),(754,9150666030035837517881),(761,63229301284926),(771,126456051982394),(773,8855405529915917942896),(775,927802002820956174),(778,64878367170607),(779,1116992770528772158),(780,63229301415998),(790,16107044891),(797,113256879095883),(800,571997215260460432665081200814),(805,119309226336310),(807,106114483224721),(809,63),(810,136904835711087),(811,3579078210305027997721),(813,64986551913254707258335368),(814,564565645203929936007949082760),(815,14351864145614343323654),(816,8486466158039661658246),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,8412526042863006523531),(824,113811735830663),(825,974951),(826,118477903405421912725274630),(828,7449731130),(829,13825335354),(835,648567828727078959),(837,136345482371159),(838,3350845),(839,1035908187906162790),(840,65289410557456870878118033),(841,3187015),(842,14647165200672710262850),(843,34458149440711615975153682),(844,531460493849018393),(845,15052993570294320398402),(848,69823362217046124644319377),(853,62871263855890825760309384),(856,2434136767347830231678982132613144),(857,869294244153655329),(861,12886147105),(863,1080990367291924544),(864,14564319433),(866,80273610948714),(868,8892375604000712237256),(870,544971292731129894),(871,47832447057946),(872,8855365002463449587776),(874,1080917242319331386),(875,50583642390587),(884,810742502202245148),(893,571996609764109536384279568406),(897,131955220938833),(899,7084342435913606955041),(902,75264524592565423122784444),(910,64685206127272410331078795),(926,16107036730),(928,819735405792378934),(934,927840490828922958),(935,8523220016998996467744),(938,80273610948698),(945,48384350666807),(947,544988887400448032),(949,7969808679346279465096),(951,1121528264047395029),(953,7600923335263932358715),(955,12214255643),(956,1121528813870227632),(957,101167352111273),(958,14351864157160289263626),(959,1035927977571672118),(961,75264524664630714949877934),(962,136903694680245),(963,113261912383542),(964,128102769434758),(971,126458199982199),(984,136353803870266),(1006,96768768434215),(1012,1085473624679514269),(1013,14832722075),(1024,614091105974070521880817033358),(1025,72542633258062549268946977),(1029,869290946961080477),(1053,131948912058401),(1067,783705507583754289),(1068,1080959577744744497),(1069,128103306305670),(1072,125359158403281),(1073,50033282596923),(1074,1121526064352821429),(1076,544988887064903712),(1077,932350683901329455),(1084,6443196443),(1085,1026940026482163865),(1088,53332220182593),(1095,869293696008462448),(1099,1026937277300465809),(1100,127008761110697),(1102,833229156942012438),(1103,508942495779250208),(1104,481935193277063238),(1105,3579078225698862096439),(1111,16108011631),(1115,136354878374007),(1118,12886081569),(1119,7637848342013284106256),(1126,75264524642109967430238414),(1133,1044962122311065775),(1138,1085473625417785504),(1146,106114617548960),(1148,1040432131183337622),(1149,1117010367546597430),(1152,824241204979908742),(1153,14315123807345938333762),(1154,16443400338),(1156,1121528813870252237),(1157,508960090113040416),(1158,136352327721024),(1159,1116998272918937664),(1161,117660630048832),(1162,1085473625686343855),(1164,537328847096122237376208683148),(1168,132504104575136),(1170,1040432130981970062),(1175,1035913683047817277),(1180,517946396499173414),(1181,495422350444249102),(1185,118211795427475),(1186,9150670557827942449320),(1187,16107036775),(1189,15436791927),(1190,126454307012635),(1194,16107552879),(1196,11677851744),(1198,1040445877024596103),(1199,1116994424628682904),(1201,7084382987553988771984),(1204,9187564032779745624237),(1208,96218408665226),(1209,136903627759817),(1213,1085492868750647503),(1215,463901001410535438),(1217,96216797241383),(1220,36574359992915616074506322),(1223,545000429789265945),(1224,1085492868750647441),(1225,116010759012502),(1229,1085481323139809415),(1232,819705165262708790),(1236,83570333442072),(1238,1121528812594897041),(1242,118761685573767),(1243,752164363649351735),(1250,106115020226720),(1253,126456723005504),(1263,1121528813870252208),(1264,32437740716054),(1266,869298094524833945),(1270,355818457570426897),(1272,83019235287072),(1275,43433863675926),(1277,927847081858039834),(1278,436899195794989070),(1281,47832514355250),(1282,1085494518957400233),(1283,114363102224523),(1286,616567892008640794358029500486),(1290,1040432681274704047),(1291,55616491349509745386070151),(1298,262466865186225991416331493382),(1300,118761685926023),(1301,117659959230487),(1304,98967590600800),(1309,15089733922307694616582),(1311,16107815023),(1314,1121523315976364201),(1317,1121530463808970968),(1323,74961333870937287085834423),(1330,1040450275608510671),(1332,436899197540114461),(1334,50031738748950),(1335,531455546046693398),(1336,10201727009),(1339,436883250863095830),(1341,436899747497394202),(1343,1040449725382910156),(1346,869291496716894365),(1352,819754099772031030),(1353,47832447057934),(1354,1044962122311327951),(1356,1040449725516931207),(1363,576949579437753854169768378502),(1369,1085481871218172070),(1374,544988887132012576),(1375,2068998919981883390543564107759622),(1380,544757697290793403921059741836),(1383,14462706768234112671750),(1384,131953610055734),(1386,14564352146),(1387,125359158263965),(1389,70427898814747242860322966),(1391,436899197137412125),(1392,936862535235281035),(1394,118761685942470),(1396,113252852039702),(1397,123615579938415747535069194),(1398,114363101437967),(1401,1085463728873414798),(1402,1121523315976626377),(1406,972895730301067417),(1410,96768768704678),(1412,127008761258150),(1413,118761685377159),(1415,1040450275608019079),(1419,1085473625417687185),(1423,8523422700980246069390),(1424,1085494517682217105),(1425,1121521666105204940),(1426,119303521828929),(1427,1085463729074946190),(1428,1040450275608289415),(1430,1121521666105114777),(1432,1121523865061171353),(1433,9187518998982964994201),(1435,136904768413877),(1437,7674638247921580048399),(1440,1121523315305275561),(1442,113262583201825),(1446,106115221397649),(1456,130303940485286),(1458,869290946692645017),(1459,968375087236817043),(1460,1040449725315375251),(1461,1085463728604979342),(1462,1044962122311000233),(1464,869291496448458905),(1465,869287647553724561),(1466,106115020095641),(1467,106115020071065),(1468,106114483200145),(1470,932341891634348177),(1471,7121294492848293650486),(1472,8117414157133615882380),(1473,1049465169229701254),(1477,4464630033127280664598),(1485,8486470663288824971398),(1487,1040432681274695830),(1495,1085482423053713424),(1497,1040455773166624934),(1500,105560230600737),(1501,495439394686681102),(1505,126457662529632),(1507,10470162465),(1511,15435948090),(1512,1121528813870399654),(1515,1035947225669755014),(1516,113259361722383),(1517,126454307086364),(1520,927847080649941007),(1525,15435948122),(1527,8412526042313250930856),(1531,98967590600762),(1533,12885426239),(1540,12416573609),(1545,12885770273),(1546,1116976276981891161),(1547,7748497284557959864409),(1548,85768148836410),(1559,1121528813870096557),(1563,1121528814205984944),(1566,1035926881885814886),(1567,56825306493165181198278796),(1568,1121526065158389941),(1573,1121523315976298665),(1576,936862535503962257),(1578,1099008064873668765),(1584,1121502422235349149),(1585,12886179873),(1586,131956831281248),(1592,106115221545133),(1594,101167352152230),(1597,128104850071694),(1598,113812943519882),(1600,896308694488260742),(1602,8855364996965891448886),(1603,16107036768),(1607,106114214731921),(1609,517963990832963606),(1612,12885377057),(1616,409860005374984217),(1624,74962256293718160435437736),(1626,8486470661086043488339),(1627,113262583472192),(1630,1026919682631073959),(1631,13825335386),(1635,69521130766659259036942470),(1639,12885639201),(1640,62871780211568413543907354),(1644,1121530463808970936),(1646,517963990765748250),(1647,828762948898177171),(1648,1035941176878686272),(1650,127558852468911),(1652,113256140496911),(1655,7121235940555579719776),(1658,62871780364736984255660168),(1660,1080977166776877137),(1663,123615100178949695544115210),(1664,109413756493959),(1667,783676368243613728),(1674,810742502202212376),(1675,98967590600810),(1676,1026919682631098536),(1677,32989308600346),(1680,13825335392),(1686,13825335343),(1687,4868293345967603203088656224075916),(1693,1121528812259319953),(1695,126456051982432),(1696,78621188775968),(1701,8523413693231168536719),(1707,824254950418817166),(1708,136903694655641),(1713,819707914578296858),(1715,279253415614431257),(1719,869298093920813089),(1720,131955220668463),(1721,4169256928722756698144),(1722,1085494517749383337),(1726,869298093920854161),(1729,8892371093253386789040),(1731,432388998896672800),(1732,927794303756263456),(1733,113256140496928),(1734,7600923284685122297888),(1735,1121528813870317752),(1741,4381530368342877992106098368331910),(1742,1269895),(1744,963870385950048399),(1745,66498483964537087903039633),(1747,584374197137547170308611612812),(1749,481920898216353809),(1751,136353267245134),(1755,103915124400186),(1761,8486497688185728516296),(1762,8412535051711327567991),(1763,126456051982451),(1767,136351656632410),(1768,85771571437601),(1770,869298093987930257),(1773,355818458577109018),(1774,1085473625417654417),(1775,113253590360079),(1776,126451824091242),(1784,58280223440918),(1785,85772108308513),(1786,16644489335),(1787,136347495817295),(1788,16643981339),(1789,105557411495950),(1790,136903694672053),(1791,810742502202146832),(1793,136353267253359),(1799,869295894763380881),(1812,16644882551),(1813,1116971880411979792),(1819,1117024656970113136),(1820,1080990362393010288),(1821,126457662595150),(1824,1040450275608486038),(1826,481918149437284378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc092833b1be9 0x1ac4f280290036 0xc092804f0096 0xcdc47240298036) (w 0x64a027c1b70097 0xa402781270fd2 0x6c0018125036e 0xc7c5f7402981da)) (q (w 0x4740ec404f81da 0x1ae1d7849480d3 0xed2053c2a70271 0x3b443d40d381da) (w 0x46e07684d081bf 0x2a006c0ed0019 0x3b4003400b81da 0x4960768b22800f))) (q (q (w 0x2cb2093c0ed10c1 0x3b456b412981da 0x4e60768b1e8267 0x2fba09dc0ed12f5) (w 0x3b468c413f81da 0x5d60768dc482ab 0x26420c0c0ed077d 0x3b4200419381da)) (q (w 0x6ae07681aa833b 0x225a0d7c0ed0495 0x3b465e41cd81da 0x766076864083a3) (w 0x1b220f2c0ed03d9 0x3b416341e781da 0x7ce076880083db 0x19ba066c0ed0199)))) (q (q (q (w 0x3b432e41f581da 0x57e076815e842b 0x5ea076c0ed0459 0x8bc414417b81e2) (w 0xe6414c8136844f 0x28c209bcc71073a 0x4dc47a83330672 0x8a647a8a30826f)) (q (w 0x8b63cd837d0c2d 0x6c41388290b5e 0x30241144137826e 0x4dc15089c5073a) (w 0x56c1768000826f 0x1e6c1b387b50e5a 0x8a648a83530036 0x1c2c082841f0955))) (q (q (w 0x1ed46048a310a7a 0x4dc114838f0322 0x4de00d879b0032 0xdf41f88227104d) (w 0x4de09b801b0f36 0x8e53280231c81 0x2ddc0274227824a 0x14ea027c2a10812)) (q (w 0xe84431422984fe 0x8be3d687df0746 0x59e04581670315 0x3fe11780ff19fd) (w 0x6240c6816315d5 0x1aec05d816701fe 0x1f343a387cf0e02 0x1c2a120c22f17f6))))) (q (q (q (q (w 0xc840aa42439ace 0x34606884c082ab 0xedc1e88763034d 0x95607e81388497) (w 0x10c0b18015157d 0x6340c484c509ba 0x8bc24286011926 0x99e0898c9284bf)) (q (w 0x62a134c543010d 0x482139c653129a 0x117422b81670efa 0xa76329822f078e) (w 0x14dc09083e11141 0x115c56742a9845e 0x43c21f8bbb0cc6 0xae6329822f031a))) (q (q (w 0x78a163ccdf18e9 0x68c37742c989b2 0x8c27c824885a7 0xb5e229853885ab) (w 0x21a16ec6530b05 0xafc53742f5915e 0x62217bc6030f7e 0x1f423441898ca6)) (q (w 0x1a543be86a702ce 0x8bc32985150242 0x996329826485fb 0xe2a135c65304d5) (w 0x194c1c443078ca6 0xc763298384861f 0x62a0c6c6530319 0x194c0c7418b8ca6)))) (q (q (q (w 0xbc632982f0831f 0xbca18fc653070d 0x194c53b42f38ca6 0xc9e32985288643) (w 0x19a2199c22f0cc9 0x8bc3354339845e 0xd0e11789028683 0x197a1a7c22f0d35)) (q (w 0x8bc3314365845e 0xdd632989ec86df 0x1bea1bcc22f1475 0x8bc3be437b8ca6) (w 0xdfe32985a086fb 0x14921c0c22f0a39 0x194c4fe4385845e 0xe26329856e870f))) (q (q (w 0x14d21c5c6531ae5 0x8bc024438f8ca6 0xe4632985f28093 0x97206cc65301b1) (w 0x8bc144425d8ca6 0x40611781008513 0xa321cbc653073d 0x8bc358428d8ca6)) (q (w 0xe86117849a873f 0xc921b9c22f06e5 0x8bc14243258ca6 0xe8e3298802850b) (w 0x2ea018c6530061 0x194c00b40bb845e 0xe96329851a802f 0x376a084c6530211)))))) (q (q (q (q (q (w 0x8bc09043a78ca6 0x39611780e48243 0x6c206bc65301ad 0x194c30c41b18ca6) (w 0x1863298060875b 0x8be117865304d9 0x59a0cbc653032d 0x194c12141678ca6)) (q (w 0x97e329825e8487 0x2dfa05bc01b016d 0x24014426d8036 0x79629181e48053) (w 0x18521d8c60905e5 0x6c60b43b58c06 0x6c62fd81b08777 0x183a1b9c19906e5))) (q (q (w 0x16cc0ea43bf9a42 0xc3c1a3837683ab 0x38a4043430f8316 0xf0e0898ad0868f) (w 0xf165eb81270895 0xf9e15e8605010d 0xd0a0f1c1e30bad 0x176c537434386ca)) (q (w 0x2daa1f5c30d09f6 0x62a1f7c207013a 0x20ec3eb43f580f6 0x180c4a3808687ef) (w 0xc2c08282f687f3 0x152416a85c48803 0x4e415e440585ca 0x18b417b86cf01fa)))) (q (q (q (w 0x116022823c85ef 0xe5a11ec3f91089 0x180c11e82d5147e 0xaf420087150a92) (w 0xa3a11ec62d0d9e 0x29c40c887e90096 0x202c5b28dfe851f 0x29c40c881a316ee)) (q (w 0xa3c16985b50afa 0xb4e45e81a39ba2 0xfe6036836b0309 0xeb2200c1131715) (w 0x13e458744098b7a 0x10661a6811d0b26 0x21a182c3050f49 0x16cc40d441f8bee))) (q (q (w 0xa045cf442b8fda 0x1b344c183508503 0x1ec042826f057e 0x2492218c7c70316) (w 0x3ee07d81af07ea 0x14f21fac2bf131d 0xdf4090444786c2 0x1ec4db827a8897)) (q (w 0x11863ca83d50316 0x11c24184e90685 0x2b7c22e852b082e 0x11e28c818b0dae) (w 0x21a1a1cdaf010d 0x277c3fc44179c76 0x35d2233c27f050e 0x23c1ff4469855e))))) (q (q (q (q (w 0x13c405743ff8316 0x1a340e9835c88e3 0x40c28b828901ca 0xc1c18f828b0a56) (w 0x59c054818d025a 0x622081c459070e 0x12207fc16701fe 0x4b60488049850e)) (q (w 0x74e3e581690f55 0x6240c582fd07fd 0xa2e1b281208513 0x10f421f801507c2) (w 0x58e0b381630a12 0x23c17ec36f0ce9 0xc7e0b380a914da 0x115422b84590511))) (q (q (w 0xd761d3857c8513 0xdbe08e80330ed5 0x21a1c3c2ed05b5 0x1e416d43e187e2) (w 0x64463040798036 0x37cc538819b1be6 0x37cc5388b79033e 0x6c4af8e0e8337)) (q (w 0x10f60dc871287ff 0x29c222ac0310af9 0x21a22bcdf3169a 0x66c38c85fd087a) (w 0x35bc0cf801b05b6 0x10f45be870488eb 0x34540e5821d1352 0x115c23a835f071a)))) (q (q (q (w 0x37cc0cd83ff033e 0x72e09b819b94e2 0x66c0c88b7919dd 0x2564160822c871b) (w 0xe340e5819b0036 0xb8c1d28826845b 0xaac1528a3118c2 0x15f40cd8191045a)) (q (w 0x66e53882090396 0x72e08e802903ad 0x75e0c88b730335 0x82607583f90019) (w 0x8b61b38dd50335 0x2e02155c11d142d 0x53c05c80df0a42 0x2e607881190cb6))) (q (q (w 0x614160c4f70265 0x76c0148065029e 0xcc407882ab0172 0x223c03c80008173) (w 0x6440cd80b917ee 0xa7c2be82a503ae 0x28c203cc367045a 0x193c05cc6e90332)) (q (w 0x1e40cd8191066e 0x644152839c8333 0x323c05c41998332 0x1e603c819b0332) (w 0x1e4198839906c2 0x356203cc1910336 0x1e435940b989f2 0xf401141998336))))))) (q (q (q (q (q (q (w 0xa4007403d8272 0x1e45e3819b0232 0x52c112839483af 0x320408d41db866e) (w 0x76c0068073042a 0x36740eb800f01c6 0x6440bf8185009a 0x66403c8bc70336)) (q (w 0x13603c8bc706ce 0xde27b811d006d 0x4cc27b83ed09a9 0x13403c8bc70336) (w 0xa3c518411b83ae 0x5320bfcbc7054e 0x6440eb811b0582 0x13403c8bc70336))) (q (q (w 0x64401b81328237 0x46c03c8bc7009a 0xab40bf40378336 0x1c005800e809b) (w 0x6440268b71001f 0x2f1c0cd803701d6 0x644542819900f2 0x1e45e38199009a)) (q (w 0xcec0e58ada809b 0x1e2208dc4f91662 0x860a984d50042 0x3c010802900d1) (w 0x13e419d8b310236 0xdc07581990322 0x8603c8bc70336 0x4dc2be88570781)))) (q (q (q (w 0x13441480790dce 0x84192832a8053 0xa40d1801b05b6 0xc4414402180f2) (w 0x31c21680be8053 0x1c1e783fa8063 0xde037806d01a6 0x6440198b0b0181)) (q (w 0x8435d8021117a 0x1a601086ba809b 0x54c0a680f3006d 0x47445e803306de) (w 0x840c8804d00d2 0x326201bc02118c6 0x9fc03d8c130282 0x30404c857d0192))) (q (q (w 0x37c03781910066 0xdc01088bd18c6 0x22f201bc0210d76 0xcc35d404d8042) (w 0x6ba034c021009a 0x1e613d827d0446 0xd34514806b01a5 0x4740a680f3000a)) (q (w 0x318c35d80690322 0xe8c5f040058042 0x1c14d857d12fe 0x34040a582db01e2) (w 0x22f463186bb0322 0x158c03185f904fe 0xb64111800680d7 0xf5c018825300d6))))) (q (q (q (q (w 0x4740348191004e 0x64c0e680df09f2 0x22f435d800509e6 0x135a003c021006e) (w 0xb401086bb023a 0x10b407b8005000e 0x318c002812701be 0x64400180370d76)) (q (w 0x136401140058042 0x10b42438494800f 0x2a013c3af0852 0x304a016c36b06d2) (w 0x38c24a40319142 0xedc0184027804e 0x846678b4508a6 0x64401384d6806f))) (q (q (w 0x1aec06f84f318c6 0x9fc38340278042 0xc341a983b3063a 0x4d416d816b02fa) (w 0x9c09e811f0232 0x158c01b8c630322 0x37c216812709f2 0x304a013c0210d76)) (q (w 0x21c0108b450b72 0x1aec57e82db07e2 0x9e01b8021004e 0x11fc52b890f064d) (w 0x1f5c0e987cd13f6 0x22f45a280270326 0x8435d84f909ee 0x2d140188cce80d3)))) (q (q (q (w 0x842298069076e 0x2bf41f882da8063 0xdc01880210d76 0x64c3eb85b3010e) (w 0x845a28027117a 0xe41578706804f 0x5ac0be83b3005a 0x6cc03286bb0322)) (q (w 0x8445e8c63000a 0x1aec0798943003a 0xebc23c802118c6 0xb6a013c0270756) (w 0xeb4000403187c2 0x8c03184730d7e 0x1aec45e846d01be 0x21a01bc021004e))) (q (q (w 0x19cc0d288290b62 0x37c0118063006e 0x1aec45e846d08e6 0x15f2013c0270042) (w 0x31ec2c84037813a 0x15f4151809d0bae 0x21c2d885bf07ee 0x158c2fc8027009a)) (q (w 0x6ca034c02100c6 0xea401d8177042a 0x840c88c6300d2 0x136013804d000a) (w 0x1a660982dd0001 0x136010804d0d75 0x845a2840900c5 0x4ca026c001009a)))))) (q (q (q (q (q (w 0x1ae0108c6312e6 0x266240811f00ed 0x16f41d4803b042a 0x40358b451b86) (w 0x18c45e8c63000a 0x840c886bb09f2 0x266002809880d7 0x250c5cd86910565)) (q (w 0x16f404c811901d6 0x22f46318005168a 0x8435d84f900c6 0x34c0718da28133) (w 0x464075894309a6 0x24141db8a0c817f 0x46e2ff84d309aa 0x46c098802d02d5))) (q (q (w 0x304c01c85b70a8e 0x25cc05f81b302ee 0x22f463180050132 0x1ac35d84f900c6) (w 0x9c02680210322 0x13dc348404d8002 0x165c24e869680d7 0x10cc2cf850f0a22)) (q (w 0x304c20985b90806 0x55c06580090aba 0x34ba04ccb45199e 0xb6c47c80ab0b4a) (w 0x140c8825b05da 0x33a2055c02106a6 0x3a62e0844301d2 0x3a42be88f9070d)))) (q (q (q (w 0x264055843307fa 0x333c26b8b45076e 0x3845b483531932 0x5f40c2815701c6) (w 0x1ac069813300de 0x9c0108191096a 0x1344a181190012 0x318c01088bd01d6)) (q (w 0xf3409940098042 0x1ae026802118c6 0x26606080390059 0x6440be816b0766) (w 0x240d98065004e 0x8445e8c63000a 0x12bc60940ab80d6 0x9fc0fa807b0afa))) (q (q (w 0x64409880c90182 0x8c5a28c99004e 0x240d98065009a 0x2ac07888bd000a) (w 0x54a026c02118c6 0xb401c80c90446 0x1940138191009a 0x22f400280090366)) (q (w 0x369a016c02118c6 0xec00580d304ae 0xecc06080c50072 0x3c4079802d08ca) (w 0x6cc032806b0156 0x840c88c63117a 0x2e0048027000a 0x11940c283b30289))))) (q (q (q (q (w 0x4cc45e8c630322 0x6cc03284f7004e 0x22f463180050012 0x318a016c0210016) (w 0xdb460940398266 0x326401c84330b3e 0x15f445e8c6300ca 0x78402b8095168a)) (q (w 0x13dc0698ccf004e 0x1400481b309e6 0x264010800b117a 0x22f40d98065005a) (w 0x840c8800918c6 0x8435d8027000a 0x2667483be800b 0x212a005c5b50091))) (q (q (w 0x7340c987f7064e 0xd8c5b98d168043 0x9e5dc819106be 0xaec0368b771a2d) (w 0x2462016cbb9004e 0x92c22740399b42 0x52c01980b3078a 0x1fac00d87a30072)) (q (w 0x6c0af8d9a8067 0xc9c3fb40399c1e 0xe426c81270066 0x3c44258c3f030a) (w 0x383c1ca8d170562 0x1400d84890322 0xb45dc80270576 0x49c0a486aa8067)))) (q (q (q (w 0x5cc02986c48073 0x144c01c82d7018a 0xb40c88c3f030a 0x10bc19d884f09be) (w 0xcc468b82a5000a 0x2ee401382bb0066 0x50c01080c88073 0x345c152803901e6)) (q (w 0x12240c880330662 0x9c15d80050036 0x345a010c02d1772 0xce15d83310602) (w 0xcc0a784d9028d 0x30fc06d88190226 0x9c016802101d6 0x1e8c002842f0322))) (q (q (w 0x1c4a010cbb90036 0x21a010c021033e 0x6c244802105a6 0x860d480051772) (w 0x1e8a013c33b1b1d 0x22ba016c01b07e2 0x2cc432a80230a46 0xb4043403389f2)) (q (w 0x206201cc033005b 0x2784087810b008e 0x1ccc3de803b82b6 0x22bc024c57d009e) (w 0x84419876100fe 0xe4427801b0f46 0x12451f404d805a 0xb402680231a5a)))))))) (q (q (q (q (q (q (q (w 0x1e8c01088330ec2 0xb601c884f0036 0x1d84027803b0e65 0x6c3d180211066) (w 0x102a01dc039109e 0xae408783330d46 0x27dc14e816102ca 0x1fdc69683a70122)) (q (w 0x1d8401d857d03b2 0x6c3d180211066 0x13cc26c8549096a 0x157401680df082a) (w 0xb5448587f68077 0x1262a480211096 0x1364024803b0f79 0x271468b403b805a))) (q (q (w 0x1bb40dd82b10096 0xf1c229845b014e 0xe40c080210fee 0xb427b80df09b2) (w 0xe24425402d8076 0x213c01d8843005a 0xf2016c0010072 0x846f840399a82)) (q (w 0x1e8c01688090226 0xbca016c8190036 0x139417940138026 0x1ef201dc18d00f6) (w 0x1e8c01088190cae 0xb601687130036 0x78a01ec07f010d 0xf1c229830704fe)))) (q (q (q (w 0x1f54010838f1096 0x21a024c603005a 0xa5c2be404d8b5e 0x1e6417787b280a7) (w 0xfac26040578a0e 0x1b6117852c80d7 0x54021841d01a1 0x6240c6845d07be)) (q (w 0x204c06e88110986 0x1eca00acc930ea6 0x1a4c09040438a0e 0xf1c29683df030e) (w 0xb4413409988ba 0x2ae593857c814f 0x1a12059c53106c9 0x1f32060c1f90672))) (q (q (w 0x21e440840c5872e 0x3374512818a8193 0x226465840d18b8e 0x209c16e882481b7) (w 0x434088834081bb 0x26412f85c70742 0x2122071c53101c3 0x44405940e98a9e)) (q (w 0x12142638121021a 0x1a2c015884f0eda 0xaf426e84df0f62 0x2ce1c8842e8057) (w 0x1ddc07082590151 0x12140e3879b0f1e 0x97c06440eb8c02 0x71c07581130d9e))))) (q (q (q (q (w 0x69c24286010a9a 0x3e006800e81d7 0x972078c24d027d 0x466396882906b2) (w 0x21a08dc079173d 0xa0c49d411d8d7e 0xa0408d412784d6 0xdcc3cc411b840e)) (q (w 0x1e7439f878f0e42 0x2dac04241318f36 0x10d410380a900f6 0x207c2b187c31a0e) (w 0x46a042c5f71bea 0x4d60c580fd00f6 0x214043413d8312 0x107c3e140858002))) (q (q (w 0x5164c983ba8287 0x5a409a85b91be1 0x16e42e0857d0f7a 0xdf404580a8826b) (w 0x29bc02484e90242 0x1e1c21b82bf061a 0x10d469087611066 0x32dc0b485b90c8e)) (q (w 0x4d433c84351bee 0x1a840aa4135810a 0x81c0518a1504ea 0x10ec0c740a38546) (w 0x28c16d81130a22 0x1aec64c848502d2 0x4d4002842f117a 0x2142e0857d086a)))) (q (q (q (w 0x10d40428cbf0002 0x28e03d8254810b 0x4e409ac3910579 0x29b405480fd00f6) (w 0x5260428342828f 0x5a40a5c7b10a59 0x2ecc1db82bd027a 0x3da0a6c20705ce)) (q (w 0x3e4570806f016a 0xf4453f8d830846 0x1ec403640b588e6 0x1b746db80b5057a) (w 0x1ed41c282850e46 0x1edc3a187ab0f86 0x5240a6857d140a 0xd4c114406d8a92))) (q (q (w 0x38ac23980b51b06 0x213c1b987391b56 0x157c41f876d105a 0x2d62be85490bee) (w 0xff40708baf0899 0x15342428cdd038e 0x2240418139057a 0x29b405480fd00f6)) (q (w 0x2432041c1690aba 0x2140368083016a 0x5240a6857d140a 0x37c121406d8a92) (w 0x114c23583c70192 0xf2426c81791b06 0x15242ae80eb0046 0x1b6042806d05be)))))) (q (q (q (q (q (w 0x2a2003c0070579 0x46a041ca6d0146 0x1ebc165807b13e2 0xca40368d2d0afa) (w 0x52c15e40a3810a 0x81c1738bb3076e 0x2d62a487bd0372 0x2a403d854500c1)) (q (w 0x281a030c3d105ce 0x24940f989710b9e 0xa0407d40f9840e 0x11140c785d501fa) (w 0x236c20780f900f6 0x5262a4820705ce 0x145c05480890771 0x324c53d810d0222))) (q (q (w 0x6e4427876109be 0x12140a4857d12b2 0x2d40b48061057a 0x28c03680850a92) (w 0x1184151843080c3 0x1ebc1948d2d0afa 0x37c37f40a3810a 0xdec6c1810508d6)) (q (w 0x1f0c01183d10792 0x1ec403540b58f1e 0x2d415e81130f86 0x191c3d5878f0b52) (w 0x152403680610146 0x37c082871880d7 0x1c2a05ac82d0642 0xfd426c80df078e)))) (q (q (q (w 0x360c229846b016a 0x191c01183c90c96 0x228c3d440b58a92 0x358a06fc82d0fb6) (w 0xba4668414989be 0x99c3cd80a900f6 0x37c24281690292 0x1ac0b480b5057a)) (q (w 0x403680610146 0x1ae38e83da80c3 0x994239827f1b05 0x15f414282370dca) (w 0x2ecc17381b903d6 0x1d4c1e885491032 0x844035406d9026 0x1d5414b800d0586))) (q (q (w 0x3e4222809f1566 0xb9c46d840f1612 0x81c3388549140a 0x2062006c7b300da) (w 0xaf4006857d06fe 0x1fb43e587b300da 0x36000808500c2 0x1ae01182c91529)) (q (w 0x15240358a030579 0xc346e780850fda 0x1e6415f87cb103e 0x403087b3001a) (w 0x14445768140801b 0x3246098e450706 0xfbc2be84731932 0x121445e8085168a))))) (q (q (q (q (w 0x694002842f199e 0x2b407b4061801a 0x45c104835302a2 0x33440f080971c8a) (w 0x1aec00e87cd1772 0x11cc4ae81911642 0x10bc24283ef0afa 0x1840e987ab000a)) (q (w 0x2d1410088bd199e 0x76000800d010a 0x33744ac83fd18a1 0x11cc66780c9006a) (w 0xb6c0428b45117a 0x694002842f003a 0x1ec0c74061801a 0x74c66e83fd089a))) (q (q (w 0x2d142398ccf00c2 0xb6c08988bd010a 0x34002842f003a 0x58c09e400d8002) (w 0x242c033852b0afa 0x1ed43df85b308b2 0x1edc3a187af0f86 0x1d3c1ae401d8f66)) (q (w 0x35c4033406182d2 0x36bc3a7845480cf 0x15f2030c0610ff2 0x512035c3a7027a) (w 0x15f415e811f040e 0x242c0338869182a 0x207c40d881108b2 0x3400e80610fda)))) (q (q (q (w 0x1ebc08487be803b 0x129c0b540619bea 0x134c1e680bf092a 0x8f43d24067836a) (w 0x1b66fa8109001a 0x62c097807d0895 0xf3409980670dc2 0xaf426c84e901fa)) (q (w 0x29bc38283530ee6 0xfd417681b1071e 0x1ff43ca83d5057e 0x1b43fc87f10e96) (w 0x7403081691bea 0x16cc1cb4061801a 0x1843f7882900db 0x18600e8df5001a))) (q (q (w 0x37d4030842b010d 0xaf200ec00d003a 0x1ec044813901c2 0x1ec2030c57d01fa) (w 0x50a042c4d90046 0x152406d40978e7a 0x25e00680968147 0x2a4536813d00c1)) (q (w 0x1860b484350aba 0x15f2056c0230579 0x255205ac5b50146 0x28e71b80870146) (w 0x2d400e8147012d 0x340f7800d0146 0x17946a082f6812f 0x7400687a50f7e))))))) (q (q (q (q (q (q (w 0xe3c3da40a3812e 0x8c26c80830b52 0x7421a855d01d6 0x20e05180971bea) (w 0xe3a051c8690579 0xa441834007800e 0x6c41868006816b 0x207c40d88110f32)) (q (w 0x37d400e800d0106 0x140594007812e 0x742d78c12803b 0x340d28829003b) (w 0x4243e34007800e 0x157401c80ea8107 0x1e441fa8701086a 0x1f3c3a387cd00c2))) (q (q (w 0xe604187ab0f96 0x10bc030c0b70721 0x343eb8039000a 0x20e00387db121a) (w 0x142178b8b0f99 0x10bc04182db0226 0x24343eb8039000a 0x3400387cb0fb6)) (q (w 0x1cf404340078002 0x8142bc817a801b 0x46c0fa805900ca 0x81c13d8971124a) (w 0x13a41c04039813a 0x19606d857c80b3 0x264a041c1df0f29 0x33a40054097899a)))) (q (q (q (w 0x2de16381ce8167 0x2ce41087570165 0x1d0c3df8ddf0015 0x18ec66e400b8f6e) (w 0x38a413440bf9022 0xf7c0e3828a81b7 0x2a429684850112 0x36a044c3c708ba)) (q (w 0x2f3c04340db800e 0x3860038e2901bf 0x16742cb80170201 0x3de53680a90022) (w 0x3941f284b5073d 0xf1c24c85610056 0x1144229813b076e 0x3dc1fe8407089a))) (q (q (w 0x151c2e3807b0022 0x3a40b480a914da 0x1db440f8849109e 0x170c0038e29107e) (w 0x114c1e980a28057 0x604208844d08a2 0xc3a001c0031336 0x1ec04d80a90d0e)) (q (w 0x19c42be807f0006 0x36c003802b0126 0x14144c4400381c2 0xedc3b38abd0ac2) (w 0xff4226845108a6 0x16dc03d85c701ee 0x1ddc3d1877f01aa 0xac00187a10f32))))) (q (q (q (q (w 0x170c0038e2901ba 0x62a001c0e101b6 0x13a4090837d00fa 0x11cc36b86ed0092) (w 0xc345378d41089a 0x5a43b08833057e 0x7c402240499c52 0x60a022c6cd06a2)) (q (w 0x34c028805b01e6 0x1460c081330822 0x14602880cd18f9 0xfd438980491a82) (w 0x5a417683531c52 0xdf414686668093 0x114423988bf00fa 0x1ec028807b089a))) (q (q (w 0x1c44417875d0152 0xfd420080490b6e 0xafc1868e2914de 0x2f6c1ab835506a6) (w 0x2fac0b482ed06b2 0x210c02280a88093 0xd5c1aa82bf1066 0xd42022c16905da)) (q (w 0xaf402480450b2a 0x2fac03f81690802 0x1c714802b072e 0x38400182bf01b6) (w 0xac0b6822a8057 0xe07080070006 0xd3a015c007068d 0xc17a40458a2e)))) (q (q (q (w 0x1f4a001c0071c52 0xc00387d505ba 0x19c42be40038002 0x109418c82388093) (w 0xa8c239809d018e 0x16fc6328bc30afa 0x18c35d88bd0056 0x6940028191000e)) (q (w 0x7c3e640518006 0x2741518b6b018e 0x16fc45e84730afa 0x1f4c01586bf19c2) (w 0xc0c880510fb6 0x2bc0694003800e 0x2f6449d4007824a 0x31040e882970afa))) (q (q (w 0x1694214827f0436 0x2bd400387791212 0xc5e881eb0afe 0x363c0768962800f) (w 0xcfc12788cd13be 0xc2a480070afe 0xa8c59b835a800f 0x6f44ef846903da)) (q (w 0x11c419f401f8afe 0x7e2bf801f0326 0x1e0018549000e 0x1e52015c5ed01a5) (w 0x206a028c6db01ae 0x31d4028405b8b16 0x2b942b480870c06 0xc31387850bda)))))) (q (q (q (q (q (w 0x37f410380788127 0x27630183968137 0x10fc03d809b00a2 0xadc37286e10806) (w 0xc0c1c580b510b2 0xc1c882bd0126 0x236c123405180b6 0x1ddc1ba40938606)) (q (w 0x24c01a86db0f2a 0x16c028862b0a92 0xc0038703017a 0x16e064824280a3) (w 0x1c0c2764093878e 0x14602884d9000e 0x1d32049c09302f1 0x134c305820308b2))) (q (q (w 0xb9c04d8097012a 0x37f4103854918ea 0x1d9441b8288812b 0x28e67c862d0ff2) (w 0x2be316806b0ff1 0x31542f6861d03ed 0x1ec3b9807104ae 0x1fdc11b83770a76)) (q (w 0x116414387af0e9a 0x216c2be858508a6 0x2ccc2c380951652 0x14401a8c851bfa) (w 0x32140578003000e 0x3152038c007006a 0x3ec63a8b610c3a 0x1ed42c282070232)))) (q (q (q (w 0x15f205ac5871462 0x1ed46fe80b51b0e 0x1b205ac0c90fde 0x2f63cd806d8c06) (w 0x1c43f78829016a 0x31d2038c0070006 0x81c2a48d4b00f2 0x177429b8098816b)) (q (w 0x31e300800b098e 0x28a05acdfd0169 0x2d40758c8508b2 0x157467c80c70afa) (w 0x31e15e86010a9a 0x1c415e8601018a 0x452038c0070006 0x18b403540c5840e))) (q (q (w 0x2cec1bb406b88b2 0x1fdc54c823710b6 0xad43a68b6715aa 0x29a4393821300de) (w 0x1ac3d78467024a 0x161c2c2845319f2 0x13e4310861b09b2 0x362c00180c50afa)) (q (w 0x14400380c50afa 0x106a035c0710006 0x16c67c80a31942 0x1ac02dc17902e2) (w 0x1364003800309f2 0x22467c406b80e2 0x2cc41440898c02 0x15f400580890147))))) (q (q (q (q (w 0x4342a68179173e 0x5407e81130222 0x188403582bd0c02 0x1c001807109b2) (w 0x15f444f80ae80d7 0x1c60018b41012a 0x33942be8ce90315 0x14400380710192)) (q (w 0xc035862b0606 0x25601a8c8480e3 0x2543f780bd1051 0x29ea038c00700e2) (w 0x19b41a784830a2a 0xc5c189853b06ae 0x1d2c1948705113e 0x118c14387f10f5e))) (q (q (w 0x33e4057845908be 0x1c062857d1b16 0x16c001807109f2 0xc03884d909f2) (w 0xcbc385405b800e 0x2ba4083862b018e 0x1c615e8ce50afa 0x1c426c80891b11)) (q (w 0x2c5748111021a 0x18042a68ce50afa 0x87c3da400b857a 0xaf431180c70bd2) (w 0x44c00a40718016 0x2c03884d902f2 0x1ac02d82bd0c02 0x134a005c0070006)))) (q (q (q (w 0x15c404b807b041a 0x81c2a48c7500f2 0x1bfc081890a802b 0x177404887b70f7e) (w 0x4b440d405b9666 0x16e02d87531026 0xc4c295866d0089 0x91427584e7062e)) (q (w 0x1c143a683dd113e 0x1fb43f887f90e96 0x2ccc6fe8b4100b6 0x37f400a857d0012) (w 0x15f45928008802b 0x342004c015018a 0x71c3f6832901c6 0xf1c25d84b905f2))) (q (q (w 0x2ba408681110a9a 0x5605182bd0c02 0x542be80c50169 0x1e92004c55d0012) (w 0x19c37f4015813a 0x6246db80fd020a 0x14ac2898c1902c6 0x1d0c3d9878f02e2)) (q (w 0x1b43bb40458f6e 0x145c07f834e80b7 0x19e27584e70a56 0x9da035c9a1087d) (w 0x32c2b48741047e 0x29b407e82fd09aa 0x1ac03d808b011e 0x2e420c8175052a))))))))) (q (q (q (q (q (q (q (w 0x180c39f80670dfa 0x1c60438587096a 0xf1a03cc22b0f39 0x1e62038c07900e2) (w 0x11402d807100da 0x2c12036c0090b0e 0x1140ee81ff0536 0x32c48240458012)) (q (w 0x12d407e82fd09a6 0x1ac045808f0642 0x1e6431182eb0256 0x2202035c6030e7e) (w 0x1ac19e86fd00ce 0x18ac30187990e7e 0x11402d839700f2 0x2c004801500da))) (q (q (w 0xb7c003800300a2 0xc003800b0012 0x14605e87ee808b 0x21c30182ff0f1d) (w 0xed43fb405b8122 0xa1c02d87af0f2a 0x5402880450afa 0xc003800b0012)) (q (w 0x136427c8092802b 0x1c0058009002a 0x1eba003c1350006 0x1c00040098daa) (w 0x561d687ba8017 0x1161058cb50579 0x10e42be80410a22 0x29b405483a701fa)))) (q (q (q (w 0x17bc2bd404182d2 0x355c579813f00aa 0x1cc40f4857d0546 0x1464375807b0122) (w 0x1b5c11a843f0a26 0xb442ff8de10806 0xc00a84170082 0x1061918b66802b)) (q (w 0x5600580150001 0x2c028c3ad102d 0xd9200ac001002a 0xaa41de801702ce) (w 0xf1c450852b0806 0x1eec3d780090f7a 0x2ea004c7b70e86 0xc7c1a083151066))) (q (q (w 0x12045cd80cb08fe 0x3f4008808b038a 0xb9425a8a6d0152 0x4609184170012) (w 0x17743fc8e3b03f5 0x2c00480110afa 0x2c0288135002a 0x11418a40098002)) (q (w 0xe9c07e857d017e 0x20443f787b50312 0x2400088270192 0x371c04340098016) (w 0x2600080090016 0x632005c32d0ef5 0x152400f401183aa 0x30dc2d38a90802b))))) (q (q (q (q (w 0x363c07682eb066a 0x5e2bf8179059e 0x7e10b81c30181 0x23d414f8b75027d) (w 0x15f2022c1bb16ca 0xe9c1b3826f1afa 0x1e543cc81310152 0xf8400d878f0eee)) (q (w 0x1c6c02786f680a3 0x7c179405b8eca 0x180c15f82ef02c2 0x19e1368d7c803f) (w 0x157401184f10891 0xaf4300834a80d7 0x6c02881790046 0xbca028c001006a))) (q (q (w 0x7a036ca9304c6 0x2a4c00986cf02ca 0x7e00d8ad08027 0x1c640d840110a5) (w 0x16d415f81130025 0x191c15e801f00e2 0x1cf4028855d0432 0x682009c00100a2)) (q (w 0x11ac239892106ce 0x1c8466881b70276 0x29ec56f807b0a26 0x324c24280a91456) (w 0x1e3c47d87990eee 0x15a00fc2bd0036 0x137c02787090622 0x27846fc815d02d2)))) (q (q (q (w 0x1b202bc1130036 0x15f415f81130c8e 0x144009801f00ae 0x2140214057857a) (w 0xaf400f811300ae 0x5bc6c1401f8026 0x8c26c85490792 0x400f80130036)) (q (w 0x1fa4025874c8027 0xfd438281b716ee 0x191c3fe801b0f2a 0x15f42e08d710f5e) (w 0x1c9a00fc01300a2 0x1d2c3f8801f008e 0x42c19487ed0ffa 0x1e543d78ae9021e))) (q (q (w 0x6c028857d0b82 0x6c3c3401f8026 0x4c51f404380a2 0x111c382404780a2) (w 0x2c141fa822103a2 0xb42dc80190466 0x14415086471c06 0x7c02380130086)) (q (w 0xb6027815c803f 0x4c028801f0cf5 0x256402840138002 0x4e00981370026) (w 0x5a42d784050725 0x30c053873d15a2 0x14451f801b00a2 0xc4009c0130a46)))))) (q (q (q (q (q (w 0x1824168401f8036 0x6c03b80128063 0x63c13183b08087 0x16d4182862d0226) (w 0xb6c002842f003e 0x7e2be801b0026 0xa7c14980e7001d 0x3e0c8839d0532)) (q (w 0x10bc00d803105b5 0x11bc0074031800a 0xb6c15f8005085e 0x1140d140478036) (w 0x10c02387b5032a 0x256200fc01f0026 0x4c01881b90042 0xc444e800e8063))) (q (q (w 0x10bc00d82db0226 0x1ec2018c013000a 0x1eca013c4d9004e 0x6c16d81131926) (w 0x1ed40ca8027085e 0x4c002801f0062 0x7e01088268027 0x1e82009c0130001)) (q (w 0x4c17a402185ba 0x4c00d87a10ce6 0x178c24f848a804f 0xf8401340318bce) (w 0x1c42013c013115e 0xc42a3894d009e 0x41402d83790d5a 0x371c2e18113021e)))) (q (q (q (w 0x56c15f80130036 0xbca018c16102d2 0xa84018803b0fba 0xafc009801b1b8e) (w 0x14aa018c027014e 0x21245ed83c700b2 0xcc02784530682 0x1bac388844100fa)) (q (w 0x16dc2a1882f0eba 0xaf40c5807b05a2 0x44c085810f020a 0xa84053803113c2) (w 0x4c00d8dc7004e 0x29c009801b0042 0x6c016820e8043 0x860108000805b))) (q (q (w 0x24544da86211289 0x174c1a98b8318f6 0x9ec11880551a36 0x62c15e807b04f2) (w 0xa8400d81890226 0x302403340318026 0x148c39c4033962e 0xc0c58b8ddd0636)) (q (w 0x1ec5b581eb05e2 0x5a401683f1031a 0x4c2016c03102b6 0x8401680330036) (w 0x148c45b4021804e 0x29c010857d0c2a 0x8601380130036 0x34fc053813705f5))))) (q (q (q (q (w 0x8600980210036 0x271460480f1096d 0x6c150800f0736 0x29c17d81910026) (w 0x140098797004e 0x37a007c0210036 0x3c009801b0c0e 0x5e430080ac801f)) (q (w 0x6e103857c8027 0x15f2010c2710af9 0xa542be4027813e 0xc61308954805b) (w 0x15f2019ccf50af9 0x9841ad403b954e 0x11613085028087 0x15f2023c3f30af9))) (q (q (w 0x6742be404b9896 0x1465b6857c809f 0xf2a02ac2610f05 0x33942be405784c2) (w 0x2e005857c80b3 0x15f202dc09b0af9 0x5c2be4067811a 0xe601c857c802f)) (q (w 0x189a036c005085d 0x472015c5850056 0x1dbc0694071801e 0x326203bc973024a) (w 0xac3154079801e 0x243d5402b8252 0x3c64c807d801e 0x109c19a81ec810b)))) (q (q (q (w 0x212044c1291b1e 0xbd2042c7af0b82 0x1343ea408b8c06 0x136301800f0fae) (w 0x180c16a8699019d 0x722046c549147e 0xafc04681a70786 0xb94045804d0e7a)) (q (w 0x694643408b806a 0x4026808b006a 0x1360188086806b 0x1402043c00f0005) (w 0xb3c10e802b024a 0x15402180570b4a 0x3362015c57f0ada 0x7ac2f789390606))) (q (q (w 0x1524025856d03da 0x1c4a021c57f0032 0x280c08281a709f2 0x2f3c15f82e505de) (w 0x16dc00085bd0162 0x12e01a808700ea 0x13e40d382671031 0x4025830b0e26)) (q (w 0x16f42db80b109b2 0xb9400789cb00ea 0x12e1f08087006a 0x10c3da85270dfd) (w 0x31042d28125034e 0x33641f4833503ce 0xedc0f685ef1496 0x1524015856b00a2))))))) (q (q (q (q (q (q (w 0x21c2bf801905ca 0x660258001006a 0xbd2015c05312d1 0x2643cc40359c52) (w 0x1e6c6fa81a711f6 0x152403282490f3a 0xd42ae84350032 0x641a240358002)) (q (w 0x73401680328087 0x4cc0398ac90382 0x1dc1b8803f075e 0x2c012800f12e6) (w 0x3372016c36b0476 0x1baa019c4850692 0x9cc03d80470922 0xb40df87310a32))) (q (q (w 0x17fc07a8825187a 0x6b417a8e391296 0x2c012800f0476 0xb600080350086) (w 0x8c21a80eb0f31 0x6401681790aba 0x1ec054800c8047 0x37f43008c7500b6)) (q (w 0x2ecc0d68115057a 0x8c00d80350a92 0xea4035400d805a 0x340004023844e) (w 0xff40198cce801b 0x18c01b85470cc2 0x18040178005117a 0x7c000802d80da)))) (q (q (q (w 0xb6c03c800f115e 0x318a00fc019001a 0x140c888bd0072 0x7c007801905b6) (w 0x331c1624005801a 0x63405481fc801b 0xbe0bc80b0803f 0x3c21a80050006)) (q (w 0x1c32001c0010032 0x9440d58db70266 0x2c3da83c708a6 0x3c0ac86c109b2) (w 0x140018087086a 0xec59b81d08067 0x2f5c02e80670156 0x140248661001a))) (q (q (w 0x10340208900801b 0xac22683e3009e 0x794278846b0842 0x360248005001a) (w 0x794094801f0579 0x564006807b0066 0x2c21a8005001e 0x2da00fc003010e)) (q (w 0x11ac2e880210c42 0x9c00f85a5014a 0xc0058049001a 0x21c002800f02b2) (w 0x15245e8400b886a 0x6c0028087001b 0xb2001c0030016 0x1e40318c130b6e))))) (q (q (q (q (w 0x6400182db001e 0x2c00d800c8017 0xc16d8005010e 0x7ea001c0010032) (w 0x3c3c880011b8e 0x1600c80030f4a 0x14000801303f5 0x643d2800f0f22)) (q (w 0xbc00040058006 0x140438019086a 0x2e0cb8002800b 0x3c3e985ff00e1) (w 0x4e2b387d2801b 0x6e00780610fad 0x180400181a50051 0x6e002806d0036))) (q (q (w 0x227a00fc04d0005 0x14ec1aa835701b2 0xa1c11b875d105e 0x7c71c8de10bfe) (w 0x2c00180310032 0x21aa005c001001a 0x37ea006c003001e 0x21c489802300f6)) (q (w 0x36005800d001e 0x1ac0f5807b024d 0x180404082bd1766 0xc01880870a92) (w 0x4005800d003e 0x2fda005c0010036 0xc246db85a510ca 0x34ec36082510356)))) (q (q (q (w 0xa1422985130dba 0x1eac3da83c708ba 0xc03f87430f6e 0x2c007815909b2) (w 0xa006c435010e 0xb0c077401b807a 0x1a3c61e8353125e 0x26b429d86210c36)) (q (w 0x9fc2e88d3b00be 0x29423585a50dd6 0x1f4c0f284f11b56 0x6c2ff8de11296) (w 0x10d40078159001a 0x2c0018005004a 0xb3431f4003810e 0x7442d381bd185e))) (q (q (w 0x79c2a48bd1148a 0x10d40ac8b370d82 0x21c00780030afe 0xe000800b000a) (w 0x612006c06900c5 0x7b4170806f091e 0x363c66c81e70112 0x342bf81bd07b2)) (q (w 0x22f419784731a76 0x1400786bb18c6 0xc0c880870016 0x1e4404180088007) (w 0x160018019001e 0x13641db84d50579 0x242c17c801101fa 0x3c5f087c7008a)))))) (q (q (q (w 0x4a005c6d10006 0x3c0018a3f0142 0x3400587d6801b 0xc51f807d0f9a) (w 0x3c004800f000a 0x160008003147e 0xfda005c00f1179 0x4002800f003a)) (q (w 0x1f4c1b883e6800b 0x64007879119c2 0x3c004400d8006 0x34004c5430006) (w 0x1f2a006c0870006 0xc00687c70482 0x260018009001e 0x640078059002d))) (q (q (w 0x3632006c0050afe 0x240068085001e 0x1a008c003010e 0x346968003001e) (w 0x4404380090006 0xb7460940078002 0x3c0038063001e 0x21c00180148013)) (w 0x2c00080050012 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h79 h95 h97 h109 h112 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4115 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1855,(R u63 Z3030 63)⟩,⟨(R u15 Z305 15),Z1184,Z2065,Z3496⟩,⟨Z516,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3925⟩,⟨Z721,Z1606,Z2679,Z4026⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4133 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z3117⟩,⟨Z345,Z1217,(R u98 Z2145 98),Z3651⟩,⟨Z554,Z1423,(R u126 Z2375 126),Z3944⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1666 1) 34),Z2756,Z4044⟩⟩,⟨⟨⟨Z194,Z4150,Z194,Z194⟩,(R (R Z1071 u93 93) u117 117),(R Z1983 u167 167),(R u63 Z3233 63)⟩,⟨Z401,Z1254,(R Z2193 u171 171),Z3816⟩,⟨Z604,Z1442,(R Z2459 u176 176),Z3984⟩,⟨(R (R Z828 u79 79) u112 112),Z1768,(R u63 Z2826 63),(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨Z249,Z1129,Z2026,Z3318⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2230,Z3906⟩,⟨(R u15 Z630 15),(R u126 Z1539 126),(R Z2615 u179 179),(R Z4007 u117 117)⟩,⟨(R u82 Z909 82),(R u34 Z1801 34),(R (R Z2933 u61 61) u185 185),(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4119 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,Z1875,(R u63 Z3037 63)⟩,⟨(R u15 Z314 15),Z1192,Z2083,Z3582⟩,⟨Z522,Z1399,Z2285,(R Z3930 u109 109)⟩,⟨(R (R u15 Z747 15) u143 143),(R Z1630 u160 160),Z2690,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4137 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R u98 Z1942 98),(R Z3121 u123 123)⟩,⟨(R Z351 u79 79),Z1224,(R u98 Z2154 98),Z3703⟩,⟨(R Z564 u79 79),Z1427,(R u63 Z2390 63),Z3950⟩,⟨Z790,(R u98 Z1735 98),Z2795,Z4048⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R Z2006 u111 111),(R u63 Z3243 63)⟩,⟨Z405,(R (R Z1287 u93 93) u121 121),Z2200,Z3848⟩,⟨Z611,Z1464,Z2512,Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,Z2897,Z4068⟩⟩,⟨⟨Z281,(R Z1154 u151 151),Z2034,Z3325⟩,⟨Z463,Z1351,Z2240,Z3911⟩,⟨(R u15 Z634 15),(R u126 Z1545 126),Z2630,(R Z4011 u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2965,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4124 u109 109) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3085⟩,⟨(R u15 Z320 15),Z1202,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3632⟩,⟨(R u15 Z530 15),Z1404,(R (R Z2302 u61 61) u173 173),Z3934⟩,⟨Z777,Z1646,Z2697,Z4035⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4142,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1023,(R u98 Z1950 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨Z382,Z1228,(R u98 Z2163 98),Z3726⟩,⟨Z593,Z1432,(R u63 (R u15 Z2398 15) 63),Z3955⟩,⟨Z796,(R u98 Z1740 98),(R u63 Z2811 63),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4162 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),(R Z2218 u111 111),Z3868⟩,⟨Z615,(R (R Z1473 u61 61) u157 157),(R u34 (R u18 Z2560 18) 34),Z3996⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2906 u119 119) u128 128),Z4072⟩⟩,⟨⟨Z289,Z1161,Z2044,Z3385⟩,⟨Z497,(R Z1366 u155 155),Z2252,(R Z3915 u121 121)⟩,⟨(R Z695 u142 142),(R u63 Z1562 63),(R (R Z2646 u119 119) u123 123),Z4017⟩,⟨Z926,(R u98 Z1837 98),Z3007,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4128 u109 109) u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z974 18),(R u34 Z1910 34),(R Z3096 u188 188)⟩,⟨Z332,Z1213,Z2117,Z3639⟩,⟨Z542,Z1412,Z2333,Z3938⟩,⟨(R u15 Z781 15),(R (R Z1655 u95 95) u128 128),(R (R Z2722 u61 61) u181 181),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1039,Z1962,(R u126 (R u125 Z3213 125) 126)⟩,⟨Z391,Z1234,Z2174,Z3773⟩,⟨Z598,Z1438,Z2450,Z3959⟩,⟨Z817,Z1754,(R u63 Z2820 63),(R Z4058 u93 93)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1119 82),Z2019,(R u63 Z3272 63)⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),Z2223,Z3900⟩,⟨(R u15 Z620 15),Z1503,(R u98 (R u82 Z2586 82) 98),(R Z4000 u112 112)⟩,⟨(R u82 Z902 82),(R Z1794 u97 97),(R Z2911 u128 128),(R Z4076 u121 121)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),(R Z2058 u112 112),Z3489⟩,⟨(R Z507 u66 66),Z1381,Z2259,Z3921⟩,⟨Z715,(R u63 (R u15 Z1569 15) 63),Z2654,Z4022⟩,⟨Z940,(R u98 Z1841 98),(R u63 Z3023 63),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1866,(R u63 Z3031 63)⟩,⟨(R u15 Z308 15),Z1187,Z2070,Z3498⟩,⟨(R u15 Z517 15),Z1394,(R Z2275 u112 112),Z3926⟩,⟨Z722,Z1620,Z2680,Z4027⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4134 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z347 u79 79),Z1218,(R u98 Z2148 98),Z3665⟩,⟨Z558,Z1424,(R (R Z2377 u109 109) u112 112),(R Z3945 u93 93)⟩,⟨(R u15 Z786 15),(R u34 (R u1 Z1668 1) 34),(R Z2779 u62 62),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4153 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1074 u93 93) u117 117),(R Z1984 u167 167),(R u63 Z3234 63)⟩,⟨Z402,Z1264,(R Z2195 u171 171),Z3817⟩,⟨Z605,Z1444,(R Z2460 u176 176),(R Z3985 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,Z2859,(R Z4063 u93 93)⟩⟩,⟨⟨Z261,Z1148,Z2028,Z3319⟩,⟨(R u65 Z450 65),Z1337,Z2233,Z3907⟩,⟨(R u15 Z631 15),Z1540,(R Z2616 u179 179),(R Z4008 u117 117)⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R (R Z2934 u61 61) u185 185),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z1877,Z3042⟩,⟨(R u15 Z315 15),Z1197,Z2086,Z3602⟩,⟨(R u15 Z524 15),Z1400,(R (R Z2297 u61 61) u173 173),(R Z3931 u112 112)⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1631 u160 160),Z2691,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4138 u112 112) u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z352 u79 79),Z1225,(R u98 Z2157 98),Z3704⟩,⟨Z565,Z1428,(R u63 (R u15 Z2392 15) 63),(R Z3951 u109 109)⟩,⟨Z792,(R u98 Z1736 98),(R u126 Z2799 126),(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4158 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R Z2007 u119 119),(R u63 Z3244 63)⟩,⟨Z406,Z1288,Z2205,Z3850⟩,⟨Z612,(R (R Z1469 u61 61) u157 157),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3993⟩,⟨(R u82 (R u65 Z859 65) 82),Z1779,Z2898,(R Z4069 u109 109)⟩⟩,⟨⟨Z282,(R Z1155 u151 151),Z2040,Z3327⟩,⟨Z486,Z1361,Z2241,Z3912⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u126 Z1546 126),(R (R Z2641 u119 119) u123 123),(R Z4012 u121 121)⟩,⟨Z917,(R u98 Z1828 98),(R Z2991 u62 62),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4125 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R (R (R Z1904 u97 97) u109 109) u117 117),(R Z3092 u188 188)⟩,⟨Z323,Z1210,(R (R Z2112 u97 97) u109 109),Z3633⟩,⟨(R u15 Z531 15),Z1406,Z2329,(R Z3935 u117 117)⟩,⟨(R u15 Z778 15),Z1649,Z2699,Z4036⟩⟩,⟨⟨⟨Z172,(R Z4143 u117 117),Z172,Z172⟩,Z1027,Z1955,(R u126 (R u125 Z3210 125) 126)⟩,⟨Z385,Z1229,Z2166,Z3729⟩,⟨Z594,Z1433,(R u63 (R u15 Z2401 15) 63),(R Z3956 u117 117)⟩,⟨Z797,(R u98 Z1742 98),(R u63 Z2814 63),(R (R Z4055 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2011,(R u63 Z3269 63)⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3895⟩,⟨Z616,Z1500,(R u34 (R u18 Z2561 18) 34),(R Z3997 u109 109)⟩,⟨(R u18 Z887 18),Z1790,(R (R Z2907 u119 119) u128 128),Z4073⟩⟩,⟨⟨Z293,Z1167,Z2047,Z3422⟩,⟨Z498,(R Z1367 u155 155),Z2253,Z3916⟩,⟨Z702,(R u63 (R u15 Z1563 15) 63),Z2647,(R Z4018 u93 93)⟩,⟨Z934,(R u98 Z1838 98),(R u126 Z3010 126),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4129 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),(R u34 Z1911 34),Z3111⟩,⟨Z333,Z1214,(R u34 Z2119 34),Z3641⟩,⟨Z546,Z1413,Z2342,Z3941⟩,⟨(R u15 Z782 15),(R (R Z1656 u95 95) u128 128),(R (R Z2724 u61 61) u181 181),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z185,(R Z4147 u121 121),Z185,Z185⟩,Z1043,Z1974,(R u126 Z3221 126)⟩,⟨Z395,Z1235,Z2179,Z3794⟩,⟨Z599,Z1439,(R Z2456 u176 176),Z3981⟩,⟨Z820,Z1763,(R u63 Z2821 63),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1120 82),Z2020,(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2224,Z3901⟩,⟨(R u15 Z621 15),Z1508,(R u98 (R u82 Z2587 82) 98),Z4004⟩,⟨(R u82 Z903 82),(R Z1795 u97 97),Z2922,Z4077⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),(R Z2059 u112 112),Z3491⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),Z2265,Z3922⟩,⟨Z718,(R u63 Z1571 63),Z2655,Z4023⟩,⟨Z941,Z1850,(R u63 Z3024 63),(R Z4111 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1867,(R u63 Z3035 63)⟩,⟨(R u15 Z309 15),Z1190,Z2076,Z3505⟩,⟨(R u15 Z518 15),Z1395,Z2281,Z3928⟩,⟨Z723,(R Z1628 u160 160),Z2681,Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4135 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z348 u79 79),Z1222,(R u98 Z2151 98),Z3670⟩,⟨(R Z559 u79 79),Z1425,(R u63 Z2385 63),Z3946⟩,⟨(R u15 Z787 15),(R u34 (R u1 Z1669 1) 34),(R u126 Z2793 126),Z4046⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z1991,(R u63 Z3236 63)⟩,⟨Z403,(R (R Z1283 u93 93) u121 121),(R Z2196 u171 171),Z3823⟩,⟨Z606,Z1446,Z2488,(R Z3986 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,Z2869,Z4065⟩⟩,⟨⟨Z275,(R Z1151 u151 151),Z2029,Z3321⟩,⟨(R u65 Z452 65),Z1341,Z2235,(R Z3908 u109 109)⟩,⟨(R u15 Z632 15),(R u126 Z1541 126),(R Z2619 u179 179),Z4009⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R (R Z2935 u61 61) u185 185),(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4121 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z1882,Z3071⟩,⟨(R u15 Z317 15),Z1199,Z2088,Z3604⟩,⟨(R u15 Z525 15),Z1401,(R (R Z2299 u61 61) u173 173),Z3932⟩,⟨(R (R u15 Z749 15) u143 143),Z1643,Z2692,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4139 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u98 Z1944 98),(R Z3123 u128 128)⟩,⟨Z380,Z1226,(R u98 Z2158 98),Z3706⟩,⟨Z575,Z1429,(R u63 Z2394 63),(R Z3952 u112 112)⟩,⟨Z793,(R u98 Z1737 98),(R Z2802 u117 117),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4159 u117 117) u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3245 63)⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2211,Z3854⟩,⟨Z613,(R (R Z1470 u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z3994⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,Z2901,(R Z4070 u112 112)⟩⟩,⟨⟨Z287,Z1156,Z2041,Z3328⟩,⟨Z489,(R Z1363 u155 155),Z2242,(R Z3913 u117 117)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u63 Z1557 63),(R (R Z2642 u119 119) u123 123),Z4013⟩,⟨Z922,(R u98 Z1829 98),(R u126 Z3003 126),(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4126 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,Z1905,(R Z3093 u188 188)⟩,⟨Z329,Z1211,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3635⟩,⟨Z536,Z1407,Z2330,Z3936⟩,⟨(R u15 Z779 15),(R Z1653 u95 95),Z2716,Z4038⟩⟩,⟨⟨⟨Z175,(R Z4144 u117 117),Z175,Z175⟩,Z1032,Z1958,(R u126 (R u125 Z3211 125) 126)⟩,⟨Z387,Z1230,Z2170,Z3756⟩,⟨Z595,Z1436,(R u63 (R u15 Z2402 15) 63),Z3957⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2815 63),(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4165 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2013,(R u63 Z3270 63)⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3896⟩,⟨Z617,Z1501,(R u98 (R u82 Z2577 82) 98),(R Z3998 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,(R (R Z2909 u119 119) u128 128),(R Z4074 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1177 u95 95) u119 119),Z2053,Z3424⟩,⟨Z504,Z1369,Z2257,Z3918⟩,⟨Z703,(R u63 Z1566 63),Z2652,Z4019⟩,⟨Z935,(R u98 Z1839 98),(R Z3015 u121 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4130 u109 109) u121 121),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z998 82),(R u34 Z1916 34),Z3112⟩,⟨Z336,Z1215,(R u34 Z2122 34),Z3642⟩,⟨Z547,Z1418,Z2344,Z3942⟩,⟨(R u15 Z783 15),(R (R Z1657 u95 95) u128 128),(R (R Z2726 u61 61) u181 181),Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4148 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R Z1979 u167 167),(R u126 Z3223 126)⟩,⟨Z399,Z1242,Z2180,Z3799⟩,⟨Z600,Z1440,(R Z2457 u176 176),Z3982⟩,⟨(R (R Z825 u79 79) u112 112),Z1765,(R u63 Z2823 63),(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),Z2021,(R u63 Z3274 63)⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2228,(R Z3902 u93 93)⟩,⟨(R u15 Z622 15),(R Z1525 u62 62),Z2594,Z4005⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),Z2926,Z4081⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1181 u95 95) u119 119),(R Z2063 u112 112),Z3493⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2269,Z3923⟩,⟨Z719,(R u63 (R u15 Z1572 15) 63),Z2673,(R Z4024 u109 109)⟩,⟨Z948,Z1852,(R u63 Z3025 63),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1872,(R u63 Z3036 63)⟩,⟨Z310,Z1191,Z2077,Z3521⟩,⟨(R u15 Z519 15),Z1398,Z2283,Z3929⟩,⟨(R u15 Z735 15),(R Z1629 u160 160),Z2682,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4136 u112 112) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z350 u79 79),Z1223,(R u98 Z2152 98),Z3691⟩,⟨(R Z560 u79 79),Z1426,(R u63 Z2388 63),Z3949⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u126 Z2794 126),(R Z4047 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4155 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3241 63)⟩,⟨Z404,(R (R Z1286 u93 93) u121 121),Z2198,Z3847⟩,⟨Z610,Z1455,Z2499,Z3987⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2871,Z4067⟩⟩,⟨⟨Z277,(R Z1153 u151 151),Z2031,Z3323⟩,⟨Z455,Z1350,Z2236,(R Z3909 u112 112)⟩,⟨(R u15 Z633 15),(R u126 Z1542 126),(R Z2620 u179 179),Z4010⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2938 u61 61) u185 185),(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4122,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z965,(R (R Z1901 u97 97) u117 117),Z3081⟩,⟨(R u15 Z318 15),Z1200,Z2094,Z3613⟩,⟨(R u15 Z529 15),Z1403,(R (R Z2300 u61 61) u173 173),Z3933⟩,⟨(R (R u15 Z750 15) u143 143),Z1644,Z2696,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,Z1021,(R u98 Z1948 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨Z381,Z1227,(R u98 Z2161 98),Z3725⟩,⟨(R Z587 u140 140),Z1430,(R u63 Z2396 63),Z3954⟩,⟨Z795,(R u98 Z1739 98),(R u63 Z2808 63),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4160 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3246 63)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3866⟩,⟨Z614,(R (R Z1471 u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3995⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,Z2904,Z4071⟩⟩,⟨⟨Z288,Z1158,Z2043,Z3357⟩,⟨Z491,(R Z1364 u155 155),Z2247,Z3914⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u63 Z1560 63),(R Z2643 u119 119),Z4014⟩,⟨Z924,(R u98 Z1836 98),(R u126 Z3004 126),(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4127 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),(R u34 Z1906 34),(R Z3094 u188 188)⟩,⟨Z330,Z1212,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3637⟩,⟨Z541,Z1411,Z2331,(R Z3937 u121 121)⟩,⟨(R u15 Z780 15),(R (R Z1654 u95 95) u128 128),(R (R Z2721 u61 61) u181 181),Z4039⟩⟩,⟨⟨⟨Z176,Z4145,Z176,Z176⟩,Z1038,Z1961,(R u126 (R u125 Z3212 125) 126)⟩,⟨Z388,Z1231,Z2173,Z3765⟩,⟨Z597,Z1437,Z2446,(R Z3958 u121 121)⟩,⟨Z815,Z1746,(R u63 Z2817 63),(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),Z2016,(R u63 Z3271 63)⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3899⟩,⟨Z618,Z1502,(R u98 (R u82 Z2583 82) 98),(R Z3999 u112 112)⟩,⟨(R u82 Z901 82),Z1792,(R (R Z2910 u119 119) u128 128),Z4075⟩⟩,⟨⟨(R Z296 u66 66),(R Z1178 u119 119),Z2056,Z3488⟩,⟨(R Z506 u66 66),Z1375,Z2258,Z3920⟩,⟨Z714,(R u63 Z1568 63),Z2653,Z4020⟩,⟨Z936,(R u98 Z1840 98),(R u63 Z3019 63),(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4131 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),Z3113⟩,⟨Z342,Z1216,(R u34 Z2125 34),Z3644⟩,⟨Z548,Z1421,(R u126 Z2374 126),Z3943⟩,⟨(R u15 Z784 15),(R u34 (R u1 Z1663 1) 34),Z2753,Z4043⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4149,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1052,(R Z1982 u167 167),(R (R u126 Z3229 126) u128 128)⟩,⟨Z400,Z1248,(R Z2191 u171 171),Z3810⟩,⟨Z601,Z1441,(R Z2458 u176 176),Z3983⟩,⟨(R (R Z826 u79 79) u112 112),Z1766,(R u63 Z2824 63),(R Z4061 u93 93)⟩⟩,⟨⟨Z244,Z1126,Z2025,Z3317⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),Z2229,Z3903⟩,⟨Z628,Z1538,Z2607,Z4006⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2932,(R Z4083 u109 109)⟩⟩,⟨⟨Z303,Z1182,Z2064,Z3495⟩,⟨(R u15 Z513 15),(R (R Z1392 u95 95) u123 123),(R Z2270 u112 112),(R Z3924 u93 93)⟩,⟨Z720,(R u63 (R u15 Z1573 15) 63),Z2678,(R Z4025 u112 112)⟩,⟨Z950,Z1854,(R u63 Z3029 63),(R Z4114 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
